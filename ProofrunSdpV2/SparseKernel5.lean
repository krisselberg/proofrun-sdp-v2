module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors

  ProofrunSdpV2.SparseKernel5
  ===========================
  5-band (`dim ≤ 1280`) verified matrix & bucket-pair kernels, compact sign-magnitude
  160-bit band unpacking (`unpackSignedBand160`), factor-max bound checking (`checkFactorMaxR`),
  `checkMCols5FromFactorRange_sound` (linking `M_b.mCols` directly to `W_b.F : ChunkedTriFactor`),
  and multi-pair carry-guarded bucket checkers (`checkG4MultiPair{1,5}Safe_sound`).

  Pure kernel-checked proofs over standard Lean 4 foundations only.
-/

public import ProofrunSdpV2.SparseKernel

@[expose] public section

namespace ProofrunSdpV2

/-! ## 1. Compact Sign-Magnitude 160-Bit Band Unpacking (`2×` Smaller `M_*.lean`!) -/

def repeatMask160 (laneVal : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => laneVal + (repeatMask160 laneVal n <<< 160)

def signMask256x160 : Nat := repeatMask160 (1 <<< 159) 256
def magMask256x160 : Nat := repeatMask160 ((1 <<< 159) - 1) 256

/-- Unpack a single sign-magnitude `256 × 160`-bit `Nat` (bit 159 = sign, bits 0..158 = mag)
    into a `SignedBand` `(pos, neg)` in 5 constant-time bitwise operations!
    (Soundness is checked downstream by `checkMCols5FromFactorRange_sound` — zero extra trust!) -/
def unpackSignedBand160 (w : Nat) : SignedBand :=
  let s := w &&& signMask256x160
  let negM := s - (s >>> 159)
  let mag := w &&& magMask256x160
  let neg := mag &&& negM
  (mag - neg, neg)

def unpackBandVec5_160 (w0 w1 w2 w3 w4 : Nat) : BandVec5 :=
  ⟨unpackSignedBand160 w0, unpackSignedBand160 w1, unpackSignedBand160 w2,
   unpackSignedBand160 w3, unpackSignedBand160 w4⟩

/-! ## 2. Tight Per-Block `maxR` Check on `ChunkedTriFactor` (`checkFactorMaxR`) -/

def checkFactorRowMaxR (F : ChunkedTriFactor) (maxR i : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => decide ((F.getEntry i j).natAbs ≤ maxR) && checkFactorRowMaxR F maxR i j

def checkFactorMaxRAux (F : ChunkedTriFactor) (maxR : Nat) : Nat → Bool
  | 0 => true
  | i + 1 => checkFactorRowMaxR F maxR i (i + 1) && checkFactorMaxRAux F maxR i

/-- Check `∀ i j, (F.getEntry i j).natAbs ≤ maxR` across all lower-triangular entries of `F`. -/
def checkFactorMaxR (F : ChunkedTriFactor) (maxR : Nat) : Bool :=
  checkFactorMaxRAux F maxR F.dim

private theorem checkFactorRowMaxR_sound (F : ChunkedTriFactor) (maxR i m : Nat)
    (h : checkFactorRowMaxR F maxR i m = true) :
    ∀ j, j < m → (F.getEntry i j).natAbs ≤ maxR := by
  induction m with
  | zero => intro _ hj; omega
  | succ k ih =>
    unfold checkFactorRowMaxR at h
    have hsp := Bool.and_eq_true _ _ |>.mp h
    intro j hj
    by_cases heq : j = k
    · subst heq; exact of_decide_eq_true hsp.1
    · exact ih hsp.2 j (by omega)

theorem checkFactorMaxR_sound (F : ChunkedTriFactor) (maxR : Nat)
    (h : checkFactorMaxR F maxR = true) :
    ∀ i j, (F.getEntry i j).natAbs ≤ maxR := by
  have haux : ∀ m, checkFactorMaxRAux F maxR m = true →
      ∀ i j, i < m → j ≤ i → (F.getEntry i j).natAbs ≤ maxR := by
    intro m hm
    induction m with
    | zero => intro _ _ hi _; omega
    | succ k ih =>
      unfold checkFactorMaxRAux at hm
      have hsp := Bool.and_eq_true _ _ |>.mp hm
      intro i j hi hj
      by_cases heq : i = k
      · subst heq; exact checkFactorRowMaxR_sound F maxR i (i + 1) hsp.1 j (by omega)
      · exact ih hsp.2 i j (by omega) hj
  intro i j
  by_cases hi : i < F.dim
  · by_cases hj : j ≤ i
    · exact haux F.dim h i j hi hj
    · have hz : F.getEntry i j = 0 := F.getEntry_upper_zero (by omega)
      rw [hz]; simp
  · have hz : F.getEntry i j = 0 := by unfold ChunkedTriFactor.getEntry; simp [hi]
    rw [hz]; simp

/-! ## 3. 5-Band Exact-Packed & Factor-to-`M` Verification (`checkMCols5FromFactorRange_sound`) -/

def checkBandVec5ExactPacked (W maxVal : Nat) (v : BandVec5) : Bool :=
  checkBandExactPacked W 256 maxVal v.b0 &&
  checkBandExactPacked W 256 maxVal v.b1 &&
  checkBandExactPacked W 256 maxVal v.b2 &&
  checkBandExactPacked W 256 maxVal v.b3 &&
  checkBandExactPacked W 256 maxVal v.b4

theorem checkBandVec5ExactPacked_sound (W maxVal : Nat) (v : BandVec5)
    (h : checkBandVec5ExactPacked W maxVal v = true) :
    checkBandExactPacked W 256 maxVal v.b0 = true ∧
    checkBandExactPacked W 256 maxVal v.b1 = true ∧
    checkBandExactPacked W 256 maxVal v.b2 = true ∧
    checkBandExactPacked W 256 maxVal v.b3 = true ∧
    checkBandExactPacked W 256 maxVal v.b4 = true := by
  unfold checkBandVec5ExactPacked at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

def checkMCols5BoundRange (W dim maxM lo : Nat) (mCols : BTree BandVec5) : Nat → Bool
  | 0 => true
  | len + 1 =>
    checkBandVec5ExactPacked W maxM (mCols.get (lo + len) dim) &&
    checkMCols5BoundRange W dim maxM lo mCols len

theorem checkMCols5BoundRange_sound (W dim maxM lo len : Nat) (mCols : BTree BandVec5)
    (h : checkMCols5BoundRange W dim maxM lo mCols len = true) :
    ∀ j, lo ≤ j → j < lo + len → checkBandVec5ExactPacked W maxM (mCols.get j dim) = true := by
  induction len with
  | zero => intro _ h1 h2; omega
  | succ m ih =>
    unfold checkMCols5BoundRange at h
    have hsp := Bool.and_eq_true _ _ |>.mp h
    intro j hj1 hj2
    by_cases heq : j = lo + m
    · subst heq; exact hsp.1
    · exact ih hsp.2 j hj1 (by omega)

/-- Build `rCols` tree of `BandVec5` directly from `F : ChunkedTriFactor`. -/
def packRCols5FromFactor (F : ChunkedTriFactor) (W : Nat) : BTree BandVec5 :=
  BTree.ofFn (fun k =>
    ⟨packSignedBand W (fun r => F.getEntry r k) 0 256,
     packSignedBand W (fun r => F.getEntry r k) 256 256,
     packSignedBand W (fun r => F.getEntry r k) 512 256,
     packSignedBand W (fun r => F.getEntry r k) 768 256,
     packSignedBand W (fun r => F.getEntry r k) 1024 256⟩) F.dim

def computeMCol5FromRCols (F : ChunkedTriFactor) (rCols : BTree BandVec5) (j : Nat) : BandVec5 :=
  ⟨sumScaledBand (fun k => F.getEntry j k) (fun k => (rCols.get k F.dim).b0) (j + 1),
   sumScaledBand (fun k => F.getEntry j k) (fun k => (rCols.get k F.dim).b1) (j + 1),
   sumScaledBand (fun k => F.getEntry j k) (fun k => (rCols.get k F.dim).b2) (j + 1),
   sumScaledBand (fun k => F.getEntry j k) (fun k => (rCols.get k F.dim).b3) (j + 1),
   sumScaledBand (fun k => F.getEntry j k) (fun k => (rCols.get k F.dim).b4) (j + 1)⟩

def checkMCols5FromRColsRange (F : ChunkedTriFactor) (rCols mCols : BTree BandVec5) (lo : Nat) : Nat → Bool
  | 0 => true
  | len + 1 =>
    let j := lo + len
    (computeMCol5FromRCols F rCols j).sameVal (mCols.get j F.dim) &&
    checkMCols5FromRColsRange F rCols mCols lo len

/-- Check `M[:, j] = (F F^T)[:, j]` for columns `j ∈ [lo, lo + len)` directly from `ChunkedTriFactor F`. -/
def checkMCols5FromFactorRange (F : ChunkedTriFactor) (W lo len : Nat) (mCols : BTree BandVec5) : Bool :=
  let rCols := packRCols5FromFactor F W
  checkMCols5FromRColsRange F rCols mCols lo len

private theorem sumScaledBand_pack_tight (W L n Bc Bv : Nat)
    (coeff : Nat → Int) (v : Nat → Nat → Int) (vec : Nat → SignedBand)
    (hvec : ∀ k, k < n →
      vec k = (packLanes W L (fun i => posPart (v k i)),
               packLanes W L (fun i => negPart (v k i))))
    (hBc : ∀ k, k < n → (coeff k).natAbs ≤ Bc)
    (hBv : ∀ k i, k < n → i < L → (v k i).natAbs ≤ Bv) :
    ∃ hp hn : Nat → Nat,
      sumScaledBand coeff vec n = (packLanes W L hp, packLanes W L hn) ∧
      (∀ i, i < L → (hp i : Int) - (hn i : Int) = sumFin n (fun k => coeff k * v k i)) ∧
      (∀ i, i < L → hp i ≤ n * Bc * Bv ∧ hn i ≤ n * Bc * Bv) := by
  induction n with
  | zero =>
    exact ⟨fun _ => 0, fun _ => 0, by simp [sumScaledBand, packLanes_zero],
           fun _ _ => by simp [sumFin], fun _ _ => by simp⟩
  | succ k ih =>
    rcases ih (fun t ht => hvec t (Nat.lt_succ_of_lt ht))
              (fun t ht => hBc t (Nat.lt_succ_of_lt ht))
              (fun t i ht hi => hBv t i (Nat.lt_succ_of_lt ht) hi) with ⟨fp, fn, heq, hval, hbd⟩
    simp only [sumScaledBand]
    rw [heq, hvec k (Nat.lt_succ_self k)]
    rcases SignedBand.addScaled_pack W L (coeff k) fp fn
      (fun i => posPart (v k i)) (fun i => negPart (v k i)) with ⟨hp, hn, hpack, hstep, hstep_bd⟩
    refine ⟨hp, hn, hpack, ?_, ?_⟩
    · intro i hi; rw [hstep i, hval i hi, posPart_sub_negPart, sumFin]
    · intro i hi
      have hsum_pn : posPart (v k i) + negPart (v k i) ≤ Bv := by
        rw [posPart_add_negPart]; exact hBv k i (Nat.lt_succ_self k) hi
      have hmul_b : (coeff k).natAbs * (posPart (v k i) + negPart (v k i)) ≤ Bc * Bv :=
        Nat.mul_le_mul (hBc k (Nat.lt_succ_self k)) hsum_pn
      have h1 := hstep_bd i
      have h2 := hbd i hi
      have hsucc : (k + 1) * Bc * Bv = k * Bc * Bv + Bc * Bv := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
      constructor <;> omega

/-- **Master 5-Band Factor-to-`M` Soundness Theorem (Seals B10 for all 18 large blocks!):**
    Links `M_b.mCols` directly to `W_b.F : ChunkedTriFactor` (`M[i, j] = ∑_k F[i,k] * F[j,k]`). -/
theorem checkMCols5FromFactorRange_sound (F : ChunkedTriFactor) (W maxR maxM lo len : Nat)
    (mCols : BTree BandVec5)
    (hpos : 0 < F.dim) (hmax : F.dim ≤ 1280) (hhi : lo + len ≤ F.dim)
    (hmaxR : ∀ i j, (F.getEntry i j).natAbs ≤ maxR)
    (hmB : checkMCols5BoundRange W F.dim maxM lo mCols len = true)
    (hmEq : checkMCols5FromFactorRange F W lo len mCols = true)
    (hcarry : F.dim * maxR * maxR + maxM < 2 ^ W) :
    ∀ i j, i < F.dim → lo ≤ j → j < lo + len →
      (mCols.get j F.dim).getRow W i =
      sumFin F.dim (fun k => F.getEntry i k * F.getEntry j k) := by
  have hmB_all := checkMCols5BoundRange_sound W F.dim maxM lo len mCols hmB
  have hsame_all : ∀ j, lo ≤ j → j < lo + len →
      (computeMCol5FromRCols F (packRCols5FromFactor F W) j).sameVal (mCols.get j F.dim) = true := by
    have haux : ∀ m, checkMCols5FromRColsRange F (packRCols5FromFactor F W) mCols lo m = true →
        ∀ j, lo ≤ j → j < lo + m →
          (computeMCol5FromRCols F (packRCols5FromFactor F W) j).sameVal (mCols.get j F.dim) = true := by
      intro m hm
      induction m with
      | zero => intro _ h1 h2; omega
      | succ k ih =>
        unfold checkMCols5FromRColsRange at hm
        have hsp := Bool.and_eq_true _ _ |>.mp hm
        intro j hj1 hj2
        by_cases heq : j = lo + k
        · subst heq; exact hsp.1
        · exact ih hsp.2 j hj1 (by omega)
    exact haux len hmEq
  -- Band helper
  have hband_eq : ∀ (j base idx : Nat) (proj : BandVec5 → SignedBand),
      j < F.dim → idx < 256 →
      (∀ k, k < j + 1 →
        proj ((packRCols5FromFactor F W).get k F.dim) =
        packSignedBand W (fun r => F.getEntry r k) base 256) →
      checkBandExactPacked W 256 maxM (proj (mCols.get j F.dim)) = true →
      (sumScaledBand (fun k => F.getEntry j k)
        (fun k => proj ((packRCols5FromFactor F W).get k F.dim)) (j + 1)).sameVal
        (proj (mCols.get j F.dim)) = true →
      (proj (mCols.get j F.dim)).lane W idx =
      sumFin F.dim (fun k => F.getEntry (base + idx) k * F.getEntry j k) := by
    intro j base idx proj hj hidx hproj hbp hsv
    have hvec : ∀ k, k < j + 1 →
        proj ((packRCols5FromFactor F W).get k F.dim) =
        (packLanes W 256 (fun r => posPart (F.getEntry (base + r) k)),
         packLanes W 256 (fun r => negPart (F.getEntry (base + r) k))) := fun k hk => by
      rw [hproj k hk, packSignedBand_eq_packLanes]
    rcases sumScaledBand_pack_tight W 256 (j + 1) maxR maxR
      (fun k => F.getEntry j k) (fun k r => F.getEntry (base + r) k)
      (fun k => proj ((packRCols5FromFactor F W).get k F.dim))
      hvec (fun k _ => hmaxR j k) (fun k r _ _ => hmaxR (base + r) k) with ⟨hp, hn, hcomp, hval, hbd⟩
    have hmj := checkBandExactPacked_sound W 256 maxM (proj (mCols.get j F.dim)) hbp
    rw [hcomp, hmj.1] at hsv
    have hbd_le : ∀ t, t < 256 → hp t ≤ F.dim * maxR * maxR ∧ hn t ≤ F.dim * maxR * maxR := by
      intro t ht
      have h1 := hbd t ht
      have hle : (j + 1) * maxR * maxR ≤ F.dim * maxR * maxR :=
        Nat.mul_le_mul_right maxR (Nat.mul_le_mul_right maxR hj)
      omega
    have hl := SignedBand.sameVal_sound W 256 hp hn
      (getLane W (proj (mCols.get j F.dim)).1) (getLane W (proj (mCols.get j F.dim)).2)
      (fun t ht => by have := hbd_le t ht; have := hmj.2 t ht; omega)
      (fun t ht => by have := hbd_le t ht; have := hmj.2 t ht; omega)
      hsv idx hidx
    have hlhs : SignedBand.lane W (packLanes W 256 hp, packLanes W 256 hn) idx = (hp idx : Int) - (hn idx : Int) := by
      unfold SignedBand.lane; dsimp only
      rw [getLane_packLanes W 256 hp (fun t ht => by have := hbd_le t ht; omega) idx hidx,
          getLane_packLanes W 256 hn (fun t ht => by have := hbd_le t ht; omega) idx hidx]
    rw [hmj.1, ← hl, hlhs, hval idx hidx, sumFin_tri_truncate F j hj (fun k => F.getEntry (base + idx) k)]
    apply sumFin_congr; intro k _; exact Int.mul_comm _ _
  intro i j hi hj1 hj2
  have hj : j < F.dim := by omega
  have hbp := checkBandVec5ExactPacked_sound W maxM (mCols.get j F.dim) (hmB_all j hj1 hj2)
  have hsv := hsame_all j hj1 hj2
  unfold BandVec5.sameVal computeMCol5FromRCols at hsv
  simp only [Bool.and_eq_true] at hsv
  have hrget : ∀ k, k < j + 1 →
      (packRCols5FromFactor F W).get k F.dim =
      ⟨packSignedBand W (fun r => F.getEntry r k) 0 256,
       packSignedBand W (fun r => F.getEntry r k) 256 256,
       packSignedBand W (fun r => F.getEntry r k) 512 256,
       packSignedBand W (fun r => F.getEntry r k) 768 256,
       packSignedBand W (fun r => F.getEntry r k) 1024 256⟩ := fun k hk => by
    unfold packRCols5FromFactor
    exact BTree.get_ofFn _ F.dim k hpos (by omega) (by omega)
  unfold BandVec5.getRow
  split
  · have h := hband_eq j 0 i BandVec5.b0 hj (by omega) (fun k hk => by rw [hrget k hk]) hbp.1 hsv.1.1.1.1
    simpa using h
  · split
    · have h := hband_eq j 256 (i - 256) BandVec5.b1 hj (by omega) (fun k hk => by rw [hrget k hk]) hbp.2.1 hsv.1.1.1.2
      rw [show 256 + (i - 256) = i by omega] at h; exact h
    · split
      · have h := hband_eq j 512 (i - 512) BandVec5.b2 hj (by omega) (fun k hk => by rw [hrget k hk]) hbp.2.2.1 hsv.1.1.2
        rw [show 512 + (i - 512) = i by omega] at h; exact h
      · split
        · have h := hband_eq j 768 (i - 768) BandVec5.b3 hj (by omega) (fun k hk => by rw [hrget k hk]) hbp.2.2.2.1 hsv.1.2
          rw [show 768 + (i - 768) = i by omega] at h; exact h
        · have h := hband_eq j 1024 (i - 1024) BandVec5.b4 hj (by omega) (fun k hk => by rw [hrget k hk]) hbp.2.2.2.2 hsv.2
          rw [show 1024 + (i - 1024) = i by omega] at h; exact h

/-! ## 4. Exact-Packed Bound for `buildMCols1` (`dim ≤ 256`, Zero Disk Storage!) -/

theorem buildMCols1_exactPacked (F : ChunkedTriFactor) (W maxR : Nat)
    (hpos : 0 < F.dim) (hmax : F.dim ≤ 256)
    (hmaxR : ∀ i j, (F.getEntry i j).natAbs ≤ maxR)
    (hcarry : 2 * (F.dim * maxR * maxR) < 2 ^ W) :
    ∀ b, b < F.dim →
      checkBandExactPacked W F.dim (2 * (F.dim * maxR * maxR)) ((buildMCols1 F W).get b F.dim) = true := by
  intro b hb
  unfold buildMCols1; dsimp only
  rw [BTree.get_ofFn _ F.dim b hpos (by omega) hb]
  have hvec : ∀ k, k < b + 1 →
      (BTree.ofFn (fun k => packSignedBand W (fun r => F.getEntry r k) 0 F.dim) F.dim).get k F.dim =
      (packLanes W F.dim (fun r => posPart (F.getEntry r k)),
       packLanes W F.dim (fun r => negPart (F.getEntry r k))) := fun k hk => by
    rw [BTree.get_ofFn _ F.dim k hpos (by omega) (by omega), packSignedBand_eq_packLanes]; simp
  rcases sumScaledBand_pack_tight W F.dim (b + 1) maxR maxR
    (fun k => F.getEntry b k) (fun k r => F.getEntry r k)
    (fun k => (BTree.ofFn (fun k => packSignedBand W (fun r => F.getEntry r k) 0 F.dim) F.dim).get k F.dim)
    hvec (fun k _ => hmaxR b k) (fun k r _ _ => hmaxR r k) with ⟨hp, hn, hpack, _, hbd⟩
  rw [hpack]
  have hle_b : (b + 1) * maxR * maxR ≤ F.dim * maxR * maxR :=
    Nat.mul_le_mul_right maxR (Nat.mul_le_mul_right maxR hb)
  have hhp : ∀ j, j < F.dim → hp j < 2 ^ W := fun j hj => by have := (hbd j hj).1; omega
  have hhn : ∀ j, j < F.dim → hn j < 2 ^ W := fun j hj => by have := (hbd j hj).2; omega
  have hsr1 : packLanes W F.dim hp >>> (F.dim * W) = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (packLanes_lt W F.dim hp hhp)
  have hsr2 : packLanes W F.dim hn >>> (F.dim * W) = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (packLanes_lt W F.dim hn hhn)
  have hlanes : ∀ m, m ≤ F.dim →
      checkBandLanesBound W (2 * (F.dim * maxR * maxR)) (packLanes W F.dim hp, packLanes W F.dim hn) m = true := by
    intro m hm
    induction m with
    | zero => rfl
    | succ k ih =>
      unfold checkBandLanesBound
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, ih (by omega)⟩
      rw [getLane_packLanes W F.dim hp hhp k (by omega),
          getLane_packLanes W F.dim hn hhn k (by omega)]
      have := hbd k (by omega); omega
  unfold checkBandExactPacked
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨hsr1, hsr2⟩, hlanes F.dim (Nat.le_refl _)⟩

/-! ## 5. 5-Band Bucket-Pair Accumulator & Multi-Pair Carry-Guarded Soundness (`1` & `5`-Band!) -/

def contractColW5 (mCols : BTree BandVec5) (dim : Nat) (colP2 : List (Nat × Int)) : BandVec5 :=
  colP2.foldl (fun acc (b, c2) => acc.addScaled c2 (mCols.get b dim)) BandVec5.zero

def dotColPWithW5 (W_M : Nat) (colW : BandVec5) (colP1 : List (Nat × Int)) : Int :=
  colP1.foldl (fun acc (a, c1) => acc + c1 * colW.getRow W_M a) 0

def accumG4BucketPair5 (W_M W_out dim mult canonMask : Nat) (mCols : BTree BandVec5)
    (b1 b2 : List G4MonEntry) (acc : SignedBand) : SignedBand :=
  b2.foldl (fun acc2 (e02, e12, colP2) =>
    let colW := contractColW5 mCols dim colP2
    b1.foldl (fun acc1 (e01, e11, colP1) =>
      let lane := triIndex (e01 + e02 + e11 + e12) (e11 + e12)
      if ((canonMask >>> lane) &&& 1) == 1 then
        let v := dotColPWithW5 W_M colW colP1
        SignedBand.addAtLane W_out acc1 lane ((mult : Int) * v)
      else acc1) acc2) acc

/-- Exact multi-pair lane sum across a list of `(mult, b1, b2)` bucket pairs. -/
def exactMultiPairLane (M : Nat → Nat → Int) (canonMask targetLane : Nat)
    (pairs : List (Nat × List G4MonEntry × List G4MonEntry)) : Int :=
  pairs.foldl (fun acc (mult, b1, b2) => acc + exactBucketPairLane M mult canonMask targetLane b1 b2) 0

def multiPairCarryBound (maxM : Nat) (pairs : List (Nat × List G4MonEntry × List G4MonEntry)) : Nat :=
  pairs.foldl (fun acc (mult, b1, b2) => acc + bucketPairCarryBound maxM mult b1 b2) 0

def checkMultiPairSafe (W_M W_out dim maxM maxDeg : Nat)
    (pairs : List (Nat × List G4MonEntry × List G4MonEntry)) : Bool :=
  let degOk (b : List G4MonEntry) : Bool :=
    b.all (fun (e0, e1, p) => decide (e0 + e1 ≤ maxDeg) && colPInBounds dim p)
  pairs.all (fun (_, b1, b2) =>
    let maxL2 := b2.foldl (fun acc (_, _, p) => max acc (colPL1 p)) 0
    degOk b1 && degOk b2 && decide (maxL2 * maxM < 2 ^ W_M)) &&
  decide (multiPairCarryBound maxM pairs < 2 ^ W_out) &&
  decide (triCount (2 * maxDeg + 1) ≤ 231)

def accumG4MultiPair1 (W_M W_out dim canonMask : Nat) (mCols : BTree SignedBand)
    (pairs : List (Nat × List G4MonEntry × List G4MonEntry)) : SignedBand :=
  pairs.foldl (fun acc (mult, b1, b2) => accumG4BucketPair1 W_M W_out dim mult canonMask mCols b1 b2 acc) (0, 0)

def accumG4MultiPair5 (W_M W_out dim canonMask : Nat) (mCols : BTree BandVec5)
    (pairs : List (Nat × List G4MonEntry × List G4MonEntry)) : SignedBand :=
  pairs.foldl (fun acc (mult, b1, b2) => accumG4BucketPair5 W_M W_out dim mult canonMask mCols b1 b2 acc) (0, 0)

def checkG4MultiPair1Safe (W_M W_out dim maxM maxDeg canonMask : Nat)
    (mCols : BTree SignedBand) (pairs : List (Nat × List G4MonEntry × List G4MonEntry))
    (targets : List (Nat × Int)) : Bool :=
  checkMultiPairSafe W_M W_out dim maxM maxDeg pairs &&
  checkBandTargets W_out (accumG4MultiPair1 W_M W_out dim canonMask mCols pairs) targets

def checkG4MultiPair5Safe (W_M W_out dim maxM maxDeg canonMask : Nat)
    (mCols : BTree BandVec5) (pairs : List (Nat × List G4MonEntry × List G4MonEntry))
    (targets : List (Nat × Int)) : Bool :=
  checkMultiPairSafe W_M W_out dim maxM maxDeg pairs &&
  checkBandTargets W_out (accumG4MultiPair5 W_M W_out dim canonMask mCols pairs) targets

private theorem foldl_nat_shift {α : Type} (l : List α) (f : α → Nat) (z : Nat) :
    l.foldl (fun acc x => acc + f x) z = z + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing z with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (z + f hd), ih (f hd)]; omega

private theorem foldl_int_shift {α : Type} (l : List α) (f : α → Int) (z : Int) :
    l.foldl (fun acc x => acc + f x) z = z + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing z with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (z + f hd), ih (f hd)]; omega

private theorem foldl_g4_shift (l : List G4MonEntry) (z : Nat) :
    l.foldl (fun s (_, _, p) => s + colPL1 p) z = z + l.foldl (fun s (_, _, p) => s + colPL1 p) 0 := by
  induction l generalizing z with
  | nil => simp
  | cons hd tl ih => rcases hd with ⟨_, _, p⟩; simp only [List.foldl_cons, Nat.zero_add]; rw [ih (z + colPL1 p), ih (colPL1 p)]; omega

private theorem foldl_mp_nat_shift (maxM : Nat) (l : List (Nat × List G4MonEntry × List G4MonEntry)) (z : Nat) :
    l.foldl (fun acc (mult, b1, b2) => acc + bucketPairCarryBound maxM mult b1 b2) z =
    z + l.foldl (fun acc (mult, b1, b2) => acc + bucketPairCarryBound maxM mult b1 b2) 0 := by
  induction l generalizing z with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨mult, b1, b2⟩; simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (z + bucketPairCarryBound maxM mult b1 b2), ih (bucketPairCarryBound maxM mult b1 b2)]; omega

private theorem foldl_mp_int_shift (M : Nat → Nat → Int) (canonMask t : Nat)
    (l : List (Nat × List G4MonEntry × List G4MonEntry)) (z : Int) :
    l.foldl (fun acc (mult, b1, b2) => acc + exactBucketPairLane M mult canonMask t b1 b2) z =
    z + l.foldl (fun acc (mult, b1, b2) => acc + exactBucketPairLane M mult canonMask t b1 b2) 0 := by
  induction l generalizing z with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨mult, b1, b2⟩; simp only [List.foldl_cons, Int.zero_add]
    rw [ih (z + exactBucketPairLane M mult canonMask t b1 b2), ih (exactBucketPairLane M mult canonMask t b1 b2)]; omega

private theorem foldl_pair_int_shift (f : Nat → Int → Int) (l : List (Nat × Int)) (z : Int) :
    l.foldl (fun s (b, c) => s + f b c) z = z + l.foldl (fun s (b, c) => s + f b c) 0 := by
  induction l generalizing z with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨b, c⟩; simp only [List.foldl_cons, Int.zero_add]
    rw [ih (z + f b c), ih (f b c)]; omega

private theorem colPL1_cons (a : Nat) (c : Int) (tl : List (Nat × Int)) :
    colPL1 ((a, c) :: tl) = c.natAbs + colPL1 tl := by
  unfold colPL1; simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_nat_shift tl (fun p => p.2.natAbs) c.natAbs

private theorem max_fold_ge (l : List G4MonEntry) (z : Nat) :
    ∀ e ∈ l, colPL1 e.2.2 ≤ l.foldl (fun acc (_, _, p) => max acc (colPL1 p)) z := by
  induction l generalizing z with
  | nil => intro _ hm; contradiction
  | cons hd tl ih =>
    intro e he; rcases hd with ⟨e0, e1, p⟩
    simp only [List.foldl_cons]
    have hmono : ∀ (l' : List G4MonEntry) (w : Nat), w ≤ l'.foldl (fun acc (_, _, q) => max acc (colPL1 q)) w := by
      intro l'; induction l' with
      | nil => intro w; exact Nat.le_refl w
      | cons hx tx ihx =>
        intro w; rcases hx with ⟨_, _, q⟩; simp only [List.foldl_cons]
        exact Nat.le_trans (Nat.le_max_left w (colPL1 q)) (ihx _)
    cases he with
    | head => exact Nat.le_trans (Nat.le_max_right z (colPL1 p)) (hmono tl _)
    | tail _ htl => exact ih _ e htl

private theorem exactPairSum_abs_le (dim maxM : Nat) (M : Nat → Nat → Int)
    (hM : ∀ a b, a < dim → b < dim → (M a b).natAbs ≤ maxM)
    (colP1 colP2 : List (Nat × Int))
    (hc1 : colPInBounds dim colP1 = true) (hc2 : colPInBounds dim colP2 = true) :
    (exactPairSum M colP1 colP2).natAbs ≤ colPL1 colP1 * colPL1 colP2 * maxM := by
  have hinner : ∀ a (c1 : Int), a < dim →
      ∀ (l2 : List (Nat × Int)) (z : Int), colPInBounds dim l2 = true →
      (l2.foldl (fun s (b, c2) => s + c1 * c2 * M a b) z).natAbs ≤
      z.natAbs + c1.natAbs * colPL1 l2 * maxM := by
    intro a c1 ha l2
    induction l2 with
    | nil => intro z _; simp [colPL1]
    | cons h2 t2 ih2 =>
      intro z hl2; rcases h2 with ⟨b, c2⟩
      unfold colPInBounds at hl2; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl2
      simp only [List.foldl_cons]
      have hterm : (c1 * c2 * M a b).natAbs ≤ c1.natAbs * c2.natAbs * maxM := by
        rw [Int.natAbs_mul, Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (hM a b ha hl2.1)
      have hrec := ih2 (z + c1 * c2 * M a b) hl2.2
      have htri := Nat.le_trans (Int.natAbs_add_le z (c1 * c2 * M a b)) (Nat.add_le_add_left hterm _)
      rw [colPL1_cons]
      have hd : c1.natAbs * (c2.natAbs + colPL1 t2) * maxM =
                c1.natAbs * c2.natAbs * maxM + c1.natAbs * colPL1 t2 * maxM := by
        rw [Nat.mul_add, Nat.add_mul]
      rw [hd]; exact Nat.le_trans hrec (by omega)
  have houter : ∀ (l1 : List (Nat × Int)) (z : Int), colPInBounds dim l1 = true →
      (l1.foldl (fun acc1 (a, c1) => acc1 + colP2.foldl (fun acc2 (b, c2) => acc2 + c1 * c2 * M a b) 0) z).natAbs ≤
      z.natAbs + colPL1 l1 * colPL1 colP2 * maxM := by
    intro l1
    induction l1 with
    | nil => intro z _; simp [colPL1]
    | cons h1 t1 ih1 =>
      intro z hl1; rcases h1 with ⟨a, c1⟩
      unfold colPInBounds at hl1; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl1
      simp only [List.foldl_cons]
      have hi_bd : (colP2.foldl (fun acc2 (b, c2) => acc2 + c1 * c2 * M a b) 0).natAbs ≤ c1.natAbs * colPL1 colP2 * maxM := by
        simpa only [Int.natAbs_zero, Nat.zero_add] using hinner a c1 hl1.1 colP2 0 hc2
      have hrec := ih1 (z + colP2.foldl (fun acc2 (b, c2) => acc2 + c1 * c2 * M a b) 0) hl1.2
      have htri : (z + colP2.foldl (fun acc2 (b, c2) => acc2 + c1 * c2 * M a b) 0).natAbs ≤
          z.natAbs + c1.natAbs * colPL1 colP2 * maxM :=
        Nat.le_trans (Int.natAbs_add_le z _) (Nat.add_le_add_left hi_bd z.natAbs)
      rw [colPL1_cons, Nat.add_mul, Nat.add_mul]
      exact Nat.le_trans hrec (by omega)
  simpa [exactPairSum] using houter colP1 0 hc1

/-- Generic pack-step theorem for ONE bucket pair `(mult, b1, b2)` into ANY existing `(initP, initN)`
    given a single exact-dot oracle `hdot`. Used for BOTH 1-band and 5-band multi-pair proofs! -/
private theorem accumBucketPair_generic_pack (W_out dim maxM mult maxDeg canonMask : Nat)
    (M : Nat → Nat → Int)
    (hM : ∀ a b, a < dim → b < dim → (M a b).natAbs ≤ maxM)
    (dotStep : List (Nat × Int) → List (Nat × Int) → Int)
    (b1 b2 : List G4MonEntry)
    (hdeg1 : b1.all (fun (e0, e1, p) => decide (e0 + e1 ≤ maxDeg) && colPInBounds dim p) = true)
    (hdeg2 : b2.all (fun (e0, e1, p) => decide (e0 + e1 ≤ maxDeg) && colPInBounds dim p) = true)
    (hdot : ∀ e1 ∈ b1, ∀ e2 ∈ b2, dotStep e1.2.2 e2.2.2 = exactPairSum M e1.2.2 e2.2.2)
    (htri : triCount (2 * maxDeg + 1) ≤ 231)
    (initP initN : Nat → Nat) (initVal : Nat → Int)
    (hinit : ∀ lane, lane < 231 → (initP lane : Int) - (initN lane : Int) = initVal lane) :
    ∃ hp hn : Nat → Nat,
      b2.foldl (fun acc2 (e02, e12, colP2) =>
        b1.foldl (fun acc1 (e01, e11, colP1) =>
          let lane := triIndex (e01 + e02 + e11 + e12) (e11 + e12)
          if ((canonMask >>> lane) &&& 1) == 1 then
            SignedBand.addAtLane W_out acc1 lane ((mult : Int) * dotStep colP1 colP2)
          else acc1) acc2) (packLanes W_out 231 initP, packLanes W_out 231 initN) =
      (packLanes W_out 231 hp, packLanes W_out 231 hn) ∧
      (∀ t, t < 231 → (hp t : Int) - (hn t : Int) = initVal t + exactBucketPairLane M mult canonMask t b1 b2) ∧
      (∀ t, t < 231 → hp t ≤ initP t + bucketPairCarryBound maxM mult b1 b2 ∧
                      hn t ≤ initN t + bucketPairCarryBound maxM mult b1 b2) := by
  have hinner : ∀ (e02 e12 : Nat) (colP2 : List (Nat × Int)),
      e02 + e12 ≤ maxDeg → colPInBounds dim colP2 = true →
      (∀ l1 : List G4MonEntry,
        l1.all (fun (e0, e1, p) => decide (e0 + e1 ≤ maxDeg) && colPInBounds dim p) = true →
        (∀ e1 ∈ l1, dotStep e1.2.2 colP2 = exactPairSum M e1.2.2 colP2) →
        ∀ (p0 n0 : Nat → Nat) (v0 : Nat → Int),
        (∀ t, t < 231 → (p0 t : Int) - (n0 t : Int) = v0 t) →
        ∃ hp hn : Nat → Nat,
          l1.foldl (fun acc1 (e01, e11, colP1) =>
            let lane := triIndex (e01 + e02 + e11 + e12) (e11 + e12)
            if ((canonMask >>> lane) &&& 1) == 1 then
              SignedBand.addAtLane W_out acc1 lane ((mult : Int) * dotStep colP1 colP2)
            else acc1) (packLanes W_out 231 p0, packLanes W_out 231 n0) =
          (packLanes W_out 231 hp, packLanes W_out 231 hn) ∧
          (∀ t, t < 231 → (hp t : Int) - (hn t : Int) =
            l1.foldl (fun acc1 (e01, e11, colP1) =>
              let lane := triIndex (e01 + e02 + e11 + e12) (e11 + e12)
              if ((canonMask >>> lane) &&& 1) == 1 && lane == t then
                acc1 + (mult : Int) * exactPairSum M colP1 colP2
              else acc1) (v0 t)) ∧
          (∀ t, t < 231 →
            hp t ≤ p0 t + mult * (l1.foldl (fun s (_, _, p) => s + colPL1 p) 0) * colPL1 colP2 * maxM ∧
            hn t ≤ n0 t + mult * (l1.foldl (fun s (_, _, p) => s + colPL1 p) 0) * colPL1 colP2 * maxM)) := by
    intro e02 e12 colP2 hdeg2_e hc2_e l1
    induction l1 with
    | nil =>
      intro _ _ p0 n0 v0 hv0
      exact ⟨p0, n0, rfl, fun t ht => hv0 t ht, fun t _ => by simp⟩
    | cons hd tl ih =>
      intro hl1 hdot1 p0 n0 v0 hv0
      rcases hd with ⟨e01, e11, colP1⟩
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl1
      rcases hl1 with ⟨⟨hdeg1_e, hc1_e⟩, htl⟩
      let lane := triIndex (e01 + e02 + e11 + e12) (e11 + e12)
      have hlane_lt : lane < 231 :=
        Nat.lt_of_lt_of_le (triIndex_lt (by omega) (by omega)) htri
      have hdot_hd := hdot1 (e01, e11, colP1) (List.Mem.head tl)
      have hdot_tl : ∀ e1 ∈ tl, dotStep e1.2.2 colP2 = exactPairSum M e1.2.2 colP2 :=
        fun e1 he1 => hdot1 e1 (List.Mem.tail _ he1)
      simp only [List.foldl_cons]
      by_cases hmask : ((canonMask >>> lane) &&& 1) == 1
      · have hmask' : ((canonMask >>> triIndex (e01 + e02 + e11 + e12) (e11 + e12)) &&& 1) == 1 := hmask
        simp only [hmask', ite_true]
        rw [hdot_hd]
        let v := exactPairSum M colP1 colP2
        have hv_abs : ((mult : Int) * v).natAbs ≤ mult * colPL1 colP1 * colPL1 colP2 * maxM := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          have := Nat.mul_le_mul_left mult (exactPairSum_abs_le dim maxM M hM colP1 colP2 hc1_e hc2_e)
          simpa [Nat.mul_assoc] using this
        rcases SignedBand.addAtLane_pack W_out 231 lane hlane_lt ((mult : Int) * v) p0 n0 with
          ⟨mp, mn, hmpack, hmval, hmbd⟩
        rw [hmpack]
        let nextV : Nat → Int := fun t =>
          if ((canonMask >>> lane) &&& 1) == 1 && lane == t then v0 t + (mult : Int) * v else v0 t
        have hnext : ∀ t, t < 231 → (mp t : Int) - (mn t : Int) = nextV t := by
          intro t ht; rw [hmval t, hv0 t ht]; dsimp only [nextV]; simp only [hmask, Bool.true_and]
          by_cases hte : t = lane
          · subst hte; simp
          · have hne : (lane == t) = false := beq_false_of_ne (Ne.symm hte); simp [hte, hne]
        rcases ih htl hdot_tl mp mn nextV hnext with ⟨hp, hn, hpack, hval, hbd⟩
        refine ⟨hp, hn, hpack, fun t ht => ?_, fun t ht => ?_⟩
        · have := hval t ht; dsimp only [nextV, lane, v] at this; rw [hmask'] at this; exact this
        · have h1 := hbd t ht; have h2 := hmbd t
          rw [Nat.zero_add, foldl_nat_shift tl (fun x => colPL1 x.2.2) (colPL1 colP1)]
          have hmul_d : mult * (colPL1 colP1 + tl.foldl (fun s (_, _, p) => s + colPL1 p) 0) * colPL1 colP2 * maxM =
              mult * colPL1 colP1 * colPL1 colP2 * maxM +
              mult * tl.foldl (fun s (_, _, p) => s + colPL1 p) 0 * colPL1 colP2 * maxM := by
            rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
          rw [hmul_d]
          have hif : (if t = lane then ((mult : Int) * v).natAbs else 0) ≤ mult * colPL1 colP1 * colPL1 colP2 * maxM := by
            split
            · exact hv_abs
            · exact Nat.zero_le _
          constructor <;> omega
      · have hmask' : (((canonMask >>> triIndex (e01 + e02 + e11 + e12) (e11 + e12)) &&& 1) == 1) = false :=
          Bool.eq_false_iff.mpr hmask
        simp only [hmask', Bool.false_eq_true, ite_false]
        let nextV : Nat → Int := fun t =>
          if ((canonMask >>> triIndex (e01 + e02 + e11 + e12) (e11 + e12)) &&& 1) == 1 &&
              triIndex (e01 + e02 + e11 + e12) (e11 + e12) == t then
            v0 t + (mult : Int) * exactPairSum M colP1 colP2
          else v0 t
        have hnext : ∀ t, t < 231 → (p0 t : Int) - (n0 t : Int) = nextV t := fun t ht => by
          dsimp only [nextV]; simp only [hmask', Bool.false_and, Bool.false_eq_true, ite_false]; exact hv0 t ht
        rcases ih htl hdot_tl p0 n0 nextV hnext with ⟨hp, hn, hpack, hval, hbd⟩
        refine ⟨hp, hn, hpack, fun t ht => ?_, fun t ht => ?_⟩
        · have := hval t ht; dsimp only [nextV] at this; rw [hmask'] at this; exact this
        · have h1 := hbd t ht
          rw [Nat.zero_add, foldl_g4_shift tl (colPL1 colP1)]
          have hle : mult * tl.foldl (fun s (_, _, p) => s + colPL1 p) 0 * colPL1 colP2 * maxM ≤
              mult * (colPL1 colP1 + tl.foldl (fun s (_, _, p) => s + colPL1 p) 0) * colPL1 colP2 * maxM := by
            apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; omega
          constructor <;> omega
  -- Helper: shift initial accumulator in exactBucketPairLane
  have h1_shift : ∀ (l1 : List G4MonEntry) (e02 e12 : Nat) (colP2 : List (Nat × Int)) (t : Nat) (z : Int),
      l1.foldl (fun acc1 (e01, e11, colP1) =>
        let lane := triIndex (e01 + e02 + e11 + e12) (e11 + e12)
        if ((canonMask >>> lane) &&& 1) == 1 && lane == t then
          acc1 + (mult : Int) * exactPairSum M colP1 colP2
        else acc1) z =
      z + l1.foldl (fun acc1 (e01, e11, colP1) =>
        let lane := triIndex (e01 + e02 + e11 + e12) (e11 + e12)
        if ((canonMask >>> lane) &&& 1) == 1 && lane == t then
          acc1 + (mult : Int) * exactPairSum M colP1 colP2
        else acc1) 0 := by
    intro l1 e02 e12 colP2 t
    induction l1 with
    | nil => intro z; simp
    | cons hd tl ih =>
      intro z; rcases hd with ⟨e01, e11, colP1⟩
      simp only [List.foldl_cons]
      split
      · rw [ih (z + _), ih (0 + _)]; omega
      · rw [ih z]
  have hexact_shift : ∀ (l2 : List G4MonEntry) (t : Nat) (z : Int),
      l2.foldl (fun acc2 (e02, e12, colP2) =>
        b1.foldl (fun acc1 (e01, e11, colP1) =>
          let lane := triIndex (e01 + e02 + e11 + e12) (e11 + e12)
          if ((canonMask >>> lane) &&& 1) == 1 && lane == t then
            acc1 + (mult : Int) * exactPairSum M colP1 colP2
          else acc1) acc2) z =
      z + exactBucketPairLane M mult canonMask t b1 l2 := by
    intro l2 t
    induction l2 with
    | nil => intro z; simp [exactBucketPairLane]
    | cons hd tl ih =>
      intro z; rcases hd with ⟨e02, e12, colP2⟩
      unfold exactBucketPairLane; simp only [List.foldl_cons]
      have hfst := h1_shift b1 e02 e12 colP2 t z
      rw [hfst]
      have hih1 := ih (z + b1.foldl (fun acc1 (e01, e11, colP1) =>
        let lane := triIndex (e01 + e02 + e11 + e12) (e11 + e12)
        if ((canonMask >>> lane) &&& 1) == 1 && lane == t then
          acc1 + (mult : Int) * exactPairSum M colP1 colP2
        else acc1) 0)
      have hih2 := ih (b1.foldl (fun acc1 (e01, e11, colP1) =>
        let lane := triIndex (e01 + e02 + e11 + e12) (e11 + e12)
        if ((canonMask >>> lane) &&& 1) == 1 && lane == t then
          acc1 + (mult : Int) * exactPairSum M colP1 colP2
        else acc1) 0)
      rw [hih1, hih2]; omega
  have houter : ∀ (l2 : List G4MonEntry),
      l2.all (fun (e0, e1, p) => decide (e0 + e1 ≤ maxDeg) && colPInBounds dim p) = true →
      (∀ e1 ∈ b1, ∀ e2 ∈ l2, dotStep e1.2.2 e2.2.2 = exactPairSum M e1.2.2 e2.2.2) →
      ∀ (p0 n0 : Nat → Nat) (v0 : Nat → Int),
      (∀ t, t < 231 → (p0 t : Int) - (n0 t : Int) = v0 t) →
      ∃ hp hn : Nat → Nat,
        l2.foldl (fun acc2 (e02, e12, colP2) =>
          b1.foldl (fun acc1 (e01, e11, colP1) =>
            let lane := triIndex (e01 + e02 + e11 + e12) (e11 + e12)
            if ((canonMask >>> lane) &&& 1) == 1 then
              SignedBand.addAtLane W_out acc1 lane ((mult : Int) * dotStep colP1 colP2)
            else acc1) acc2) (packLanes W_out 231 p0, packLanes W_out 231 n0) =
        (packLanes W_out 231 hp, packLanes W_out 231 hn) ∧
        (∀ t, t < 231 → (hp t : Int) - (hn t : Int) = v0 t + exactBucketPairLane M mult canonMask t b1 l2) ∧
        (∀ t, t < 231 → hp t ≤ p0 t + bucketPairCarryBound maxM mult b1 l2 ∧
                        hn t ≤ n0 t + bucketPairCarryBound maxM mult b1 l2) := by
    intro l2
    induction l2 with
    | nil =>
      intro _ _ p0 n0 v0 hv0
      exact ⟨p0, n0, rfl, fun t ht => by simp [exactBucketPairLane, hv0 t ht],
             fun t _ => by simp [bucketPairCarryBound]⟩
    | cons hd tl ih =>
      intro hl2 hdot2 p0 n0 v0 hv0
      rcases hd with ⟨e02, e12, colP2⟩
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl2
      rcases hl2 with ⟨⟨hdeg2_e, hc2_e⟩, htl⟩
      simp only [List.foldl_cons]
      rcases hinner e02 e12 colP2 hdeg2_e hc2_e b1 hdeg1
        (fun e1 he1 => hdot2 e1 he1 _ (List.Mem.head tl)) p0 n0 v0 hv0 with ⟨mp, mn, hmpack, hmval, hmbd⟩
      rw [hmpack]
      rcases ih htl (fun e1 he1 e2 he2 => hdot2 e1 he1 e2 (List.Mem.tail _ he2)) mp mn _ hmval with
        ⟨hp, hn, hpack, hval, hbd⟩
      refine ⟨hp, hn, hpack, fun t ht => ?_, fun t ht => ?_⟩
      · rw [hval t ht]
        have hstep_ex : exactBucketPairLane M mult canonMask t b1 ((e02, e12, colP2) :: tl) =
            b1.foldl (fun acc1 (e01, e11, colP1) =>
              let lane := triIndex (e01 + e02 + e11 + e12) (e11 + e12)
              if ((canonMask >>> lane) &&& 1) == 1 && lane == t then
                acc1 + (mult : Int) * exactPairSum M colP1 colP2
              else acc1) 0 + exactBucketPairLane M mult canonMask t b1 tl := by
          unfold exactBucketPairLane; simp only [List.foldl_cons]
          exact hexact_shift tl t _
        rw [hstep_ex, h1_shift b1 e02 e12 colP2 t (v0 t)]; omega
      · have h1 := hbd t ht; have h2 := hmbd t ht
        unfold bucketPairCarryBound at h1 ⊢
        dsimp only at h1 ⊢
        have h1' : hp t ≤ mp t + mult * (b1.foldl (fun s (_, _, p) => s + colPL1 p) 0) *
                     (tl.foldl (fun s (_, _, p) => s + colPL1 p) 0) * maxM ∧
                   hn t ≤ mn t + mult * (b1.foldl (fun s (_, _, p) => s + colPL1 p) 0) *
                     (tl.foldl (fun s (_, _, p) => s + colPL1 p) 0) * maxM := h1
        simp only [List.foldl_cons, Nat.zero_add]
        rw [foldl_g4_shift tl (colPL1 colP2)]
        have hd : mult * (b1.foldl (fun s (_, _, p) => s + colPL1 p) 0) *
                  (colPL1 colP2 + tl.foldl (fun s (_, _, p) => s + colPL1 p) 0) * maxM =
                  mult * (b1.foldl (fun s (_, _, p) => s + colPL1 p) 0) * colPL1 colP2 * maxM +
                  mult * (b1.foldl (fun s (_, _, p) => s + colPL1 p) 0) *
                    tl.foldl (fun s (_, _, p) => s + colPL1 p) 0 * maxM := by
          rw [Nat.mul_add, Nat.add_mul]
        rw [hd]; constructor <;> omega
  exact houter b2 hdeg2 hdot initP initN initVal hinit

private theorem contractColW5_pack (W_M dim maxM : Nat) (mCols : BTree BandVec5)
    (hmB : ∀ b, b < dim → checkBandVec5ExactPacked W_M maxM (mCols.get b dim) = true)
    (colP2 : List (Nat × Int)) (hcol : colPInBounds dim colP2 = true)
    (hcm : colPL1 colP2 * maxM < 2 ^ W_M) :
    ∀ a, a < dim → a < 1280 →
      (contractColW5 mCols dim colP2).getRow W_M a =
      colP2.foldl (fun s (b, c2) => s + c2 * (mCols.get b dim).getRow W_M a) 0 := by
  have hband : ∀ (proj : BandVec5 → SignedBand) (idx : Nat), idx < 256 →
      (∀ b, b < dim → checkBandExactPacked W_M 256 maxM (proj (mCols.get b dim)) = true) →
      (∀ acc c v, proj (BandVec5.addScaled acc c v) = SignedBand.addScaled (proj acc) c (proj v)) →
      proj BandVec5.zero = (0, 0) →
      (proj (contractColW5 mCols dim colP2)).lane W_M idx =
      colP2.foldl (fun s (b, c2) => s + c2 * (proj (mCols.get b dim)).lane W_M idx) 0 := by
    intro proj idx hidx hbp hadd hz
    have hfold : ∀ (l : List (Nat × Int)) (initP initN : Nat → Nat),
        colPInBounds dim l = true →
        ∃ hp hn : Nat → Nat,
          l.foldl (fun acc (b, c2) => SignedBand.addScaled acc c2 (proj (mCols.get b dim)))
            (packLanes W_M 256 initP, packLanes W_M 256 initN) =
          (packLanes W_M 256 hp, packLanes W_M 256 hn) ∧
          (∀ j, j < 256 → (hp j : Int) - (hn j : Int) =
            ((initP j : Int) - (initN j : Int)) +
            l.foldl (fun s (b, c2) => s + c2 * (proj (mCols.get b dim)).lane W_M j) 0) ∧
          (∀ j, j < 256 → hp j ≤ initP j + colPL1 l * maxM ∧ hn j ≤ initN j + colPL1 l * maxM) := by
      intro l; induction l with
      | nil => intro p0 n0 _; exact ⟨p0, n0, rfl, fun _ _ => by simp, fun _ _ => by simp [colPL1]⟩
      | cons hd tl ih =>
        intro p0 n0 hl; rcases hd with ⟨b, c2⟩
        unfold colPInBounds at hl; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
        have hmb := checkBandExactPacked_sound W_M 256 maxM (proj (mCols.get b dim)) (hbp b hl.1)
        simp only [List.foldl_cons]
        rcases SignedBand.addScaled_pack W_M 256 c2 p0 n0
          (getLane W_M (proj (mCols.get b dim)).1) (getLane W_M (proj (mCols.get b dim)).2) with
          ⟨mp, mn, hmpack, hmval, hmbd⟩
        rw [← hmb.1] at hmpack; rw [hmpack]
        rcases ih mp mn hl.2 with ⟨hp, hn, hpack, hval, hbd⟩
        refine ⟨hp, hn, hpack, fun j hj => ?_, fun j hj => ?_⟩
        · rw [hval j hj, hmval j,
              foldl_int_shift tl (fun x => x.2 * (proj (mCols.get x.1 dim)).lane W_M j)
                (0 + c2 * (proj (mCols.get b dim)).lane W_M j)]
          have hl_eq : (getLane W_M (proj (mCols.get b dim)).1 j : Int) -
                       (getLane W_M (proj (mCols.get b dim)).2 j : Int) =
                       (proj (mCols.get b dim)).lane W_M j := rfl
          rw [hl_eq, Int.zero_add]; dsimp only; omega
        · have h1 := hbd j hj; have h2 := hmbd j
          have hmul : c2.natAbs * (getLane W_M (proj (mCols.get b dim)).1 j +
              getLane W_M (proj (mCols.get b dim)).2 j) ≤ c2.natAbs * maxM :=
            Nat.mul_le_mul_left _ (hmb.2 j hj)
          rw [colPL1_cons, Nat.add_mul]; constructor <;> omega
    have hproj_fold : ∀ (l : List (Nat × Int)) (acc : BandVec5),
        proj (l.foldl (fun a (b, c2) => a.addScaled c2 (mCols.get b dim)) acc) =
        l.foldl (fun a (b, c2) => a.addScaled c2 (proj (mCols.get b dim))) (proj acc) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons hd tl ih => intro acc; rcases hd with ⟨b, c2⟩; simp only [List.foldl_cons, ih, hadd]
    unfold contractColW5
    rw [hproj_fold colP2 BandVec5.zero, hz]
    rcases hfold colP2 (fun _ => 0) (fun _ => 0) hcol with ⟨hp, hn, hpack, hval, hbd⟩
    have h0 : ((0, 0) : SignedBand) = (packLanes W_M 256 (fun _ => 0), packLanes W_M 256 (fun _ => 0)) := by
      simp [packLanes_zero]
    rw [h0, hpack]; unfold SignedBand.lane; dsimp only
    rw [getLane_packLanes W_M 256 hp (fun j hj => Nat.lt_of_le_of_lt (by simpa using (hbd j hj).1) hcm) idx hidx,
        getLane_packLanes W_M 256 hn (fun j hj => Nat.lt_of_le_of_lt (by simpa using (hbd j hj).2) hcm) idx hidx]
    have hv := hval idx hidx; simp only [Int.ofNat_zero, Int.sub_self, Int.zero_add] at hv; exact hv
  have hadd_b0 : ∀ acc c v, (BandVec5.addScaled acc c v).b0 = SignedBand.addScaled acc.b0 c v.b0 := fun acc c v => by
    unfold BandVec5.addScaled SignedBand.addScaled; by_cases h : c == 0 <;> simp [h]
  have hadd_b1 : ∀ acc c v, (BandVec5.addScaled acc c v).b1 = SignedBand.addScaled acc.b1 c v.b1 := fun acc c v => by
    unfold BandVec5.addScaled SignedBand.addScaled; by_cases h : c == 0 <;> simp [h]
  have hadd_b2 : ∀ acc c v, (BandVec5.addScaled acc c v).b2 = SignedBand.addScaled acc.b2 c v.b2 := fun acc c v => by
    unfold BandVec5.addScaled SignedBand.addScaled; by_cases h : c == 0 <;> simp [h]
  have hadd_b3 : ∀ acc c v, (BandVec5.addScaled acc c v).b3 = SignedBand.addScaled acc.b3 c v.b3 := fun acc c v => by
    unfold BandVec5.addScaled SignedBand.addScaled; by_cases h : c == 0 <;> simp [h]
  have hadd_b4 : ∀ acc c v, (BandVec5.addScaled acc c v).b4 = SignedBand.addScaled acc.b4 c v.b4 := fun acc c v => by
    unfold BandVec5.addScaled SignedBand.addScaled; by_cases h : c == 0 <;> simp [h]
  intro a ha ha1280
  unfold BandVec5.getRow
  split
  · exact hband BandVec5.b0 a (by omega) (fun b hb => (checkBandVec5ExactPacked_sound _ _ _ (hmB b hb)).1) hadd_b0 rfl
  · split
    · exact hband BandVec5.b1 (a - 256) (by omega) (fun b hb => (checkBandVec5ExactPacked_sound _ _ _ (hmB b hb)).2.1) hadd_b1 rfl
    · split
      · exact hband BandVec5.b2 (a - 512) (by omega) (fun b hb => (checkBandVec5ExactPacked_sound _ _ _ (hmB b hb)).2.2.1) hadd_b2 rfl
      · split
        · exact hband BandVec5.b3 (a - 768) (by omega) (fun b hb => (checkBandVec5ExactPacked_sound _ _ _ (hmB b hb)).2.2.2.1) hadd_b3 rfl
        · exact hband BandVec5.b4 (a - 1024) (by omega) (fun b hb => (checkBandVec5ExactPacked_sound _ _ _ (hmB b hb)).2.2.2.2) hadd_b4 rfl

private theorem dotColP_eq_exactPairSum (dim : Nat) (M : Nat → Nat → Int)
    (getW : Nat → Int) (colP1 colP2 : List (Nat × Int))
    (hc1 : colPInBounds dim colP1 = true)
    (hW : ∀ a, a < dim → getW a = colP2.foldl (fun s (b, c2) => s + c2 * M a b) 0) :
    colP1.foldl (fun acc (a, c1) => acc + c1 * getW a) 0 = exactPairSum M colP1 colP2 := by
  have hgen : ∀ (l : List (Nat × Int)) (z : Int), colPInBounds dim l = true →
      l.foldl (fun acc (a, c1) => acc + c1 * getW a) z =
      l.foldl (fun acc1 (a, c1) => acc1 + colP2.foldl (fun acc2 (b, c2) => acc2 + c1 * c2 * M a b) 0) z := by
    intro l; induction l with
    | nil => intro z _; rfl
    | cons hd tl ih =>
      intro z hl; rcases hd with ⟨a, c1⟩
      unfold colPInBounds at hl; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
      simp only [List.foldl_cons]
      have hmul : ∀ (l2 : List (Nat × Int)) (w : Int),
          c1 * l2.foldl (fun s (b, c2) => s + c2 * M a b) w =
          l2.foldl (fun s (b, c2) => s + c1 * c2 * M a b) (c1 * w) := by
        intro l2; induction l2 with
        | nil => intro _; rfl
        | cons h2 t2 ih2 => intro w; rcases h2 with ⟨b, c2⟩; simp only [List.foldl_cons]; rw [ih2, Int.mul_add, Int.mul_assoc]
      have hm0 := hmul colP2 0; rw [Int.mul_zero] at hm0
      rw [hW a hl.1, hm0]; exact ih _ hl.2
  exact hgen colP1 0 hc1

/-- **Soundness of `checkG4MultiPair1Safe` (1-band multi-pair bucket checker, seals B4/B7/B10!).** -/
theorem checkG4MultiPair1Safe_sound (W_M W_out dim maxM maxDeg canonMask : Nat)
    (mCols : BTree SignedBand) (pairs : List (Nat × List G4MonEntry × List G4MonEntry))
    (targets : List (Nat × Int))
    (hmB : ∀ b, b < dim → checkBandExactPacked W_M dim maxM (mCols.get b dim) = true)
    (hsafe : checkG4MultiPair1Safe W_M W_out dim maxM maxDeg canonMask mCols pairs targets = true) :
    ∀ t ∈ targets, t.1 < 231 →
      t.2 = exactMultiPairLane (fun a b => (mCols.get b dim).lane W_M a) canonMask t.1 pairs := by
  unfold checkG4MultiPair1Safe checkMultiPairSafe at hsafe
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsafe
  rcases hsafe with ⟨⟨⟨hall, hwout⟩, htri⟩, htgt_raw⟩
  have htgt := checkBandTargets_sound W_out _ targets htgt_raw
  let M : Nat → Nat → Int := fun a b => (mCols.get b dim).lane W_M a
  have hM : ∀ a b, a < dim → b < dim → (M a b).natAbs ≤ maxM := fun a b ha hb => by
    have hmb := checkBandExactPacked_sound W_M dim maxM (mCols.get b dim) (hmB b hb)
    have := hmb.2 a ha; unfold M SignedBand.lane; omega
  have hcw1 : ∀ colP2, colPInBounds dim colP2 = true → colPL1 colP2 * maxM < 2 ^ W_M →
      ∀ a, a < dim → (contractColW1 mCols dim colP2).lane W_M a = colP2.foldl (fun s (b, c2) => s + c2 * M a b) 0 := by
    intro colP2 hc2 hcm a ha
    have hpack : ∀ (l : List (Nat × Int)) (p0 n0 : Nat → Nat), colPInBounds dim l = true →
        ∃ hp hn : Nat → Nat,
          l.foldl (fun acc (b, c2) => SignedBand.addScaled acc c2 (mCols.get b dim)) (packLanes W_M dim p0, packLanes W_M dim n0) =
          (packLanes W_M dim hp, packLanes W_M dim hn) ∧
          (∀ j, j < dim → (hp j : Int) - (hn j : Int) = ((p0 j : Int) - (n0 j : Int)) + l.foldl (fun s (b, c2) => s + c2 * M j b) 0) ∧
          (∀ j, j < dim → hp j ≤ p0 j + colPL1 l * maxM ∧ hn j ≤ n0 j + colPL1 l * maxM) := by
      intro l; induction l with
      | nil => intro p0 n0 _; exact ⟨p0, n0, rfl, fun _ _ => by simp, fun _ _ => by simp [colPL1]⟩
      | cons hd tl ih =>
        intro p0 n0 hl; rcases hd with ⟨b, c2⟩
        unfold colPInBounds at hl; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
        have hmb := checkBandExactPacked_sound W_M dim maxM (mCols.get b dim) (hmB b hl.1)
        simp only [List.foldl_cons]
        rcases SignedBand.addScaled_pack W_M dim c2 p0 n0 (getLane W_M (mCols.get b dim).1) (getLane W_M (mCols.get b dim).2) with
          ⟨mp, mn, hmpack, hmval, hmbd⟩
        rw [← hmb.1] at hmpack; rw [hmpack]
        rcases ih mp mn hl.2 with ⟨hp, hn, hpack, hval, hbd⟩
        refine ⟨hp, hn, hpack, fun j hj => ?_, fun j hj => ?_⟩
        · rw [hval j hj, hmval j, foldl_pair_int_shift (fun b c2 => c2 * M j b) tl (0 + c2 * M j b)]
          change _ = _ + ((0 + c2 * M j b) + _); unfold M SignedBand.lane; omega
        · have h1 := hbd j hj; have h2 := hmbd j
          have hmul : c2.natAbs * (getLane W_M (mCols.get b dim).1 j + getLane W_M (mCols.get b dim).2 j) ≤ c2.natAbs * maxM :=
            Nat.mul_le_mul_left _ (hmb.2 j hj)
          rw [colPL1_cons, Nat.add_mul]; constructor <;> omega
    rcases hpack colP2 (fun _ => 0) (fun _ => 0) hc2 with ⟨hp, hn, hp_eq, hval, hbd⟩
    have h0 : ((0, 0) : SignedBand) = (packLanes W_M dim (fun _ => 0), packLanes W_M dim (fun _ => 0)) := by simp [packLanes_zero]
    unfold contractColW1; rw [h0, hp_eq]; unfold SignedBand.lane; dsimp only
    rw [getLane_packLanes W_M dim hp (fun j hj => Nat.lt_of_le_of_lt (by simpa using (hbd j hj).1) hcm) a ha,
        getLane_packLanes W_M dim hn (fun j hj => Nat.lt_of_le_of_lt (by simpa using (hbd j hj).2) hcm) a ha]
    have hv := hval a ha; simp only [Int.ofNat_zero, Int.sub_self, Int.zero_add] at hv; exact hv
  have hloop : ∀ (ps : List (Nat × List G4MonEntry × List G4MonEntry)),
      ps.all (fun (_, b1, b2) =>
        let maxL2 := b2.foldl (fun acc (_, _, p) => max acc (colPL1 p)) 0
        b1.all (fun (e0, e1, p) => decide (e0 + e1 ≤ maxDeg) && colPInBounds dim p) &&
        b2.all (fun (e0, e1, p) => decide (e0 + e1 ≤ maxDeg) && colPInBounds dim p) &&
        decide (maxL2 * maxM < 2 ^ W_M)) = true →
      ∀ (p0 n0 : Nat → Nat) (v0 : Nat → Int),
      (∀ t, t < 231 → (p0 t : Int) - (n0 t : Int) = v0 t) →
      ∃ hp hn : Nat → Nat,
        ps.foldl (fun acc (mult, b1, b2) => accumG4BucketPair1 W_M W_out dim mult canonMask mCols b1 b2 acc)
          (packLanes W_out 231 p0, packLanes W_out 231 n0) =
        (packLanes W_out 231 hp, packLanes W_out 231 hn) ∧
        (∀ t, t < 231 → (hp t : Int) - (hn t : Int) = v0 t + exactMultiPairLane M canonMask t ps) ∧
        (∀ t, t < 231 → hp t ≤ p0 t + multiPairCarryBound maxM ps ∧ hn t ≤ n0 t + multiPairCarryBound maxM ps) := by
    intro ps; induction ps with
    | nil =>
      intro _ p0 n0 v0 hv0
      exact ⟨p0, n0, rfl, fun t ht => by simp [exactMultiPairLane, hv0 t ht],
             fun t _ => by simp [multiPairCarryBound]⟩
    | cons hd tl ih =>
      intro hps p0 n0 v0 hv0
      rcases hd with ⟨mult, b1, b2⟩
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hps
      rcases hps with ⟨⟨⟨hdeg1, hdeg2⟩, hwm⟩, htl⟩
      have hdot : ∀ e1 ∈ b1, ∀ e2 ∈ b2,
          dotColPWithW1 W_M (contractColW1 mCols dim e2.2.2) e1.2.2 = exactPairSum M e1.2.2 e2.2.2 := by
        intro e1 he1 e2 he2
        have hc1 := (Bool.and_eq_true _ _ |>.mp ((List.all_eq_true.mp hdeg1) e1 he1)).2
        have hc2 := (Bool.and_eq_true _ _ |>.mp ((List.all_eq_true.mp hdeg2) e2 he2)).2
        have hcm := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right maxM (max_fold_ge b2 0 e2 he2)) hwm
        exact dotColP_eq_exactPairSum dim M (fun a => (contractColW1 mCols dim e2.2.2).lane W_M a) e1.2.2 e2.2.2 hc1 (hcw1 e2.2.2 hc2 hcm)
      simp only [List.foldl_cons]
      rcases accumBucketPair_generic_pack W_out dim maxM mult maxDeg canonMask M hM
        (fun c1 c2 => dotColPWithW1 W_M (contractColW1 mCols dim c2) c1)
        b1 b2 hdeg1 hdeg2 hdot htri p0 n0 v0 hv0 with ⟨mp, mn, hmpack, hmval, hmbd⟩
      unfold accumG4BucketPair1; rw [hmpack]
      rcases ih htl mp mn _ hmval with ⟨hp, hn, hpack, hval, hbd⟩
      refine ⟨hp, hn, hpack, fun t ht => ?_, fun t ht => ?_⟩
      · rw [hval t ht]; unfold exactMultiPairLane; simp only [List.foldl_cons, Int.zero_add]
        have hsh := foldl_mp_int_shift M canonMask t tl (exactBucketPairLane M mult canonMask t b1 b2)
        change _ = v0 t + tl.foldl (fun acc (mult, b1, b2) => acc + exactBucketPairLane M mult canonMask t b1 b2)
          (exactBucketPairLane M mult canonMask t b1 b2)
        rw [hsh]
        change (v0 t + exactBucketPairLane M mult canonMask t b1 b2) +
               tl.foldl (fun acc (mult, b1, b2) => acc + exactBucketPairLane M mult canonMask t b1 b2) 0 = _
        omega
      · have h1 := hbd t ht; have h2 := hmbd t ht
        unfold multiPairCarryBound at h1 ⊢; simp only [List.foldl_cons, Nat.zero_add]
        rw [foldl_mp_nat_shift maxM tl _]; constructor <;> omega
  rcases hloop pairs hall (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ _ => rfl) with ⟨hp, hn, hpack, hval, hbd⟩
  have hacc : accumG4MultiPair1 W_M W_out dim canonMask mCols pairs = (packLanes W_out 231 hp, packLanes W_out 231 hn) := by
    unfold accumG4MultiPair1
    have h0 : ((0, 0) : SignedBand) = (packLanes W_out 231 (fun _ => 0), packLanes W_out 231 (fun _ => 0)) := by simp [packLanes_zero]
    rw [h0]; exact hpack
  intro t ht hlt
  have heq := htgt t ht; rw [← heq, hacc]; unfold SignedBand.lane; dsimp only
  rw [getLane_packLanes W_out 231 hp (fun j hj => Nat.lt_of_le_of_lt (by simpa using (hbd j hj).1) hwout) t.1 hlt,
      getLane_packLanes W_out 231 hn (fun j hj => Nat.lt_of_le_of_lt (by simpa using (hbd j hj).2) hwout) t.1 hlt]
  have hv := hval t.1 hlt
  rw [Int.zero_add] at hv
  exact hv

/-- **Soundness of `checkG4MultiPair5Safe` (5-band multi-pair bucket checker for all 18 large blocks!).** -/
theorem checkG4MultiPair5Safe_sound (W_M W_out dim maxM maxDeg canonMask : Nat)
    (mCols : BTree BandVec5) (pairs : List (Nat × List G4MonEntry × List G4MonEntry))
    (targets : List (Nat × Int))
    (hdim : dim ≤ 1280)
    (hmB : ∀ b, b < dim → checkBandVec5ExactPacked W_M maxM (mCols.get b dim) = true)
    (hsafe : checkG4MultiPair5Safe W_M W_out dim maxM maxDeg canonMask mCols pairs targets = true) :
    ∀ t ∈ targets, t.1 < 231 →
      t.2 = exactMultiPairLane (fun a b => (mCols.get b dim).getRow W_M a) canonMask t.1 pairs := by
  unfold checkG4MultiPair5Safe checkMultiPairSafe at hsafe
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsafe
  rcases hsafe with ⟨⟨⟨hall, hwout⟩, htri⟩, htgt_raw⟩
  have htgt := checkBandTargets_sound W_out _ targets htgt_raw
  let M : Nat → Nat → Int := fun a b => (mCols.get b dim).getRow W_M a
  have hM : ∀ a b, a < dim → b < dim → (M a b).natAbs ≤ maxM := by
    intro a b ha hb
    have hbp := checkBandVec5ExactPacked_sound W_M maxM (mCols.get b dim) (hmB b hb)
    unfold M BandVec5.getRow
    split
    · have h := (checkBandExactPacked_sound _ _ _ _ hbp.1).2 a (by omega); unfold SignedBand.lane; omega
    · split
      · have h := (checkBandExactPacked_sound _ _ _ _ hbp.2.1).2 (a - 256) (by omega); unfold SignedBand.lane; omega
      · split
        · have h := (checkBandExactPacked_sound _ _ _ _ hbp.2.2.1).2 (a - 512) (by omega); unfold SignedBand.lane; omega
        · split
          · have h := (checkBandExactPacked_sound _ _ _ _ hbp.2.2.2.1).2 (a - 768) (by omega); unfold SignedBand.lane; omega
          · have h := (checkBandExactPacked_sound _ _ _ _ hbp.2.2.2.2).2 (a - 1024) (by omega); unfold SignedBand.lane; omega
  have hloop : ∀ (ps : List (Nat × List G4MonEntry × List G4MonEntry)),
      ps.all (fun (_, b1, b2) =>
        let maxL2 := b2.foldl (fun acc (_, _, p) => max acc (colPL1 p)) 0
        b1.all (fun (e0, e1, p) => decide (e0 + e1 ≤ maxDeg) && colPInBounds dim p) &&
        b2.all (fun (e0, e1, p) => decide (e0 + e1 ≤ maxDeg) && colPInBounds dim p) &&
        decide (maxL2 * maxM < 2 ^ W_M)) = true →
      ∀ (p0 n0 : Nat → Nat) (v0 : Nat → Int),
      (∀ t, t < 231 → (p0 t : Int) - (n0 t : Int) = v0 t) →
      ∃ hp hn : Nat → Nat,
        ps.foldl (fun acc (mult, b1, b2) => accumG4BucketPair5 W_M W_out dim mult canonMask mCols b1 b2 acc)
          (packLanes W_out 231 p0, packLanes W_out 231 n0) =
        (packLanes W_out 231 hp, packLanes W_out 231 hn) ∧
        (∀ t, t < 231 → (hp t : Int) - (hn t : Int) = v0 t + exactMultiPairLane M canonMask t ps) ∧
        (∀ t, t < 231 → hp t ≤ p0 t + multiPairCarryBound maxM ps ∧ hn t ≤ n0 t + multiPairCarryBound maxM ps) := by
    intro ps; induction ps with
    | nil =>
      intro _ p0 n0 v0 hv0
      exact ⟨p0, n0, rfl, fun t ht => by simp [exactMultiPairLane, hv0 t ht],
             fun t _ => by simp [multiPairCarryBound]⟩
    | cons hd tl ih =>
      intro hps p0 n0 v0 hv0
      rcases hd with ⟨mult, b1, b2⟩
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hps
      rcases hps with ⟨⟨⟨hdeg1, hdeg2⟩, hwm⟩, htl⟩
      have hdot : ∀ e1 ∈ b1, ∀ e2 ∈ b2,
          dotColPWithW5 W_M (contractColW5 mCols dim e2.2.2) e1.2.2 = exactPairSum M e1.2.2 e2.2.2 := by
        intro e1 he1 e2 he2
        have hc1 := (Bool.and_eq_true _ _ |>.mp ((List.all_eq_true.mp hdeg1) e1 he1)).2
        have hc2 := (Bool.and_eq_true _ _ |>.mp ((List.all_eq_true.mp hdeg2) e2 he2)).2
        have hcm := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right maxM (max_fold_ge b2 0 e2 he2)) hwm
        exact dotColP_eq_exactPairSum dim M (fun a => (contractColW5 mCols dim e2.2.2).getRow W_M a) e1.2.2 e2.2.2 hc1
          (fun a ha => contractColW5_pack W_M dim maxM mCols hmB e2.2.2 hc2 hcm a ha (by omega))
      simp only [List.foldl_cons]
      rcases accumBucketPair_generic_pack W_out dim maxM mult maxDeg canonMask M hM
        (fun c1 c2 => dotColPWithW5 W_M (contractColW5 mCols dim c2) c1)
        b1 b2 hdeg1 hdeg2 hdot htri p0 n0 v0 hv0 with ⟨mp, mn, hmpack, hmval, hmbd⟩
      unfold accumG4BucketPair5; rw [hmpack]
      rcases ih htl mp mn _ hmval with ⟨hp, hn, hpack, hval, hbd⟩
      refine ⟨hp, hn, hpack, fun t ht => ?_, fun t ht => ?_⟩
      · rw [hval t ht]; unfold exactMultiPairLane; simp only [List.foldl_cons, Int.zero_add]
        have hsh := foldl_mp_int_shift M canonMask t tl (exactBucketPairLane M mult canonMask t b1 b2)
        change _ = v0 t + tl.foldl (fun acc (mult, b1, b2) => acc + exactBucketPairLane M mult canonMask t b1 b2)
          (exactBucketPairLane M mult canonMask t b1 b2)
        rw [hsh]
        change (v0 t + exactBucketPairLane M mult canonMask t b1 b2) +
               tl.foldl (fun acc (mult, b1, b2) => acc + exactBucketPairLane M mult canonMask t b1 b2) 0 = _
        omega
      · have h1 := hbd t ht; have h2 := hmbd t ht
        unfold multiPairCarryBound at h1 ⊢; simp only [List.foldl_cons, Nat.zero_add]
        rw [foldl_mp_nat_shift maxM tl _]; constructor <;> omega
  rcases hloop pairs hall (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ _ => rfl) with ⟨hp, hn, hpack, hval, hbd⟩
  have hacc : accumG4MultiPair5 W_M W_out dim canonMask mCols pairs = (packLanes W_out 231 hp, packLanes W_out 231 hn) := by
    unfold accumG4MultiPair5
    have h0 : ((0, 0) : SignedBand) = (packLanes W_out 231 (fun _ => 0), packLanes W_out 231 (fun _ => 0)) := by simp [packLanes_zero]
    rw [h0]; exact hpack
  intro t ht hlt
  have heq := htgt t ht; rw [← heq, hacc]; unfold SignedBand.lane; dsimp only
  rw [getLane_packLanes W_out 231 hp (fun j hj => Nat.lt_of_le_of_lt (by simpa using (hbd j hj).1) hwout) t.1 hlt,
      getLane_packLanes W_out 231 hn (fun j hj => Nat.lt_of_le_of_lt (by simpa using (hbd j hj).2) hwout) t.1 hlt]
  have hv := hval t.1 hlt
  rw [Int.zero_add] at hv
  exact hv


/-- Precomputed 256-lane sign-bit mask for `W = 160` (`smBand160`). -/
def smSignMask160 : Nat := 0x8000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000

/-- Precomputed 256-lane magnitude mask (`2^159 - 1` per lane) for `W = 160` (`smBand160`). -/
def smMagMask160 : Nat := 0x7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff

/-- Decode a compact single-`Nat` sign-magnitude 256-lane (`W = 160`) witness band into a
    `SignedBand` `(pos, neg)` in 4 `O(1)` bitwise operations (halves `M_*.lean` disk footprint!). -/
def smBand160 (x : Nat) : SignedBand :=
  let signs := x &&& smSignMask160
  let negMask := signs - (signs >>> 159)
  let mag := x &&& smMagMask160
  let negBand := mag &&& negMask
  (mag - negBand, negBand)

end ProofrunSdpV2
end
