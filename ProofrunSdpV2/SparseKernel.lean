module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors

  ProofrunSdpV2.SparseKernel
  ==========================
  Verified balanced-tree `SignedBand` / `BandVec5` matrix kernels with
  complete soundness & carry-freedom theorems for `checkMCols{1,5}Range`
  and `accumG4BucketPair1Checked` (sealing B10 and Attack 3B!).

  Pure kernel-checked proofs over standard Lean 4 foundations only.
-/

public import ProofrunSdpV2.PackedBand

@[expose] public section

namespace ProofrunSdpV2

/-- Balanced binary tree for `O(log N)` kernel-reducible lookups. -/
inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)

def BTree.get {α : Type} : BTree α → Nat → Nat → α
  | .leaf v, _, _ => v
  | .node l r, idx, sz =>
    let half := sz / 2
    if idx < half then l.get idx half else r.get (idx - half) (sz - half)

def BTree.ofFnAux {α : Type} (f : Nat → α) : Nat → Nat → Nat → BTree α
  | 0, base, _ => .leaf (f base)
  | fuel + 1, base, sz =>
    if sz ≤ 1 then .leaf (f base)
    else
      let half := sz / 2
      .node (BTree.ofFnAux f fuel base half) (BTree.ofFnAux f fuel (base + half) (sz - half))

def BTree.ofFn {α : Type} (f : Nat → α) (sz : Nat) : BTree α :=
  BTree.ofFnAux f 16 0 sz

private theorem BTree.get_ofFnAux {α : Type} (f : Nat → α) :
    ∀ fuel base sz idx, 0 < sz → sz ≤ 2 ^ fuel → idx < sz →
      (BTree.ofFnAux f fuel base sz).get idx sz = f (base + idx)
  | 0, base, sz, idx, hpos, hle, hlt => by
    have hsz : sz = 1 := by simp at hle; omega
    have hidx : idx = 0 := by omega
    subst hsz hidx; simp [BTree.ofFnAux, BTree.get]
  | fuel + 1, base, sz, idx, hpos, hle, hlt => by
    unfold BTree.ofFnAux
    by_cases h1 : sz ≤ 1
    · have hsz : sz = 1 := by omega
      have hidx : idx = 0 := by omega
      subst hsz hidx; simp [BTree.get]
    · simp only [h1, ite_false]; unfold BTree.get; dsimp only
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
      by_cases hlt_half : idx < sz / 2
      · simp only [hlt_half, ite_true]
        exact BTree.get_ofFnAux f fuel base (sz / 2) idx (by omega) (by omega) hlt_half
      · simp only [hlt_half, ite_false]
        have hrec := BTree.get_ofFnAux f fuel (base + sz / 2) (sz - sz / 2) (idx - sz / 2)
          (by omega) (by omega) (by omega)
        rw [hrec]; congr 1; omega

theorem BTree.get_ofFn {α : Type} (f : Nat → α) (sz idx : Nat)
    (hpos : 0 < sz) (hmax : sz ≤ 65536) (hlt : idx < sz) :
    (BTree.ofFn f sz).get idx sz = f idx := by
  unfold BTree.ofFn
  have h := BTree.get_ofFnAux f 16 0 sz idx hpos hmax hlt
  simpa using h

/-- 5-band column vector storing up to `5 × 256 = 1,280` signed rows. -/
structure BandVec5 where
  b0 : SignedBand
  b1 : SignedBand
  b2 : SignedBand
  b3 : SignedBand
  b4 : SignedBand

def BandVec5.zero : BandVec5 := ⟨(0, 0), (0, 0), (0, 0), (0, 0), (0, 0)⟩

def BandVec5.getRow (W : Nat) (v : BandVec5) (r : Nat) : Int :=
  if r < 256 then v.b0.lane W r
  else if r < 512 then v.b1.lane W (r - 256)
  else if r < 768 then v.b2.lane W (r - 512)
  else if r < 1024 then v.b3.lane W (r - 768)
  else v.b4.lane W (r - 1024)

def BandVec5.addScaled (acc : BandVec5) (c : Int) (v : BandVec5) : BandVec5 :=
  if c == 0 then acc
  else ⟨acc.b0.addScaled c v.b0, acc.b1.addScaled c v.b1,
        acc.b2.addScaled c v.b2, acc.b3.addScaled c v.b3, acc.b4.addScaled c v.b4⟩

def BandVec5.sameVal (a b : BandVec5) : Bool :=
  a.b0.sameVal b.b0 && a.b1.sameVal b.b1 && a.b2.sameVal b.b2 &&
  a.b3.sameVal b.b3 && a.b4.sameVal b.b4

/-- Build all `dim` columns of `M = R R^T` directly from `ChunkedTriFactor` (`dim ≤ 256`). -/
def buildMCols1 (F : ChunkedTriFactor) (W : Nat) : BTree SignedBand :=
  let rCols := BTree.ofFn (fun k => packSignedBand W (fun r => F.getEntry r k) 0 F.dim) F.dim
  BTree.ofFn (fun j => sumScaledBand (fun k => F.getEntry j k) (fun k => rCols.get k F.dim) (j + 1)) F.dim

theorem buildMCols1_sound (F : ChunkedTriFactor) (W : Nat)
    (hpos : 0 < F.dim) (hmax : F.dim ≤ 256)
    (hcarry : F.dim * (2 ^ (F.slotBits - 1)) * (2 ^ (F.slotBits - 1)) < 2 ^ W) :
    ∀ i j, i < F.dim → j < F.dim →
      ((buildMCols1 F W).get j F.dim).lane W i =
      sumFin F.dim (fun k => F.getEntry i k * F.getEntry j k) := by
  intro i j hi hj
  unfold buildMCols1; dsimp only
  rw [BTree.get_ofFn _ F.dim j hpos (by omega) hj]
  have hcarry_j : (j + 1) * (2 ^ (F.slotBits - 1)) * (2 ^ (F.slotBits - 1)) < 2 ^ W := by
    have hle : j + 1 ≤ F.dim := hj
    have hm1 : (j + 1) * (2 ^ (F.slotBits - 1)) ≤ F.dim * (2 ^ (F.slotBits - 1)) :=
      Nat.mul_le_mul_right _ hle
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hm1) hcarry
  have hvec : ∀ k, k < j + 1 →
      (BTree.ofFn (fun k => packSignedBand W (fun r => F.getEntry r k) 0 F.dim) F.dim).get k F.dim =
      (packLanes W F.dim (fun r => posPart (F.getEntry r k)),
       packLanes W F.dim (fun r => negPart (F.getEntry r k))) := by
    intro k hk
    rw [BTree.get_ofFn _ F.dim k hpos (by omega) (by omega), packSignedBand_eq_packLanes]
    simp
  have hmain := sumScaledBand_sound W F.dim (j + 1) (2 ^ (F.slotBits - 1)) (2 ^ (F.slotBits - 1))
    (fun k => F.getEntry j k) (fun k r => F.getEntry r k)
    (fun k => (BTree.ofFn (fun k => packSignedBand W (fun r => F.getEntry r k) 0 F.dim) F.dim).get k F.dim)
    hvec (fun k _ => F.getEntry_natAbs_le j k) (fun k r _ _ => F.getEntry_natAbs_le r k) hcarry_j
  rw [hmain i hi, sumFin_tri_truncate F j hj (fun k => F.getEntry i k)]
  congr 1; funext k; exact Int.mul_comm _ _

/-- Build all `dim` columns of `M = R R^T` directly from `ChunkedTriFactor` (`dim ≤ 1280`). -/
def buildMCols5 (F : ChunkedTriFactor) (W : Nat) : BTree BandVec5 :=
  let packCol (k : Nat) : BandVec5 :=
    ⟨packSignedBand W (fun r => F.getEntry r k) 0 256,
     packSignedBand W (fun r => F.getEntry r k) 256 256,
     packSignedBand W (fun r => F.getEntry r k) 512 256,
     packSignedBand W (fun r => F.getEntry r k) 768 256,
     packSignedBand W (fun r => F.getEntry r k) 1024 256⟩
  let rCols := BTree.ofFn packCol F.dim
  BTree.ofFn (fun j =>
    ⟨sumScaledBand (fun k => F.getEntry j k) (fun k => (rCols.get k F.dim).b0) (j + 1),
     sumScaledBand (fun k => F.getEntry j k) (fun k => (rCols.get k F.dim).b1) (j + 1),
     sumScaledBand (fun k => F.getEntry j k) (fun k => (rCols.get k F.dim).b2) (j + 1),
     sumScaledBand (fun k => F.getEntry j k) (fun k => (rCols.get k F.dim).b3) (j + 1),
     sumScaledBand (fun k => F.getEntry j k) (fun k => (rCols.get k F.dim).b4) (j + 1)⟩) F.dim

theorem buildMCols5_sound (F : ChunkedTriFactor) (W : Nat)
    (hpos : 0 < F.dim) (hmax : F.dim ≤ 1280)
    (hcarry : F.dim * (2 ^ (F.slotBits - 1)) * (2 ^ (F.slotBits - 1)) < 2 ^ W) :
    ∀ i j, i < F.dim → j < F.dim →
      ((buildMCols5 F W).get j F.dim).getRow W i =
      sumFin F.dim (fun k => F.getEntry i k * F.getEntry j k) := by
  intro i j hi hj
  unfold buildMCols5; dsimp only
  rw [BTree.get_ofFn _ F.dim j hpos (by omega) hj]
  have hcarry_j : (j + 1) * (2 ^ (F.slotBits - 1)) * (2 ^ (F.slotBits - 1)) < 2 ^ W := by
    have hle : j + 1 ≤ F.dim := hj
    have hm1 : (j + 1) * (2 ^ (F.slotBits - 1)) ≤ F.dim * (2 ^ (F.slotBits - 1)) :=
      Nat.mul_le_mul_right _ hle
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hm1) hcarry
  have hband : ∀ base idx, idx < 256 → base + idx = i →
      (sumScaledBand (fun k => F.getEntry j k)
        (fun k => packSignedBand W (fun r => F.getEntry r k) base 256) (j + 1)).lane W idx =
      sumFin F.dim (fun k => F.getEntry i k * F.getEntry j k) := by
    intro base idx hidx heq
    have h := bandComputeM_tri_sound F W base 256 j hj hcarry_j idx hidx
    rw [heq] at h; exact h
  have hcongr_band : ∀ (proj : BandVec5 → SignedBand) (base : Nat),
      (∀ k, k < j + 1 →
        proj ((BTree.ofFn (fun k =>
          ⟨packSignedBand W (fun r => F.getEntry r k) 0 256,
           packSignedBand W (fun r => F.getEntry r k) 256 256,
           packSignedBand W (fun r => F.getEntry r k) 512 256,
           packSignedBand W (fun r => F.getEntry r k) 768 256,
           packSignedBand W (fun r => F.getEntry r k) 1024 256⟩) F.dim).get k F.dim) =
        packSignedBand W (fun r => F.getEntry r k) base 256) →
      ∀ m, m ≤ j + 1 →
        sumScaledBand (fun k => F.getEntry j k)
          (fun k => proj ((BTree.ofFn (fun k =>
            ⟨packSignedBand W (fun r => F.getEntry r k) 0 256,
             packSignedBand W (fun r => F.getEntry r k) 256 256,
             packSignedBand W (fun r => F.getEntry r k) 512 256,
             packSignedBand W (fun r => F.getEntry r k) 768 256,
             packSignedBand W (fun r => F.getEntry r k) 1024 256⟩) F.dim).get k F.dim)) m =
        sumScaledBand (fun k => F.getEntry j k)
          (fun k => packSignedBand W (fun r => F.getEntry r k) base 256) m := by
    intro proj base hproj m hm
    induction m with
    | zero => rfl
    | succ k ih =>
      simp only [sumScaledBand, ih (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hm)),
                 hproj k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hm)]
  unfold BandVec5.getRow; dsimp only
  split
  · rw [hcongr_band BandVec5.b0 0 (fun k hk => by rw [BTree.get_ofFn _ F.dim k hpos (by omega) (by omega)]) (j + 1) (Nat.le_refl _)]
    exact hband 0 i (by omega) (by omega)
  · split
    · rw [hcongr_band BandVec5.b1 256 (fun k hk => by rw [BTree.get_ofFn _ F.dim k hpos (by omega) (by omega)]) (j + 1) (Nat.le_refl _)]
      exact hband 256 (i - 256) (by omega) (by omega)
    · split
      · rw [hcongr_band BandVec5.b2 512 (fun k hk => by rw [BTree.get_ofFn _ F.dim k hpos (by omega) (by omega)]) (j + 1) (Nat.le_refl _)]
        exact hband 512 (i - 512) (by omega) (by omega)
      · split
        · rw [hcongr_band BandVec5.b3 768 (fun k hk => by rw [BTree.get_ofFn _ F.dim k hpos (by omega) (by omega)]) (j + 1) (Nat.le_refl _)]
          exact hband 768 (i - 768) (by omega) (by omega)
        · rw [hcongr_band BandVec5.b4 1024 (fun k hk => by rw [BTree.get_ofFn _ F.dim k hpos (by omega) (by omega)]) (j + 1) (Nat.le_refl _)]
          exact hband 1024 (i - 1024) (by omega) (by omega)

/-! ## Pre-Verified `rCols`/`mCols` Checkers & Complete Soundness Proofs (Sealing B10!) -/

def checkRCols1UpperZero (W : Nat) (b : SignedBand) : Nat → Bool
  | 0 => true
  | i + 1 => (getLane W b.1 i == 0) && (getLane W b.2 i == 0) && checkRCols1UpperZero W b i

theorem checkRCols1UpperZero_sound (W : Nat) (b : SignedBand) (k : Nat)
    (h : checkRCols1UpperZero W b k = true) :
    ∀ i, i < k → getLane W b.1 i = 0 ∧ getLane W b.2 i = 0 := by
  induction k with
  | zero => intro _ hi; omega
  | succ m ih =>
    unfold checkRCols1UpperZero at h
    have h1 := Bool.and_eq_true _ _ |>.mp h
    have h2 := Bool.and_eq_true _ _ |>.mp h1.1
    intro i hi
    by_cases heq : i = m
    · subst heq; exact ⟨beq_iff_eq.mp h2.1, beq_iff_eq.mp h2.2⟩
    · exact ih h1.2 i (by omega)

def checkRCols1Range (W dim maxR lo : Nat) (rCols : BTree SignedBand) : Nat → Bool
  | 0 => true
  | len + 1 =>
    let k := lo + len
    let c := rCols.get k dim
    checkBandExactPacked W dim maxR c && checkRCols1UpperZero W c k &&
    checkRCols1Range W dim maxR lo rCols len

theorem checkRCols1Range_sound (W dim maxR lo len : Nat) (rCols : BTree SignedBand)
    (h : checkRCols1Range W dim maxR lo rCols len = true) :
    ∀ k, lo ≤ k → k < lo + len →
      checkBandExactPacked W dim maxR (rCols.get k dim) = true ∧
      checkRCols1UpperZero W (rCols.get k dim) k = true := by
  induction len with
  | zero => intro _ h1 h2; omega
  | succ m ih =>
    unfold checkRCols1Range at h
    have h1 := Bool.and_eq_true _ _ |>.mp h
    have h2 := Bool.and_eq_true _ _ |>.mp h1.1
    intro k hk1 hk2
    by_cases heq : k = lo + m
    · subst heq; exact ⟨h2.1, h2.2⟩
    · exact ih h1.2 k hk1 (by omega)

def checkMCols1BoundRange (W dim maxM lo : Nat) (mCols : BTree SignedBand) : Nat → Bool
  | 0 => true
  | len + 1 =>
    checkBandExactPacked W dim maxM (mCols.get (lo + len) dim) &&
    checkMCols1BoundRange W dim maxM lo mCols len

theorem checkMCols1BoundRange_sound (W dim maxM lo len : Nat) (mCols : BTree SignedBand)
    (h : checkMCols1BoundRange W dim maxM lo mCols len = true) :
    ∀ j, lo ≤ j → j < lo + len → checkBandExactPacked W dim maxM (mCols.get j dim) = true := by
  induction len with
  | zero => intro _ h1 h2; omega
  | succ m ih =>
    unfold checkMCols1BoundRange at h
    have h1 := Bool.and_eq_true _ _ |>.mp h
    intro j hj1 hj2
    by_cases heq : j = lo + m
    · subst heq; exact h1.1
    · exact ih h1.2 j hj1 (by omega)

def computeMCol1Lit (rCols : BTree SignedBand) (W dim j : Nat) : Nat → SignedBand
  | 0 => (0, 0)
  | k + 1 =>
    let acc := computeMCol1Lit rCols W dim j k
    let rcol := rCols.get k dim
    let rjk := rcol.lane W j
    if rjk == 0 then acc else acc.addScaled rjk rcol

def checkMCols1Range (W dim lo : Nat) (rCols mCols : BTree SignedBand) : Nat → Bool
  | 0 => true
  | len + 1 =>
    let j := lo + len
    (computeMCol1Lit rCols W dim j (j + 1)).sameVal (mCols.get j dim) &&
    checkMCols1Range W dim lo rCols mCols len

theorem computeMCol1Lit_pack (W dim maxR j m : Nat) (rCols : BTree SignedBand)
    (hj : j < dim) (hm : m ≤ dim)
    (hr : ∀ k, k < m → checkBandExactPacked W dim maxR (rCols.get k dim) = true) :
    ∃ hp hn : Nat → Nat,
      computeMCol1Lit rCols W dim j m = (packLanes W dim hp, packLanes W dim hn) ∧
      (∀ i, i < dim → (hp i : Int) - (hn i : Int) =
        sumFin m (fun k => (rCols.get k dim).lane W i * (rCols.get k dim).lane W j)) ∧
      (∀ i, i < dim → hp i ≤ m * maxR * maxR ∧ hn i ≤ m * maxR * maxR) := by
  induction m with
  | zero =>
    refine ⟨fun _ => 0, fun _ => 0, by simp [computeMCol1Lit, packLanes_zero],
            fun _ _ => by simp [sumFin], fun _ _ => by simp⟩
  | succ k ih =>
    rcases ih (Nat.le_of_lt hm) (fun t ht => hr t (Nat.lt_succ_of_lt ht)) with ⟨fp, fn, heq, hval, hbd⟩
    have hrk := checkBandExactPacked_sound W dim maxR (rCols.get k dim) (hr k (Nat.lt_succ_self k))
    have hrjk_abs : ((rCols.get k dim).lane W j).natAbs ≤ maxR := by
      unfold SignedBand.lane
      have := hrk.2 j hj
      omega
    simp only [computeMCol1Lit]
    rw [heq]
    by_cases h0 : (rCols.get k dim).lane W j == 0
    · simp only [h0, ite_true]
      have hz : (rCols.get k dim).lane W j = 0 := beq_iff_eq.mp h0
      refine ⟨fp, fn, rfl, ?_, ?_⟩
      · intro i hi; rw [hval i hi, sumFin, hz, Int.mul_zero, Int.add_zero]
      · intro i hi
        have hb := hbd i hi
        have hsucc : (k + 1) * maxR * maxR = k * maxR * maxR + maxR * maxR := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
        constructor <;> omega
    · simp only [h0, Bool.false_eq_true, ite_false]
      rcases SignedBand.addScaled_pack W dim ((rCols.get k dim).lane W j) fp fn
        (getLane W (rCols.get k dim).1) (getLane W (rCols.get k dim).2) with
        ⟨hp, hn, hpack, hstep, hstep_bd⟩
      rw [← hrk.1] at hpack
      refine ⟨hp, hn, hpack, ?_, ?_⟩
      · intro i hi
        rw [hstep i, hval i hi, sumFin]
        have hlane_eq : (getLane W (rCols.get k dim).1 i : Int) - (getLane W (rCols.get k dim).2 i : Int) =
                        (rCols.get k dim).lane W i := rfl
        rw [hlane_eq, Int.mul_comm]
      · intro i hi
        have hmul : ((rCols.get k dim).lane W j).natAbs *
            (getLane W (rCols.get k dim).1 i + getLane W (rCols.get k dim).2 i) ≤ maxR * maxR :=
          Nat.mul_le_mul hrjk_abs (hrk.2 i hi)
        have hstep_i := hstep_bd i
        have hb := hbd i hi
        have hsucc : (k + 1) * maxR * maxR = k * maxR * maxR + maxR * maxR := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
        constructor <;> omega

/-- **Master Pre-Verified `M = R R^T` Soundness Theorem (1-Band, Seals B10!):**
    If `checkRCols1Range`, `checkMCols1BoundRange`, `checkMCols1Range` all pass AND
    `dim * maxR * maxR + maxM < 2 ^ W`, then EVERY entry `(mCols.get j dim).lane W i`
    is PROVABLY EQUAL to the exact factor Gram matrix `∑_{k < dim} R_{i,k} R_{j,k}`! -/
theorem checkMCols1Range_sound (W dim maxR maxM : Nat) (rCols mCols : BTree SignedBand)
    (hr : checkRCols1Range W dim maxR 0 rCols dim = true)
    (hmB : checkMCols1BoundRange W dim maxM 0 mCols dim = true)
    (hmEq : checkMCols1Range W dim 0 rCols mCols dim = true)
    (hcarry : dim * maxR * maxR + maxM < 2 ^ W) :
    ∀ i j, i < dim → j < dim →
      (mCols.get j dim).lane W i =
      sumFin dim (fun k => (if k ≤ i then (rCols.get k dim).lane W i else 0) *
                           (if k ≤ j then (rCols.get k dim).lane W j else 0)) := by
  have hr_all := checkRCols1Range_sound W dim maxR 0 dim rCols hr
  have hmB_all := checkMCols1BoundRange_sound W dim maxM 0 dim mCols hmB
  have hsame_all : ∀ j, j < dim →
      (computeMCol1Lit rCols W dim j (j + 1)).sameVal (mCols.get j dim) = true := by
    have haux : ∀ len, checkMCols1Range W dim 0 rCols mCols len = true →
        ∀ j, j < len → (computeMCol1Lit rCols W dim j (j + 1)).sameVal (mCols.get j dim) = true := by
      intro len hlen
      induction len with
      | zero => intro _ hj; omega
      | succ n ih =>
        unfold checkMCols1Range at hlen
        have hsp := Bool.and_eq_true _ _ |>.mp hlen
        intro j hj
        by_cases heq : j = n
        · subst heq; simpa using hsp.1
        · exact ih hsp.2 j (by omega)
    exact haux dim hmEq
  intro i j hi hj
  rcases computeMCol1Lit_pack W dim maxR j (j + 1) rCols hj hj
    (fun k hk => (hr_all k (Nat.zero_le k) (by omega)).1) with ⟨hp, hn, hcomp, hval, hbd⟩
  have hmj := checkBandExactPacked_sound W dim maxM (mCols.get j dim) (hmB_all j (Nat.zero_le j) (by omega))
  have hsame := hsame_all j hj
  rw [hcomp, hmj.1] at hsame
  have hbd_le : ∀ t, t < dim → hp t ≤ dim * maxR * maxR ∧ hn t ≤ dim * maxR * maxR := by
    intro t ht
    have h1 := hbd t ht
    have hle : (j + 1) * maxR * maxR ≤ dim * maxR * maxR :=
      Nat.mul_le_mul_right maxR (Nat.mul_le_mul_right maxR hj)
    omega
  have hlane_eq := SignedBand.sameVal_sound W dim hp hn
    (getLane W (mCols.get j dim).1) (getLane W (mCols.get j dim).2)
    (fun t ht => by have := hbd_le t ht; have := hmj.2 t ht; omega)
    (fun t ht => by have := hbd_le t ht; have := hmj.2 t ht; omega)
    hsame i hi
  have hlane_lhs : SignedBand.lane W (packLanes W dim hp, packLanes W dim hn) i =
      (hp i : Int) - (hn i : Int) := by
    unfold SignedBand.lane; dsimp only
    rw [getLane_packLanes W dim hp (fun t ht => by have := hbd_le t ht; omega) i hi,
        getLane_packLanes W dim hn (fun t ht => by have := hbd_le t ht; omega) i hi]
  rw [hmj.1, ← hlane_eq, hlane_lhs, hval i hi]
  -- Show upper-triangular terms k > j (or k > i) are 0 by `checkRCols1UpperZero`
  have hzero_upper : ∀ k r, k < dim → r < k → (rCols.get k dim).lane W r = 0 := by
    intro k r hk hrk
    have huz := checkRCols1UpperZero_sound W (rCols.get k dim) k (hr_all k (Nat.zero_le k) (by omega)).2 r hrk
    unfold SignedBand.lane; rw [huz.1, huz.2]; rfl
  have htrunc : ∀ m, j + 1 ≤ m → m ≤ dim →
      sumFin m (fun k => (if k ≤ i then (rCols.get k dim).lane W i else 0) *
                         (if k ≤ j then (rCols.get k dim).lane W j else 0)) =
      sumFin (j + 1) (fun k => (if k ≤ i then (rCols.get k dim).lane W i else 0) *
                               (if k ≤ j then (rCols.get k dim).lane W j else 0)) := by
    intro m hm1 hm2
    induction m with
    | zero => omega
    | succ p ih =>
      by_cases heq : p + 1 = j + 1
      · rw [heq]
      · have hp : j + 1 ≤ p := by omega
        have hnot : ¬ (p ≤ j) := by omega
        simp only [sumFin, hnot, ite_false, Int.mul_zero, Int.add_zero]
        exact ih hp (Nat.le_of_lt hm2)
  rw [htrunc dim hj (Nat.le_refl dim)]
  apply sumFin_congr
  intro k hk
  have hkj : k ≤ j := by omega
  simp only [hkj, ite_true]
  by_cases hki : k ≤ i
  · simp [hki]
  · simp only [hki, ite_false, Int.zero_mul]
    rw [hzero_upper k i (by omega) (by omega), Int.zero_mul]

/-! ## Attack-3B-Proof Carry-Guarded Bucket Pair Accumulator (`accumG4BucketPair1Checked`) -/

/-- Bucket entry `(e0, e1, [(rowIdx, coeff), ...])`. -/
abbrev G4MonEntry := Nat × Nat × List (Nat × Int)

def exactPairSum (M : Nat → Nat → Int) (colP1 colP2 : List (Nat × Int)) : Int :=
  colP1.foldl (fun acc1 (a, c1) =>
    acc1 + colP2.foldl (fun acc2 (b, c2) => acc2 + c1 * c2 * M a b) 0) 0

def colPL1 (colP : List (Nat × Int)) : Nat :=
  colP.foldl (fun acc (_, c) => acc + c.natAbs) 0

def colPInBounds (dim : Nat) (colP : List (Nat × Int)) : Bool :=
  colP.all (fun (r, _) => decide (r < dim))

def dotColPWithW1 (W_M : Nat) (colW : SignedBand) (colP1 : List (Nat × Int)) : Int :=
  colP1.foldl (fun acc (a, c1) => acc + c1 * colW.lane W_M a) 0

def contractColW1 (mCols : BTree SignedBand) (dim : Nat) (colP2 : List (Nat × Int)) : SignedBand :=
  colP2.foldl (fun acc (b, c2) => acc.addScaled c2 (mCols.get b dim)) (0, 0)

/-- Exact mathematical sum of `mult * exactPairSum M colP1 colP2` landing in lane `targetLane`. -/
def exactBucketPairLane (M : Nat → Nat → Int) (mult canonMask targetLane : Nat)
    (b1 b2 : List G4MonEntry) : Int :=
  b2.foldl (fun acc2 (e02, e12, colP2) =>
    b1.foldl (fun acc1 (e01, e11, colP1) =>
      let lane := triIndex (e01 + e02 + e11 + e12) (e11 + e12)
      if ((canonMask >>> lane) &&& 1) == 1 && lane == targetLane then
        acc1 + (mult : Int) * exactPairSum M colP1 colP2
      else acc1) acc2) 0

/-- Compute an exact upper bound on the `ℓ₁` accumulation magnitude across all pairs in `b1 × b2`. -/
def bucketPairCarryBound (maxM mult : Nat) (b1 b2 : List G4MonEntry) : Nat :=
  let s1 := b1.foldl (fun acc (_, _, p) => acc + colPL1 p) 0
  let s2 := b2.foldl (fun acc (_, _, p) => acc + colPL1 p) 0
  mult * s1 * s2 * maxM

/-- Check that every bucket entry has `e0 + e1 ≤ maxDeg`, `colP` indices `< dim`,
    and the carry bounds for BOTH `W_M` (in `contractColW1`) and `W_out` (in output band) hold! -/
def checkBucketPairSafe (W_M W_out dim maxM mult maxDeg : Nat) (b1 b2 : List G4MonEntry) : Bool :=
  let maxL2 := b2.foldl (fun acc (_, _, p) => max acc (colPL1 p)) 0
  let degOk (b : List G4MonEntry) : Bool :=
    b.all (fun (e0, e1, p) => decide (e0 + e1 ≤ maxDeg) && colPInBounds dim p)
  degOk b1 && degOk b2 &&
  decide (maxL2 * maxM < 2 ^ W_M) &&
  decide (bucketPairCarryBound maxM mult b1 b2 < 2 ^ W_out) &&
  decide (triCount (2 * maxDeg + 1) ≤ 231)

/-- Raw 1-band bucket-pair accumulator. -/
def accumG4BucketPair1 (W_M W_out dim mult canonMask : Nat) (mCols : BTree SignedBand)
    (b1 b2 : List G4MonEntry) (acc : SignedBand) : SignedBand :=
  b2.foldl (fun acc2 (e02, e12, colP2) =>
    let colW := contractColW1 mCols dim colP2
    b1.foldl (fun acc1 (e01, e11, colP1) =>
      let lane := triIndex (e01 + e02 + e11 + e12) (e11 + e12)
      if ((canonMask >>> lane) &&& 1) == 1 then
        let v := dotColPWithW1 W_M colW colP1
        SignedBand.addAtLane W_out acc1 lane ((mult : Int) * v)
      else acc1) acc2) acc

/-- **Attack-3B-Proof Carry-Guarded Bucket-Pair Checker:**
    Returns `true` ONLY if BOTH carry-freedom (`checkBucketPairSafe`, guaranteeing zero
    overflow in `W_M` AND `W_out`!) AND all `(lane, expected)` targets match! -/
def checkBandTargets (W_out : Nat) (band : SignedBand) : List (Nat × Int) → Bool
  | [] => true
  | (lane, expected) :: rest => (band.lane W_out lane == expected) && checkBandTargets W_out band rest

def checkG4BucketPair1Safe (W_M W_out dim maxM mult maxDeg canonMask : Nat)
    (mCols : BTree SignedBand) (b1 b2 : List G4MonEntry) (targets : List (Nat × Int)) : Bool :=
  checkBucketPairSafe W_M W_out dim maxM mult maxDeg b1 b2 &&
  checkBandTargets W_out (accumG4BucketPair1 W_M W_out dim mult canonMask mCols b1 b2 (0, 0)) targets

theorem checkBandTargets_sound (W_out : Nat) (band : SignedBand) (targets : List (Nat × Int))
    (h : checkBandTargets W_out band targets = true) :
    ∀ t ∈ targets, band.lane W_out t.1 = t.2 := by
  induction targets with
  | nil => intro _ ht; contradiction
  | cons hd tl ih =>
    rcases hd with ⟨lane, expected⟩
    unfold checkBandTargets at h
    have hsp := Bool.and_eq_true _ _ |>.mp h
    intro t ht
    cases ht with
    | head => exact beq_iff_eq.mp hsp.1
    | tail _ hm => exact ih hsp.2 t hm

private theorem contractColW1_pack (W_M dim maxM : Nat) (mCols : BTree SignedBand)
    (hmB : ∀ b, b < dim → checkBandExactPacked W_M dim maxM (mCols.get b dim) = true)
    (colP2 : List (Nat × Int)) (hcol : colPInBounds dim colP2 = true) :
    ∀ initP initN : Nat → Nat,
    ∃ hp hn : Nat → Nat,
      colP2.foldl (fun (acc : SignedBand) (b, c2) => SignedBand.addScaled acc c2 (mCols.get b dim))
        (packLanes W_M dim initP, packLanes W_M dim initN) =
        (packLanes W_M dim hp, packLanes W_M dim hn) ∧
      (∀ a, a < dim → (hp a : Int) - (hn a : Int) =
        ((initP a : Int) - (initN a : Int)) +
        colP2.foldl (fun s (b, c2) => s + c2 * (mCols.get b dim).lane W_M a) 0) ∧
      (∀ a, a < dim →
        hp a ≤ initP a + colPL1 colP2 * maxM ∧ hn a ≤ initN a + colPL1 colP2 * maxM) := by
  -- Helper: foldl shift
  have hfold_add : ∀ (l : List (Nat × Int)) (f : Nat → Int → Int) (z : Int),
      l.foldl (fun s (b, c) => s + f b c) z = z + l.foldl (fun s (b, c) => s + f b c) 0 := by
    intro l f
    induction l with
    | nil => intro z; simp
    | cons hd tl ih =>
      intro z; rcases hd with ⟨b, c⟩
      simp only [List.foldl_cons, Int.zero_add]
      rw [ih (z + f b c), ih (f b c)]; omega
  have hfold_nat : ∀ (l : List (Nat × Int)) (z : Nat),
      l.foldl (fun s (_, c) => s + c.natAbs) z = z + l.foldl (fun s (_, c) => s + c.natAbs) 0 := by
    intro l
    induction l with
    | nil => intro z; simp
    | cons hd tl ih =>
      intro z; rcases hd with ⟨b, c⟩
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (z + c.natAbs), ih c.natAbs]; omega
  induction colP2 with
  | nil =>
    intro initP initN
    exact ⟨initP, initN, rfl, fun a _ => by simp, fun a _ => by simp [colPL1]⟩
  | cons hd tl ih =>
    intro initP initN
    rcases hd with ⟨b, c2⟩
    unfold colPInBounds at hcol
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hcol
    have hb_lt : b < dim := hcol.1
    have hmb := checkBandExactPacked_sound W_M dim maxM (mCols.get b dim) (hmB b hb_lt)
    simp only [List.foldl_cons]
    have hstep1 := SignedBand.addScaled_pack W_M dim c2 initP initN
      (getLane W_M (mCols.get b dim).1) (getLane W_M (mCols.get b dim).2)
    rcases hstep1 with ⟨mp, mn, hmpack, hmval, hmbd⟩
    rw [← hmb.1] at hmpack
    rw [hmpack]
    rcases ih hcol.2 mp mn with ⟨hp, hn, hpack, hval, hbd⟩
    refine ⟨hp, hn, hpack, ?_, ?_⟩
    · intro a ha
      rw [hval a ha, hmval a,
          hfold_add tl (fun b c => c * (mCols.get b dim).lane W_M a) (0 + c2 * (mCols.get b dim).lane W_M a)]
      have hlane : (getLane W_M (mCols.get b dim).1 a : Int) - (getLane W_M (mCols.get b dim).2 a : Int) =
                   (mCols.get b dim).lane W_M a := rfl
      rw [hlane, Int.zero_add]; dsimp only; omega
    · intro a ha
      have h1 := hbd a ha
      have h2 := hmbd a
      have hmul : c2.natAbs * (getLane W_M (mCols.get b dim).1 a + getLane W_M (mCols.get b dim).2 a) ≤
                  c2.natAbs * maxM := Nat.mul_le_mul_left _ (hmb.2 a ha)
      have hl1 : colPL1 ((b, c2) :: tl) = c2.natAbs + colPL1 tl := by
        unfold colPL1; simp only [List.foldl_cons, Nat.zero_add]; exact hfold_nat tl c2.natAbs
      rw [hl1, Nat.add_mul]
      constructor <;> omega

/-- **Soundness of `checkG4BucketPair1Safe` (Seals B10 & Attack 3B!):**
    If `checkG4BucketPair1Safe` returns `true` and `mCols` is bounded by `maxM`, then
    for EVERY target `(lane, expected) ∈ targets` with `lane < 231`, `expected` is
    PROVABLY EQUAL to the exact mathematical bucket-pair sum `exactBucketPairLane`! -/
theorem checkG4BucketPair1Safe_sound (W_M W_out dim maxM mult maxDeg canonMask : Nat)
    (mCols : BTree SignedBand) (b1 b2 : List G4MonEntry) (targets : List (Nat × Int))
    (hmB : ∀ b, b < dim → checkBandExactPacked W_M dim maxM (mCols.get b dim) = true)
    (hsafe : checkG4BucketPair1Safe W_M W_out dim maxM mult maxDeg canonMask mCols b1 b2 targets = true) :
    ∀ t ∈ targets, t.1 < 231 →
      t.2 = exactBucketPairLane (fun a b => (mCols.get b dim).lane W_M a) mult canonMask t.1 b1 b2 := by
  unfold checkG4BucketPair1Safe at hsafe
  have hsp := Bool.and_eq_true _ _ |>.mp hsafe
  have hchk := hsp.1
  have htgt := checkBandTargets_sound W_out _ targets hsp.2
  unfold checkBucketPairSafe at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hdeg1, hdeg2⟩, hwm⟩, hwout⟩, htri⟩
  -- Prove exact dotColPWithW1 = exactPairSum for any valid colP1, colP2
  have hdot_eq : ∀ colP1 colP2,
      colPInBounds dim colP1 = true → colPInBounds dim colP2 = true →
      colPL1 colP2 * maxM < 2 ^ W_M →
      dotColPWithW1 W_M (contractColW1 mCols dim colP2) colP1 =
      exactPairSum (fun a b => (mCols.get b dim).lane W_M a) colP1 colP2 := by
    intro colP1 colP2 hc1 hc2 hcm
    have hcw := contractColW1_pack W_M dim maxM mCols hmB colP2 hc2 (fun _ => 0) (fun _ => 0)
    rcases hcw with ⟨hp, hn, hpack, hval, hbd⟩
    have hcw_eq : contractColW1 mCols dim colP2 = (packLanes W_M dim hp, packLanes W_M dim hn) := by
      unfold contractColW1
      have h0 : (0, 0) = (packLanes W_M dim (fun _ => 0), packLanes W_M dim (fun _ => 0)) := by
        simp [packLanes_zero]
      rw [h0]; exact hpack
    have hlane_cw : ∀ a, a < dim →
        (contractColW1 mCols dim colP2).lane W_M a =
        colP2.foldl (fun s (b, c2) => s + c2 * (mCols.get b dim).lane W_M a) 0 := by
      intro a ha
      rw [hcw_eq]; unfold SignedBand.lane; dsimp only
      rw [getLane_packLanes W_M dim hp (fun j hj => Nat.lt_of_le_of_lt (by simpa using (hbd j hj).1) hcm) a ha,
          getLane_packLanes W_M dim hn (fun j hj => Nat.lt_of_le_of_lt (by simpa using (hbd j hj).2) hcm) a ha]
      have hval' := hval a ha
      simp only [Int.ofNat_zero, Int.sub_self, Int.zero_add] at hval'
      exact hval'
    -- Prove foldl equality with general initial accumulator
    have hgen : ∀ (l : List (Nat × Int)) (z : Int), colPInBounds dim l = true →
        l.foldl (fun acc (a, c1) => acc + c1 * (contractColW1 mCols dim colP2).lane W_M a) z =
        l.foldl (fun acc1 (a, c1) => acc1 + colP2.foldl (fun acc2 (b, c2) => acc2 + c1 * c2 * (mCols.get b dim).lane W_M a) 0) z := by
      intro l
      induction l with
      | nil => intro z _; rfl
      | cons hd tl ih =>
        intro z hl
        rcases hd with ⟨a, c1⟩
        unfold colPInBounds at hl
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
        simp only [List.foldl_cons]
        have hmul_fold : ∀ (l2 : List (Nat × Int)) (w : Int),
            c1 * l2.foldl (fun s (b, c2) => s + c2 * (mCols.get b dim).lane W_M a) w =
            l2.foldl (fun s (b, c2) => s + c1 * c2 * (mCols.get b dim).lane W_M a) (c1 * w) := by
          intro l2
          induction l2 with
          | nil => intro w; rfl
          | cons h2 t2 ih2 =>
            intro w; rcases h2 with ⟨b, c2⟩
            simp only [List.foldl_cons]
            rw [ih2, Int.mul_add, Int.mul_assoc]
        have hm0 := hmul_fold colP2 0
        rw [Int.mul_zero] at hm0
        rw [hlane_cw a hl.1, hm0]
        exact ih _ hl.2
    exact hgen colP1 0 hc1
  -- Magnitude bound on exactPairSum
  have hexact_abs : ∀ colP1 colP2,
      colPInBounds dim colP1 = true → colPInBounds dim colP2 = true →
      (exactPairSum (fun a b => (mCols.get b dim).lane W_M a) colP1 colP2).natAbs ≤
      colPL1 colP1 * colPL1 colP2 * maxM := by
    intro colP1 colP2 hc1 hc2
    have hinner : ∀ a (c1 : Int), a < dim →
        ∀ (l2 : List (Nat × Int)) (z : Int), colPInBounds dim l2 = true →
        (l2.foldl (fun s (b, c2) => s + c1 * c2 * (mCols.get b dim).lane W_M a) z).natAbs ≤
        z.natAbs + c1.natAbs * colPL1 l2 * maxM := by
      intro a c1 ha l2
      induction l2 with
      | nil => intro z _; simp [colPL1]
      | cons h2 t2 ih2 =>
        intro z hl2; rcases h2 with ⟨b, c2⟩
        unfold colPInBounds at hl2
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl2
        simp only [List.foldl_cons]
        have hmb := checkBandExactPacked_sound W_M dim maxM (mCols.get b dim) (hmB b hl2.1)
        have hma : ((mCols.get b dim).lane W_M a).natAbs ≤ maxM := by
          unfold SignedBand.lane; have := hmb.2 a ha; omega
        have hterm : (c1 * c2 * (mCols.get b dim).lane W_M a).natAbs ≤ c1.natAbs * c2.natAbs * maxM := by
          rw [Int.natAbs_mul, Int.natAbs_mul]
          exact Nat.mul_le_mul_left _ hma
        have hrec := ih2 (z + c1 * c2 * (mCols.get b dim).lane W_M a) hl2.2
        have htri_int : (z + c1 * c2 * (mCols.get b dim).lane W_M a).natAbs ≤
            z.natAbs + (c1 * c2 * (mCols.get b dim).lane W_M a).natAbs := Int.natAbs_add_le _ _
        have hl1_eq : colPL1 ((b, c2) :: t2) = c2.natAbs + colPL1 t2 := by
          unfold colPL1; simp only [List.foldl_cons, Nat.zero_add]
          have hfn : ∀ (l : List (Nat × Int)) (w : Nat),
              l.foldl (fun s (_, c) => s + c.natAbs) w = w + l.foldl (fun s (_, c) => s + c.natAbs) 0 := by
            intro l; induction l with
            | nil => intro w; simp
            | cons hx tx ihx => intro w; rcases hx with ⟨_, cx⟩; simp only [List.foldl_cons, Nat.zero_add]; rw [ihx (w + cx.natAbs), ihx cx.natAbs]; omega
          exact hfn t2 c2.natAbs
        have htri_int' : (z + c1 * c2 * (mCols.get b dim).lane W_M a).natAbs ≤
            z.natAbs + c1.natAbs * c2.natAbs * maxM := Nat.le_trans htri_int (Nat.add_le_add_left hterm _)
        rw [hl1_eq]
        have hd : c1.natAbs * (c2.natAbs + colPL1 t2) * maxM =
                  c1.natAbs * c2.natAbs * maxM + c1.natAbs * colPL1 t2 * maxM := by
          rw [Nat.mul_add, Nat.add_mul]
        rw [hd]
        exact Nat.le_trans hrec (by omega)
    have houter : ∀ (l1 : List (Nat × Int)) (z : Int), colPInBounds dim l1 = true →
        (l1.foldl (fun acc1 (a, c1) => acc1 + colP2.foldl (fun acc2 (b, c2) => acc2 + c1 * c2 * (mCols.get b dim).lane W_M a) 0) z).natAbs ≤
        z.natAbs + colPL1 l1 * colPL1 colP2 * maxM := by
      intro l1
      induction l1 with
      | nil => intro z _; simp [colPL1]
      | cons h1 t1 ih1 =>
        intro z hl1; rcases h1 with ⟨a, c1⟩
        unfold colPInBounds at hl1
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl1
        simp only [List.foldl_cons]
        have hi_bd := hinner a c1 hl1.1 colP2 0 hc2
        simp only [Int.natAbs_zero, Nat.zero_add] at hi_bd
        have hrec := ih1 (z + colP2.foldl (fun acc2 (b, c2) => acc2 + c1 * c2 * (mCols.get b dim).lane W_M a) 0) hl1.2
        have htri_int := Int.natAbs_add_le z (colP2.foldl (fun acc2 (b, c2) => acc2 + c1 * c2 * (mCols.get b dim).lane W_M a) 0)
        have hl1_eq : colPL1 ((a, c1) :: t1) = c1.natAbs + colPL1 t1 := by
          unfold colPL1; simp only [List.foldl_cons, Nat.zero_add]
          have hfn : ∀ (l : List (Nat × Int)) (w : Nat),
              l.foldl (fun s (_, c) => s + c.natAbs) w = w + l.foldl (fun s (_, c) => s + c.natAbs) 0 := by
            intro l; induction l with
            | nil => intro w; simp
            | cons hx tx ihx => intro w; rcases hx with ⟨_, cx⟩; simp only [List.foldl_cons, Nat.zero_add]; rw [ihx (w + cx.natAbs), ihx cx.natAbs]; omega
          exact hfn t1 c1.natAbs
        rw [hl1_eq, Nat.add_mul, Nat.add_mul]
        have hstep := Nat.le_trans htri_int (Nat.add_le_add_left hi_bd z.natAbs)
        exact Nat.le_trans hrec (by omega)
    have h0 := houter colP1 0 hc1
    simpa [exactPairSum] using h0
  -- Pack invariant over inner foldl (b1) and outer foldl (b2)
  have hsum_fold_nat : ∀ (l : List G4MonEntry) (z : Nat),
      l.foldl (fun acc (_, _, p) => acc + colPL1 p) z = z + l.foldl (fun acc (_, _, p) => acc + colPL1 p) 0 := by
    intro l; induction l with
    | nil => intro z; simp
    | cons hd tl ih =>
      intro z; rcases hd with ⟨_, _, p⟩; simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (z + colPL1 p), ih (colPL1 p)]; omega
  have hmax_le : ∀ (l : List G4MonEntry) (z : Nat),
      ∀ e ∈ l, colPL1 e.2.2 ≤ l.foldl (fun acc (_, _, p) => max acc (colPL1 p)) z := by
    intro l
    induction l with
    | nil => intro _ _ hm; contradiction
    | cons hd tl ih =>
      intro z e he
      rcases hd with ⟨e0, e1, p⟩
      simp only [List.foldl_cons]
      have hmono : ∀ (l' : List G4MonEntry) (w : Nat), w ≤ l'.foldl (fun acc (_, _, q) => max acc (colPL1 q)) w := by
        intro l'; induction l' with
        | nil => intro w; exact Nat.le_refl w
        | cons hx tx ihx =>
          intro w; rcases hx with ⟨_, _, q⟩; simp only [List.foldl_cons]
          exact Nat.le_trans (Nat.le_max_left w (colPL1 q)) (ihx (max w (colPL1 q)))
      cases he with
      | head => exact Nat.le_trans (Nat.le_max_right z (colPL1 p)) (hmono tl (max z (colPL1 p)))
      | tail _ htl => exact ih (max z (colPL1 p)) e htl
  have hinner_pack : ∀ (e02 e12 : Nat) (colP2 : List (Nat × Int)),
      e02 + e12 ≤ maxDeg → colPInBounds dim colP2 = true → colPL1 colP2 * maxM < 2 ^ W_M →
      ∀ (l1 : List G4MonEntry),
      l1.all (fun (e0, e1, p) => decide (e0 + e1 ≤ maxDeg) && colPInBounds dim p) = true →
      ∀ (initP initN : Nat → Nat) (initVal : Nat → Int),
      (∀ lane, lane < 231 → (initP lane : Int) - (initN lane : Int) = initVal lane) →
      ∃ hp hn : Nat → Nat,
        l1.foldl (fun acc1 (e01, e11, colP1) =>
          let lane := triIndex (e01 + e02 + e11 + e12) (e11 + e12)
          if ((canonMask >>> lane) &&& 1) == 1 then
            let v := dotColPWithW1 W_M (contractColW1 mCols dim colP2) colP1
            SignedBand.addAtLane W_out acc1 lane ((mult : Int) * v)
          else acc1) (packLanes W_out 231 initP, packLanes W_out 231 initN) =
        (packLanes W_out 231 hp, packLanes W_out 231 hn) ∧
        (∀ targetLane, targetLane < 231 → (hp targetLane : Int) - (hn targetLane : Int) =
          l1.foldl (fun acc1 (e01, e11, colP1) =>
            let lane := triIndex (e01 + e02 + e11 + e12) (e11 + e12)
            if ((canonMask >>> lane) &&& 1) == 1 && lane == targetLane then
              acc1 + (mult : Int) * exactPairSum (fun a b => (mCols.get b dim).lane W_M a) colP1 colP2
            else acc1) (initVal targetLane)) ∧
        (∀ lane, lane < 231 →
          hp lane ≤ initP lane + mult * (l1.foldl (fun s (_, _, p) => s + colPL1 p) 0) * colPL1 colP2 * maxM ∧
          hn lane ≤ initN lane + mult * (l1.foldl (fun s (_, _, p) => s + colPL1 p) 0) * colPL1 colP2 * maxM) := by
    intro e02 e12 colP2 hdeg2_e hc2_e hcm2 l1
    induction l1 with
    | nil =>
      intro _ initP initN initVal hinit
      exact ⟨initP, initN, rfl, fun lane hl => hinit lane hl, fun lane _ => by simp⟩
    | cons hd tl ih =>
      intro hl1 initP initN initVal hinit
      rcases hd with ⟨e01, e11, colP1⟩
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl1
      rcases hl1 with ⟨⟨hdeg1_e, hc1_e⟩, htl⟩
      let lane := triIndex (e01 + e02 + e11 + e12) (e11 + e12)
      have hlane_lt : lane < 231 := by
        have hlt1 : triIndex (e01 + e02 + e11 + e12) (e11 + e12) < triCount (2 * maxDeg + 1) :=
          triIndex_lt (by omega) (by omega)
        omega
      have hl1_sum : ((e01, e11, colP1) :: tl).foldl (fun s (_, _, p) => s + colPL1 p) 0 =
          colPL1 colP1 + tl.foldl (fun s (_, _, p) => s + colPL1 p) 0 := by
        simp only [List.foldl_cons, Nat.zero_add]; exact hsum_fold_nat tl (colPL1 colP1)
      simp only [List.foldl_cons]
      by_cases hmask : ((canonMask >>> lane) &&& 1) == 1
      · have hmask' : ((canonMask >>> triIndex (e01 + e02 + e11 + e12) (e11 + e12)) &&& 1) == 1 := hmask
        simp only [hmask', ite_true]
        have hdot := hdot_eq colP1 colP2 hc1_e hc2_e hcm2
        let v := exactPairSum (fun a b => (mCols.get b dim).lane W_M a) colP1 colP2
        have hv_abs : ((mult : Int) * v).natAbs ≤ mult * colPL1 colP1 * colPL1 colP2 * maxM := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          have he := hexact_abs colP1 colP2 hc1_e hc2_e
          have := Nat.mul_le_mul_left mult he
          simpa [Nat.mul_assoc] using this
        rw [hdot]
        rcases SignedBand.addAtLane_pack W_out 231 lane hlane_lt ((mult : Int) * v) initP initN with
          ⟨mp, mn, hmpack, hmval, hmbd⟩
        rw [hmpack]
        let nextVal : Nat → Int := fun t =>
          if ((canonMask >>> lane) &&& 1) == 1 && lane == t then initVal t + (mult : Int) * v else initVal t
        have hnext : ∀ t, t < 231 → (mp t : Int) - (mn t : Int) = nextVal t := by
          intro t ht
          rw [hmval t, hinit t ht]
          dsimp only [nextVal]
          simp only [hmask, Bool.true_and]
          by_cases hte : t = lane
          · subst hte; simp
          · have hne : (lane == t) = false := beq_false_of_ne (Ne.symm hte)
            simp [hte, hne]
        rcases ih htl mp mn nextVal hnext with ⟨hp, hn, hpack, hval, hbd⟩
        refine ⟨hp, hn, hpack, ?_, ?_⟩
        · intro t ht
          have hvt := hval t ht
          dsimp only [nextVal, lane, v] at hvt
          rw [hmask'] at hvt
          exact hvt
        · intro t ht
          have h1 := hbd t ht
          have h2 := hmbd t
          rw [Nat.zero_add, hsum_fold_nat tl (colPL1 colP1)]
          have hmul_dist : mult * (colPL1 colP1 + tl.foldl (fun s (_, _, p) => s + colPL1 p) 0) * colPL1 colP2 * maxM =
              mult * colPL1 colP1 * colPL1 colP2 * maxM +
              mult * tl.foldl (fun s (_, _, p) => s + colPL1 p) 0 * colPL1 colP2 * maxM := by
            rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
          rw [hmul_dist]
          have hif : (if t = lane then ((mult : Int) * v).natAbs else 0) ≤
              mult * colPL1 colP1 * colPL1 colP2 * maxM := by
            split
            · exact hv_abs
            · exact Nat.zero_le _
          constructor <;> omega
      · have hmask' : (((canonMask >>> triIndex (e01 + e02 + e11 + e12) (e11 + e12)) &&& 1) == 1) = false :=
          Bool.eq_false_iff.mpr hmask
        simp only [hmask', Bool.false_eq_true, ite_false]
        let nextVal2 : Nat → Int := fun t =>
          if ((canonMask >>> triIndex (e01 + e02 + e11 + e12) (e11 + e12)) &&& 1) == 1 &&
              triIndex (e01 + e02 + e11 + e12) (e11 + e12) == t then
            initVal t + (mult : Int) * exactPairSum (fun a b => (mCols.get b dim).lane W_M a) colP1 colP2
          else initVal t
        have hnext : ∀ t, t < 231 → (initP t : Int) - (initN t : Int) = nextVal2 t := by
          intro t ht
          dsimp only [nextVal2]
          simp only [hmask', Bool.false_and, Bool.false_eq_true, ite_false]
          exact hinit t ht
        rcases ih htl initP initN nextVal2 hnext with ⟨hp, hn, hpack, hval, hbd⟩
        refine ⟨hp, hn, hpack, fun t ht => ?_, ?_⟩
        · have hvt := hval t ht; dsimp only [nextVal2] at hvt; rw [hmask'] at hvt; exact hvt
        · intro t ht
          have h1 := hbd t ht
          rw [Nat.zero_add, hsum_fold_nat tl (colPL1 colP1)]
          have hle : mult * tl.foldl (fun s (_, _, p) => s + colPL1 p) 0 * colPL1 colP2 * maxM ≤
              mult * (colPL1 colP1 + tl.foldl (fun s (_, _, p) => s + colPL1 p) 0) * colPL1 colP2 * maxM := by
            apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; omega
          constructor <;> omega
  -- Outer induction over b2
  have houter_pack : ∀ (l2 : List G4MonEntry),
      l2.all (fun (e0, e1, p) => decide (e0 + e1 ≤ maxDeg) && colPInBounds dim p) = true →
      (∀ e ∈ l2, colPL1 e.2.2 * maxM < 2 ^ W_M) →
      ∀ (initP initN : Nat → Nat) (initVal : Nat → Int),
      (∀ lane, lane < 231 → (initP lane : Int) - (initN lane : Int) = initVal lane) →
      ∃ hp hn : Nat → Nat,
        l2.foldl (fun acc2 (e02, e12, colP2) =>
          let colW := contractColW1 mCols dim colP2
          b1.foldl (fun acc1 (e01, e11, colP1) =>
            let lane := triIndex (e01 + e02 + e11 + e12) (e11 + e12)
            if ((canonMask >>> lane) &&& 1) == 1 then
              let v := dotColPWithW1 W_M colW colP1
              SignedBand.addAtLane W_out acc1 lane ((mult : Int) * v)
            else acc1) acc2) (packLanes W_out 231 initP, packLanes W_out 231 initN) =
        (packLanes W_out 231 hp, packLanes W_out 231 hn) ∧
        (∀ targetLane, targetLane < 231 → (hp targetLane : Int) - (hn targetLane : Int) =
          l2.foldl (fun acc2 (e02, e12, colP2) =>
            b1.foldl (fun acc1 (e01, e11, colP1) =>
              let lane := triIndex (e01 + e02 + e11 + e12) (e11 + e12)
              if ((canonMask >>> lane) &&& 1) == 1 && lane == targetLane then
                acc1 + (mult : Int) * exactPairSum (fun a b => (mCols.get b dim).lane W_M a) colP1 colP2
              else acc1) acc2) (initVal targetLane)) ∧
        (∀ lane, lane < 231 →
          hp lane ≤ initP lane + mult * (b1.foldl (fun s (_, _, p) => s + colPL1 p) 0) *
            (l2.foldl (fun s (_, _, p) => s + colPL1 p) 0) * maxM ∧
          hn lane ≤ initN lane + mult * (b1.foldl (fun s (_, _, p) => s + colPL1 p) 0) *
            (l2.foldl (fun s (_, _, p) => s + colPL1 p) 0) * maxM) := by
    intro l2
    induction l2 with
    | nil =>
      intro _ _ initP initN initVal hinit
      exact ⟨initP, initN, rfl, fun t ht => hinit t ht, fun t _ => by simp⟩
    | cons hd tl ih =>
      intro hl2 hcm2_all initP initN initVal hinit
      rcases hd with ⟨e02, e12, colP2⟩
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl2
      rcases hl2 with ⟨⟨hdeg2_e, hc2_e⟩, htl⟩
      have hcm2_hd : colPL1 colP2 * maxM < 2 ^ W_M := hcm2_all (e02, e12, colP2) (List.Mem.head tl)
      simp only [List.foldl_cons]
      rcases hinner_pack e02 e12 colP2 hdeg2_e hc2_e hcm2_hd b1 hdeg1 initP initN initVal hinit with
        ⟨mp, mn, hmpack, hmval, hmbd⟩
      rw [hmpack]
      rcases ih htl (fun e he => hcm2_all e (List.Mem.tail _ he)) mp mn _ hmval with
        ⟨hp, hn, hpack, hval, hbd⟩
      refine ⟨hp, hn, hpack, hval, ?_⟩
      intro t ht
      have h1 := hbd t ht
      have h2 := hmbd t ht
      have hl2_sum : ((e02, e12, colP2) :: tl).foldl (fun s (_, _, p) => s + colPL1 p) 0 =
          colPL1 colP2 + tl.foldl (fun s (_, _, p) => s + colPL1 p) 0 := by
        simp only [List.foldl_cons, Nat.zero_add]; exact hsum_fold_nat tl (colPL1 colP2)
      rw [Nat.zero_add, hsum_fold_nat tl (colPL1 colP2)]
      have hd : mult * (b1.foldl (fun s (_, _, p) => s + colPL1 p) 0) *
                (colPL1 colP2 + tl.foldl (fun s (_, _, p) => s + colPL1 p) 0) * maxM =
                mult * (b1.foldl (fun s (_, _, p) => s + colPL1 p) 0) * colPL1 colP2 * maxM +
                mult * (b1.foldl (fun s (_, _, p) => s + colPL1 p) 0) *
                  tl.foldl (fun s (_, _, p) => s + colPL1 p) 0 * maxM := by
        rw [Nat.mul_add, Nat.add_mul]
      rw [hd]
      constructor <;> omega
  have hcm2_b2 : ∀ e ∈ b2, colPL1 e.2.2 * maxM < 2 ^ W_M := by
    intro e he
    have hle := hmax_le b2 0 e he
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right maxM hle) hwm
  rcases houter_pack b2 hdeg2 hcm2_b2 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ _ => rfl) with
    ⟨hp, hn, hpack, hval, hbd⟩
  have hacc_eq : accumG4BucketPair1 W_M W_out dim mult canonMask mCols b1 b2 (0, 0) =
      (packLanes W_out 231 hp, packLanes W_out 231 hn) := by
    unfold accumG4BucketPair1
    have h0 : (0, 0) = (packLanes W_out 231 (fun _ => 0), packLanes W_out 231 (fun _ => 0)) := by
      simp [packLanes_zero]
    rw [h0]; exact hpack
  intro t ht hlt
  have heq := htgt t ht
  rw [← heq, hacc_eq]
  unfold SignedBand.lane; dsimp only
  have hhp : ∀ j, j < 231 → hp j < 2 ^ W_out := fun j hj =>
    Nat.lt_of_le_of_lt (by simpa [bucketPairCarryBound] using (hbd j hj).1) hwout
  have hhn : ∀ j, j < 231 → hn j < 2 ^ W_out := fun j hj =>
    Nat.lt_of_le_of_lt (by simpa [bucketPairCarryBound] using (hbd j hj).2) hwout
  rw [getLane_packLanes W_out 231 hp hhp t.1 hlt,
      getLane_packLanes W_out 231 hn hhn t.1 hlt]
  exact hval t.1 hlt

end ProofrunSdpV2
end
