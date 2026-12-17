module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors

  ProofrunSdpV2.FastG4
  ====================
  Structurally-recursive (fuel-bounded) `O(B)` two-pointer pair finder for `G4`
  SOS shard verification. Proves exact equality with `g4PairsTwoPtrAux` /
  `checkG4Shard1` / `checkG4Shard5` so Lean's kernel reduces `by decide` in
  `O(B)` without well-founded recursion overhead.
-/

public import ProofrunSdpV2.AssemblyBridge

@[expose] public section

namespace ProofrunSdpV2

/-- Fuel-bounded structurally-recursive two-pointer pair finder on ascending `l1`
    and descending `l2`. Structurally recursive on `fuel : Nat`, so Lean's kernel
    reduces it directly in `O(B)` during `by decide`. -/
def g4PairsTwoPtrFuel (fuel tgt : Nat)
    (l1 l2 : List (Nat × List G4MonEntry)) :
    List (Nat × List G4MonEntry × List G4MonEntry) :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
    match l1, l2 with
    | [], _ => []
    | _, [] => []
    | (k1, e1) :: r1, (k2, e2) :: r2 =>
      if k1 + k2 == tgt then (1, e1, e2) :: g4PairsTwoPtrFuel fuel tgt r1 r2
      else if k1 + k2 < tgt then g4PairsTwoPtrFuel fuel tgt r1 ((k2, e2) :: r2)
      else g4PairsTwoPtrFuel fuel tgt ((k1, e1) :: r1) r2

theorem g4PairsTwoPtrFuel_eq_aux (fuel tgt : Nat)
    (l1 l2 : List (Nat × List G4MonEntry))
    (hfuel : l1.length + l2.length ≤ fuel) :
    g4PairsTwoPtrFuel fuel tgt l1 l2 = g4PairsTwoPtrAux tgt l1 l2 := by
  induction fuel generalizing l1 l2 with
  | zero =>
    cases l1 with
    | nil => simp [g4PairsTwoPtrFuel, g4PairsTwoPtrAux]
    | cons _ _ => simp at hfuel
  | succ f ih =>
    cases l1 with
    | nil => simp [g4PairsTwoPtrFuel, g4PairsTwoPtrAux]
    | cons p1 r1 =>
      cases l2 with
      | nil => simp [g4PairsTwoPtrFuel, g4PairsTwoPtrAux]
      | cons p2 r2 =>
        rcases p1 with ⟨k1, e1⟩
        rcases p2 with ⟨k2, e2⟩
        simp only [g4PairsTwoPtrFuel, g4PairsTwoPtrAux]
        split_ifs with h1 h2
        · congr 1
          exact ih r1 r2 (by simp at hfuel; omega)
        · exact ih r1 ((k2, e2) :: r2) (by simp only [List.length_cons] at hfuel ⊢; omega)
        · exact ih ((k1, e1) :: r1) r2 (by simp only [List.length_cons] at hfuel ⊢; omega)

def checkG4Shard1Fast (W_M W_out dim maxM maxDeg : Nat) (mCols : BTree SignedBand)
    (g4Buckets : List (Nat × List G4MonEntry)) (entries : List G4CheckEntry) : Bool :=
  let rev := g4Buckets.reverse
  let fuel := 2 * g4Buckets.length
  isStrictG4Buckets g4Buckets &&
  entries.all fun (g4Key, mask, tgts) =>
    checkG4MultiPair1Safe W_M W_out dim maxM maxDeg mask mCols (g4PairsTwoPtrFuel fuel g4Key g4Buckets rev) tgts

theorem checkG4Shard1Fast_eq (W_M W_out dim maxM maxDeg : Nat) (mCols : BTree SignedBand)
    (g4Buckets : List (Nat × List G4MonEntry)) (entries : List G4CheckEntry) :
    checkG4Shard1Fast W_M W_out dim maxM maxDeg mCols g4Buckets entries =
    checkG4Shard1 W_M W_out dim maxM maxDeg mCols g4Buckets entries := by
  unfold checkG4Shard1Fast checkG4Shard1
  dsimp only
  congr 1
  congr 1
  funext ⟨g4Key, mask, tgts⟩
  dsimp only
  rw [g4PairsTwoPtrFuel_eq_aux (2 * g4Buckets.length) g4Key g4Buckets g4Buckets.reverse (by simp; omega)]

theorem checkG4Shard1Fast_sound (W_M W_out maxDegB maxM maxDeg : Nat) (F : ChunkedTriFactor)
    (mCols : BTree SignedBand) (g4Buckets : List (Nat × List G4MonEntry)) (entries : List G4CheckEntry)
    (hbk : checkG4BucketsValid F.dim maxDegB g4Buckets = true)
    (hmB : ∀ b, b < F.dim → checkBandExactPacked W_M F.dim maxM (mCols.get b F.dim) = true)
    (hMeq : ∀ i j, i < F.dim → j < F.dim →
      (mCols.get j F.dim).lane W_M i = sumFin F.dim (fun r => F.getEntry i r * F.getEntry j r))
    (hchk : checkG4Shard1Fast W_M W_out F.dim maxM maxDeg mCols g4Buckets entries = true) :
    ∀ e ∈ entries, ∀ t ∈ e.2.2, t.1 < 231 →
      t.2 = exactMultiPairLane (fun i j => sumFin F.dim (fun r => F.getEntry i r * F.getEntry j r))
        e.2.1 t.1 (g4PairsForTarget g4Buckets e.1) := by
  rw [checkG4Shard1Fast_eq] at hchk
  exact checkG4Shard1_sound W_M W_out maxDegB maxM maxDeg F mCols g4Buckets entries hbk hmB hMeq hchk

def checkG4Shard5Fast (W_M W_out dim maxM maxDeg : Nat) (mCols : BTree BandVec5)
    (g4Buckets : List (Nat × List G4MonEntry)) (entries : List G4CheckEntry) : Bool :=
  let rev := g4Buckets.reverse
  let fuel := 2 * g4Buckets.length
  isStrictG4Buckets g4Buckets &&
  entries.all fun (g4Key, mask, tgts) =>
    checkG4MultiPair5Safe W_M W_out dim maxM maxDeg mask mCols (g4PairsTwoPtrFuel fuel g4Key g4Buckets rev) tgts

theorem checkG4Shard5Fast_eq (W_M W_out dim maxM maxDeg : Nat) (mCols : BTree BandVec5)
    (g4Buckets : List (Nat × List G4MonEntry)) (entries : List G4CheckEntry) :
    checkG4Shard5Fast W_M W_out dim maxM maxDeg mCols g4Buckets entries =
    checkG4Shard5 W_M W_out dim maxM maxDeg mCols g4Buckets entries := by
  unfold checkG4Shard5Fast checkG4Shard5
  dsimp only
  congr 1
  congr 1
  funext ⟨g4Key, mask, tgts⟩
  dsimp only
  rw [g4PairsTwoPtrFuel_eq_aux (2 * g4Buckets.length) g4Key g4Buckets g4Buckets.reverse (by simp; omega)]

theorem checkG4Shard5Fast_sound (W_M W_out maxDegB maxM maxDeg : Nat) (F : ChunkedTriFactor)
    (mCols : BTree BandVec5) (g4Buckets : List (Nat × List G4MonEntry)) (entries : List G4CheckEntry)
    (hdim : F.dim ≤ 1280)
    (hbk : checkG4BucketsValid F.dim maxDegB g4Buckets = true)
    (hmB : ∀ b, b < F.dim → checkBandVec5ExactPacked W_M maxM (mCols.get b F.dim) = true)
    (hMeq : ∀ i j, i < F.dim → j < F.dim →
      (mCols.get j F.dim).getRow W_M i = sumFin F.dim (fun r => F.getEntry i r * F.getEntry j r))
    (hchk : checkG4Shard5Fast W_M W_out F.dim maxM maxDeg mCols g4Buckets entries = true) :
    ∀ e ∈ entries, ∀ t ∈ e.2.2, t.1 < 231 →
      t.2 = exactMultiPairLane (fun i j => sumFin F.dim (fun r => F.getEntry i r * F.getEntry j r))
        e.2.1 t.1 (g4PairsForTarget g4Buckets e.1) := by
  rw [checkG4Shard5Fast_eq] at hchk
  exact checkG4Shard5_sound W_M W_out maxDegB maxM maxDeg F mCols g4Buckets entries hdim hbk hmB hMeq hchk

/-! ## Fast Binomial-Dense `C2` Zonal Evaluator (Zero `insertTerm` / `2^k` Blowup!) -/

def evalDense1R (p : List Int) (x : ℝ) : ℝ :=
  match p with
  | [] => 0
  | c :: rest => (c : ℝ) + x * evalDense1R rest x

private theorem evalDense1R_append_zero (d : Nat) (p : List Int) (x : ℝ) :
    evalDense1R (List.replicate d 0 ++ p) x = x ^ d * evalDense1R p x := by
  induction d with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, evalDense1R, Int.cast_zero, zero_add, ih, pow_succ]
    ring

def addDense1 : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addDense1 p q

private theorem evalDense1R_addDense1 (p q : List Int) (x : ℝ) :
    evalDense1R (addDense1 p q) x = evalDense1R p x + evalDense1R q x := by
  induction p generalizing q with
  | nil => simp [addDense1, evalDense1R]
  | cons a p ih =>
    cases q with
    | nil => simp [addDense1, evalDense1R]
    | cons b q =>
      simp only [addDense1, evalDense1R, ih, Int.cast_add]; ring

private theorem evalDense1R_range_map (n : Nat) (f : Nat → Int) (x : ℝ) :
    evalDense1R ((List.range n).map f) x = ∑ k ∈ Finset.range n, (f k : ℝ) * x ^ k := by
  induction n generalizing f with
  | zero => simp [evalDense1R]
  | succ m ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, evalDense1R,
        Finset.sum_range_succ']
    have hcomp : (f ∘ Nat.succ) = fun k => f (k + 1) := rfl
    rw [hcomp, ih (fun k => f (k + 1)), Finset.mul_sum]
    simp only [pow_zero, mul_one, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ']; ring

def bin1Coeff (p q k : Nat) : Int :=
  (List.range (k + 1)).foldl (fun acc i =>
    let term : Int := (Nat.choose p (k - i) * Nat.choose q i : Nat)
    if i % 2 == 0 then acc + term else acc - term) 0

private theorem bin1Coeff_cast (p q k : Nat) :
    (bin1Coeff p q k : ℝ) =
      ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * (Nat.choose p (k - i) : ℝ) * (Nat.choose q i : ℝ) := by
  unfold bin1Coeff
  have hgen : ∀ (m : Nat) (acc : Int),
      (((List.range m).foldl (fun (a : Int) i =>
        let term : Int := (Nat.choose p (k - i) * Nat.choose q i : Nat)
        if i % 2 == 0 then a + term else a - term) acc : Int) : ℝ) =
      (acc : ℝ) + ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * (Nat.choose p (k - i) : ℝ) * (Nat.choose q i : ℝ) := by
    intro m; induction m with
    | zero => intro acc; simp
    | succ r ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Finset.sum_range_succ]
      have hprev := ih acc
      by_cases hev : r % 2 = 0
      · have hbt : (r % 2 == 0) = true := beq_iff_eq.mpr hev
        have hpow : (-1 : ℝ) ^ r = 1 := Even.neg_one_pow (Nat.even_iff.mpr hev)
        simp only [hbt, ite_true, Int.cast_add]
        rw [hprev, hpow]; push_cast; ring
      · have hbf : (r % 2 == 0) = false := beq_false_of_ne hev
        have hpow : (-1 : ℝ) ^ r = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
        simp only [hbf, Bool.false_eq_true, ite_false, Int.cast_sub]
        rw [hprev, hpow]; push_cast; ring
  simpa using hgen (k + 1) 0

def pow2pmCoeff (p q k : Nat) : Int :=
  bin1Coeff p q k * (2 : Int) ^ (p + q)

private theorem sum_pow2pmCoeff (p q : Nat) (c : Int) (x : ℝ) :
    evalDense1R ((List.range (p + q + 1)).map fun k => c * pow2pmCoeff p q k) x =
      (c : ℝ) * (2 + 2 * x) ^ p * (2 - 2 * x) ^ q := by
  rw [evalDense1R_range_map]
  have h1 : (∑ k ∈ Finset.range (p + q + 1), ((c * pow2pmCoeff p q k : Int) : ℝ) * x ^ k) =
      (c : ℝ) * (2 : ℝ) ^ (p + q) *
        ∑ k ∈ Finset.range (p + q + 1), (bin1Coeff p q k : ℝ) * x ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold pow2pmCoeff; push_cast; ring
  rw [h1]
  have hbin : (∑ k ∈ Finset.range (p + q + 1), (bin1Coeff p q k : ℝ) * x ^ k) =
      (1 + x) ^ p * (1 - x) ^ q := by
    have hp : (1 + x) ^ p = ∑ a ∈ Finset.range (p + 1), (Nat.choose p a : ℝ) * x ^ a := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun a _ => by rw [one_pow, mul_one, mul_comm]
    have hq : (1 - x) ^ q = ∑ b ∈ Finset.range (q + 1), (-1 : ℝ) ^ b * (Nat.choose q b : ℝ) * x ^ b := by
      have : (1 : ℝ) - x = (-x) + 1 := by ring
      rw [this, add_pow]
      refine Finset.sum_congr rfl fun b _ => by
        rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
    rw [hp, hq, Finset.sum_mul_sum]
    -- Extend product sum and match with diagonal sum over k = a + b
    have hdiag : (∑ k ∈ Finset.range (p + q + 1), (bin1Coeff p q k : ℝ) * x ^ k) =
        ∑ s ∈ (Finset.range (p + q + 1)).sigma (fun k => Finset.range (k + 1)),
          ((-1 : ℝ) ^ s.2 * (Nat.choose p (s.1 - s.2) : ℝ) * (Nat.choose q s.2 : ℝ)) * x ^ s.1 := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [bin1Coeff_cast, Finset.sum_mul]
    rw [hdiag]
    let S := (Finset.range (p + 1) ×ˢ Finset.range (q + 1)).image (fun ab : Nat × Nat => (⟨ab.1 + ab.2, ab.2⟩ : Σ _ : Nat, Nat))
    have hsub : S ⊆ (Finset.range (p + q + 1)).sigma (fun k => Finset.range (k + 1)) := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨⟨a, b⟩, hab, rfl⟩
      simp only [Finset.mem_product, Finset.mem_range] at hab
      simp only [Finset.mem_sigma, Finset.mem_range]; omega
    have hzero : ∀ s ∈ (Finset.range (p + q + 1)).sigma (fun k => Finset.range (k + 1)), s ∉ S →
        ((-1 : ℝ) ^ s.2 * (Nat.choose p (s.1 - s.2) : ℝ) * (Nat.choose q s.2 : ℝ)) * x ^ s.1 = 0 := by
      intro s hs hns
      simp only [Finset.mem_sigma, Finset.mem_range] at hs
      have hout : ¬ (s.1 - s.2 ≤ p ∧ s.2 ≤ q) := by
        intro hle
        apply hns
        exact Finset.mem_image.mpr ⟨(s.1 - s.2, s.2),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
          Sigma.ext (by dsimp; omega) (heq_of_eq rfl)⟩
      by_cases h1 : p < s.1 - s.2
      · rw [Nat.choose_eq_zero_of_lt h1]; simp
      · have h2 : q < s.2 := by omega
        rw [Nat.choose_eq_zero_of_lt h2]; simp
    rw [← Finset.sum_subset hsub hzero]
    rw [Finset.sum_image]
    · rw [← Finset.sum_product']
      refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
      simp only [Nat.add_sub_cancel, pow_add]; ring
    · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ heq
      have hfst : a1 + b1 = a2 + b2 := congrArg Sigma.fst heq
      have hsnd : b1 = b2 := by
        have := congrArg Sigma.snd heq
        simpa using this
      exact Prod.ext (by omega) hsnd
  have h2 : (c : ℝ) * (2 : ℝ) ^ (p + q) * ((1 + x) ^ p * (1 - x) ^ q) =
      (c : ℝ) * (2 + 2 * x) ^ p * (2 - 2 * x) ^ q := by
    rw [pow_add]
    have ha : (2 : ℝ) ^ p * (1 + x) ^ p = (2 + 2 * x) ^ p := by rw [← mul_pow]; ring_nf
    have hb : (2 : ℝ) ^ q * (1 - x) ^ q = (2 - 2 * x) ^ q := by rw [← mul_pow]; ring_nf
    calc (c : ℝ) * ((2 : ℝ) ^ p * (2 : ℝ) ^ q) * ((1 + x) ^ p * (1 - x) ^ q)
        = (c : ℝ) * ((2 : ℝ) ^ p * (1 + x) ^ p) * ((2 : ℝ) ^ q * (1 - x) ^ q) := by ring
      _ = (c : ℝ) * (2 + 2 * x) ^ p * (2 - 2 * x) ^ q := by rw [ha, hb]
  rw [hbin, h2]

def denseToSparse1 (p : List Int) : SparseIntPoly :=
  normalizePoly (embedPoly1To6 0 (p.zipIdx.map fun (c, k) => (k, c)))

private theorem evalPoly1R_zipIdx_shift (p : List Int) (base : Nat) (x : ℝ) :
    evalPoly1R ((p.zipIdx base).map fun (c, k) => (k, c)) x = x ^ base * evalDense1R p x := by
  induction p generalizing base with
  | nil => simp [evalPoly1R, evalDense1R]
  | cons c rest ih =>
    simp only [List.zipIdx_cons, List.map_cons, evalPoly1R, evalDense1R, ih (base + 1), pow_succ]
    ring

private theorem evalPoly6R_denseToSparse1 (p : List Int) (hlen : p.length ≤ 256) (x : Fin 6 → ℝ) :
    evalPoly6R (denseToSparse1 p) x = evalDense1R p (x 0) := by
  unfold denseToSparse1
  rw [evalPoly6R_normalizePoly, evalPoly6R_embedPoly1To6 0 (by decide) _ _ x]
  · simpa using evalPoly1R_zipIdx_shift p 0 (x 0)
  · intro t ht
    rcases List.mem_map.mp ht with ⟨⟨c, k⟩, hmem, rfl⟩
    have hlt := (List.mem_zipIdx hmem).2
    dsimp only; omega

def evalZonal1VarTermFast (l : ℕ × ℕ) (k1 k2 : ℕ) (mode : ℕ) (baseDeg : ℕ) (c : Int) (t : ZonalTerm) :
    List Int :=
  let (a, b) := if k2 ≤ k1 then (k1, k2) else (k2, k1)
  let e0 := t.e.getD 0 0; let e1 := t.e.getD 1 0; let e2 := t.e.getD 2 0; let e3 := t.e.getD 3 0
  let f0 := (l.1 - a - (e0 + e2)) / 2; let f1 := (l.2 + a - (e1 + e3)) / 2
  let f2 := (l.1 - b - (e0 + e1)) / 2; let f3 := (l.2 + b - (e2 + e3)) / 2
  if mode == 0 then
    if e0 == 0 && e1 == 0 && e2 == 0 && e3 == 0 && f1 == 0 && f0 == 0 then
      List.replicate baseDeg 0 ++ (List.range (f2 + f3 + 1)).map (fun k => c * pow2pmCoeff f2 f3 k)
    else []
  else if mode == 1 then
    if e1 == 0 && e2 == 0 && e3 == 0 && f1 == 0 && f3 == 0 then
      List.replicate (baseDeg + e0) 0 ++ [c * (4 : Int) ^ (e0 + f0 + f2)]
    else []
  else if mode == 2 then
    if k2 ≤ k1 then
      if e1 == 0 && e3 == 0 && f1 == 0 then
        let c0 := c * (4 : Int) ^ f0
        List.replicate baseDeg 0 ++ (List.range ((e0 + f2) + (e2 + f3) + 1)).map (fun k => c0 * pow2pmCoeff (e0 + f2) (e2 + f3) k)
      else []
    else
      if e2 == 0 && e3 == 0 && f3 == 0 then
        let c0 := c * (4 : Int) ^ f2
        List.replicate baseDeg 0 ++ (List.range ((e0 + f0) + (e1 + f1) + 1)).map (fun k => c0 * pow2pmCoeff (e0 + f0) (e1 + f1) k)
      else []
  else -- mode == 3
    if e1 == 0 && e2 == 0 then
      List.replicate baseDeg 0 ++ (List.range ((e0 + f0 + f2) + (e3 + f1 + f3) + 1)).map (fun k => c * pow2pmCoeff (e0 + f0 + f2) (e3 + f1 + f3) k)
    else []

theorem evalDense1R_evalZonal1VarTermFast (l : ℕ × ℕ) (k1 k2 mode baseDeg : ℕ) (c : Int) (t : ZonalTerm) (x : ℝ) :
    evalDense1R (evalZonal1VarTermFast l k1 k2 mode baseDeg c t) x =
    evalPoly1R (evalZonal1VarTerm l k1 k2 mode baseDeg c t) x := by
  unfold evalZonal1VarTermFast evalZonal1VarTerm
  dsimp only
  split_ifs
  all_goals
    simp only [evalDense1R, evalDense1R_append_zero, sum_pow2pmCoeff,
      evalPoly1R, evalPoly1R_applyPowLin1, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      Int.cast_neg, add_zero, mul_zero]
  all_goals ring

def c2TermStepFast (l : ℕ × ℕ) (k1 k2 mode bd : ℕ) (sc : Int)
    (a3 : Option (List Int)) (t : ZonalTerm) : Option (List Int) :=
  match a3, scaleZonalCoeffExact sc t with
  | some p, some c => some (addDense1 (evalZonal1VarTermFast l k1 k2 mode bd c t) p)
  | _, _ => none

def evalZonalC2ModeFast (cfg : ZonalCfg) (delta : Int) (l : ℕ × ℕ) (M : ℕ → ℕ → ℤ)
    (i1 i2 mode : ℕ) (mult : Int) (acc : Option (List Int)) : Option (List Int) :=
  (admTuples cfg.d2 l i1).foldl (fun a1 tup1 =>
    (admTuples cfg.d2 l i2).foldl (fun a2 tup2 =>
      let r1 := zonalRowIndex cfg.d2 l i1 tup1
      let r2 := zonalRowIndex cfg.d2 l i2 tup2
      let sc := mult * delta * M r1 r2
      let baseDeg := (if i1 == 2 then tup1.1 else 0) + (if i2 == 2 then tup2.1 else 0)
      let ts := zonalFile cfg.table l tup1.2 tup2.2
      ts.foldl (c2TermStepFast l tup1.2 tup2.2 mode baseDeg sc) a2) a1) acc

def zonalBlockC2PolyFast (cfg : ZonalCfg) (delta : Int) (l : ℕ × ℕ) (M : ℕ → ℕ → ℤ) : Option SparseIntPoly :=
  let p0 := if l.1 + l.2 == 0 then evalZonalC2ModeFast cfg delta l M 0 2 0 2 (some []) else some []
  let p1 := evalZonalC2ModeFast cfg delta l M 1 1 1 2 p0
  let p2 := evalZonalC2ModeFast cfg delta l M 1 2 2 4 p1
  let p3 := evalZonalC2ModeFast cfg delta l M 2 2 3 1 p2
  match p3 with
  | some raw =>
    if raw.length ≤ 256 then some (denseToSparse1 raw)
    else none
  | none => none

private theorem evalMode_c2Fast_sound {n : ℕ} (cfg : ZonalCfg) (delta : Int) (l : ℕ × ℕ) (B : ChunkedTriFactor)
    (i1 i2 mode : ℕ) (mult : Int) (J1 J2 : List (EuclideanSpace ℝ (Fin n))) (x : ℝ)
    (hi1 : J1.length = i1) (hi2 : J2.length = i2)
    (hmode :
      (mode = 0 ∧ ipsPts J1 J2 0 = 1 ∧ ipsPts J1 J2 1 = x ∧ ipsPts J1 J2 2 = 0 ∧ ipsPts J1 J2 3 = 0 ∧ ipsPts J1 J2 4 = 0 ∧ ipsPts J1 J2 5 = 0 ∧ l = (0, 0) ∧ i1 = 0 ∧ i2 = 2) ∨
      (mode = 1 ∧ ipsPts J1 J2 0 = 1 ∧ ipsPts J1 J2 1 = 1 ∧ ipsPts J1 J2 2 = x ∧ ipsPts J1 J2 3 = x ∧ ipsPts J1 J2 4 = x ∧ ipsPts J1 J2 5 = x ∧ i1 = 1 ∧ i2 = 1) ∨
      (mode = 2 ∧ ipsPts J1 J2 0 = 1 ∧ ipsPts J1 J2 1 = x ∧ ipsPts J1 J2 2 = 1 ∧ ipsPts J1 J2 3 = x ∧ ipsPts J1 J2 4 = 1 ∧ ipsPts J1 J2 5 = x ∧ i1 = 1 ∧ i2 = 2) ∨
      (mode = 3 ∧ ipsPts J1 J2 0 = x ∧ ipsPts J1 J2 1 = x ∧ ipsPts J1 J2 2 = 1 ∧ ipsPts J1 J2 3 = x ∧ ipsPts J1 J2 4 = x ∧ ipsPts J1 J2 5 = 1 ∧ i1 = 2 ∧ i2 = 2))
    (acc out : List Int)
    (hfold : evalZonalC2ModeFast cfg delta l (fun i j => sumFin B.dim (fun k => B.getEntry i k * B.getEntry j k))
      i1 i2 mode mult (some acc) = some out) :
    evalDense1R out x = evalDense1R acc x + (mult : ℝ) * (delta : ℝ) * zonalBlockPairVal cfg l B J1 J2 := by
  unfold evalZonalC2ModeFast at hfold
  let M : ℕ → ℕ → ℤ := fun i j => sumFin B.dim (fun k => B.getEntry i k * B.getEntry j k)
  have hnone_t : ∀ (sc : Int) (k1 k2 bd : ℕ) (ts : List ZonalTerm),
      ts.foldl (c2TermStepFast l k1 k2 mode bd sc) none = none := fun sc k1 k2 bd ts => by
    induction ts with | nil => rfl | cons _ _ ih => simp only [List.foldl_cons, c2TermStepFast, ih]
  have hts_fold : ∀ (tup1 tup2 : ℕ × ℕ) (ts : List ZonalTerm) (p0 p1 : List Int),
      (mode = 0 → tup1.2 = 0 ∧ tup2.2 = 0) →
      ts.foldl (c2TermStepFast l tup1.2 tup2.2 mode ((if i1 == 2 then tup1.1 else 0) + (if i2 == 2 then tup2.1 else 0))
        (mult * delta * M (zonalRowIndex cfg.d2 l i1 tup1) (zonalRowIndex cfg.d2 l i2 tup2))) (some p0) = some p1 →
      evalDense1R p1 x = evalDense1R p0 x + ((mult * delta * M (zonalRowIndex cfg.d2 l i1 tup1) (zonalRowIndex cfg.d2 l i2 tup2) : ℤ) : ℝ) *
        x ^ ((if i1 == 2 then tup1.1 else 0) + (if i2 == 2 then tup2.1 else 0)) *
        (ts.map fun t =>
          let (a, b, u0, u1, s0, s1, s2, s3) :=
            if tup2.2 ≤ tup1.2 then
              (tup1.2, tup2.2, ipsPts J1 J2 0, ipsPts J1 J2 1,
               ipsPts J1 J2 2 + ipsPts J1 J2 3 + ipsPts J1 J2 4 + ipsPts J1 J2 5,
               ipsPts J1 J2 2 + ipsPts J1 J2 3 - ipsPts J1 J2 4 - ipsPts J1 J2 5,
               ipsPts J1 J2 2 - ipsPts J1 J2 3 + ipsPts J1 J2 4 - ipsPts J1 J2 5,
               ipsPts J1 J2 2 - ipsPts J1 J2 3 - ipsPts J1 J2 4 + ipsPts J1 J2 5)
            else
              (tup2.2, tup1.2, ipsPts J1 J2 1, ipsPts J1 J2 0,
               ipsPts J1 J2 2 + ipsPts J1 J2 3 + ipsPts J1 J2 4 + ipsPts J1 J2 5,
               ipsPts J1 J2 2 - ipsPts J1 J2 3 + ipsPts J1 J2 4 - ipsPts J1 J2 5,
               ipsPts J1 J2 2 + ipsPts J1 J2 3 - ipsPts J1 J2 4 - ipsPts J1 J2 5,
               ipsPts J1 J2 2 - ipsPts J1 J2 3 - ipsPts J1 J2 4 + ipsPts J1 J2 5)
          let e0 := t.e.getD 0 0; let e1 := t.e.getD 1 0; let e2 := t.e.getD 2 0; let e3 := t.e.getD 3 0
          let f0 := (l.1 - a - (e0 + e2)) / 2; let f1 := (l.2 + a - (e1 + e3)) / 2
          let f2 := (l.1 - b - (e0 + e1)) / 2; let f3 := (l.2 + b - (e2 + e3)) / 2
          ((t.num : ℝ) / (t.den : ℝ)) *
            (∏ r : Fin 4, (![s0, s1, s2, s3] : Fin 4 → ℝ) r ^ (t.e.getD r.val 0)) *
            ((2 * (1 + u0)) ^ f0 * (2 * (1 - u0)) ^ f1 * (2 * (1 + u1)) ^ f2 * (2 * (1 - u1)) ^ f3)).sum := by
    intro tup1 tup2 ts; induction ts with
    | nil =>
      intro p0 p1 _ hf
      simp only [List.foldl_nil, Option.some.injEq] at hf; subst hf
      simp only [List.map_nil, List.sum_nil, mul_zero, add_zero]
    | cons t rest ih =>
      intro p0 p1 hk0 hf
      simp only [List.foldl_cons] at hf
      conv_lhs at hf => arg 2; unfold c2TermStepFast
      cases hc : scaleZonalCoeffExact (mult * delta * M (zonalRowIndex cfg.d2 l i1 tup1) (zonalRowIndex cfg.d2 l i2 tup2)) t with
      | none => rw [hc] at hf; dsimp only at hf; rw [hnone_t] at hf; cases hf
      | some c =>
        rw [hc] at hf; dsimp only at hf
        have hm' : (mode = 0 ∧ ipsPts J1 J2 0 = 1 ∧ ipsPts J1 J2 1 = x ∧ ipsPts J1 J2 2 = 0 ∧ ipsPts J1 J2 3 = 0 ∧ ipsPts J1 J2 4 = 0 ∧ ipsPts J1 J2 5 = 0 ∧ tup1.2 = 0 ∧ tup2.2 = 0 ∧ l = (0, 0)) ∨
                   (mode = 1 ∧ ipsPts J1 J2 0 = 1 ∧ ipsPts J1 J2 1 = 1 ∧ ipsPts J1 J2 2 = x ∧ ipsPts J1 J2 3 = x ∧ ipsPts J1 J2 4 = x ∧ ipsPts J1 J2 5 = x) ∨
                   (mode = 2 ∧ ipsPts J1 J2 0 = 1 ∧ ipsPts J1 J2 1 = x ∧ ipsPts J1 J2 2 = 1 ∧ ipsPts J1 J2 3 = x ∧ ipsPts J1 J2 4 = 1 ∧ ipsPts J1 J2 5 = x) ∨
                   (mode = 3 ∧ ipsPts J1 J2 0 = x ∧ ipsPts J1 J2 1 = x ∧ ipsPts J1 J2 2 = 1 ∧ ipsPts J1 J2 3 = x ∧ ipsPts J1 J2 4 = x ∧ ipsPts J1 J2 5 = 1) := by
          rcases hmode with ⟨hm0, h0, h1, h2, h3, h4, h5, hl, _, _⟩ | ⟨hm1, h0, h1, h2, h3, h4, h5, _, _⟩ |
                            ⟨hm2, h0, h1, h2, h3, h4, h5, _, _⟩ | ⟨hm3, h0, h1, h2, h3, h4, h5, _, _⟩
          · exact Or.inl ⟨hm0, h0, h1, h2, h3, h4, h5, (hk0 hm0).1, (hk0 hm0).2, hl⟩
          · exact Or.inr (Or.inl ⟨hm1, h0, h1, h2, h3, h4, h5⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨hm2, h0, h1, h2, h3, h4, h5⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hm3, h0, h1, h2, h3, h4, h5⟩))
        have hstep := evalZonal1VarTerm_sound l tup1.2 tup2.2 mode
          ((if i1 == 2 then tup1.1 else 0) + (if i2 == 2 then tup2.1 else 0)) _ c t hc x (ipsPts J1 J2) hm'
        have hfast := evalDense1R_evalZonal1VarTermFast l tup1.2 tup2.2 mode
          ((if i1 == 2 then tup1.1 else 0) + (if i2 == 2 then tup2.1 else 0)) c t x
        have hrec := ih _ p1 hk0 hf
        by_cases hle : tup2.2 ≤ tup1.2 <;> simp only [hle, ite_true, ite_false] at hstep
        all_goals
          rw [hrec, evalDense1R_addDense1, hfast, hstep, List.map_cons, List.sum_cons, add_comm _ (evalDense1R p0 x), add_assoc]
          conv_rhs => arg 2; rw [mul_add]
          simp only [hle, ite_true, ite_false]
  have hinner : ∀ (tup1 : ℕ × ℕ) (l2 : List (ℕ × ℕ)) (p0 p1 : List Int),
      (i1 ≠ 2 → tup1.1 = 0) →
      (i2 ≠ 2 → ∀ t2 ∈ l2, t2.1 = 0) →
      (mode = 0 → tup1.2 = 0 ∧ ∀ t2 ∈ l2, t2.2 = 0) →
      l2.foldl (fun a2 tup2 =>
        let r1 := zonalRowIndex cfg.d2 l i1 tup1
        let r2 := zonalRowIndex cfg.d2 l i2 tup2
        let sc := mult * delta * M r1 r2
        let baseDeg := (if i1 == 2 then tup1.1 else 0) + (if i2 == 2 then tup2.1 else 0)
        (zonalFile cfg.table l tup1.2 tup2.2).foldl (c2TermStepFast l tup1.2 tup2.2 mode baseDeg sc) a2) (some p0) = some p1 →
      evalDense1R p1 x = evalDense1R p0 x + (mult : ℝ) * (delta : ℝ) *
        (l2.map fun tup2 => ((M (zonalRowIndex cfg.d2 l i1 tup1) (zonalRowIndex cfg.d2 l i2 tup2) : ℤ) : ℝ) *
          zhat cfg l J1 J2 tup1 tup2).sum := by
    intro tup1 l2; induction l2 with
    | nil => intro p0 p1 _ _ _ hf; simp at hf; subst hf; simp
    | cons tup2 rest ih =>
      intro p0 p1 ht1 ht2 hk0 hf
      simp only [List.foldl_cons] at hf
      cases hmid : (zonalFile cfg.table l tup1.2 tup2.2).foldl
          (c2TermStepFast l tup1.2 tup2.2 mode ((if i1 == 2 then tup1.1 else 0) + (if i2 == 2 then tup2.1 else 0))
            (mult * delta * M (zonalRowIndex cfg.d2 l i1 tup1) (zonalRowIndex cfg.d2 l i2 tup2))) (some p0) with
      | none =>
        rw [hmid] at hf
        have hnn : ∀ xs : List (ℕ × ℕ), xs.foldl (fun a2 tup2 =>
            (zonalFile cfg.table l tup1.2 tup2.2).foldl
              (c2TermStepFast l tup1.2 tup2.2 mode ((if i1 == 2 then tup1.1 else 0) + (if i2 == 2 then tup2.1 else 0))
                (mult * delta * M (zonalRowIndex cfg.d2 l i1 tup1) (zonalRowIndex cfg.d2 l i2 tup2))) a2) none = none := fun xs => by
          induction xs with | nil => rfl | cons y ys ihy => simp only [List.foldl_cons, hnone_t, ihy]
        rw [hnn] at hf; cases hf
      | some pm =>
        rw [hmid] at hf
        have ht := hts_fold tup1 tup2 (zonalFile cfg.table l tup1.2 tup2.2) p0 pm
          (fun h0 => ⟨(hk0 h0).1, (hk0 h0).2 tup2 (List.Mem.head rest)⟩) hmid
        have hrec := ih pm p1 ht1 (fun hi2 t2 hmem => ht2 hi2 t2 (List.Mem.tail _ hmem))
          (fun h0 => ⟨(hk0 h0).1, fun t2 ht2 => (hk0 h0).2 t2 (List.Mem.tail _ ht2)⟩) hf
        have hpow : x ^ ((if i1 == 2 then tup1.1 else 0) + (if i2 == 2 then tup2.1 else 0)) =
            (ipsPts J1 J2 0) ^ tup1.1 * (ipsPts J1 J2 1) ^ tup2.1 := by
          rcases hmode with ⟨_, h0, h1, _, _, _, _, _, rfl, rfl⟩ | ⟨_, h0, h1, _, _, _, _, rfl, rfl⟩ |
                            ⟨_, h0, h1, _, _, _, _, rfl, rfl⟩ | ⟨_, h0, h1, _, _, _, _, rfl, rfl⟩
          · have h10 := ht1 (by decide); simp [h0, h1, h10]
          · have h10 := ht1 (by decide); have h20 := ht2 (by decide) tup2 (List.Mem.head rest); simp [h0, h1, h10, h20]
          · have h10 := ht1 (by decide); simp [h0, h1, h10]
          · simp [h0, h1, pow_add]
        have hz_eq : ((mult * delta * M (zonalRowIndex cfg.d2 l i1 tup1) (zonalRowIndex cfg.d2 l i2 tup2) : ℤ) : ℝ) *
            x ^ ((if i1 == 2 then tup1.1 else 0) + (if i2 == 2 then tup2.1 else 0)) *
            evalZonal cfg l tup1.2 tup2.2 (ipsPts J1 J2) =
            (mult : ℝ) * (delta : ℝ) * (((M (zonalRowIndex cfg.d2 l i1 tup1) (zonalRowIndex cfg.d2 l i2 tup2) : ℤ) : ℝ) *
              zhat cfg l J1 J2 tup1 tup2) := by
          unfold zhat; rw [hpow]; push_cast; ring
        have hts_ez : evalDense1R pm x = evalDense1R p0 x +
            ((mult * delta * M (zonalRowIndex cfg.d2 l i1 tup1) (zonalRowIndex cfg.d2 l i2 tup2) : ℤ) : ℝ) *
            x ^ ((if i1 == 2 then tup1.1 else 0) + (if i2 == 2 then tup2.1 else 0)) *
            evalZonal cfg l tup1.2 tup2.2 (ipsPts J1 J2) := by
          rw [ht]; unfold evalZonal
          by_cases hle : tup2.2 ≤ tup1.2
          · simp only [hle, ite_true]
          · have hzf_sym : zonalFile cfg.table l tup1.2 tup2.2 = zonalFile cfg.table l tup2.2 tup1.2 := by
              unfold zonalFile
              have hle2 : tup1.2 ≤ tup2.2 := by omega
              simp only [hle, hle2, ite_true, ite_false]
            simp only [hle, ite_false, hzf_sym]
        rw [hrec, hts_ez, hz_eq]
        simp only [List.map_cons, List.sum_cons, mul_add]; ring
  have houter : ∀ (l1 : List (ℕ × ℕ)) (p0 p1 : List Int),
      (i1 ≠ 2 → ∀ t1 ∈ l1, t1.1 = 0) →
      (i2 ≠ 2 → ∀ t2 ∈ admTuples cfg.d2 l i2, t2.1 = 0) →
      (mode = 0 → (∀ t1 ∈ l1, t1.2 = 0) ∧ ∀ t2 ∈ admTuples cfg.d2 l i2, t2.2 = 0) →
      l1.foldl (fun a1 tup1 =>
        (admTuples cfg.d2 l i2).foldl (fun a2 tup2 =>
          let r1 := zonalRowIndex cfg.d2 l i1 tup1
          let r2 := zonalRowIndex cfg.d2 l i2 tup2
          let sc := mult * delta * M r1 r2
          let baseDeg := (if i1 == 2 then tup1.1 else 0) + (if i2 == 2 then tup2.1 else 0)
          (zonalFile cfg.table l tup1.2 tup2.2).foldl (c2TermStepFast l tup1.2 tup2.2 mode baseDeg sc) a2) a1) (some p0) = some p1 →
      evalDense1R p1 x = evalDense1R p0 x + (mult : ℝ) * (delta : ℝ) *
        (l1.map fun tup1 => ((admTuples cfg.d2 l i2).map fun tup2 =>
          ((M (zonalRowIndex cfg.d2 l i1 tup1) (zonalRowIndex cfg.d2 l i2 tup2) : ℤ) : ℝ) *
            zhat cfg l J1 J2 tup1 tup2).sum).sum := by
    intro l1; induction l1 with
    | nil => intro p0 p1 _ _ _ hf; simp at hf; subst hf; simp
    | cons tup1 rest ih =>
      intro p0 p1 ht1 ht2 hk0 hf
      simp only [List.foldl_cons] at hf
      cases hmid : (admTuples cfg.d2 l i2).foldl (fun a2 tup2 =>
          let r1 := zonalRowIndex cfg.d2 l i1 tup1
          let r2 := zonalRowIndex cfg.d2 l i2 tup2
          let sc := mult * delta * M r1 r2
          let baseDeg := (if i1 == 2 then tup1.1 else 0) + (if i2 == 2 then tup2.1 else 0)
          (zonalFile cfg.table l tup1.2 tup2.2).foldl (c2TermStepFast l tup1.2 tup2.2 mode baseDeg sc) a2) (some p0) with
      | none =>
        rw [hmid] at hf
        have hnn_in : ∀ t1 (xs : List (ℕ × ℕ)), xs.foldl (fun a2 tup2 =>
            (zonalFile cfg.table l t1.2 tup2.2).foldl
              (c2TermStepFast l t1.2 tup2.2 mode ((if i1 == 2 then t1.1 else 0) + (if i2 == 2 then tup2.1 else 0))
                (mult * delta * M (zonalRowIndex cfg.d2 l i1 t1) (zonalRowIndex cfg.d2 l i2 tup2))) a2) none = none := fun t1 xs => by
          induction xs with | nil => rfl | cons y ys ihy => simp only [List.foldl_cons, hnone_t, ihy]
        have hnn_out : ∀ xs : List (ℕ × ℕ), xs.foldl (fun a1 t1 =>
            (admTuples cfg.d2 l i2).foldl (fun a2 tup2 =>
              (zonalFile cfg.table l t1.2 tup2.2).foldl
                (c2TermStepFast l t1.2 tup2.2 mode ((if i1 == 2 then t1.1 else 0) + (if i2 == 2 then tup2.1 else 0))
                  (mult * delta * M (zonalRowIndex cfg.d2 l i1 t1) (zonalRowIndex cfg.d2 l i2 tup2))) a2) a1) none = none := fun xs => by
          induction xs with | nil => rfl | cons y ys ihy => simp only [List.foldl_cons, hnn_in, ihy]
        rw [hnn_out] at hf; cases hf
      | some pm =>
        rw [hmid] at hf
        have hin := hinner tup1 (admTuples cfg.d2 l i2) p0 pm
          (fun hi1 => ht1 hi1 tup1 (List.Mem.head rest)) ht2
          (fun h0 => ⟨(hk0 h0).1 tup1 (List.Mem.head rest), (hk0 h0).2⟩) hmid
        have hrec := ih pm p1 (fun hi1 t1 hmem => ht1 hi1 t1 (List.Mem.tail _ hmem)) ht2
          (fun h0 => ⟨fun t1 ht1 => (hk0 h0).1 t1 (List.Mem.tail _ ht1), (hk0 h0).2⟩) hf
        rw [hrec, hin]; simp only [List.map_cons, List.sum_cons, mul_add]; ring
  have hadm0 : ∀ i, i ≠ 2 → ∀ t ∈ admTuples cfg.d2 l i, t.1 = 0 := fun i hi t ht => by
    unfold admTuples at ht
    simp only [beq_false_of_ne hi, Bool.false_eq_true, ite_false] at ht
    split at ht
    · simp at ht; rw [ht]
    · simp at ht
  have hk0_ok : mode = 0 → (∀ t1 ∈ admTuples cfg.d2 l i1, t1.2 = 0) ∧ ∀ t2 ∈ admTuples cfg.d2 l i2, t2.2 = 0 := by
    intro hm0
    rcases hmode with ⟨_, _, _, _, _, _, _, hl, hi1', hi2'⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · subst hl; subst hi1'; subst hi2'
      refine ⟨fun t1 ht1 => ?_, fun t2 ht2 => ?_⟩
      · simp [admTuples] at ht1; rw [ht1]
      · simp only [admTuples, beq_self_eq_true, ite_true, List.mem_flatMap, List.mem_map, weven,
          Nat.sub_self, List.mem_filter, List.mem_range] at ht2
        rcases ht2 with ⟨_, _, k, ⟨hk, _⟩, rfl⟩; omega
    · omega
    · omega
    · omega
  unfold zonalBlockPairVal
  rw [hi1, hi2]
  exact houter (admTuples cfg.d2 l i1) acc out (hadm0 i1) (hadm0 i2) hk0_ok hfold

theorem zonalBlockC2PolyFast_sound {n : ℕ} (cfg : ZonalCfg) (hcfg : checkZonalCfgValid cfg = true)
    (delta : Int) (l : ℕ × ℕ) (B : ChunkedTriFactor)
    (u v : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v)
    (x : Fin 6 → ℝ) (hx0 : x 0 = inner ℝ u v) (p : SparseIntPoly)
    (h : zonalBlockC2PolyFast cfg delta l (fun i j => sumFin B.dim (fun k => B.getEntry i k * B.getEntry j k)) = some p) :
    (delta : ℝ) * zonalBlockFiber cfg l B {u, v} = evalPoly6R p x := by
  let M : ℕ → ℕ → ℤ := fun i j => sumFin B.dim (fun k => B.getEntry i k * B.getEntry j k)
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hvu : inner ℝ v u = x 0 := by rw [real_inner_comm, hx0]
  rw [zonalBlockFiber_card2 hcfg l B u v huv, zonalBlockPairVal_single_pair_symm hcfg l B u v hu hv]
  unfold zonalBlockC2PolyFast at h
  dsimp only at h
  have hnone_em : ∀ i1 i2 mode mult, evalZonalC2ModeFast cfg delta l M i1 i2 mode mult none = none := by
    intro i1 i2 mode mult
    unfold evalZonalC2ModeFast
    have hnone_t : ∀ (sc : Int) (k1 k2 bd : ℕ) (ts : List ZonalTerm),
        ts.foldl (c2TermStepFast l k1 k2 mode bd sc) none = none := fun sc k1 k2 bd ts => by
      induction ts with | nil => rfl | cons _ _ ih => simp only [List.foldl_cons, c2TermStepFast, ih]
    have hnn_in : ∀ t1 (xs : List (ℕ × ℕ)), xs.foldl (fun a2 tup2 =>
        (zonalFile cfg.table l t1.2 tup2.2).foldl
          (c2TermStepFast l t1.2 tup2.2 mode ((if i1 == 2 then t1.1 else 0) + (if i2 == 2 then tup2.1 else 0))
            (mult * delta * M (zonalRowIndex cfg.d2 l i1 t1) (zonalRowIndex cfg.d2 l i2 tup2))) a2) none = none := fun t1 xs => by
      induction xs with | nil => rfl | cons y ys ihy => simp only [List.foldl_cons, hnone_t, ihy]
    have hnn_out : ∀ xs : List (ℕ × ℕ), xs.foldl (fun a1 t1 =>
        (admTuples cfg.d2 l i2).foldl (fun a2 tup2 =>
          (zonalFile cfg.table l t1.2 tup2.2).foldl
            (c2TermStepFast l t1.2 tup2.2 mode ((if i1 == 2 then t1.1 else 0) + (if i2 == 2 then tup2.1 else 0))
              (mult * delta * M (zonalRowIndex cfg.d2 l i1 t1) (zonalRowIndex cfg.d2 l i2 tup2))) a2) a1) none = none := fun xs => by
      induction xs with | nil => rfl | cons y ys ihy => simp only [List.foldl_cons, hnn_in, ihy]
    exact hnn_out (admTuples cfg.d2 l i1)
  cases hp0 : (if (l.1 + l.2 == 0) = true then evalZonalC2ModeFast cfg delta l M 0 2 0 2 (some []) else some []) with
  | none => rw [hp0, hnone_em, hnone_em, hnone_em] at h; cases h
  | some r0 =>
    cases hp1 : evalZonalC2ModeFast cfg delta l M 1 1 1 2 (some r0) with
    | none => rw [hp0, hp1, hnone_em, hnone_em] at h; cases h
    | some r1 =>
      cases hp2 : evalZonalC2ModeFast cfg delta l M 1 2 2 4 (some r1) with
      | none => rw [hp0, hp1, hp2, hnone_em] at h; cases h
      | some r2 =>
        cases hp3 : evalZonalC2ModeFast cfg delta l M 2 2 3 1 (some r2) with
        | none => rw [hp0, hp1, hp2, hp3] at h; cases h
        | some r3 =>
          rw [hp0, hp1, hp2, hp3] at h
          by_cases hdeg : r3.length ≤ 256
          · simp only [hdeg, ite_true, Option.some.injEq] at h; subst h
            rw [evalPoly6R_denseToSparse1 r3 hdeg x]
            have hE0 : evalDense1R r0 (x 0) = 2 * (delta : ℝ) * zonalBlockPairVal cfg l B [] [u, v] := by
              by_cases h00 : l.1 + l.2 = 0
              · have hl00 : l = (0, 0) := by cases l; simp at h00 ⊢; omega
                have h00b : (l.1 + l.2 == 0) = true := beq_iff_eq.mpr h00
                simp only [h00b, ite_true] at hp0
                have hs0 := evalMode_c2Fast_sound cfg delta l B 0 2 0 2 [] [u, v] (x 0) rfl rfl
                  (Or.inl ⟨rfl, by simp [ipsPts], by simp [ipsPts, eltPt, hx0], by simp [ipsPts],
                    by simp [ipsPts], by simp [ipsPts], by simp [ipsPts], hl00, rfl, rfl⟩) [] r0 hp0
                simpa [evalDense1R] using hs0
              · have h00b : (l.1 + l.2 == 0) = false := beq_false_of_ne h00
                simp only [h00b, Bool.false_eq_true, ite_false] at hp0; cases hp0
                unfold zonalBlockPairVal; simp [admTuples, h00b, evalDense1R]
            have hE1 := evalMode_c2Fast_sound cfg delta l B 1 1 1 2 [u] [v] (x 0) rfl rfl
              (Or.inr (Or.inl ⟨rfl, by simp [ipsPts, eltPt, hu], by simp [ipsPts, eltPt, hv],
                by simp [ipsPts, eltPt, hx0], by simp [ipsPts, eltPt, hx0],
                by simp [ipsPts, eltPt, hx0], by simp [ipsPts, eltPt, hx0], rfl, rfl⟩)) r0 r1 hp1
            have hE2 := evalMode_c2Fast_sound cfg delta l B 1 2 2 4 [u] [u, v] (x 0) rfl rfl
              (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [ipsPts, eltPt, hu], by simp [ipsPts, eltPt, hx0],
                by simp [ipsPts, eltPt, hu], by simp [ipsPts, eltPt, hx0],
                by simp [ipsPts, eltPt, hu], by simp [ipsPts, eltPt, hx0], rfl, rfl⟩))) r1 r2 hp2
            have hE3 := evalMode_c2Fast_sound cfg delta l B 2 2 3 1 [u, v] [u, v] (x 0) rfl rfl
              (Or.inr (Or.inr (Or.inr ⟨rfl, by simp [ipsPts, eltPt, hx0], by simp [ipsPts, eltPt, hx0],
                by simp [ipsPts, eltPt, hu], by simp [ipsPts, eltPt, hx0],
                by simp [ipsPts, eltPt, hvu], by simp [ipsPts, eltPt, hv], rfl, rfl⟩))) r2 r3 hp3
            rw [hE3, hE2, hE1, hE0]; push_cast; ring
          · simp only [hdeg, ite_false] at h; cases h

end ProofrunSdpV2
end
