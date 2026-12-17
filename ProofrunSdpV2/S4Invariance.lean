module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors

  ProofrunSdpV2.S4Invariance
  ==========================
  Complete `MvPolynomial.funext`-backed `S_4` invariance, orbit-collapse `ℓ₁` bound,
  `checkBlockS4Equiv_sound`, bucket-to-basis equality (`checkG4BucketsMatchBasis_sound`),
  and witness-permutation `S_4` prefactor convolution (`checkS4PrefConv_sound`),
  sealing **B7**, **B8**, **B9**, and **B10** with ZERO hardcoded mirror tables!

  Pure kernel-checked proofs over standard Lean 4 foundations only.
-/

public import Mathlib.Algebra.MvPolynomial.Funext
public import ProofrunSdpV2.RealLasserre
public import ProofrunSdpV2.SparseKernel5

@[expose] public section

namespace ProofrunSdpV2

/-! ## 1. `S_4` Vector Action & Permutation Homomorphism on `evalMon6R` / `evalPoly6R` -/

/-- Edge permutation induced by vertex permutation `p ∈ S_4` on `Fin 6`. -/
def edgePermOfVert (p : Nat × Nat × Nat × Nat) (r : Fin 6) : Fin 6 :=
  let (u, v) :=
    match r.val with
    | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3)
    | 3 => (1, 2) | 4 => (1, 3) | _ => (2, 3)
  let e := edgeIndex (applyVertPerm p u) (applyVertPerm p v)
  if h : e < 6 then ⟨e, h⟩ else 0

/-- Apply vertex permutation `p ∈ S_4` to a real 6-vector `x : Fin 6 → ℝ` (dual to `permMonByVert`). -/
def permVec6 (p : Nat × Nat × Nat × Nat) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun r => x (edgePermOfVert p r)

def invertVertPerm (p : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  let inv (v : Nat) : Nat :=
    if p.1 == v then 0 else if p.2.1 == v then 1 else if p.2.2.1 == v then 2 else 3
  (inv 0, inv 1, inv 2, inv 3)

def compVertPerm (p q : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  (applyVertPerm p q.1, applyVertPerm p q.2.1, applyVertPerm p q.2.2.1, applyVertPerm p q.2.2.2)

private theorem monExp_packMon6 (e0 e1 e2 e3 e4 e5 : Nat)
    (h0 : e0 < 256) (h1 : e1 < 256) (h2 : e2 < 256) (h3 : e3 < 256) (h4 : e4 < 256) (h5 : e5 < 256) :
    monExp (packMon6 e0 e1 e2 e3 e4 e5) 0 = e0 ∧
    monExp (packMon6 e0 e1 e2 e3 e4 e5) 1 = e1 ∧
    monExp (packMon6 e0 e1 e2 e3 e4 e5) 2 = e2 ∧
    monExp (packMon6 e0 e1 e2 e3 e4 e5) 3 = e3 ∧
    monExp (packMon6 e0 e1 e2 e3 e4 e5) 4 = e4 ∧
    monExp (packMon6 e0 e1 e2 e3 e4 e5) 5 = e5 := by
  unfold monExp packMon6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] <;> omega

theorem monExp_lt_256 (k r : Nat) : monExp k r < 256 :=
  Nat.mod_lt _ (by decide)

theorem isValidMonKey6_packMon6 (e0 e1 e2 e3 e4 e5 : Nat)
    (h0 : e0 < 256) (h1 : e1 < 256) (h2 : e2 < 256) (h3 : e3 < 256) (h4 : e4 < 256) (h5 : e5 < 256) :
    isValidMonKey6 (packMon6 e0 e1 e2 e3 e4 e5) = true := by
  unfold isValidMonKey6 packMon6
  simp only [beq_iff_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  norm_num
  omega

theorem isValidMonKey6_permMonByVert (p : Nat × Nat × Nat × Nat) (k : MonKey6) :
    isValidMonKey6 (permMonByVert p k) = true := by
  unfold permMonByVert
  exact isValidMonKey6_packMon6 _ _ _ _ _ _ (monExp_lt_256 _ _) (monExp_lt_256 _ _)
    (monExp_lt_256 _ _) (monExp_lt_256 _ _) (monExp_lt_256 _ _) (monExp_lt_256 _ _)

private theorem edgePerm_inv_all :
    allS4VertPerms.all (fun p =>
      let q := invertVertPerm p
      (List.finRange 6).all fun r => decide (edgePermOfVert p (edgePermOfVert q r) = r) &&
                                     decide (edgePermOfVert q (edgePermOfVert p r) = r)) = true := by
  decide

private theorem edgePerm_comp_all :
    allS4VertPerms.all (fun p =>
      allS4VertPerms.all (fun q =>
        (List.finRange 6).all fun r =>
          decide (edgePermOfVert (compVertPerm p q) r = edgePermOfVert p (edgePermOfVert q r)))) = true := by
  decide

private theorem edgePerm_mem_s4_inv :
    allS4VertPerms.all (fun p => decide (invertVertPerm p ∈ allS4VertPerms)) = true := by decide

private theorem edgePerm_mem_s4_comp :
    allS4VertPerms.all (fun p => allS4VertPerms.all fun q => decide (compVertPerm p q ∈ allS4VertPerms)) = true := by decide

theorem monExp_permMonByVert (p : Nat × Nat × Nat × Nat) (k : MonKey6) (r : Fin 6) :
    monExp (permMonByVert p k) r.val = monExp k (edgePermOfVert p r).val := by
  unfold permMonByVert
  let e0 := monExp k (edgeIndex (applyVertPerm p 0) (applyVertPerm p 1))
  let e1 := monExp k (edgeIndex (applyVertPerm p 0) (applyVertPerm p 2))
  let e2 := monExp k (edgeIndex (applyVertPerm p 0) (applyVertPerm p 3))
  let e3 := monExp k (edgeIndex (applyVertPerm p 1) (applyVertPerm p 2))
  let e4 := monExp k (edgeIndex (applyVertPerm p 1) (applyVertPerm p 3))
  let e5 := monExp k (edgeIndex (applyVertPerm p 2) (applyVertPerm p 3))
  have hm := monExp_packMon6 e0 e1 e2 e3 e4 e5
    (monExp_lt_256 k _) (monExp_lt_256 k _) (monExp_lt_256 k _)
    (monExp_lt_256 k _) (monExp_lt_256 k _) (monExp_lt_256 k _)
  have hedge_lt : ∀ u v, edgeIndex u v < 6 := fun u v => by
    unfold edgeIndex; dsimp only
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> omega
  fin_cases r
  · dsimp only; rw [hm.1]; simp only [edgePermOfVert, hedge_lt, ↓reduceDIte, e0]
  · dsimp only; rw [hm.2.1]; simp only [edgePermOfVert, hedge_lt, ↓reduceDIte, e1]
  · dsimp only; rw [hm.2.2.1]; simp only [edgePermOfVert, hedge_lt, ↓reduceDIte, e2]
  · dsimp only; rw [hm.2.2.2.1]; simp only [edgePermOfVert, hedge_lt, ↓reduceDIte, e3]
  · dsimp only; rw [hm.2.2.2.2.1]; simp only [edgePermOfVert, hedge_lt, ↓reduceDIte, e4]
  · dsimp only; rw [hm.2.2.2.2.2]; simp only [edgePermOfVert, hedge_lt, ↓reduceDIte, e5]

/-- Key algebraic identity: `evalMon6R x (permMonByVert p k) = evalMon6R (permVec6 (invertVertPerm p) x) k`! -/
theorem evalMon6R_permMonByVert (p : Nat × Nat × Nat × Nat) (hp : p ∈ allS4VertPerms)
    (x : Fin 6 → ℝ) (k : MonKey6) :
    evalMon6R x (permMonByVert p k) = evalMon6R (permVec6 (invertVertPerm p) x) k := by
  have heval_prod : ∀ (y : Fin 6 → ℝ) (m : MonKey6),
      evalMon6R y m = ∏ r : Fin 6, (y r) ^ (monExp m r.val) := fun y m => by
    unfold evalMon6R; simp only [Fin.prod_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
      show (5 : Fin 6).val = 5 from rfl]
  rw [heval_prod, heval_prod]
  have hinv := List.all_eq_true.mp edgePerm_inv_all p hp
  have hleft : ∀ r : Fin 6, edgePermOfVert p (edgePermOfVert (invertVertPerm p) r) = r := fun r => by
    have hr := List.all_eq_true.mp hinv r (List.mem_finRange r)
    exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hr).1
  have hright : ∀ r : Fin 6, edgePermOfVert (invertVertPerm p) (edgePermOfVert p r) = r := fun r => by
    have hr := List.all_eq_true.mp hinv r (List.mem_finRange r)
    exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hr).2
  let e : Fin 6 ≃ Fin 6 := ⟨edgePermOfVert p, edgePermOfVert (invertVertPerm p), hright, hleft⟩
  rw [← Equiv.prod_comp e.symm]
  refine Finset.prod_congr rfl fun r _ => ?_
  have hpv : permVec6 (invertVertPerm p) x r = x (edgePermOfVert (invertVertPerm p) r) := rfl
  rw [hpv, monExp_permMonByVert p k (e.symm r)]
  change x (edgePermOfVert (invertVertPerm p) r) ^ monExp k (edgePermOfVert p (edgePermOfVert (invertVertPerm p) r)).val = _
  rw [hleft r]

theorem evalPoly6R_permuteSparsePoly (p : Nat × Nat × Nat × Nat) (hp : p ∈ allS4VertPerms)
    (poly : SparseIntPoly) (x : Fin 6 → ℝ) :
    evalPoly6R (permuteSparsePoly (permMonByVert p) poly) x =
    evalPoly6R poly (permVec6 (invertVertPerm p) x) := by
  have hgen : ∀ (l acc : SparseIntPoly),
      evalPoly6R (l.foldl (fun a (k, c) => insertTerm (permMonByVert p k) c a) acc) x =
      evalPoly6R acc x + evalPoly6R l (permVec6 (invertVertPerm p) x) := by
    intro l; induction l with
    | nil => intro acc; simp [evalPoly6R]
    | cons hd tl ih =>
      intro acc; rcases hd with ⟨k, c⟩
      simp only [List.foldl_cons, evalPoly6R]
      rw [ih _, evalPoly6R_insertTerm, evalMon6R_permMonByVert p hp x k]; ring
  unfold permuteSparsePoly
  rw [hgen poly []]; simp [evalPoly6R]

/-- Generator constants matching `permMonS12` and `permMonC1234`! -/
def vertS12 : Nat × Nat × Nat × Nat := (1, 0, 2, 3)
def vertC1234 : Nat × Nat × Nat × Nat := (1, 2, 3, 0)
def vertC1234Inv : Nat × Nat × Nat × Nat := (3, 0, 1, 2)

theorem permMonS12_eq_vert (k : MonKey6) : permMonS12 k = permMonByVert vertS12 k := rfl
theorem permMonC1234_eq_vert (k : MonKey6) : permMonC1234 k = permMonByVert vertC1234Inv k := rfl

theorem vertS12_mem : vertS12 ∈ allS4VertPerms := by decide
theorem vertC1234Inv_mem : vertC1234Inv ∈ allS4VertPerms := by decide

theorem permVec6_comp (p q : Nat × Nat × Nat × Nat) (hp : p ∈ allS4VertPerms) (hq : q ∈ allS4VertPerms)
    (x : Fin 6 → ℝ) :
    permVec6 (compVertPerm p q) x = permVec6 q (permVec6 p x) := by
  funext r
  have hcomp := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp edgePerm_comp_all p hp) q hq) r (List.mem_finRange r))
  have h1 : ∀ u y, permVec6 u y r = y (edgePermOfVert u r) := fun _ _ => rfl
  have h2 : ∀ u (s : Fin 6) y, permVec6 u y s = y (edgePermOfVert u s) := fun _ _ _ => rfl
  rw [h1 (compVertPerm p q) x, h1 q (permVec6 p x), h2 p (edgePermOfVert q r) x, hcomp]

/-- Every permutation `p ∈ S_4` is generated by `s12 = (1,0,2,3)` and `c = (1,2,3,0)`! -/
def genWordS4 (w : List Bool) : Nat × Nat × Nat × Nat :=
  w.foldl (fun acc b => compVertPerm acc (if b then vertS12 else vertC1234)) (0, 1, 2, 3)

private def allWordsS4 : List (List Bool) := [
  [], [false, false, true, false, false], [false, true, false, false, false], [true, false],
  [true, false, true, false], [false, true, false, false, true], [true], [true, false, false, true, false, false],
  [true, false, true, false, false, false], [false], [false, true, false], [true, false, true, false, false, true],
  [false, false, true, false], [true, false, true], [true, false, false, true, false], [false, true],
  [false, false], [true, false, false], [false, false, false], [false, true, false, false],
  [true, false, false, false], [true, false, true, false, false], [false, false, true], [true, false, false, true]
]

private theorem allS4_covered_by_words :
    allS4VertPerms.all (fun p => allWordsS4.any fun w => decide (genWordS4 w = p)) = true := by decide

theorem s4_invariance_of_generators (f : (Fin 6 → ℝ) → ℝ)
    (hs : ∀ x, f (permVec6 vertS12 x) = f x)
    (hc : ∀ x, f (permVec6 vertC1234 x) = f x) :
    ∀ p ∈ allS4VertPerms, ∀ x, f (permVec6 p x) = f x := by
  have hword : ∀ (w : List Bool) (acc : Nat × Nat × Nat × Nat),
      acc ∈ allS4VertPerms → (∀ x, f (permVec6 acc x) = f x) →
      ∀ x, f (permVec6 (w.foldl (fun a b => compVertPerm a (if b then vertS12 else vertC1234)) acc) x) = f x := by
    intro w; induction w with
    | nil => intro acc _ hacc x; exact hacc x
    | cons b rest ih =>
      intro acc hacc hinv x
      simp only [List.foldl_cons]
      have hb_mem : (if b then vertS12 else vertC1234) ∈ allS4VertPerms := by cases b <;> decide
      have hcomp_mem : compVertPerm acc (if b then vertS12 else vertC1234) ∈ allS4VertPerms :=
        of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp edgePerm_mem_s4_comp acc hacc) _ hb_mem)
      exact ih _ hcomp_mem (fun y => by
        rw [permVec6_comp acc _ hacc hb_mem y]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hc, hinv]
        · simp only [↓reduceIte]; rw [hs, hinv]) x
  intro p hp x
  have hcov := List.any_eq_true.mp (List.all_eq_true.mp allS4_covered_by_words p hp)
  rcases hcov with ⟨w, _, hw⟩
  rw [← of_decide_eq_true hw]
  exact hword w (0, 1, 2, 3) (by decide) (fun y => by
    have hid : permVec6 (0, 1, 2, 3) y = y := by funext r; fin_cases r <;> rfl
    rw [hid]) x

/-! ## 2. `checkBlockS4Equiv_sound`: Equivariance Check → Exact `S_4` Invariance Over `ℝ`! -/

private theorem evalPoly6R_linComb (qs : List Int) (ps : List SparseIntPoly) (x : Fin 6 → ℝ) :
    evalPoly6R (linCombSparsePolys qs ps) x =
    (List.zipWith (fun (q : Int) (p : SparseIntPoly) => (q : ℝ) * evalPoly6R p x) qs ps).sum := by
  induction qs generalizing ps with
  | nil => simp [linCombSparsePolys, evalPoly6R]
  | cons q qs ih =>
    cases ps with
    | nil => simp [linCombSparsePolys, evalPoly6R]
    | cons p ps =>
      simp only [linCombSparsePolys, List.zipWith_cons_cons, List.sum_cons,
                 evalPoly6R_addPolyNorm, evalPoly6R_scalePoly, ih]

private theorem zipWith_range_eq_finset_sum (n : Nat) (f : Nat → ℝ) :
    (List.zipWith (fun q p => q * p) ((List.range n).map f) ((List.range n).map fun _ => (1 : ℝ))).sum =
    ∑ q ∈ Finset.range n, f q := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.zipWith_append (by simp),
        List.sum_append, Finset.sum_range_succ, ih]
    simp

private theorem zipWith_range_mul_eq_finset_sum (n : Nat) (a b : Nat → ℝ) :
    (List.zipWith (fun x y => x * y) ((List.range n).map a) ((List.range n).map b)).sum =
    ∑ q ∈ Finset.range n, a q * b q := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.zipWith_append (by simp),
        List.sum_append, Finset.sum_range_succ, ih]
    simp

private theorem checkBasisRowsEquiv_sound (perm : MonKey6 → MonKey6) (npre s : Nat) (d : Int)
    (ρ : Nat → Nat → Int) (basis : Nat → Nat → SparseIntPoly)
    (h : checkBasisRowsEquiv perm npre s d ρ basis = true) :
    ∀ i < s, ∀ p < npre,
      normalizePoly (scalePoly d (permuteSparsePoly perm (basis p i))) =
      linCombSparsePolys ((List.range npre).map (fun q => ρ p q)) ((List.range npre).map (fun q => basis q i)) := by
  have hparts : ∀ i m, checkBasisRowsEquiv.checkParts perm npre d ρ basis i m = true →
      ∀ p < m, normalizePoly (scalePoly d (permuteSparsePoly perm (basis p i))) =
        linCombSparsePolys ((List.range npre).map (fun q => ρ p q)) ((List.range npre).map (fun q => basis q i)) := by
    intro i m hm; induction m with
    | zero => intro _ hp; omega
    | succ k ih =>
      unfold checkBasisRowsEquiv.checkParts at hm
      have hsp := Bool.and_eq_true _ _ |>.mp hm
      intro p hp
      by_cases heq : p = k
      · subst heq; exact sparsePolyEq_sound _ _ hsp.1
      · exact ih hsp.2 p (by omega)
  have hrows : ∀ m, checkBasisRowsEquiv.checkRows perm npre d ρ basis m = true →
      ∀ i < m, ∀ p < npre,
        normalizePoly (scalePoly d (permuteSparsePoly perm (basis p i))) =
        linCombSparsePolys ((List.range npre).map (fun q => ρ p q)) ((List.range npre).map (fun q => basis q i)) := by
    intro m hm; induction m with
    | zero => intro _ hi; omega
    | succ k ih =>
      unfold checkBasisRowsEquiv.checkRows at hm
      have hsp := Bool.and_eq_true _ _ |>.mp hm
      intro i hi
      by_cases heq : i = k
      · subst heq; exact hparts i npre hsp.1
      · exact ih hsp.2 i (by omega)
  exact hrows s h

private theorem gen_invariance_of_equiv (g : Nat × Nat × Nat × Nat) (hg : g ∈ allS4VertPerms)
    (npre s : Nat) (α : Nat → Int) (w : SparseIntPoly) (d : Int) (ρ : Nat → Nat → Int)
    (basis : Nat → Nat → SparseIntPoly) (M : Nat → Nat → Int)
    (hw : sparsePolyEq (permuteSparsePoly (permMonByVert g) w) (normalizePoly w) = true)
    (horth : checkRhoOrthogonal npre d α ρ = true)
    (hbasis : checkBasisRowsEquiv (permMonByVert g) npre s d ρ basis = true)
    (x : Fin 6 → ℝ) :
    let Q (y : Fin 6 → ℝ) : ℝ :=
      evalPoly6R w y * ∑ p ∈ Finset.range npre, (α p : ℝ) *
        ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s,
          (M i j : ℝ) * evalPoly6R (basis p i) y * evalPoly6R (basis p j) y
    Q (permVec6 (invertVertPerm g) x) = Q x := by
  rcases checkRhoOrthogonal_sound npre d α ρ horth with ⟨hd_ne, _, horth_eq⟩
  have hbas := checkBasisRowsEquiv_sound (permMonByVert g) npre s d ρ basis hbasis
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_ne
  have hd2R : (d : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hdR
  have hw_eq : evalPoly6R w (permVec6 (invertVertPerm g) x) = evalPoly6R w x := by
    have h1 := congrArg (fun poly => evalPoly6R poly x) (sparsePolyEq_sound _ _ hw)
    rw [evalPoly6R_permuteSparsePoly g hg w x, evalPoly6R_normalizePoly] at h1
    exact h1
  have hbas_eval : ∀ i < s, ∀ p < npre,
      (d : ℝ) * evalPoly6R (basis p i) (permVec6 (invertVertPerm g) x) =
      ∑ q ∈ Finset.range npre, (ρ p q : ℝ) * evalPoly6R (basis q i) x := by
    intro i hi p hp
    have h1 := congrArg (fun poly => evalPoly6R poly x) (hbas i hi p hp)
    rw [evalPoly6R_normalizePoly, evalPoly6R_scalePoly, evalPoly6R_permuteSparsePoly g hg,
        evalPoly6R_linComb] at h1
    rw [h1]
    have hzip : (List.zipWith (fun (q : Int) (poly : SparseIntPoly) => (q : ℝ) * evalPoly6R poly x)
        ((List.range npre).map (fun q => ρ p q)) ((List.range npre).map (fun q => basis q i))).sum =
        (List.zipWith (fun a b => a * b) ((List.range npre).map (fun q => (ρ p q : ℝ)))
          ((List.range npre).map (fun q => evalPoly6R (basis q i) x))).sum := by
      congr 1; simp only [List.zipWith_map_left, List.zipWith_map_right]
    rw [hzip, zipWith_range_mul_eq_finset_sum]
  dsimp only
  rw [hw_eq]; congr 1
  -- Multiply both sides by d^2 ≠ 0
  apply mul_left_cancel₀ hd2R
  rw [Finset.mul_sum]
  have hlhs : ∑ p ∈ Finset.range npre, (d : ℝ) ^ 2 * ((α p : ℝ) *
        ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s,
          (M i j : ℝ) * evalPoly6R (basis p i) (permVec6 (invertVertPerm g) x) *
            evalPoly6R (basis p j) (permVec6 (invertVertPerm g) x)) =
      ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, (M i j : ℝ) *
        ∑ q1 ∈ Finset.range npre, ∑ q2 ∈ Finset.range npre,
          (∑ p ∈ Finset.range npre, (α p : ℝ) * (ρ p q1 : ℝ) * (ρ p q2 : ℝ)) *
          evalPoly6R (basis q1 i) x * evalPoly6R (basis q2 j) x := by
    have hstep1 : ∀ p ∈ Finset.range npre,
        (d : ℝ) ^ 2 * ((α p : ℝ) *
          ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s,
            (M i j : ℝ) * evalPoly6R (basis p i) (permVec6 (invertVertPerm g) x) *
              evalPoly6R (basis p j) (permVec6 (invertVertPerm g) x)) =
        ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, (M i j : ℝ) *
          ∑ q1 ∈ Finset.range npre, ∑ q2 ∈ Finset.range npre,
            ((α p : ℝ) * (ρ p q1 : ℝ) * (ρ p q2 : ℝ)) *
            evalPoly6R (basis q1 i) x * evalPoly6R (basis q2 j) x := by
      intro p hp_m
      have hp := Finset.mem_range.mp hp_m
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi_m => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj_m => ?_
      have hi := Finset.mem_range.mp hi_m; have hj := Finset.mem_range.mp hj_m
      have hbi := hbas_eval i hi p hp; have hbj := hbas_eval j hj p hp
      have hmul : (d : ℝ) ^ 2 * (α p : ℝ) *
          ((M i j : ℝ) * evalPoly6R (basis p i) (permVec6 (invertVertPerm g) x) *
            evalPoly6R (basis p j) (permVec6 (invertVertPerm g) x)) =
          (M i j : ℝ) * ((α p : ℝ) *
            (((d : ℝ) * evalPoly6R (basis p i) (permVec6 (invertVertPerm g) x)) *
             ((d : ℝ) * evalPoly6R (basis p j) (permVec6 (invertVertPerm g) x)))) := by ring
      rw [hmul, hbi, hbj]; congr 1
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q1 _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q2 _ => by ring
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q2 _ => ?_
    simp_rw [Finset.sum_mul]
  rw [hlhs]
  have horthR : ∀ q1 ∈ Finset.range npre, ∀ q2 ∈ Finset.range npre,
      (∑ p ∈ Finset.range npre, (α p : ℝ) * (ρ p q1 : ℝ) * (ρ p q2 : ℝ)) =
      if q1 = q2 then (d : ℝ) ^ 2 * (α q1 : ℝ) else 0 := by
    intro q1 hq1 q2 hq2
    have hZ := horth_eq q1 q2 (Finset.mem_range.mp hq1) (Finset.mem_range.mp hq2)
    have hR : ((sumFin npre (fun p => α p * ρ p q1 * ρ p q2) : ℤ) : ℝ) =
        ((if q1 = q2 then d * d * α q1 else 0 : ℤ) : ℝ) := by exact_mod_cast hZ
    rw [sumFin_cast_real] at hR
    have hcast : (∑ p ∈ Finset.range npre, (α p : ℝ) * (ρ p q1 : ℝ) * (ρ p q2 : ℝ)) =
        ∑ p ∈ Finset.range npre, ((α p * ρ p q1 * ρ p q2 : ℤ) : ℝ) := by
      refine Finset.sum_congr rfl fun p _ => by push_cast; rfl
    rw [hcast, hR]
    split <;> push_cast <;> ring
  have hcollapse :
      ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, (M i j : ℝ) *
        ∑ q1 ∈ Finset.range npre, ∑ q2 ∈ Finset.range npre,
          (∑ p ∈ Finset.range npre, (α p : ℝ) * (ρ p q1 : ℝ) * (ρ p q2 : ℝ)) *
          evalPoly6R (basis q1 i) x * evalPoly6R (basis q2 j) x =
      ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, (M i j : ℝ) *
        ∑ q1 ∈ Finset.range npre, (d : ℝ) ^ 2 * (α q1 : ℝ) *
          evalPoly6R (basis q1 i) x * evalPoly6R (basis q1 j) x := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1; refine Finset.sum_congr rfl fun q1 hq1 => ?_
    rw [Finset.sum_eq_single q1]
    · rw [horthR q1 hq1 q1 hq1]; simp
    · intro q2 hq2 hne; rw [horthR q1 hq1 q2 hq2, ite_eq_right (fun hc => absurd hc.symm hne)]; ring
    · intro h; exact absurd hq1 h
  rw [hcollapse]
  -- Swap sums to match RHS
  rw [Finset.mul_sum]
  calc ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, (M i j : ℝ) *
          ∑ q1 ∈ Finset.range npre, (d : ℝ) ^ 2 * (α q1 : ℝ) * evalPoly6R (basis q1 i) x * evalPoly6R (basis q1 j) x
      = ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, ∑ q1 ∈ Finset.range npre,
          (d : ℝ) ^ 2 * ((α q1 : ℝ) * ((M i j : ℝ) * evalPoly6R (basis q1 i) x * evalPoly6R (basis q1 j) x)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q1 _ => by ring
    _ = ∑ q1 ∈ Finset.range npre, (d : ℝ) ^ 2 * ((α q1 : ℝ) *
          ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, (M i j : ℝ) * evalPoly6R (basis q1 i) x * evalPoly6R (basis q1 j) x) := by
        rw [Finset.sum_comm]
        have h1 : ∀ j, ∑ i ∈ Finset.range s, ∑ q1 ∈ Finset.range npre,
              (d : ℝ) ^ 2 * ((α q1 : ℝ) * ((M i j : ℝ) * evalPoly6R (basis q1 i) x * evalPoly6R (basis q1 j) x)) =
            ∑ q1 ∈ Finset.range npre, ∑ i ∈ Finset.range s,
              (d : ℝ) ^ 2 * ((α q1 : ℝ) * ((M i j : ℝ) * evalPoly6R (basis q1 i) x * evalPoly6R (basis q1 j) x)) :=
          fun j => Finset.sum_comm
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q1 _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]

/-- **Master `checkBlockS4Equiv_sound` Theorem (Seals B7, B8, B9, B10!):**
    If `checkBlockS4Equiv = true`, the full real SOS4 polynomial is `S_4`-invariant
    under ALL 24 permutations in `allS4VertPerms`! -/
theorem checkBlockS4Equiv_sound (npre s : Nat) (α : Nat → Int) (w : SparseIntPoly)
    (d1 : Int) (ρ1 : Nat → Nat → Int) (d2 : Int) (ρ2 : Nat → Nat → Int)
    (basis : Nat → Nat → SparseIntPoly) (M : Nat → Nat → Int)
    (h : checkBlockS4Equiv npre s α w d1 ρ1 d2 ρ2 basis = true) :
    let Q (y : Fin 6 → ℝ) : ℝ :=
      evalPoly6R w y * ∑ p ∈ Finset.range npre, (α p : ℝ) *
        ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s,
          (M i j : ℝ) * evalPoly6R (basis p i) y * evalPoly6R (basis p j) y
    ∀ σ ∈ allS4VertPerms, ∀ x : Fin 6 → ℝ, Q (permVec6 σ x) = Q x := by
  unfold checkBlockS4Equiv at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hw1, hw2⟩, ho1⟩, ho2⟩, hb1⟩, hb2⟩
  have hinv_s : invertVertPerm vertS12 = vertS12 := by decide
  have hinv_c : invertVertPerm vertC1234Inv = vertC1234 := by decide
  have hs12 : ∀ x, (evalPoly6R w (permVec6 vertS12 x) * ∑ p ∈ Finset.range npre, (α p : ℝ) *
        ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s,
          (M i j : ℝ) * evalPoly6R (basis p i) (permVec6 vertS12 x) * evalPoly6R (basis p j) (permVec6 vertS12 x)) =
      (evalPoly6R w x * ∑ p ∈ Finset.range npre, (α p : ℝ) *
        ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s,
          (M i j : ℝ) * evalPoly6R (basis p i) x * evalPoly6R (basis p j) x) := fun x => by
    have hg := gen_invariance_of_equiv vertS12 vertS12_mem npre s α w d1 ρ1 basis M hw1 ho1 hb1 x
    rwa [hinv_s] at hg
  have hc1234 : ∀ x, (evalPoly6R w (permVec6 vertC1234 x) * ∑ p ∈ Finset.range npre, (α p : ℝ) *
        ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s,
          (M i j : ℝ) * evalPoly6R (basis p i) (permVec6 vertC1234 x) * evalPoly6R (basis p j) (permVec6 vertC1234 x)) =
      (evalPoly6R w x * ∑ p ∈ Finset.range npre, (α p : ℝ) *
        ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s,
          (M i j : ℝ) * evalPoly6R (basis p i) x * evalPoly6R (basis p j) x) := fun x => by
    have hg := gen_invariance_of_equiv vertC1234Inv vertC1234Inv_mem npre s α w d2 ρ2 basis M hw2 ho2 hb2 x
    rwa [hinv_c] at hg
  exact s4_invariance_of_generators
    (fun y => evalPoly6R w y * ∑ p ∈ Finset.range npre, (α p : ℝ) *
        ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s,
          (M i j : ℝ) * evalPoly6R (basis p i) y * evalPoly6R (basis p j) y)
    hs12 hc1234

/-! ## 3. `MvPolynomial.funext` Bridge & Exact `S_4` Orbit-Collapse `ℓ₁` Bound (Seals B9!) -/

/-- Convert a packed `MonKey6` into a `Fin 6 →₀ ℕ` exponent vector. -/
noncomputable def monToFinsupp (k : MonKey6) : Fin 6 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun r => monExp k r.val

/-- Pack a `Fin 6 →₀ ℕ` exponent vector back into `MonKey6`. -/
def finsuppToMon (m : Fin 6 →₀ ℕ) : MonKey6 :=
  packMon6 (m 0) (m 1) (m 2) (m 3) (m 4) (m 5)

theorem monToFinsupp_apply (k : MonKey6) (r : Fin 6) : monToFinsupp k r = monExp k r.val := rfl

theorem monToFinsupp_finsuppToMon (m : Fin 6 →₀ ℕ) (hb : ∀ r : Fin 6, m r < 256) :
    monToFinsupp (finsuppToMon m) = m := by
  ext r
  rw [monToFinsupp_apply]
  unfold finsuppToMon
  have hm := monExp_packMon6 (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) (hb 5)
  fin_cases r
  · exact hm.1
  · exact hm.2.1
  · exact hm.2.2.1
  · exact hm.2.2.2.1
  · exact hm.2.2.2.2.1
  · exact hm.2.2.2.2.2

theorem finsuppToMon_monToFinsupp (k : MonKey6) (hv : isValidMonKey6 k = true) :
    finsuppToMon (monToFinsupp k) = k := by
  unfold finsuppToMon
  have hk := eq_packLanes_of_shiftRight_zero 8 6 k (beq_iff_eq.mp hv)
  have hlane : ∀ r, monExp k r = getLane 8 k r := fun r => by unfold monExp getLane; rw [Nat.mul_comm]
  simp only [monToFinsupp_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
    show (5 : Fin 6).val = 5 from rfl, hlane]
  conv_rhs => rw [hk]
  unfold packMon6
  simp only [packLanes, Nat.shiftLeft_eq]
  ring

theorem monToFinsupp_injective_valid {k1 k2 : MonKey6}
    (h1 : isValidMonKey6 k1 = true) (h2 : isValidMonKey6 k2 = true)
    (heq : monToFinsupp k1 = monToFinsupp k2) : k1 = k2 := by
  have := congrArg finsuppToMon heq
  rwa [finsuppToMon_monToFinsupp k1 h1, finsuppToMon_monToFinsupp k2 h2] at this

/-- Convert a `SparseIntPoly` into a genuine Mathlib `MvPolynomial (Fin 6) ℝ`. -/
noncomputable def toMvPolyR : SparseIntPoly → MvPolynomial (Fin 6) ℝ
  | [] => 0
  | (k, c) :: rest => MvPolynomial.monomial (monToFinsupp k) (c : ℝ) + toMvPolyR rest

theorem eval_toMvPolyR (p : SparseIntPoly) (x : Fin 6 → ℝ) :
    MvPolynomial.eval x (toMvPolyR p) = evalPoly6R p x := by
  induction p with
  | nil => simp [toMvPolyR, evalPoly6R]
  | cons hd tl ih =>
    rcases hd with ⟨k, c⟩
    simp only [toMvPolyR, evalPoly6R, map_add, MvPolynomial.eval_monomial, ih]
    congr 1; congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    unfold evalMon6R
    simp only [Fin.prod_univ_six, monToFinsupp_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
      show (5 : Fin 6).val = 5 from rfl]

/-- Lookup coefficient of `k` in a `SparseIntPoly` (summing duplicates if any). -/
def polyCoeff (p : SparseIntPoly) (k : MonKey6) : Int :=
  p.foldl (fun acc (k', c) => if k' == k then acc + c else acc) 0

theorem coeff_toMvPolyR (p : SparseIntPoly) (hv : ∀ t ∈ p, isValidMonKey6 t.1 = true)
    (k : MonKey6) (hvk : isValidMonKey6 k = true) :
    (toMvPolyR p).coeff (monToFinsupp k) = (polyCoeff p k : ℝ) := by
  have hgen : ∀ (l : SparseIntPoly) (z : Int), (∀ t ∈ l, isValidMonKey6 t.1 = true) →
      (z : ℝ) + (toMvPolyR l).coeff (monToFinsupp k) =
      ((l.foldl (fun (acc : Int) (p : MonKey6 × Int) => if p.1 == k then acc + p.2 else acc) z : Int) : ℝ) := by
    intro l; induction l with
    | nil => intro z _; simp [toMvPolyR]
    | cons hd tl ih =>
      intro z hl; rcases hd with ⟨k', c⟩
      have hvk' := hl (k', c) (List.Mem.head tl)
      have htl := fun t ht => hl t (List.Mem.tail _ ht)
      simp only [toMvPolyR, List.foldl_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial]
      by_cases heq : k' = k
      · subst heq
        simp only [↓reduceIte, beq_self_eq_true]
        rw [← ih (z + c) htl]; push_cast; ring
      · have hne_m : monToFinsupp k' ≠ monToFinsupp k :=
          fun hm => heq (monToFinsupp_injective_valid hvk' hvk hm)
        have hbf : (k' == k) = false := beq_false_of_ne heq
        simp only [hne_m, hbf, ↓reduceIte, Bool.false_eq_true, zero_add]
        exact ih z htl
  have h0 := hgen p 0 hv
  rw [Int.cast_zero, zero_add] at h0
  exact h0

/-- Permuting variables of `P : MvPolynomial (Fin 6) ℝ` by `σ ∈ S_4` permutes coefficients by `permMonByVert`. -/
noncomputable def permMvPoly (p : Nat × Nat × Nat × Nat) (P : MvPolynomial (Fin 6) ℝ) : MvPolynomial (Fin 6) ℝ :=
  MvPolynomial.rename (edgePermOfVert p) P

theorem eval_permMvPoly (p : Nat × Nat × Nat × Nat) (P : MvPolynomial (Fin 6) ℝ) (x : Fin 6 → ℝ) :
    MvPolynomial.eval x (permMvPoly p P) = MvPolynomial.eval (permVec6 p x) P := by
  unfold permMvPoly
  rw [MvPolynomial.eval_rename]
  rfl

theorem coeff_permMvPoly_of_s4_inv (P : MvPolynomial (Fin 6) ℝ)
    (hinv : ∀ σ ∈ allS4VertPerms, ∀ x : Fin 6 → ℝ, MvPolynomial.eval (permVec6 σ x) P = MvPolynomial.eval x P)
    (σ : Nat × Nat × Nat × Nat) (hσ : σ ∈ allS4VertPerms) (k : MonKey6) :
    P.coeff (monToFinsupp (permMonByVert σ k)) = P.coeff (monToFinsupp k) := by
  have hinv_mem : invertVertPerm σ ∈ allS4VertPerms :=
    of_decide_eq_true (List.all_eq_true.mp edgePerm_mem_s4_inv σ hσ)
  have hlinv : ∀ r : Fin 6, edgePermOfVert σ (edgePermOfVert (invertVertPerm σ) r) = r := fun r =>
    of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp (List.all_eq_true.mp edgePerm_inv_all σ hσ) r (List.mem_finRange r))).1
  have hrinv : ∀ r : Fin 6, edgePermOfVert (invertVertPerm σ) (edgePermOfVert σ r) = r := fun r =>
    of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp (List.all_eq_true.mp edgePerm_inv_all σ hσ) r (List.mem_finRange r))).2
  let e : Fin 6 ≃ Fin 6 := ⟨edgePermOfVert σ, edgePermOfVert (invertVertPerm σ), hrinv, hlinv⟩
  have hPeq_inv : permMvPoly (invertVertPerm σ) P = P := MvPolynomial.funext fun x => by
    rw [eval_permMvPoly, hinv (invertVertPerm σ) hinv_mem x]
  have hmap : Finsupp.mapDomain (edgePermOfVert (invertVertPerm σ)) (monToFinsupp k) =
      monToFinsupp (permMonByVert σ k) := by
    ext r
    have hme : Finsupp.mapDomain e.symm (monToFinsupp k) r = monToFinsupp k (e r) :=
      Finsupp.mapDomain_equiv_apply (f := e.symm) (monToFinsupp k) r
    change Finsupp.mapDomain e.symm (monToFinsupp k) r = monExp (permMonByVert σ k) r.val
    rw [hme, monExp_permMonByVert σ k r]; rfl
  have hcoeff : (permMvPoly (invertVertPerm σ) P).coeff
      (Finsupp.mapDomain (edgePermOfVert (invertVertPerm σ)) (monToFinsupp k)) = P.coeff (monToFinsupp k) := by
    unfold permMvPoly
    exact MvPolynomial.coeff_rename_mapDomain _ e.symm.injective P (monToFinsupp k)
  rw [hmap, hPeq_inv] at hcoeff
  exact hcoeff

private theorem mem_insertSortedNat_iff (x : Nat) (l : List Nat) (y : Nat) :
    y ∈ insertSortedNat x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertSortedNat]
  | cons hd tl ih =>
    unfold insertSortedNat
    split
    · next heq =>
      have hxh : x = hd := beq_iff_eq.mp heq
      constructor
      · intro h; right; exact h
      · rintro (rfl | h)
        · rw [hxh]; exact List.Mem.head tl
        · exact h
    · split
      · simp only [List.mem_cons]
      · simp only [List.mem_cons, ih]; tauto

private theorem pairwise_insertSortedNat (x : Nat) (l : List Nat) (hpw : l.Pairwise (· < ·)) :
    (insertSortedNat x l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insertSortedNat]
  | cons hd tl ih =>
    unfold insertSortedNat
    have hpw' := List.pairwise_cons.mp hpw
    split
    · exact hpw
    · split
      · next _ hlt =>
        rw [List.pairwise_cons]
        exact ⟨fun z hz => by
          cases hz with
          | head => exact hlt
          | tail _ htl => exact Nat.lt_trans hlt (hpw'.1 z htl), hpw⟩
      · next hne hnotlt =>
        have hgt : hd < x := by have : x ≠ hd := fun e => hne (beq_iff_eq.mpr e); omega
        rw [List.pairwise_cons]
        refine ⟨fun z hz => ?_, ih hpw'.2⟩
        rcases (mem_insertSortedNat_iff x tl z).mp hz with rfl | htl
        · exact hgt
        · exact hpw'.1 z htl

private theorem mem_fold_insertSorted {α : Type} (f : α → Nat) (ps : List α) (acc : List Nat) (y : Nat) :
    y ∈ ps.foldl (fun a p => insertSortedNat (f p) a) acc ↔
    (∃ σ ∈ ps, f σ = y) ∨ y ∈ acc := by
  induction ps generalizing acc with
  | nil => simp
  | cons p rest ih =>
    simp only [List.foldl_cons, ih, mem_insertSortedNat_iff, List.mem_cons]
    constructor
    · rintro (⟨σ, hσ, hEq⟩ | rfl | hacc)
      · exact Or.inl ⟨σ, Or.inr hσ, hEq⟩
      · exact Or.inl ⟨p, Or.inl rfl, rfl⟩
      · exact Or.inr hacc
    · rintro (⟨σ, (rfl | hσ), rfl⟩ | hacc)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨σ, hσ, rfl⟩
      · exact Or.inr (Or.inr hacc)

theorem mem_s4Orbit_iff (k m : MonKey6) :
    m ∈ s4Orbit k ↔ ∃ σ ∈ allS4VertPerms, permMonByVert σ k = m := by
  unfold s4Orbit
  exact (mem_fold_insertSorted (fun p => permMonByVert p k) allS4VertPerms [] m).trans
    (by simp only [List.not_mem_nil, or_false])

theorem mem_s4Orbit_exists_perm (k m : MonKey6) (hm : m ∈ s4Orbit k) :
    ∃ σ ∈ allS4VertPerms, permMonByVert σ k = m :=
  (mem_s4Orbit_iff k m).mp hm

theorem s4Orbit_pairwise (k : MonKey6) : (s4Orbit k).Pairwise (· < ·) := by
  have hfold : ∀ (ps : List (Nat × Nat × Nat × Nat)) (acc : List Nat),
      acc.Pairwise (· < ·) →
      (ps.foldl (fun a p => insertSortedNat (permMonByVert p k) a) acc).Pairwise (· < ·) := by
    intro ps; induction ps with
    | nil => intro acc h; exact h
    | cons p rest ih => intro acc h; simp only [List.foldl_cons]; exact ih _ (pairwise_insertSortedNat _ acc h)
  unfold s4Orbit
  exact hfold allS4VertPerms [] List.Pairwise.nil

theorem s4CanonRep_mem_s4Orbit (k : MonKey6) : s4CanonRep k ∈ s4Orbit k := by
  have hpos := s4OrbitSize_pos k
  unfold s4OrbitSize at hpos
  unfold s4CanonRep
  cases h : s4Orbit k with
  | nil => simp [h] at hpos
  | cons hd tl => simp

theorem s4_coeff_eq_canon (P : MvPolynomial (Fin 6) ℝ)
    (hinv : ∀ σ ∈ allS4VertPerms, ∀ x : Fin 6 → ℝ, MvPolynomial.eval (permVec6 σ x) P = MvPolynomial.eval x P)
    (k : MonKey6) :
    P.coeff (monToFinsupp k) = P.coeff (monToFinsupp (s4CanonRep k)) := by
  rcases mem_s4Orbit_exists_perm k (s4CanonRep k) (s4CanonRep_mem_s4Orbit k) with ⟨σ, hσ, hEq⟩
  rw [← hEq, coeff_permMvPoly_of_s4_inv P hinv σ hσ k]

private theorem permMonByVert_comp (p q : Nat × Nat × Nat × Nat)
    (hp : p ∈ allS4VertPerms) (hq : q ∈ allS4VertPerms) (m : MonKey6) :
    permMonByVert p (permMonByVert q m) = permMonByVert (compVertPerm q p) m := by
  apply monToFinsupp_injective_valid (isValidMonKey6_permMonByVert _ _) (isValidMonKey6_permMonByVert _ _)
  ext r; simp only [monToFinsupp_apply]
  rw [monExp_permMonByVert p _ r, monExp_permMonByVert q m (edgePermOfVert p r), monExp_permMonByVert (compVertPerm q p) m r]
  have hc := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp edgePerm_comp_all q hq) p hp) r (List.mem_finRange r))
  rw [hc]

private theorem list_eq_of_pairwise_lt (l1 l2 : List Nat) (h1 : l1.Pairwise (· < ·))
    (h2 : l2.Pairwise (· < ·)) (hm : ∀ y, y ∈ l1 ↔ y ∈ l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons hd tl => exact absurd ((hm hd).mpr (List.Mem.head tl)) (by simp)
  | cons a1 t1 ih =>
    cases l2 with
    | nil => exact absurd ((hm a1).mp (List.Mem.head t1)) (by simp)
    | cons a2 t2 =>
      have hp1 := List.pairwise_cons.mp h1; have hp2 := List.pairwise_cons.mp h2
      have ha1_in : a1 ∈ a2 :: t2 := (hm a1).mp (List.Mem.head t1)
      have ha2_in : a2 ∈ a1 :: t1 := (hm a2).mpr (List.Mem.head t2)
      have ha_eq : a1 = a2 := by
        cases ha1_in with
        | head => rfl
        | tail _ ht2 =>
          have hlt1 : a2 < a1 := hp2.1 a1 ht2
          cases ha2_in with
          | head => omega
          | tail _ ht1 => have hlt2 : a1 < a2 := hp1.1 a2 ht1; omega
      subst ha_eq; congr 1
      refine ih t2 hp1.2 hp2.2 fun y => ?_
      constructor
      · intro hy; have hy' : y ∈ a1 :: t2 := (hm y).mp (List.Mem.tail a1 hy)
        cases hy' with | head => have := hp1.1 a1 hy; omega | tail _ ht => exact ht
      · intro hy; have hy' : y ∈ a1 :: t1 := (hm y).mpr (List.Mem.tail a1 hy)
        cases hy' with | head => have := hp2.1 a1 hy; omega | tail _ ht => exact ht

private theorem comp_inv_id_all :
    allS4VertPerms.all (fun u => decide (compVertPerm u (invertVertPerm u) = (0, 1, 2, 3))) = true := by decide

private theorem comp_id_left_all :
    allS4VertPerms.all (fun u => decide (compVertPerm (0, 1, 2, 3) u = u)) = true := by decide

theorem s4Orbit_eq_of_perm (a b : MonKey6) (σ : Nat × Nat × Nat × Nat)
    (hσ : σ ∈ allS4VertPerms) (hEq : permMonByVert σ a = b) :
    s4Orbit b = s4Orbit a := by
  apply list_eq_of_pairwise_lt _ _ (s4Orbit_pairwise b) (s4Orbit_pairwise a)
  intro y
  rw [mem_s4Orbit_iff b y, mem_s4Orbit_iff a y]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    rw [← hEq, permMonByVert_comp τ σ hτ hσ a]
    exact ⟨compVertPerm σ τ, of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp edgePerm_mem_s4_comp σ hσ) τ hτ), rfl⟩
  · rintro ⟨τ, hτ, rfl⟩
    have hσi : invertVertPerm σ ∈ allS4VertPerms := of_decide_eq_true (List.all_eq_true.mp edgePerm_mem_s4_inv σ hσ)
    have hτ' : compVertPerm (invertVertPerm σ) τ ∈ allS4VertPerms :=
      of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp edgePerm_mem_s4_comp _ hσi) τ hτ)
    refine ⟨compVertPerm (invertVertPerm σ) τ, hτ', ?_⟩
    rw [← permMonByVert_comp τ (invertVertPerm σ) hτ hσi b, ← hEq,
        permMonByVert_comp (invertVertPerm σ) σ hσi hσ a,
        of_decide_eq_true (List.all_eq_true.mp comp_inv_id_all σ hσ),
        permMonByVert_comp τ (0, 1, 2, 3) hτ (by decide) a,
        of_decide_eq_true (List.all_eq_true.mp comp_id_left_all τ hτ)]

theorem s4CanonRep_idempotent (k : MonKey6) : s4CanonRep (s4CanonRep k) = s4CanonRep k := by
  rcases mem_s4Orbit_exists_perm k (s4CanonRep k) (s4CanonRep_mem_s4Orbit k) with ⟨σ, hσ, hEq⟩
  have hEqOrb := s4Orbit_eq_of_perm k (s4CanonRep k) σ hσ hEq
  change (s4Orbit (s4CanonRep k)).headD (s4CanonRep k) = s4CanonRep k
  rw [hEqOrb]
  have hpos := s4OrbitSize_pos k; unfold s4OrbitSize at hpos
  unfold s4CanonRep
  cases ho : s4Orbit k with
  | nil => simp [ho] at hpos
  | cons hd tl => rfl

/-! ## 4. Complete `S_4`-Orbit `ℓ₁` Bound Over All `230,230` Degree-`≤ 20` Monomials! -/

theorem s4_eval_abs_le_orbit_l1 (P : MvPolynomial (Fin 6) ℝ) (maxDeg bound : Nat) (hmaxDeg : maxDeg < 256)
    (hdeg : ∀ m ∈ P.support, ∑ r : Fin 6, m r ≤ maxDeg)
    (hinv : ∀ σ ∈ allS4VertPerms, ∀ x : Fin 6 → ℝ, MvPolynomial.eval (permVec6 σ x) P = MvPolynomial.eval x P)
    (canonRes : SparseIntPoly)
    (hmatch : ∀ k : MonKey6, isValidMonKey6 k = true → monDeg6 k ≤ maxDeg → k = s4CanonRep k →
      P.coeff (monToFinsupp k) = (polyCoeff canonRes k : ℝ))
    (hchk : checkCanonResidualL1 canonRes maxDeg bound = true)
    (x : Fin 6 → ℝ) (hx : ∀ r : Fin 6, |x r| ≤ 1) :
    |MvPolynomial.eval x P| ≤ (bound : ℝ) := by
  -- 1. Triangle inequality on P.support: |eval x P| ≤ ∑ m ∈ P.support, |P.coeff m|
  have htri : |MvPolynomial.eval x P| ≤ ∑ m ∈ P.support, |P.coeff m| := by
    rw [MvPolynomial.eval_eq']
    calc |∑ m ∈ P.support, P.coeff m * ∏ r : Fin 6, (x r) ^ m r|
        ≤ ∑ m ∈ P.support, |P.coeff m * ∏ r : Fin 6, (x r) ^ m r| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ P.support, |P.coeff m| := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [abs_mul]
          have hprod : |∏ r : Fin 6, (x r) ^ m r| ≤ 1 := by
            have hpow : ∀ r : Fin 6, |(x r) ^ m r| ≤ 1 := fun r => by
              rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hx r)
            have hmul1 : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → a * b ≤ 1 := fun a b _ ha1 hb _ => by
              calc a * b ≤ 1 * 1 := mul_le_mul ha1 (by assumption) hb zero_le_one
                _ = 1 := one_mul 1
            rw [Fin.prod_univ_six]; simp only [abs_mul]
            have p01 := hmul1 _ _ (abs_nonneg _) (hpow 0) (abs_nonneg _) (hpow 1)
            have p012 := hmul1 _ _ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) p01 (abs_nonneg _) (hpow 2)
            have p0123 := hmul1 _ _ (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) p012 (abs_nonneg _) (hpow 3)
            have p01234 := hmul1 _ _ (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)) p0123 (abs_nonneg _) (hpow 4)
            exact hmul1 _ _ (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)) p01234 (abs_nonneg _) (hpow 5)
          calc |P.coeff m| * |∏ r : Fin 6, (x r) ^ m r|
              ≤ |P.coeff m| * 1 := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
            _ = |P.coeff m| := mul_one _
  have hvalid_m : ∀ m ∈ P.support, ∀ r : Fin 6, m r < 256 := fun m hm r => by
    have hs := hdeg m hm
    have hle : m r ≤ ∑ j : Fin 6, m j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    omega
  have hm_valid_key : ∀ m ∈ P.support, isValidMonKey6 (finsuppToMon m) = true := fun m hm =>
    isValidMonKey6_packMon6 _ _ _ _ _ _ (hvalid_m m hm 0) (hvalid_m m hm 1) (hvalid_m m hm 2)
      (hvalid_m m hm 3) (hvalid_m m hm 4) (hvalid_m m hm 5)
  have hm_deg_key : ∀ m ∈ P.support, monDeg6 (finsuppToMon m) ≤ maxDeg := fun m hm => by
    have heq := monToFinsupp_finsuppToMon m (hvalid_m m hm)
    have hsum : monDeg6 (finsuppToMon m) = ∑ r : Fin 6, m r := by
      unfold monDeg6
      have hr : ∀ r : Fin 6, monExp (finsuppToMon m) r.val = m r := fun r => by
        rw [← monToFinsupp_apply, heq]
      simp only [Fin.sum_univ_six, ← hr 0, ← hr 1, ← hr 2, ← hr 3, ← hr 4, ← hr 5]; rfl
    rw [hsum]; exact hdeg m hm
  have hcanon_valid : ∀ k, isValidMonKey6 (s4CanonRep k) = true := fun k => by
    rcases mem_s4Orbit_exists_perm k (s4CanonRep k) (s4CanonRep_mem_s4Orbit k) with ⟨σ, _, hEq⟩
    rw [← hEq]; exact isValidMonKey6_permMonByVert σ k
  have hcanon_deg : ∀ k, monDeg6 (s4CanonRep k) = monDeg6 k := fun k => by
    rcases mem_s4Orbit_exists_perm k (s4CanonRep k) (s4CanonRep_mem_s4Orbit k) with ⟨σ, hσ, hEq⟩
    rw [← hEq]
    have hinv_s := List.all_eq_true.mp edgePerm_inv_all σ hσ
    let e : Fin 6 ≃ Fin 6 := ⟨edgePermOfVert σ, edgePermOfVert (invertVertPerm σ),
      fun r => of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hinv_s r (List.mem_finRange r))).2,
      fun r => of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hinv_s r (List.mem_finRange r))).1⟩
    have hsum_eq : ∀ q : MonKey6, monDeg6 q = ∑ r : Fin 6, monExp q r.val := fun q => by
      unfold monDeg6; simp only [Fin.sum_univ_six]; rfl
    rw [hsum_eq, hsum_eq]
    have hmap : ∀ r : Fin 6, monExp (permMonByVert σ k) r.val = monExp k (e r).val :=
      fun r => monExp_permMonByVert σ k r
    simp_rw [hmap]
    exact Equiv.sum_comp e (fun r : Fin 6 => monExp k r.val)
  rcases checkCanonResidualL1_sound canonRes maxDeg bound hchk with ⟨hcanon_poly, hcanon_all, hl1_le⟩
  let canonKeys : Finset MonKey6 := (canonRes.map Prod.fst).toFinset
  have hmaps : ∀ m ∈ P.support, s4CanonRep (finsuppToMon m) ∈ canonKeys := by
    intro m hm
    have hcoeff_ne : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hm_eq : monToFinsupp (finsuppToMon m) = m := monToFinsupp_finsuppToMon m (hvalid_m m hm)
    rw [← hm_eq, s4_coeff_eq_canon P hinv (finsuppToMon m)] at hcoeff_ne
    have hdeg_c : monDeg6 (s4CanonRep (finsuppToMon m)) ≤ maxDeg := by
      rw [hcanon_deg]; exact hm_deg_key m hm
    rw [hmatch (s4CanonRep (finsuppToMon m)) (hcanon_valid _) hdeg_c (s4CanonRep_idempotent _).symm] at hcoeff_ne
    have hpc_ne : polyCoeff canonRes (s4CanonRep (finsuppToMon m)) ≠ 0 := fun hz => by
      rw [hz, Int.cast_zero] at hcoeff_ne; exact hcoeff_ne rfl
    have hmem_fold : ∀ (l : SparseIntPoly) (k : MonKey6) (z : Int),
        k ∉ l.map Prod.fst → l.foldl (fun acc (k', c) => if k' == k then acc + c else acc) z = z := by
      intro l k; induction l with
      | nil => intro z _; rfl
      | cons hd tl ih =>
        intro z hnm; rcases hd with ⟨k', c⟩
        simp only [List.map_cons, List.mem_cons, not_or] at hnm
        have hbf : (k' == k) = false := beq_false_of_ne (Ne.symm hnm.1)
        simp only [List.foldl_cons, hbf, Bool.false_eq_true, ↓reduceIte]
        exact ih z hnm.2
    by_contra hnot
    have hnm : s4CanonRep (finsuppToMon m) ∉ canonRes.map Prod.fst := fun h => hnot (List.mem_toFinset.mpr h)
    exact hpc_ne (hmem_fold canonRes _ 0 hnm)
  have hfib := Finset.sum_fiberwise_of_maps_to (s := P.support) (t := canonKeys)
    (g := fun m => s4CanonRep (finsuppToMon m)) (f := fun m => |P.coeff m|) hmaps
  have hfib_le : ∑ k ∈ canonKeys, ∑ m ∈ P.support with s4CanonRep (finsuppToMon m) = k, |P.coeff m| ≤
      ∑ k ∈ canonKeys, (s4OrbitSize k : ℝ) * |(polyCoeff canonRes k : ℝ)| := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_mem : k ∈ canonRes.map Prod.fst := List.mem_toFinset.mp hk
    rcases List.mem_map.mp hk_mem with ⟨⟨k', c'⟩, hkc, rfl⟩
    have hkc_info := hcanon_all (k', c') hkc
    have hconst : ∑ m ∈ P.support with s4CanonRep (finsuppToMon m) = k', |P.coeff m| =
        ((P.support.filter fun m => s4CanonRep (finsuppToMon m) = k').card : ℝ) * |(polyCoeff canonRes k' : ℝ)| := by
      have hterm : ∀ m ∈ P.support.filter (fun m => s4CanonRep (finsuppToMon m) = k'),
          |P.coeff m| = |(polyCoeff canonRes k' : ℝ)| := by
        intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmS, hrep⟩
        have hm_eq := monToFinsupp_finsuppToMon m (hvalid_m m hmS)
        rw [← hm_eq, s4_coeff_eq_canon P hinv (finsuppToMon m), hrep,
            hmatch k' hkc_info.1 hkc_info.2.2 hkc_info.2.1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hcard_le : (P.support.filter fun m => s4CanonRep (finsuppToMon m) = k').card ≤ s4OrbitSize k' := by
      have hsub_orb : (P.support.filter fun m => s4CanonRep (finsuppToMon m) = k').image finsuppToMon ⊆
          (s4Orbit k').toFinset := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨m, hm, rfl⟩
        rcases Finset.mem_filter.mp hm with ⟨hmS, hrep⟩
        rcases mem_s4Orbit_exists_perm (finsuppToMon m) k' (by rw [← hrep]; exact s4CanonRep_mem_s4Orbit _) with ⟨σ, hσ, hEq⟩
        have hσi : invertVertPerm σ ∈ allS4VertPerms := of_decide_eq_true (List.all_eq_true.mp edgePerm_mem_s4_inv σ hσ)
        have hperm_inv : permMonByVert (invertVertPerm σ) k' = finsuppToMon m := by
          have hvk := hm_valid_key m hmS
          apply monToFinsupp_injective_valid (isValidMonKey6_permMonByVert _ _) hvk
          ext r; simp only [monToFinsupp_apply]
          rw [← hEq, monExp_permMonByVert (invertVertPerm σ) _ r, monExp_permMonByVert σ _ _]
          have hlinv := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp (List.all_eq_true.mp edgePerm_inv_all σ hσ) r (List.mem_finRange r))).1
          rw [hlinv]
        rw [List.mem_toFinset, mem_s4Orbit_iff]
        exact ⟨invertVertPerm σ, hσi, hperm_inv⟩
      have hinj : Set.InjOn finsuppToMon (P.support.filter fun m => s4CanonRep (finsuppToMon m) = k') := by
        intro m1 hm1 m2 hm2 heq
        have h1 := monToFinsupp_finsuppToMon m1 (hvalid_m m1 (Finset.mem_filter.mp hm1).1)
        have h2 := monToFinsupp_finsuppToMon m2 (hvalid_m m2 (Finset.mem_filter.mp hm2).1)
        rw [← h1, ← h2, heq]
      calc (P.support.filter fun m => s4CanonRep (finsuppToMon m) = k').card
          = ((P.support.filter fun m => s4CanonRep (finsuppToMon m) = k').image finsuppToMon).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (s4Orbit k').toFinset.card := Finset.card_le_card hsub_orb
        _ ≤ (s4Orbit k').length := List.toFinset_card_le _
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (abs_nonneg _)
  -- 4. Connect ∑ k ∈ canonKeys, s4OrbitSize k * |polyCoeff canonRes k| to canonRes.foldl ≤ bound!
  have hsum_canon : ∑ k ∈ canonKeys, (s4OrbitSize k : ℝ) * |(polyCoeff canonRes k : ℝ)| =
      ((canonRes.foldl (fun acc (k, c) => acc + s4OrbitSize k * c.natAbs) 0 : Nat) : ℝ) := by
    have haux : ∀ (l : SparseIntPoly) (prev : MonKey6),
        isCanonicalPolyAux prev l = true →
        (∀ t ∈ l, prev < t.1) ∧ (l.map Prod.fst).Nodup ∧
        (∀ k c, (k, c) ∈ l → polyCoeff l k = c) := by
      intro l; induction l with
      | nil => intro _ _; exact ⟨fun _ h => by contradiction, List.nodup_nil, fun _ _ h => by contradiction⟩
      | cons hd tl ih =>
        intro prev hca; rcases hd with ⟨k, c⟩
        unfold isCanonicalPolyAux at hca; simp only [Bool.and_eq_true, decide_eq_true_eq] at hca
        rcases ih k hca.2 with ⟨hlt_tl, hnd_tl, hpc_tl⟩
        have hlt_all : ∀ t ∈ (k, c) :: tl, prev < t.1 := fun t ht => by
          cases ht with
          | head => exact hca.1.1
          | tail _ hm => exact Nat.lt_trans hca.1.1 (hlt_tl t hm)
        have hk_not_tl : k ∉ tl.map Prod.fst := fun hm => by
          rcases List.mem_map.mp hm with ⟨t, ht, htk⟩
          have h1 := hlt_tl t ht; exact absurd htk (Nat.ne_of_gt h1)
        have hnd : ((k, c) :: tl |>.map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hk_not_tl, hnd_tl⟩
        have hfold_none : ∀ (u : SparseIntPoly) (q : MonKey6) (z : Int), q ∉ u.map Prod.fst →
            u.foldl (fun acc (k', c') => if k' == q then acc + c' else acc) z = z := fun u q => by
          induction u with
          | nil => intro z _; rfl
          | cons hu tu ihu =>
            intro z hnm; rcases hu with ⟨ku, cu⟩
            simp only [List.map_cons, List.mem_cons, not_or] at hnm
            have hbf : (ku == q) = false := beq_false_of_ne (Ne.symm hnm.1)
            simp only [List.foldl_cons, hbf, Bool.false_eq_true, ↓reduceIte]; exact ihu z hnm.2
        have hpc : ∀ q v, (q, v) ∈ (k, c) :: tl → polyCoeff ((k, c) :: tl) q = v := by
          intro q v hqv; unfold polyCoeff; simp only [List.foldl_cons]
          cases hqv with
          | head =>
            simp only [beq_self_eq_true, ↓reduceIte, Int.zero_add]
            exact hfold_none tl k c hk_not_tl
          | tail _ htl =>
            have hne : k ≠ q := Nat.ne_of_lt (hlt_tl (q, v) htl)
            have hbf : (k == q) = false := beq_false_of_ne hne
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            exact hpc_tl q v htl
        exact ⟨hlt_all, hnd, hpc⟩
    have hcanon_props : (canonRes.map Prod.fst).Nodup ∧ ∀ k c, (k, c) ∈ canonRes → polyCoeff canonRes k = c := by
      cases hcr : canonRes with
      | nil => exact ⟨List.nodup_nil, fun _ _ h => by contradiction⟩
      | cons hd tl =>
        rw [hcr] at hcanon_poly
        rcases hd with ⟨k, c⟩
        unfold isCanonicalPoly at hcanon_poly
        have hsp := Bool.and_eq_true _ _ |>.mp hcanon_poly
        rcases haux tl k hsp.2 with ⟨hlt_tl, hnd_tl, hpc_tl⟩
        have hk_not_tl : k ∉ tl.map Prod.fst := fun hm => by
          rcases List.mem_map.mp hm with ⟨t, ht, htk⟩
          have h1 := hlt_tl t ht; exact absurd htk (Nat.ne_of_gt h1)
        have hfold_none : ∀ (u : SparseIntPoly) (q : MonKey6) (z : Int), q ∉ u.map Prod.fst →
            u.foldl (fun acc (k', c') => if k' == q then acc + c' else acc) z = z := fun u q => by
          induction u with
          | nil => intro z _; rfl
          | cons hu tu ihu =>
            intro z hnm; rcases hu with ⟨ku, cu⟩
            simp only [List.map_cons, List.mem_cons, not_or] at hnm
            have hbf : (ku == q) = false := beq_false_of_ne (Ne.symm hnm.1)
            simp only [List.foldl_cons, hbf, Bool.false_eq_true, ↓reduceIte]; exact ihu z hnm.2
        refine ⟨List.nodup_cons.mpr ⟨hk_not_tl, hnd_tl⟩, fun q v hqv => ?_⟩
        unfold polyCoeff; simp only [List.foldl_cons]
        cases hqv with
        | head => simp only [beq_self_eq_true, ↓reduceIte, Int.zero_add]; exact hfold_none tl k c hk_not_tl
        | tail _ htl =>
          have hne : k ≠ q := Nat.ne_of_lt (hlt_tl (q, v) htl)
          have hbf : (k == q) = false := beq_false_of_ne hne
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]; exact hpc_tl q v htl
    have hfold_sum : ∀ (l : SparseIntPoly) (z : Nat),
        ((l.foldl (fun acc (k, c) => acc + s4OrbitSize k * c.natAbs) z : Nat) : ℝ) =
        (z : ℝ) + (l.map fun (k, c) => (s4OrbitSize k : ℝ) * |(c : ℝ)|).sum := by
      intro l; induction l with
      | nil => intro z; simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
      | cons hd tl ih =>
        intro z; rcases hd with ⟨k, c⟩
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Nat.cast_add, Nat.cast_mul]
        have hc : |(c : ℝ)| = (c.natAbs : ℝ) := by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
        rw [hc]; ring
    rw [hfold_sum canonRes 0, Nat.cast_zero, zero_add]
    have hlist_sum : ∑ k ∈ canonKeys, (s4OrbitSize k : ℝ) * |(polyCoeff canonRes k : ℝ)| =
        ((canonRes.map Prod.fst).map fun k => (s4OrbitSize k : ℝ) * |(polyCoeff canonRes k : ℝ)|).sum := by
      unfold canonKeys
      rw [List.sum_toFinset _ hcanon_props.1]
    rw [hlist_sum, List.map_map]
    congr 1; refine List.map_congr_left fun t ht => ?_
    rcases t with ⟨k, c⟩; simp only [Function.comp_apply, hcanon_props.2 k c ht]
  have hbdR : ((canonRes.foldl (fun acc (k, c) => acc + s4OrbitSize k * c.natAbs) 0 : Nat) : ℝ) ≤ (bound : ℝ) := by
    exact_mod_cast hl1_le
  calc |MvPolynomial.eval x P|
      ≤ ∑ m ∈ P.support, |P.coeff m| := htri
    _ = ∑ k ∈ canonKeys, ∑ m ∈ P.support with s4CanonRep (finsuppToMon m) = k, |P.coeff m| := hfib.symm
    _ ≤ ∑ k ∈ canonKeys, (s4OrbitSize k : ℝ) * |(polyCoeff canonRes k : ℝ)| := hfib_le
    _ = ((canonRes.foldl (fun acc (k, c) => acc + s4OrbitSize k * c.natAbs) 0 : Nat) : ℝ) := hsum_canon
    _ ≤ (bound : ℝ) := hbdR

/-! ## 5. Single-Source-of-Truth Bucket-to-Basis & `S_4` Prefactor Convolution Checkers (Seals B7 & B8!) -/

/-- Pack 4 outer exponents `(e2, e3, e4, e5)` into a `Nat` key (aligned at bit 16 of `MonKey6`!). -/
def packG4Key (e2 e3 e4 e5 : Nat) : Nat :=
  (e2 <<< 16) + (e3 <<< 24) + (e4 <<< 32) + (e5 <<< 40)

/-- Full `MonKey6` reconstructed from `g4Key` + `(e0, e1)`. -/
def mkG4MonKey (g4Key e0 e1 : Nat) : MonKey6 :=
  e0 + (e1 <<< 8) + g4Key

/-- Check that every bucket `(g4Key, entries)` in `g4Buckets` reconstructs the EXACT
    `basis : Nat → SparseIntPoly` verified by `S4Equiv` (ZERO duplicate `bkt_*` tables — seals B7!). -/
def reconstructBasisFromBuckets (_s : Nat) (g4Buckets : List (Nat × List G4MonEntry)) (row : Nat) : SparseIntPoly :=
  let raw := g4Buckets.foldl (fun acc (g4Key, entries) =>
    entries.foldl (fun acc2 (e0, e1, colP) =>
      let mk := mkG4MonKey g4Key e0 e1
      colP.foldl (fun acc3 (r, c) => if r == row then (mk, c) :: acc3 else acc3) acc2) acc) []
  normalizePoly raw

/-- Single-pass `O(nnz)` bucket-to-row-array inversion (replaces `O(s * nnz)` scanning!). -/
def bucketsToRowArray (s : Nat) (g4Buckets : List (Nat × List G4MonEntry)) : Array SparseIntPoly :=
  g4Buckets.foldl (fun arr (g4Key, entries) =>
    entries.foldl (fun arr2 (e0, e1, colP) =>
      let mk := mkG4MonKey g4Key e0 e1
      colP.foldl (fun arr3 (r, c) =>
        if h : r < arr3.size then arr3.set r ((mk, c) :: arr3[r]) h else arr3) arr2) arr)
    (Array.replicate s [])

private theorem bucketsToRowArray_size_and_get (s : Nat) (g4Buckets : List (Nat × List G4MonEntry))
    (row : Nat) (hrow : row < s) :
    (bucketsToRowArray s g4Buckets).size = s ∧
    (bucketsToRowArray s g4Buckets).getD row [] =
      g4Buckets.foldl (fun acc (g4Key, entries) =>
        entries.foldl (fun acc2 (e0, e1, colP) =>
          let mk := mkG4MonKey g4Key e0 e1
          colP.foldl (fun acc3 (r, c) => if r == row then (mk, c) :: acc3 else acc3) acc2) acc) [] := by
  have hcol : ∀ (mk : MonKey6) (colP : List (Nat × Int)) (arr : Array SparseIntPoly),
      arr.size = s →
      (colP.foldl (fun a (r, c) => if h : r < a.size then a.set r ((mk, c) :: a[r]) h else a) arr).size = s ∧
      (colP.foldl (fun a (r, c) => if h : r < a.size then a.set r ((mk, c) :: a[r]) h else a) arr).getD row [] =
        colP.foldl (fun acc (r, c) => if r == row then (mk, c) :: acc else acc) (arr.getD row []) := by
    intro mk colP
    induction colP with
    | nil => intro arr hs; exact ⟨hs, rfl⟩
    | cons hd tl ih =>
      intro arr hs; rcases hd with ⟨r, c⟩
      simp only [List.foldl_cons]
      by_cases hr : r < arr.size
      · simp only [hr, ↓reduceDIte]
        have hs' : (arr.set r ((mk, c) :: arr[r]) hr).size = s := by rw [Array.size_set, hs]
        have hstep := ih (arr.set r ((mk, c) :: arr[r]) hr) hs'
        refine ⟨hstep.1, ?_⟩
        rw [hstep.2]
        have hget : (arr.set r ((mk, c) :: arr[r]) hr).getD row [] =
            if r == row then (mk, c) :: arr.getD row [] else arr.getD row [] := by
          have hrow_arr : row < arr.size := hs ▸ hrow
          have hrow_set : row < (arr.set r ((mk, c) :: arr[r]) hr).size := hs' ▸ hrow
          simp only [Array.getD, hrow_set, hrow_arr, ↓reduceDIte]
          by_cases heq : r = row
          · subst heq; simp [Array.getElem_set_self]
          · have hbf : (r == row) = false := beq_false_of_ne heq
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            exact Array.getElem_set_ne hr hrow_arr heq
        rw [hget]
      · simp only [hr, ↓reduceDIte]
        have hne : r ≠ row := fun h => hr (by omega)
        have hbf : (r == row) = false := beq_false_of_ne hne
        simpa [hbf] using ih arr hs
  have hent : ∀ (g4Key : Nat) (entries : List G4MonEntry) (arr : Array SparseIntPoly),
      arr.size = s →
      (entries.foldl (fun arr2 (e0, e1, colP) =>
        let mk := mkG4MonKey g4Key e0 e1
        colP.foldl (fun arr3 (r, c) => if h : r < arr3.size then arr3.set r ((mk, c) :: arr3[r]) h else arr3) arr2) arr).size = s ∧
      (entries.foldl (fun arr2 (e0, e1, colP) =>
        let mk := mkG4MonKey g4Key e0 e1
        colP.foldl (fun arr3 (r, c) => if h : r < arr3.size then arr3.set r ((mk, c) :: arr3[r]) h else arr3) arr2) arr).getD row [] =
        entries.foldl (fun acc2 (e0, e1, colP) =>
          let mk := mkG4MonKey g4Key e0 e1
          colP.foldl (fun acc3 (r, c) => if r == row then (mk, c) :: acc3 else acc3) acc2) (arr.getD row []) := by
    intro g4Key entries
    induction entries with
    | nil => intro arr hs; exact ⟨hs, rfl⟩
    | cons hd tl ih =>
      intro arr hs; rcases hd with ⟨e0, e1, colP⟩
      simp only [List.foldl_cons]
      have h1 := hcol (mkG4MonKey g4Key e0 e1) colP arr hs
      have h2 := ih _ h1.1
      rw [h1.2] at h2
      exact h2
  have hbkt : ∀ (bkts : List (Nat × List G4MonEntry)) (arr : Array SparseIntPoly),
      arr.size = s →
      (bkts.foldl (fun a (g4Key, entries) =>
        entries.foldl (fun arr2 (e0, e1, colP) =>
          let mk := mkG4MonKey g4Key e0 e1
          colP.foldl (fun arr3 (r, c) => if h : r < arr3.size then arr3.set r ((mk, c) :: arr3[r]) h else arr3) arr2) a) arr).size = s ∧
      (bkts.foldl (fun a (g4Key, entries) =>
        entries.foldl (fun arr2 (e0, e1, colP) =>
          let mk := mkG4MonKey g4Key e0 e1
          colP.foldl (fun arr3 (r, c) => if h : r < arr3.size then arr3.set r ((mk, c) :: arr3[r]) h else arr3) arr2) a) arr).getD row [] =
        bkts.foldl (fun acc (g4Key, entries) =>
          entries.foldl (fun acc2 (e0, e1, colP) =>
            let mk := mkG4MonKey g4Key e0 e1
            colP.foldl (fun acc3 (r, c) => if r == row then (mk, c) :: acc3 else acc3) acc2) acc) (arr.getD row []) := by
    intro bkts
    induction bkts with
    | nil => intro arr hs; exact ⟨hs, rfl⟩
    | cons hd tl ih =>
      intro arr hs; rcases hd with ⟨g4Key, entries⟩
      simp only [List.foldl_cons]
      have h1 := hent g4Key entries arr hs
      have h2 := ih _ h1.1
      rw [h1.2] at h2
      exact h2
  unfold bucketsToRowArray
  have hinit_sz : (Array.replicate s ([] : SparseIntPoly)).size = s := by simp
  have hinit_get : (Array.replicate s ([] : SparseIntPoly)).getD row [] = [] := by
    simp [Array.getD, hrow]
  have hres := hbkt g4Buckets (Array.replicate s []) hinit_sz
  rw [hinit_get] at hres
  exact hres

def checkBucketsMatchBasis (s : Nat) (g4Buckets : List (Nat × List G4MonEntry))
    (basis : Nat → SparseIntPoly) : Bool :=
  let arr := bucketsToRowArray s g4Buckets
  let rec loop : Nat → Bool
    | 0 => true
    | i + 1 => sparsePolyEq (normalizePoly (arr.getD i [])) (normalizePoly (basis i)) && loop i
  loop s

theorem checkBucketsMatchBasis_sound (s : Nat) (g4Buckets : List (Nat × List G4MonEntry))
    (basis : Nat → SparseIntPoly) (h : checkBucketsMatchBasis s g4Buckets basis = true) :
    ∀ i < s, reconstructBasisFromBuckets s g4Buckets i = normalizePoly (basis i) := by
  unfold checkBucketsMatchBasis at h
  have haux : ∀ m, checkBucketsMatchBasis.loop basis (bucketsToRowArray s g4Buckets) m = true →
      ∀ i < m, i < s → reconstructBasisFromBuckets s g4Buckets i = normalizePoly (basis i) := by
    intro m hm; induction m with
    | zero => intro _ hi _; omega
    | succ k ih =>
      unfold checkBucketsMatchBasis.loop at hm
      have hsp := Bool.and_eq_true _ _ |>.mp hm
      intro i hi his
      by_cases heq : i = k
      · subst heq
        have hEq := sparsePolyEq_sound _ _ hsp.1
        rw [reconstructBasisFromBuckets, ← (bucketsToRowArray_size_and_get s g4Buckets i his).2]
        exact hEq
      · exact ih hsp.2 i (by omega) his
  intro i hi
  exact haux s h i hi hi

/-- Subtract two `MonKey6`s componentwise if `k1 ≥ k2` in all 6 variables. -/
def monSubOpt (k1 k2 : MonKey6) : Option MonKey6 :=
  let a0 := monExp k1 0; let b0 := monExp k2 0
  let a1 := monExp k1 1; let b1 := monExp k2 1
  let a2 := monExp k1 2; let b2 := monExp k2 2
  let a3 := monExp k1 3; let b3 := monExp k2 3
  let a4 := monExp k1 4; let b4 := monExp k2 4
  let a5 := monExp k1 5; let b5 := monExp k2 5
  if b0 ≤ a0 && b1 ≤ a1 && b2 ≤ a2 && b3 ≤ a3 && b4 ≤ a4 && b5 ≤ a5 then
    some (packMon6 (a0 - b0) (a1 - b1) (a2 - b2) (a3 - b3) (a4 - b4) (a5 - b5))
  else none

/-- Binary search in a strictly sorted `BTree (MonKey6 × Int)` of size `qSz` (O(log N)!). -/
def lookupSortedTree (tree : BTree (MonKey6 × Int)) (qSz : Nat) (key : MonKey6) : Int :=
  let rec go : Nat → Nat → Nat → Int
    | 0, _, _ => 0
    | fuel + 1, lo, hi =>
      if hi ≤ lo then 0
      else
        let mid := (lo + hi) / 2
        let (km, vm) := tree.get mid qSz
        if key == km then vm
        else if key < km then go fuel lo mid
        else go fuel (mid + 1) hi
  go 16 0 qSz

/-- Fast `O(1)` witness-verified lookup of `Q[s4CanonRep diff]` in `qTree`:
    given permutation index `pid < 24` (`σ = allS4VertPerms[pid]`), checks:
    - If `qi < qSz`: `qTree.get qi qSz = (k_q, v)` AND `permMonByVert σ diff == k_q` (proving `s4CanonRep diff = k_q`!)
    - If `qi == qSz` (zero term): verifies `lookupSortedTree qTree qSz (s4CanonRep diff) == 0`! -/
def getVertPermByIdx (pid : Nat) : Nat × Nat × Nat × Nat :=
  allS4VertPerms.getD pid (0, 1, 2, 3)

def evalPrefConvAtKey (pre : SparseIntPoly) (qTree : BTree (MonKey6 × Int)) (qSz maxDegQ : Nat)
    (mk : MonKey6) (hints : List Nat) : Option Int :=
  let rec loop : SparseIntPoly → List Nat → Int → Option Int
    | [], _, acc => some acc
    | (mp, pc) :: rest, hs, acc =>
      match monSubOpt mk mp with
      | none => loop rest hs acc
      | some diff =>
        if maxDegQ < monDeg6 diff then loop rest hs acc
        else
          match hs with
          | [] => none
          | h :: hrest =>
            let qi := h / 24
            let pid := h % 24
            if qi < qSz then
              let (kq, vq) := qTree.get qi qSz
              if permMonByVert (getVertPermByIdx pid) diff == kq then
                loop rest hrest (acc + pc * vq)
              else none
            else
              let rk := s4CanonRep diff
              if lookupSortedTree qTree qSz rk == 0 then
                loop rest hrest acc
              else none
  loop pre hints 0

/-- **Single-Source-of-Truth `S_4` Prefactor Convolution Checker Over ALL Canonical Reps (Seals B8!):**
    Walks `reps` (e.g. `canonReps20`, strictly sorted) and `outPoly` (strictly sorted, nonzero terms)
    in lockstep, verifying BOTH nonzero AND zero canonical coefficients of `pre * Q` with packed
    `qi * 24 + pid` hints! ZERO duplicate `exp_v`s, ZERO disconnected `qTree`! -/
def checkS4PrefConvOverReps (pre : SparseIntPoly) (qTree : BTree (MonKey6 × Int)) (qSz maxDegQ : Nat) :
    List MonKey6 → SparseIntPoly → List (List Nat) → Bool
  | [], [], [] => true
  | mk :: rrest, outPoly, hs :: hrest =>
    match outPoly with
    | (mk', exp_v) :: orest =>
      if mk' == mk then
        (evalPrefConvAtKey pre qTree qSz maxDegQ mk hs == some exp_v) &&
        checkS4PrefConvOverReps pre qTree qSz maxDegQ rrest orest hrest
      else
        (evalPrefConvAtKey pre qTree qSz maxDegQ mk hs == some 0) &&
        checkS4PrefConvOverReps pre qTree qSz maxDegQ rrest outPoly hrest
    | [] =>
      (evalPrefConvAtKey pre qTree qSz maxDegQ mk hs == some 0) &&
      checkS4PrefConvOverReps pre qTree qSz maxDegQ rrest [] hrest
  | _, _, _ => false

/-- Build a balanced `BTree (MonKey6 × Int)` directly from a `List (MonKey6 × Int)` (ZERO separate `qTree`!). -/
def buildPolyBTree (l : SparseIntPoly) : BTree (MonKey6 × Int) :=
  let arr := l.toArray
  BTree.ofFn (fun i => arr.getD i (0, 0)) l.length

/-- Verify that `canonReps20` has all `10,791` distinct canonical reps of degree `≤ 20`
    whose `S_4` orbit sizes sum to `230,230 = Nat.choose 26 6`! -/
def checkCanonReps20Complete (reps : List MonKey6) : Bool :=
  let rec isStrict : MonKey6 → List MonKey6 → Bool
    | _, [] => true
    | prev, k :: rest => decide (prev < k) && isStrict k rest
  let strictOk := match reps with | [] => false | k :: rest => isStrict k rest
  strictOk &&
  reps.all (fun k => isValidMonKey6 k && decide (k = s4CanonRep k) && decide (monDeg6 k ≤ 20)) &&
  decide (reps.foldl (fun acc k => acc + s4OrbitSize k) 0 = 230230)

/-! ## 6. Soundness of `buildPolyBTree`, `lookupSortedTree`, `checkS4PrefConvOverReps`, and `checkCanonReps20Complete`! -/

theorem buildPolyBTree_get (l : SparseIntPoly) (i : Nat)
    (hmax : l.length ≤ 65536) (hi : i < l.length) :
    (buildPolyBTree l).get i l.length = l[i] := by
  unfold buildPolyBTree
  rw [BTree.get_ofFn _ l.length i (by omega) hmax hi]
  simp [Array.getD, hi]

/-- Strict ascending-key check (sorted with no duplicate keys). -/
def isSortedNoDup : SparseIntPoly → Bool
  | [] => true
  | (k, _) :: rest => go k rest
where
  go : MonKey6 → SparseIntPoly → Bool
    | _, [] => true
    | prev, (k, _) :: rest => decide (prev < k) && go k rest

private theorem isSortedNoDup_pairwise_lt (l : SparseIntPoly) (h : isSortedNoDup l = true) :
    l.Pairwise (fun a b => a.1 < b.1) := by
  have hgo : ∀ (prev : MonKey6) (rest : SparseIntPoly),
      isSortedNoDup.go prev rest = true →
      (∀ t ∈ rest, prev < t.1) ∧ rest.Pairwise (fun a b => a.1 < b.1) := by
    intro prev rest
    induction rest generalizing prev with
    | nil => intro _; exact ⟨by simp, List.Pairwise.nil⟩
    | cons hd tl ih =>
      intro hg; unfold isSortedNoDup.go at hg
      have hsp := Bool.and_eq_true _ _ |>.mp hg
      have hlt : prev < hd.1 := of_decide_eq_true hsp.1
      have ⟨hall, hpw⟩ := ih hd.1 hsp.2
      refine ⟨fun t ht => ?_, List.pairwise_cons.mpr ⟨hall, hpw⟩⟩
      cases ht with
      | head => exact hlt
      | tail _ htl => exact Nat.lt_trans hlt (hall t htl)
  cases l with
  | nil => exact List.Pairwise.nil
  | cons hd tl =>
    unfold isSortedNoDup at h
    have ⟨hall, hpw⟩ := hgo hd.1 tl h
    exact List.pairwise_cons.mpr ⟨hall, hpw⟩

private theorem getElem_lt_of_pairwise_lt {l : SparseIntPoly} (hpw : l.Pairwise (fun a b => a.1 < b.1))
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    l[i].1 < l[j].1 :=
  List.pairwise_iff_getElem.mp hpw i j hi hj hij

private theorem polyCoeff_foldl_shift (l : SparseIntPoly) (key : MonKey6) (acc : Int) :
    l.foldl (fun a x => if x.1 == key then a + x.2 else a) acc = acc + polyCoeff l key := by
  induction l generalizing acc with
  | nil => simp [polyCoeff]
  | cons hd tl ih =>
    unfold polyCoeff
    simp only [List.foldl_cons, ih]
    split <;> omega

private theorem polyCoeff_cons (k : MonKey6) (c : Int) (tl : SparseIntPoly) (key : MonKey6) :
    polyCoeff ((k, c) :: tl) key = (if k == key then c else 0) + polyCoeff tl key := by
  unfold polyCoeff
  simp only [List.foldl_cons, polyCoeff_foldl_shift]
  split <;> omega

private theorem polyCoeff_eq_zero_of_all_ne {l : SparseIntPoly} {key : MonKey6}
    (hall : ∀ t ∈ l, t.1 ≠ key) :
    polyCoeff l key = 0 := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rw [polyCoeff_cons, beq_false_of_ne (hall hd (List.Mem.head tl))]
    simp only [Bool.false_eq_true, ite_false, zero_add]
    exact ih (fun t ht => hall t (List.Mem.tail hd ht))

private theorem polyCoeff_of_getElem_eq {l : SparseIntPoly} (hpw : l.Pairwise (fun a b => a.1 < b.1))
    {i : Nat} (hi : i < l.length) :
    polyCoeff l l[i].1 = l[i].2 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    have hp := List.pairwise_cons.mp hpw
    cases i with
    | zero =>
      rw [List.getElem_cons_zero, polyCoeff_cons, beq_self_eq_true]
      simp only [ite_true]
      have h0 : polyCoeff tl hd.1 = 0 :=
        polyCoeff_eq_zero_of_all_ne (fun t ht => Nat.ne_of_gt (hp.1 t ht))
      rw [h0, add_zero]
    | succ j =>
      have hj : j < tl.length := by simpa using hi
      have hlt : hd.1 < tl[j].1 := hp.1 tl[j] (List.getElem_mem hj)
      rw [List.getElem_cons_succ, polyCoeff_cons, beq_false_of_ne (Nat.ne_of_lt hlt)]
      simp only [Bool.false_eq_true, ite_false, zero_add]
      exact ih hp.2 hj

private theorem polyCoeff_eq_zero_of_not_mem_range {l : SparseIntPoly} {key : MonKey6}
    (hnone : ∀ i (hi : i < l.length), l[i].1 ≠ key) :
    polyCoeff l key = 0 := by
  apply polyCoeff_eq_zero_of_all_ne
  intro t ht
  rcases List.getElem_of_mem ht with ⟨i, hi, rfl⟩
  exact hnone i hi

theorem lookupSortedTree_sound (l : SparseIntPoly) (key : MonKey6)
    (hsort : isSortedNoDup l = true) (hmax : l.length < 65536) :
    lookupSortedTree (buildPolyBTree l) l.length key = polyCoeff l key := by
  have hpw := isSortedNoDup_pairwise_lt l hsort
  have hgo : ∀ fuel lo hi, lo ≤ hi → hi ≤ l.length → hi - lo < 2 ^ fuel →
      (∀ i (hi' : i < l.length), i < lo → l[i].1 < key) →
      (∀ i (hi' : i < l.length), hi ≤ i → key < l[i].1) →
      lookupSortedTree.go (buildPolyBTree l) l.length key fuel lo hi = polyCoeff l key := by
    intro fuel; induction fuel with
    | zero =>
      intro lo hi hle hhi hlen hlo hhi_gt
      have heq : hi = lo := by simp at hlen; omega
      unfold lookupSortedTree.go
      have hnone : ∀ i (hi' : i < l.length), l[i].1 ≠ key := by
        intro i hi'
        by_cases h1 : i < lo
        · exact Nat.ne_of_lt (hlo i hi' h1)
        · exact Nat.ne_of_gt (hhi_gt i hi' (by omega))
      exact (polyCoeff_eq_zero_of_not_mem_range hnone).symm
    | succ f ih =>
      intro lo hi hle hhi hlen hlo hhi_gt
      unfold lookupSortedTree.go
      by_cases hemp : hi ≤ lo
      · simp only [hemp, ite_true]
        have hnone : ∀ i (hi' : i < l.length), l[i].1 ≠ key := by
          intro i hi'
          by_cases h1 : i < lo
          · exact Nat.ne_of_lt (hlo i hi' h1)
          · exact Nat.ne_of_gt (hhi_gt i hi' (by omega))
        exact (polyCoeff_eq_zero_of_not_mem_range hnone).symm
      · simp only [hemp, ite_false]
        let mid := (lo + hi) / 2
        have hmid_lo : lo ≤ mid := by omega
        have hmid_hi : mid < hi := by omega
        have hmid_lt : mid < l.length := by omega
        rw [buildPolyBTree_get l mid (by omega) hmid_lt]
        by_cases heq : key = l[mid].1
        · simp only [heq, beq_self_eq_true, ite_true]
          exact (polyCoeff_of_getElem_eq hpw hmid_lt).symm
        · simp only [beq_false_of_ne heq, Bool.false_eq_true, ite_false]
          have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ, Nat.mul_comm]
          by_cases hlt : key < l[mid].1
          · simp only [hlt, ite_true]
            refine ih lo mid hmid_lo (by omega) (by omega) hlo fun i hi' hge => ?_
            by_cases hm : i = mid
            · subst hm; exact hlt
            · exact Nat.lt_trans hlt (getElem_lt_of_pairwise_lt hpw hmid_lt hi' (by omega))
          · simp only [hlt, ite_false]
            have hgt : l[mid].1 < key := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
            refine ih (mid + 1) hi (by omega) hhi (by omega) (fun i hi' hlti => ?_) hhi_gt
            by_cases hm : i = mid
            · subst hm; exact hgt
            · exact Nat.lt_trans (getElem_lt_of_pairwise_lt hpw hi' hmid_lt (by omega)) hgt
  unfold lookupSortedTree
  exact hgo 16 0 l.length (Nat.zero_le _) (le_refl _) (by simpa using hmax)
    (fun i _ hi => by omega) (fun i hi' hge => by omega)

private theorem getVertPermByIdx_mem (pid : Nat) (h : pid < 24) :
    getVertPermByIdx pid ∈ allS4VertPerms := by
  have hall : (List.range 24).all (fun i => decide (getVertPermByIdx i ∈ allS4VertPerms)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall pid (List.mem_range.mpr h))

private theorem monSubOpt_spec (mk mp : MonKey6)
    (_hmk : isValidMonKey6 mk = true) (_hmp : isValidMonKey6 mp = true) :
    match monSubOpt mk mp with
    | none => ¬ (monToFinsupp mp ≤ monToFinsupp mk)
    | some diff =>
      isValidMonKey6 diff = true ∧
      monToFinsupp mp ≤ monToFinsupp mk ∧
      monToFinsupp diff = monToFinsupp mk - monToFinsupp mp := by
  unfold monSubOpt; dsimp only
  have hle_iff : (monExp mp 0 ≤ monExp mk 0 && monExp mp 1 ≤ monExp mk 1 &&
      monExp mp 2 ≤ monExp mk 2 && monExp mp 3 ≤ monExp mk 3 &&
      monExp mp 4 ≤ monExp mk 4 && monExp mp 5 ≤ monExp mk 5) = true ↔
      monToFinsupp mp ≤ monToFinsupp mk := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Finsupp.le_def, monToFinsupp_apply]
    constructor
    · intro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ r
      fin_cases r <;> assumption
    · intro h
      exact ⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩
  by_cases hc : (decide (monExp mp 0 ≤ monExp mk 0) && decide (monExp mp 1 ≤ monExp mk 1) &&
      decide (monExp mp 2 ≤ monExp mk 2) && decide (monExp mp 3 ≤ monExp mk 3) &&
      decide (monExp mp 4 ≤ monExp mk 4) && decide (monExp mp 5 ≤ monExp mk 5)) = true
  · simp only [hc, ite_true]
    have hle := hle_iff.mp hc
    refine ⟨isValidMonKey6_packMon6 _ _ _ _ _ _ (by have := monExp_lt_256 mk 0; omega)
      (by have := monExp_lt_256 mk 1; omega) (by have := monExp_lt_256 mk 2; omega)
      (by have := monExp_lt_256 mk 3; omega) (by have := monExp_lt_256 mk 4; omega)
      (by have := monExp_lt_256 mk 5; omega), hle, ?_⟩
    have hm := monExp_packMon6 (monExp mk 0 - monExp mp 0) (monExp mk 1 - monExp mp 1)
      (monExp mk 2 - monExp mp 2) (monExp mk 3 - monExp mp 3)
      (monExp mk 4 - monExp mp 4) (monExp mk 5 - monExp mp 5)
      (by have := monExp_lt_256 mk 0; omega) (by have := monExp_lt_256 mk 1; omega)
      (by have := monExp_lt_256 mk 2; omega) (by have := monExp_lt_256 mk 3; omega)
      (by have := monExp_lt_256 mk 4; omega) (by have := monExp_lt_256 mk 5; omega)
    ext r
    simp only [Finsupp.coe_tsub, Pi.sub_apply, monToFinsupp_apply]
    fin_cases r
    · exact hm.1
    · exact hm.2.1
    · exact hm.2.2.1
    · exact hm.2.2.2.1
    · exact hm.2.2.2.2.1
    · exact hm.2.2.2.2.2
  · simp only [hc]
    intro hle; exact hc (hle_iff.mpr hle)

private theorem coeff_monomial_mul_ite (a b : Fin 6 →₀ ℕ) (c : ℝ) (Q : MvPolynomial (Fin 6) ℝ) :
    (MvPolynomial.monomial a c * Q).coeff b =
      if a ≤ b then c * Q.coeff (b - a) else 0 := by
  by_cases hle : a ≤ b
  · simp only [hle, ite_true]
    have hadd : b = a + (b - a) := (add_tsub_cancel_of_le hle).symm
    conv_lhs => rw [hadd]
    exact MvPolynomial.coeff_monomial_mul (b - a) a c Q
  · simp only [hle, ite_false]
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = b := Finset.mem_antidiagonal.mp hx
    by_cases hxa : a = x.1
    · subst hxa; exact absurd (hsum ▸ le_self_add) hle
    · simp [MvPolynomial.coeff_monomial, hxa]

private theorem permMonByVert_deg_eq (σ : Nat × Nat × Nat × Nat) (hσ : σ ∈ allS4VertPerms) (k : MonKey6) :
    monDeg6 (permMonByVert σ k) = monDeg6 k := by
  have hinv := List.all_eq_true.mp edgePerm_inv_all σ hσ
  have hleft : ∀ r : Fin 6, edgePermOfVert σ (edgePermOfVert (invertVertPerm σ) r) = r := fun r =>
    of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hinv r (List.mem_finRange r))).1
  have hright : ∀ r : Fin 6, edgePermOfVert (invertVertPerm σ) (edgePermOfVert σ r) = r := fun r =>
    of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hinv r (List.mem_finRange r))).2
  let e : Fin 6 ≃ Fin 6 := ⟨edgePermOfVert σ, edgePermOfVert (invertVertPerm σ), hright, hleft⟩
  have hsum_eq : ∑ r : Fin 6, monExp (permMonByVert σ k) r.val = ∑ r : Fin 6, monExp k r.val :=
    calc ∑ r : Fin 6, monExp (permMonByVert σ k) r.val
        = ∑ r : Fin 6, monExp k (e r).val := Finset.sum_congr rfl fun r _ => monExp_permMonByVert _ _ r
      _ = ∑ r : Fin 6, monExp k r.val := Equiv.sum_comp e (fun r : Fin 6 => monExp k r.val)
  have h1' : ∑ r : Fin 6, monExp (permMonByVert σ k) r.val = monDeg6 (permMonByVert σ k) := by
    simp only [Fin.sum_univ_six, monDeg6, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
      show (5 : Fin 6).val = 5 from rfl]
  have h2' : ∑ r : Fin 6, monExp k r.val = monDeg6 k := by
    simp only [Fin.sum_univ_six, monDeg6, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
      show (5 : Fin 6).val = 5 from rfl]
  omega

theorem evalPrefConvAtKey_sound (pre : SparseIntPoly) (qExpected : SparseIntPoly) (maxDegQ : Nat)
    (Q : MvPolynomial (Fin 6) ℝ)
    (hq_sort : isSortedNoDup qExpected = true) (hq_len : qExpected.length < 65536)
    (hq_canon : ∀ t ∈ qExpected, isValidMonKey6 t.1 = true ∧ t.1 = s4CanonRep t.1)
    (hQ_deg : ∀ m ∈ Q.support, ∑ r : Fin 6, m r ≤ maxDegQ)
    (hQ_inv : ∀ σ ∈ allS4VertPerms, ∀ x : Fin 6 → ℝ, MvPolynomial.eval (permVec6 σ x) Q = MvPolynomial.eval x Q)
    (hQ_match : ∀ k : MonKey6, isValidMonKey6 k = true → monDeg6 k ≤ maxDegQ → k = s4CanonRep k →
      Q.coeff (monToFinsupp k) = (polyCoeff qExpected k : ℝ))
    (hpre_valid : ∀ t ∈ pre, isValidMonKey6 t.1 = true)
    (mk : MonKey6) (hmk : isValidMonKey6 mk = true)
    (hints : List Nat) (outVal : Int)
    (hchk : evalPrefConvAtKey pre (buildPolyBTree qExpected) qExpected.length maxDegQ mk hints = some outVal) :
    (toMvPolyR pre * Q).coeff (monToFinsupp mk) = (outVal : ℝ) := by
  have hpw := isSortedNoDup_pairwise_lt qExpected hq_sort
  have hloop : ∀ (ps : SparseIntPoly) (hs : List Nat) (acc : Int),
      (∀ t ∈ ps, isValidMonKey6 t.1 = true) →
      evalPrefConvAtKey.loop (buildPolyBTree qExpected) qExpected.length maxDegQ mk ps hs acc = some outVal →
      (acc : ℝ) + (toMvPolyR ps * Q).coeff (monToFinsupp mk) = (outVal : ℝ) := by
    intro ps; induction ps with
    | nil =>
      intro hs acc _ hrun
      unfold evalPrefConvAtKey.loop at hrun
      have heq : acc = outVal := Option.some.inj hrun
      subst heq; simp [toMvPolyR]
    | cons hd tl ih =>
      rcases hd with ⟨mp, pc⟩
      intro hs acc hval hrun
      have hmp : isValidMonKey6 mp = true := hval (mp, pc) (List.Mem.head tl)
      have htl : ∀ t ∈ tl, isValidMonKey6 t.1 = true := fun t ht => hval t (List.Mem.tail _ ht)
      have hmul_step : (toMvPolyR ((mp, pc) :: tl) * Q).coeff (monToFinsupp mk) =
          (MvPolynomial.monomial (monToFinsupp mp) (pc : ℝ) * Q).coeff (monToFinsupp mk) +
          (toMvPolyR tl * Q).coeff (monToFinsupp mk) := by
        simp only [toMvPolyR, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      rw [hmul_step, coeff_monomial_mul_ite]
      unfold evalPrefConvAtKey.loop at hrun
      have hspec := monSubOpt_spec mk mp hmk hmp
      cases hsub : monSubOpt mk mp with
      | none =>
        rw [hsub] at hspec hrun
        simp only [hspec, ite_false, zero_add]
        exact ih hs acc htl hrun
      | some diff =>
        rw [hsub] at hspec hrun
        rcases hspec with ⟨hdiff_val, hle, hdiff_eq⟩
        simp only [hle, ite_true, ← hdiff_eq]
        by_cases hdeg : maxDegQ < monDeg6 diff
        · simp only [hdeg, ite_true] at hrun
          have hq0 : Q.coeff (monToFinsupp diff) = 0 := by
            by_contra hne
            have hmem : monToFinsupp diff ∈ Q.support := MvPolynomial.mem_support_iff.mpr hne
            have hdle := hQ_deg (monToFinsupp diff) hmem
            have hdeq : ∑ r : Fin 6, (monToFinsupp diff) r = monDeg6 diff := by
              simp only [Fin.sum_univ_six, monToFinsupp_apply, monDeg6, Fin.val_zero, Fin.val_one,
                Fin.val_two, show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
                show (5 : Fin 6).val = 5 from rfl]
            omega
          rw [hq0, mul_zero, zero_add]
          exact ih hs acc htl hrun
        · simp only [hdeg, ite_false] at hrun
          cases hs with
          | nil => simp at hrun
          | cons h hrest =>
            dsimp only at hrun
            set qi := h / 24
            set pid := h % 24
            have hpid_lt : pid < 24 := Nat.mod_lt h (by omega)
            by_cases hqi : qi < qExpected.length
            · simp only [hqi, ite_true] at hrun
              rw [buildPolyBTree_get qExpected qi (by omega) hqi] at hrun
              split at hrun
              · next hpm =>
                have hperm_eq : permMonByVert (getVertPermByIdx pid) diff = qExpected[qi].1 :=
                  beq_iff_eq.mp hpm
                have hσ_mem : getVertPermByIdx pid ∈ allS4VertPerms := getVertPermByIdx_mem pid hpid_lt
                have hkq_canon := hq_canon qExpected[qi] (List.getElem_mem hqi)
                have hQ_eq : Q.coeff (monToFinsupp diff) = (qExpected[qi].2 : ℝ) := by
                  have h1 := coeff_permMvPoly_of_s4_inv Q hQ_inv (getVertPermByIdx pid) hσ_mem diff
                  rw [hperm_eq] at h1
                  have hdeg_kq : monDeg6 qExpected[qi].1 ≤ maxDegQ := by
                    rw [← hperm_eq, permMonByVert_deg_eq _ hσ_mem diff]; omega
                  rw [← h1, hQ_match qExpected[qi].1 hkq_canon.1 hdeg_kq hkq_canon.2,
                      polyCoeff_of_getElem_eq hpw hqi]
                rw [hQ_eq]
                have hrec := ih hrest (acc + pc * qExpected[qi].2) htl hrun
                push_cast at hrec
                linarith
              · simp at hrun
            · simp only [hqi, ite_false] at hrun
              split at hrun
              · next hlk =>
                have hlk0 : lookupSortedTree (buildPolyBTree qExpected) qExpected.length (s4CanonRep diff) = 0 :=
                  beq_iff_eq.mp hlk
                have hpc0 : polyCoeff qExpected (s4CanonRep diff) = 0 := by
                  rw [← lookupSortedTree_sound qExpected (s4CanonRep diff) hq_sort (by omega)]
                  exact hlk0
                have hQ_eq : Q.coeff (monToFinsupp diff) = 0 := by
                  rw [s4_coeff_eq_canon Q hQ_inv diff]
                  have hcan_val : isValidMonKey6 (s4CanonRep diff) = true := by
                    rcases mem_s4Orbit_exists_perm diff (s4CanonRep diff) (s4CanonRep_mem_s4Orbit diff) with ⟨σ, _, hEq⟩
                    rw [← hEq]; exact isValidMonKey6_permMonByVert σ diff
                  have hcan_deg : monDeg6 (s4CanonRep diff) ≤ maxDegQ := by
                    rcases mem_s4Orbit_exists_perm diff (s4CanonRep diff) (s4CanonRep_mem_s4Orbit diff) with ⟨σ, hσ, hEq⟩
                    rw [← hEq, permMonByVert_deg_eq σ hσ diff]; omega
                  rw [hQ_match (s4CanonRep diff) hcan_val hcan_deg (s4CanonRep_idempotent diff).symm, hpc0]
                  simp
                rw [hQ_eq, mul_zero, zero_add]
                exact ih hrest acc htl hrun
              · simp at hrun
  have h0 := hloop pre hints 0 hpre_valid hchk
  simpa using h0

private theorem checkS4PrefConvOverReps_out_subset (pre : SparseIntPoly)
    (qTree : BTree (MonKey6 × Int)) (qSz maxDegQ : Nat)
    (rs : List MonKey6) (o : SparseIntPoly) (hs_all : List (List Nat))
    (hc : checkS4PrefConvOverReps pre qTree qSz maxDegQ rs o hs_all = true) :
    ∀ t ∈ o, t.1 ∈ rs := by
  induction rs generalizing o hs_all with
  | nil =>
    cases o with
    | nil => intro _ ht; simp at ht
    | cons _ _ => cases hs_all <;> simp [checkS4PrefConvOverReps] at hc
  | cons r2 rrest2 ih2 =>
    cases hs_all with
    | nil => simp [checkS4PrefConvOverReps] at hc
    | cons hs2 hrest2 =>
      intro t ht
      unfold checkS4PrefConvOverReps at hc
      cases o with
      | nil => simp at ht
      | cons oh ot =>
        rcases oh with ⟨mk', exp_v⟩
        dsimp only at hc
        split at hc
        · next heq =>
          have hsp := Bool.and_eq_true _ _ |>.mp hc
          cases ht with
          | head =>
            have h1 : mk' = r2 := beq_iff_eq.mp heq
            rw [h1]; exact List.Mem.head rrest2
          | tail _ htt => exact List.Mem.tail r2 (ih2 ot hrest2 hsp.2 t htt)
        · have hsp := Bool.and_eq_true _ _ |>.mp hc
          exact List.Mem.tail r2 (ih2 ((mk', exp_v) :: ot) hrest2 hsp.2 t ht)

private theorem checkS4PrefConvOverReps_mem_outPoly (pre : SparseIntPoly)
    (qTree : BTree (MonKey6 × Int)) (qSz maxDegQ : Nat)
    (reps : List MonKey6) (outPoly : SparseIntPoly) (hints : List (List Nat))
    (hreps_pw : reps.Pairwise (· < ·))
    (hout_pw : outPoly.Pairwise (fun a b => a.1 < b.1))
    (hchk : checkS4PrefConvOverReps pre qTree qSz maxDegQ reps outPoly hints = true) :
    ∀ mk ∈ reps, ∃ hs, evalPrefConvAtKey pre qTree qSz maxDegQ mk hs = some (polyCoeff outPoly mk) := by
  induction reps generalizing outPoly hints with
  | nil => intro _ hm; simp at hm
  | cons r rrest ih =>
    cases hints with
    | nil => simp [checkS4PrefConvOverReps] at hchk
    | cons hs hrest =>
      have hrp := List.pairwise_cons.mp hreps_pw
      unfold checkS4PrefConvOverReps at hchk
      cases outPoly with
      | nil =>
        have hsp := Bool.and_eq_true _ _ |>.mp hchk
        intro mk hmk
        cases hmk with
        | head => exact ⟨hs, beq_iff_eq.mp hsp.1⟩
        | tail _ htl => exact ih [] hrest hrp.2 List.Pairwise.nil hsp.2 mk htl
      | cons oh ot =>
        rcases oh with ⟨mk', exp_v⟩
        dsimp only at hchk
        have hop := List.pairwise_cons.mp hout_pw
        split at hchk
        · next heq =>
          have hmk'_eq : mk' = r := beq_iff_eq.mp heq
          subst mk'
          have hsp := Bool.and_eq_true _ _ |>.mp hchk
          intro mk hmk
          cases hmk with
          | head =>
            rw [polyCoeff_cons, beq_self_eq_true]
            simp only [ite_true]
            have h0 : polyCoeff ot r = 0 :=
              polyCoeff_eq_zero_of_all_ne (fun t ht => Nat.ne_of_gt (hop.1 t ht))
            rw [h0, add_zero]
            exact ⟨hs, beq_iff_eq.mp hsp.1⟩
          | tail _ htl =>
            have hlt : r < mk := hrp.1 mk htl
            rw [polyCoeff_cons, beq_false_of_ne (Nat.ne_of_lt hlt)]
            simp only [Bool.false_eq_true, ite_false, zero_add]
            exact ih ot hrest hrp.2 hop.2 hsp.2 mk htl
        · next hne =>
          have hsp := Bool.and_eq_true _ _ |>.mp hchk
          intro mk hmk
          cases hmk with
          | head =>
            have hmk'_in : mk' ∈ rrest :=
              checkS4PrefConvOverReps_out_subset pre qTree qSz maxDegQ rrest ((mk', exp_v) :: ot) hrest
                hsp.2 (mk', exp_v) (List.Mem.head ot)
            have hr_lt_mk' : r < mk' := hrp.1 mk' hmk'_in
            have hzero : polyCoeff ((mk', exp_v) :: ot) r = 0 := by
              refine polyCoeff_eq_zero_of_all_ne fun t ht => ?_
              cases ht with
              | head => exact Nat.ne_of_gt hr_lt_mk'
              | tail _ htt => exact Nat.ne_of_gt (Nat.lt_trans hr_lt_mk' (hop.1 t htt))
            rw [hzero]
            exact ⟨hs, beq_iff_eq.mp hsp.1⟩
          | tail _ htl =>
            exact ih ((mk', exp_v) :: ot) hrest hrp.2 hout_pw hsp.2 mk htl

theorem checkS4PrefConvOverReps_sound (pre qExpected outPoly : SparseIntPoly) (maxDegQ : Nat)
    (reps : List MonKey6) (hints : List (List Nat))
    (Q : MvPolynomial (Fin 6) ℝ)
    (hreps_pw : reps.Pairwise (· < ·))
    (hout_sort : isSortedNoDup outPoly = true)
    (hq_sort : isSortedNoDup qExpected = true) (hq_len : qExpected.length < 65536)
    (hq_canon : ∀ t ∈ qExpected, isValidMonKey6 t.1 = true ∧ t.1 = s4CanonRep t.1)
    (hQ_deg : ∀ m ∈ Q.support, ∑ r : Fin 6, m r ≤ maxDegQ)
    (hQ_inv : ∀ σ ∈ allS4VertPerms, ∀ x : Fin 6 → ℝ, MvPolynomial.eval (permVec6 σ x) Q = MvPolynomial.eval x Q)
    (hQ_match : ∀ k : MonKey6, isValidMonKey6 k = true → monDeg6 k ≤ maxDegQ → k = s4CanonRep k →
      Q.coeff (monToFinsupp k) = (polyCoeff qExpected k : ℝ))
    (hpre_valid : ∀ t ∈ pre, isValidMonKey6 t.1 = true)
    (hchk : checkS4PrefConvOverReps pre (buildPolyBTree qExpected) qExpected.length maxDegQ reps outPoly hints = true) :
    ∀ mk ∈ reps, isValidMonKey6 mk = true →
      (toMvPolyR pre * Q).coeff (monToFinsupp mk) = (polyCoeff outPoly mk : ℝ) := by
  intro mk hmk hval
  rcases checkS4PrefConvOverReps_mem_outPoly pre (buildPolyBTree qExpected) qExpected.length maxDegQ
    reps outPoly hints hreps_pw (isSortedNoDup_pairwise_lt outPoly hout_sort) hchk mk hmk with ⟨hs, hrun⟩
  exact evalPrefConvAtKey_sound pre qExpected maxDegQ Q hq_sort hq_len hq_canon hQ_deg hQ_inv hQ_match
    hpre_valid mk hval hs (polyCoeff outPoly mk) hrun

/-! ## 7. Stars-and-Bars Completeness Proof for `checkCanonReps20Complete` (`230,230 = choose 26 6`)! -/

private def degLeFinset (k d : Nat) : Finset (Fin k → Fin (d + 1)) :=
  Finset.univ.filter (fun f => ∑ i : Fin k, (f i).val ≤ d)

private theorem sum_range_add_choose (k d : Nat) :
    ∑ m ∈ Finset.range (d + 1), Nat.choose (m + k) k = Nat.choose (d + k + 1) (k + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : d + 1 + k = d + k + 1 := by omega
    rw [h1, Nat.add_comm]
    exact (Nat.choose_succ_succ (d + k + 1) k).symm

private theorem card_degLeFinset (k d : Nat) :
    (degLeFinset k d).card = Nat.choose (d + k) k := by
  induction k generalizing d with
  | zero =>
    simp [degLeFinset]
  | succ k ih =>
    have hfib : (degLeFinset (k + 1) d).card =
        ∑ j ∈ Finset.range (d + 1), ((degLeFinset (k + 1) d).filter (fun f => (f 0).val = j)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext f
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · intro hf; exact ⟨(f 0).val, (f 0).isLt, hf, rfl⟩
        · rintro ⟨_, _, hf, _⟩; exact hf
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro f ha hb
        simp only [Finset.mem_filter] at ha hb
        exact hab (ha.2.symm.trans hb.2)
    rw [hfib]
    have hterm : ∀ j ∈ Finset.range (d + 1),
        ((degLeFinset (k + 1) d).filter (fun f => (f 0).val = j)).card = (degLeFinset k (d - j)).card := by
      intro j hj
      have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      refine Finset.card_bij
        (fun f (hf : f ∈ (degLeFinset (k + 1) d).filter (fun f => (f 0).val = j)) =>
          fun idx : Fin k => ⟨(f idx.succ).val, by
            have hmem := Finset.mem_filter.mp hf
            have hdeg : ∑ r : Fin (k + 1), (f r).val ≤ d := (Finset.mem_filter.mp hmem.1).2
            rw [Fin.sum_univ_succ] at hdeg
            have hle_sum : (f idx.succ).val ≤ ∑ i : Fin k, (f i.succ).val :=
              Finset.single_le_sum (f := fun i : Fin k => (f i.succ).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx)
            omega⟩) ?_ ?_ ?_
      · intro f hf
        have hmem := Finset.mem_filter.mp hf
        have hdeg : ∑ r : Fin (k + 1), (f r).val ≤ d := (Finset.mem_filter.mp hmem.1).2
        rw [Fin.sum_univ_succ] at hdeg
        simp only [degLeFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro f1 hf1 f2 hf2 heq
        have h1 := (Finset.mem_filter.mp hf1).2
        have h2 := (Finset.mem_filter.mp hf2).2
        funext r
        refine Fin.cases ?_ ?_ r
        · exact Fin.ext (h1.trans h2.symm)
        · intro idx
          have hi := congrFun heq idx
          exact Fin.ext (congrArg (fun x : Fin (d - j + 1) => x.val) hi)
      · intro g hg
        have hdeg_g : ∑ i : Fin k, (g i).val ≤ d - j := (Finset.mem_filter.mp hg).2
        let f : Fin (k + 1) → Fin (d + 1) :=
          Fin.cons ⟨j, by omega⟩ (fun i => ⟨(g i).val, by
            have hle := Finset.single_le_sum (f := fun i : Fin k => (g i).val)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            omega⟩)
        refine ⟨f, ?_, ?_⟩
        · simp only [Finset.mem_filter, degLeFinset, Finset.mem_univ, true_and]
          refine ⟨?_, by simp [f]⟩
          rw [Fin.sum_univ_succ]; simp only [f, Fin.cons_zero, Fin.cons_succ]; omega
        · funext idx; exact Fin.ext rfl
    rw [Finset.sum_congr rfl hterm]
    have hsum_ih : ∑ j ∈ Finset.range (d + 1), (degLeFinset k (d - j)).card =
        ∑ m ∈ Finset.range (d + 1), Nat.choose (m + k) k := by
      have h1 : ∀ j ∈ Finset.range (d + 1), (degLeFinset k (d - j)).card = Nat.choose (d - j + k) k :=
        fun j _ => ih (d - j)
      rw [Finset.sum_congr rfl h1]
      exact Finset.sum_range_reflect (fun m => Nat.choose (m + k) k) (d + 1)
    rw [hsum_ih, sum_range_add_choose k d, Nat.add_assoc]

private def s4OrbitFinset (r : MonKey6) : Finset MonKey6 :=
  (s4Orbit r).toFinset

private theorem mem_s4OrbitFinset_iff (r m : MonKey6) : m ∈ s4OrbitFinset r ↔ m ∈ s4Orbit r := by
  unfold s4OrbitFinset; exact List.mem_toFinset

private def packFin21 (f : Fin 6 → Fin 21) : MonKey6 :=
  packMon6 (f 0).val (f 1).val (f 2).val (f 3).val (f 4).val (f 5).val

private def allMon20 : Finset MonKey6 :=
  (degLeFinset 6 20).image packFin21

private theorem packFin21_inj : Function.Injective packFin21 := by
  intro f1 f2 heq
  have hm1 := monExp_packMon6 (f1 0).val (f1 1).val (f1 2).val (f1 3).val (f1 4).val (f1 5).val
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hm2 := monExp_packMon6 (f2 0).val (f2 1).val (f2 2).val (f2 3).val (f2 4).val (f2 5).val
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  funext r
  have hval : (f1 r).val = (f2 r).val := by
    fin_cases r
    · calc (f1 0).val = monExp (packFin21 f1) 0 := hm1.1.symm
        _ = monExp (packFin21 f2) 0 := congrArg (fun m => monExp m 0) heq
        _ = (f2 0).val := hm2.1
    · calc (f1 1).val = monExp (packFin21 f1) 1 := hm1.2.1.symm
        _ = monExp (packFin21 f2) 1 := congrArg (fun m => monExp m 1) heq
        _ = (f2 1).val := hm2.2.1
    · calc (f1 2).val = monExp (packFin21 f1) 2 := hm1.2.2.1.symm
        _ = monExp (packFin21 f2) 2 := congrArg (fun m => monExp m 2) heq
        _ = (f2 2).val := hm2.2.2.1
    · calc (f1 3).val = monExp (packFin21 f1) 3 := hm1.2.2.2.1.symm
        _ = monExp (packFin21 f2) 3 := congrArg (fun m => monExp m 3) heq
        _ = (f2 3).val := hm2.2.2.2.1
    · calc (f1 4).val = monExp (packFin21 f1) 4 := hm1.2.2.2.2.1.symm
        _ = monExp (packFin21 f2) 4 := congrArg (fun m => monExp m 4) heq
        _ = (f2 4).val := hm2.2.2.2.2.1
    · calc (f1 5).val = monExp (packFin21 f1) 5 := hm1.2.2.2.2.2.symm
        _ = monExp (packFin21 f2) 5 := congrArg (fun m => monExp m 5) heq
        _ = (f2 5).val := hm2.2.2.2.2.2
  exact Fin.ext hval

private theorem card_allMon20 : allMon20.card = 230230 := by
  unfold allMon20
  rw [Finset.card_image_of_injective _ packFin21_inj, card_degLeFinset 6 20,
      Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial]

private theorem mem_allMon20_of_valid (m : MonKey6) (hm_val : isValidMonKey6 m = true)
    (hm_deg : monDeg6 m ≤ 20) : m ∈ allMon20 := by
  have hlt : ∀ r : Fin 6, monExp m r.val < 21 := fun r => by
    unfold monDeg6 at hm_deg; fin_cases r <;> dsimp only <;> omega
  let f : Fin 6 → Fin 21 := fun r => ⟨monExp m r.val, hlt r⟩
  have hf_mem : f ∈ degLeFinset 6 20 := by
    simp only [degLeFinset, Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_six, f]
    exact hm_deg
  unfold allMon20
  refine Finset.mem_image.mpr ⟨f, hf_mem, ?_⟩
  exact finsuppToMon_monToFinsupp m hm_val

theorem checkCanonReps20Complete_sound (reps : List MonKey6)
    (hchk : checkCanonReps20Complete reps = true) :
    reps.Pairwise (· < ·) ∧
    (∀ k : MonKey6, isValidMonKey6 k = true → monDeg6 k ≤ 20 → k = s4CanonRep k → k ∈ reps) := by
  unfold checkCanonReps20Complete at hchk
  have hsp1 := Bool.and_eq_true _ _ |>.mp hchk
  have hsp2 := Bool.and_eq_true _ _ |>.mp hsp1.1
  have hstrict := hsp2.1
  have hall := List.all_eq_true.mp hsp2.2
  have hsum_eq : reps.foldl (fun acc k => acc + s4OrbitSize k) 0 = 230230 := of_decide_eq_true hsp1.2
  have hpw : reps.Pairwise (· < ·) := by
    have hgo : ∀ (prev : MonKey6) (l : List MonKey6),
        checkCanonReps20Complete.isStrict prev l = true →
        (∀ x ∈ l, prev < x) ∧ l.Pairwise (· < ·) := by
      intro prev l; induction l generalizing prev with
      | nil => intro _; exact ⟨by simp, List.Pairwise.nil⟩
      | cons hd tl ih =>
        intro hs; unfold checkCanonReps20Complete.isStrict at hs
        have hsp := Bool.and_eq_true _ _ |>.mp hs
        have hlt : prev < hd := of_decide_eq_true hsp.1
        have ⟨ha, hp⟩ := ih hd hsp.2
        refine ⟨fun x hx => ?_, List.pairwise_cons.mpr ⟨ha, hp⟩⟩
        cases hx with
        | head => exact hlt
        | tail _ htl => exact Nat.lt_trans hlt (ha x htl)
    cases reps with
    | nil => simp at hstrict
    | cons hd tl =>
      have ⟨ha, hp⟩ := hgo hd tl hstrict
      exact List.pairwise_cons.mpr ⟨ha, hp⟩
  refine ⟨hpw, fun k hk_val hk_deg hk_can => ?_⟩
  have hU_sub : reps.toFinset.biUnion s4OrbitFinset ⊆ allMon20 := by
    intro m hm
    rcases Finset.mem_biUnion.mp hm with ⟨r, hr, hm_orb⟩
    have hr_in : r ∈ reps := List.mem_toFinset.mp hr
    have hr_props := hall r hr_in
    have hr_sp1 := Bool.and_eq_true _ _ |>.mp hr_props
    have hr_deg : monDeg6 r ≤ 20 := of_decide_eq_true hr_sp1.2
    rcases mem_s4Orbit_exists_perm r m ((mem_s4OrbitFinset_iff r m).mp hm_orb) with ⟨σ, hσ, hEq⟩
    rw [← hEq]
    exact mem_allMon20_of_valid _ (isValidMonKey6_permMonByVert σ r) (by rw [permMonByVert_deg_eq σ hσ r]; exact hr_deg)
  have hU_card : (reps.toFinset.biUnion s4OrbitFinset).card = 230230 := by
    have hdisj : (reps.toFinset : Set MonKey6).PairwiseDisjoint s4OrbitFinset := by
      intro r1 hr1 r2 hr2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      have h1_props := hall r1 (List.mem_toFinset.mp hr1)
      have h2_props := hall r2 (List.mem_toFinset.mp hr2)
      have h1_can : r1 = s4CanonRep r1 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h1_props).1).2
      have h2_can : r2 = s4CanonRep r2 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h2_props).1).2
      rcases mem_s4Orbit_exists_perm r1 m ((mem_s4OrbitFinset_iff r1 m).mp hm1) with ⟨σ1, hσ1, hEq1⟩
      rcases mem_s4Orbit_exists_perm r2 m ((mem_s4OrbitFinset_iff r2 m).mp hm2) with ⟨σ2, hσ2, hEq2⟩
      have ho1 := s4Orbit_eq_of_perm r1 m σ1 hσ1 hEq1
      have ho2 := s4Orbit_eq_of_perm r2 m σ2 hσ2 hEq2
      have ho12 : s4Orbit r1 = s4Orbit r2 := ho1.symm.trans ho2
      have hcan1 : s4CanonRep r1 = (s4Orbit r1).headD r1 := rfl
      have hcan2 : s4CanonRep r2 = (s4Orbit r2).headD r2 := rfl
      have hpos1 := s4OrbitSize_pos r1; unfold s4OrbitSize at hpos1
      cases ho : s4Orbit r1 with
      | nil => simp [ho] at hpos1
      | cons hd tl =>
        have hr1_eq : r1 = hd := by rw [h1_can, hcan1, ho]; rfl
        have hr2_eq : r2 = hd := by rw [h2_can, hcan2, ← ho12, ho]; rfl
        exact hne (hr1_eq.trans hr2_eq.symm)
    rw [Finset.card_biUnion hdisj]
    have hcard_orb : ∀ r ∈ reps.toFinset, (s4OrbitFinset r).card = s4OrbitSize r := fun r _ => by
      unfold s4OrbitFinset
      rw [List.toFinset_card_of_nodup ((s4Orbit_pairwise r).imp (fun h => Nat.ne_of_lt h))]
      rfl
    rw [Finset.sum_congr rfl hcard_orb]
    have hnodup : reps.Nodup := hpw.imp (fun h => Nat.ne_of_lt h)
    rw [List.sum_toFinset _ hnodup]
    have hfold : ∀ (l : List MonKey6) (acc : Nat),
        l.foldl (fun a r => a + s4OrbitSize r) acc = acc + (l.map s4OrbitSize).sum := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons hd tl ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
    have h0 := hfold reps 0; simp only [Nat.zero_add] at h0
    rw [← h0, hsum_eq]
  have hU_eq : reps.toFinset.biUnion s4OrbitFinset = allMon20 :=
    Finset.eq_of_subset_of_card_le hU_sub (by rw [card_allMon20, hU_card])
  have hk_in_U : k ∈ reps.toFinset.biUnion s4OrbitFinset := by rw [hU_eq]; exact mem_allMon20_of_valid k hk_val hk_deg
  rcases Finset.mem_biUnion.mp hk_in_U with ⟨r, hr, hk_orb⟩
  have hr_in : r ∈ reps := List.mem_toFinset.mp hr
  have hr_can : r = s4CanonRep r :=
    of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (hall r hr_in)).1).2
  rcases mem_s4Orbit_exists_perm r k ((mem_s4OrbitFinset_iff r k).mp hk_orb) with ⟨σ, hσ, hEq⟩
  have ho := s4Orbit_eq_of_perm r k σ hσ hEq
  have hpos := s4OrbitSize_pos r; unfold s4OrbitSize at hpos
  have hk_eq_r : k = r := by
    cases h : s4Orbit r with
    | nil => simp [h] at hpos
    | cons hd tl =>
      have hk1 : k = hd := by rw [hk_can]; unfold s4CanonRep; rw [ho, h]; rfl
      have hr1 : r = hd := by rw [hr_can]; unfold s4CanonRep; rw [h]; rfl
      exact hk1.trans hr1.symm
  exact hk_eq_r ▸ hr_in

end ProofrunSdpV2
end
