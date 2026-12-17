module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors

  ProofrunSdpV2.FastMergeList
  ===========================
  Structurally-recursive `mergePolyList` built on `FastMerge.mergePoly`, with
  proved `evalPoly6R_mergePolyList` and `polyCoeff_mergePolyList` so `by decide`
  reduces cleanly in the kernel (avoiding well-founded `mergeAddSorted`).
-/

public import ProofrunSdpV2.FastMerge

@[expose] public section

namespace ProofrunSdpV2

def mergePolyList : List SparseIntPoly → SparseIntPoly
  | [] => []
  | p :: ps => mergePoly p (mergePolyList ps)

theorem evalPoly6R_mergePolyList (ps : List SparseIntPoly) (x : Fin 6 → ℝ) :
    evalPoly6R (mergePolyList ps) x = (ps.map fun p => evalPoly6R p x).sum := by
  induction ps with
  | nil => simp [mergePolyList, evalPoly6R]
  | cons p ps ih =>
    simp only [mergePolyList, List.map_cons, List.sum_cons, evalPoly6R_mergePoly, ih]

private theorem foldl_polyCoeff_shift' (l : SparseIntPoly) (k : MonKey6) (z : Int) :
    l.foldl (fun (acc : Int) (t : MonKey6 × Int) => if t.1 == k then acc + t.2 else acc) z =
      z + polyCoeff l k := by
  unfold polyCoeff
  induction l generalizing z with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨k', c⟩
    simp only [List.foldl_cons]
    by_cases h : k' = k
    · subst h
      simp only [beq_self_eq_true, ↓reduceIte, Int.zero_add]
      rw [ih (z + c), ih c]
      omega
    · have hbf : (k' == k) = false := beq_false_of_ne h
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      exact ih z

private theorem polyCoeff_nil' (k : MonKey6) : polyCoeff [] k = 0 := rfl

private theorem polyCoeff_cons' (k1 : MonKey6) (c1 : Int) (r : SparseIntPoly) (k : MonKey6) :
    polyCoeff ((k1, c1) :: r) k = (if k1 == k then c1 else 0) + polyCoeff r k := by
  unfold polyCoeff
  simp only [List.foldl_cons]
  by_cases h : k1 = k
  · subst h
    simp only [beq_self_eq_true, ↓reduceIte, Int.zero_add]
    exact foldl_polyCoeff_shift' r k1 c1
  · have hbf : (k1 == k) = false := beq_false_of_ne h
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.zero_add]

private theorem polyCoeff_append' (p q : SparseIntPoly) (k : MonKey6) :
    polyCoeff (p ++ q) k = polyCoeff p k + polyCoeff q k := by
  induction p with
  | nil => simp [polyCoeff_nil']
  | cons hd tl ih =>
    rcases hd with ⟨k1, c1⟩
    simp only [List.cons_append, polyCoeff_cons', ih]
    omega

theorem polyCoeff_mergePolyFuel (fuel : Nat) (p q : SparseIntPoly) (k : MonKey6) :
    polyCoeff (mergePolyFuel fuel p q) k = polyCoeff p k + polyCoeff q k := by
  induction fuel generalizing p q with
  | zero =>
    unfold mergePolyFuel
    exact polyCoeff_append' p q k
  | succ f ih =>
    cases p with
    | nil => simp [mergePolyFuel, polyCoeff_nil']
    | cons h1 r1 =>
      cases q with
      | nil => simp [mergePolyFuel, polyCoeff_nil']
      | cons h2 r2 =>
        rcases h1 with ⟨k1, c1⟩
        rcases h2 with ⟨k2, c2⟩
        unfold mergePolyFuel
        by_cases heq : k1 = k2
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte]
          by_cases hs : c1 + c2 = 0
          · have hbt : (c1 + c2 == 0) = true := beq_iff_eq.mpr hs
            simp only [hbt, ↓reduceIte, ih r1 r2, polyCoeff_cons']
            by_cases hk : k1 = k
            · subst hk; simp only [beq_self_eq_true, ↓reduceIte]; omega
            · have hbf : (k1 == k) = false := beq_false_of_ne hk
              simp only [hbf, Bool.false_eq_true, ↓reduceIte]; omega
          · have hbf : (c1 + c2 == 0) = false := beq_false_of_ne hs
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, polyCoeff_cons', ih r1 r2]
            by_cases hk : k1 = k
            · subst hk; simp only [beq_self_eq_true, ↓reduceIte]; omega
            · have hbf2 : (k1 == k) = false := beq_false_of_ne hk
              simp only [hbf2, Bool.false_eq_true, ↓reduceIte]; omega
        · have hne : (k1 == k2) = false := beq_false_of_ne heq
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : k1 < k2
          · simp only [hlt, ↓reduceIte, polyCoeff_cons', ih r1 ((k2, c2) :: r2)]
            omega
          · simp only [hlt, ↓reduceIte, polyCoeff_cons', ih ((k1, c1) :: r1) r2]
            omega

theorem polyCoeff_mergePoly (p q : SparseIntPoly) (k : MonKey6) :
    polyCoeff (mergePoly p q) k = polyCoeff p k + polyCoeff q k := by
  unfold mergePoly
  exact polyCoeff_mergePolyFuel _ p q k

theorem polyCoeff_mergePolyList (ps : List SparseIntPoly) (k : MonKey6) :
    polyCoeff (mergePolyList ps) k = (ps.map fun p => polyCoeff p k).sum := by
  induction ps with
  | nil => simp [mergePolyList, polyCoeff_nil']
  | cons p ps ih =>
    simp only [mergePolyList, List.map_cons, List.sum_cons, polyCoeff_mergePoly, ih]

end ProofrunSdpV2
end
