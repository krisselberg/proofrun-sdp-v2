module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors

  ProofrunSdpV2.FastMerge
  =======================
  `O(|p| + |q|)` structurally-recursive (fuel-bounded) sorted polynomial merge
  and parallel-chunked `checkSumPoly2ByEv4` bridge. Avoids `O(N^2)` `insertTerm`
  overhead when merging large normalized `SparseIntPoly`s in `C3ZonalAssemble`
  and `ZonalC4BTotal`.
-/

public import ProofrunSdpV2.AssemblyBridge

@[expose] public section

namespace ProofrunSdpV2

/-- Fuel-bounded `O(|p| + |q|)` merge of two `SparseIntPoly`s.
    Structurally recursive on `fuel : Nat` so Lean's kernel reduces `by decide`
    directly in linear time without `O(N^2)` `insertTerm`. -/
def mergePolyFuel : Nat → SparseIntPoly → SparseIntPoly → SparseIntPoly
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, p, [] => p
  | fuel + 1, (k1, c1) :: r1, (k2, c2) :: r2 =>
    if k1 == k2 then
      let s := c1 + c2
      if s == 0 then mergePolyFuel fuel r1 r2
      else (k1, s) :: mergePolyFuel fuel r1 r2
    else if k1 < k2 then
      (k1, c1) :: mergePolyFuel fuel r1 ((k2, c2) :: r2)
    else
      (k2, c2) :: mergePolyFuel fuel ((k1, c1) :: r1) r2

theorem evalPoly6R_mergePolyFuel (fuel : Nat) (p q : SparseIntPoly) (x : Fin 6 → ℝ) :
    evalPoly6R (mergePolyFuel fuel p q) x = evalPoly6R p x + evalPoly6R q x := by
  induction fuel generalizing p q with
  | zero =>
    unfold mergePolyFuel
    exact evalPoly6R_append p q x
  | succ f ih =>
    cases p with
    | nil => simp [mergePolyFuel, evalPoly6R]
    | cons h1 r1 =>
      cases q with
      | nil => simp [mergePolyFuel, evalPoly6R]
      | cons h2 r2 =>
        rcases h1 with ⟨k1, c1⟩
        rcases h2 with ⟨k2, c2⟩
        unfold mergePolyFuel
        by_cases heq : k1 = k2
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte]
          by_cases hs : c1 + c2 = 0
          · have hbt : (c1 + c2 == 0) = true := beq_iff_eq.mpr hs
            simp only [hbt, ↓reduceIte, ih r1 r2]
            have hsR : (c1 : ℝ) + (c2 : ℝ) = 0 := by exact_mod_cast hs
            change evalPoly6R r1 x + evalPoly6R r2 x =
              ((c1 : ℝ) * evalMon6R x k1 + evalPoly6R r1 x) + ((c2 : ℝ) * evalMon6R x k1 + evalPoly6R r2 x)
            linear_combination -evalMon6R x k1 * hsR
          · have hbf : (c1 + c2 == 0) = false := beq_false_of_ne hs
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            change ((c1 + c2 : Int) : ℝ) * evalMon6R x k1 + evalPoly6R (mergePolyFuel f r1 r2) x =
              ((c1 : ℝ) * evalMon6R x k1 + evalPoly6R r1 x) + ((c2 : ℝ) * evalMon6R x k1 + evalPoly6R r2 x)
            rw [ih r1 r2, Int.cast_add]; ring
        · have hbf : (k1 == k2) = false := beq_false_of_ne heq
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : k1 < k2
          · simp only [hlt, ↓reduceIte]
            change (c1 : ℝ) * evalMon6R x k1 + evalPoly6R (mergePolyFuel f r1 ((k2, c2) :: r2)) x =
              ((c1 : ℝ) * evalMon6R x k1 + evalPoly6R r1 x) + ((c2 : ℝ) * evalMon6R x k2 + evalPoly6R r2 x)
            rw [ih r1 ((k2, c2) :: r2)]
            change (c1 : ℝ) * evalMon6R x k1 + (evalPoly6R r1 x + ((c2 : ℝ) * evalMon6R x k2 + evalPoly6R r2 x)) = _
            ring
          · simp only [hlt, ↓reduceIte]
            change (c2 : ℝ) * evalMon6R x k2 + evalPoly6R (mergePolyFuel f ((k1, c1) :: r1) r2) x =
              ((c1 : ℝ) * evalMon6R x k1 + evalPoly6R r1 x) + ((c2 : ℝ) * evalMon6R x k2 + evalPoly6R r2 x)
            rw [ih ((k1, c1) :: r1) r2]
            change (c2 : ℝ) * evalMon6R x k2 + (((c1 : ℝ) * evalMon6R x k1 + evalPoly6R r1 x) + evalPoly6R r2 x) = _
            ring

def mergePoly (p q : SparseIntPoly) : SparseIntPoly :=
  mergePolyFuel (p.length + q.length) p q

theorem evalPoly6R_mergePoly (p q : SparseIntPoly) (x : Fin 6 → ℝ) :
    evalPoly6R (mergePoly p q) x = evalPoly6R p x + evalPoly6R q x :=
  evalPoly6R_mergePolyFuel (p.length + q.length) p q x

/-- Single-entry checker for parallel sharding of `checkSumPoly2ByEv4`. -/
def checkSumPoly2Entry (kScale : ℤ) (blockTargets : List (List (Ev4 × List (ℕ × ℕ × ℤ))))
    (entry : Ev4 × List (ℕ × ℕ × ℤ)) : Bool :=
  let raw := blockTargets.flatMap (fun bt => (bt.filter (fun p => p.1 == entry.1)).flatMap Prod.snd)
  normalizePoly2 (raw.map fun (e0, e5, c) => (e0, e5, kScale * c)) == normalizePoly2 entry.2

theorem checkSumPoly2ByEv4_of_chunks (kScale : ℤ)
    (blockTargets : List (List (Ev4 × List (ℕ × ℕ × ℤ))))
    (chunks : List (List (Ev4 × List (ℕ × ℕ × ℤ))))
    (hnd : isNoDupList (chunks.flatten.map Prod.fst) = true)
    (hcov : blockTargets.all (fun bt => bt.all (fun p => (chunks.flatten.map Prod.fst).contains p.1)) = true)
    (hchunks : ∀ c ∈ chunks, c.all (checkSumPoly2Entry kScale blockTargets) = true) :
    checkSumPoly2ByEv4 kScale blockTargets chunks.flatten = true := by
  unfold checkSumPoly2ByEv4
  simp only [Bool.and_eq_true]
  refine ⟨⟨hnd, hcov⟩, ?_⟩
  rw [List.all_eq_true]
  intro e he
  rcases List.mem_flatten.mp he with ⟨c, hc, hec⟩
  exact List.all_eq_true.mp (hchunks c hc) e hec

end ProofrunSdpV2
end
