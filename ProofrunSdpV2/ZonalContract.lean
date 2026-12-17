module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors

  ProofrunSdpV2.ZonalContract
  ===========================
  Closing real-analysis & exact-contraction bridges for `C1`, `C2`, `C3`, and `C4`:
    1. Direct zero-mirror-table `C3` Type-A (`|J1|=1, |J2|=2`) evaluator
       (`zonalBlockC3ARawTerms_sound`, `checkC3ATargets_sound`),
    2. Unified recursive `S`-power table verifier (`checkSPow4Table_sound`) for
       BOTH `C3` (Type-A & Type-B) and `C4`,
    3. Exact `C3` 3-permutation symmetrization (`zonalC3Total_sound`),
    4. Exact `C4` separable `mMid` (`0x00FFFFFFFF00`) canonical-rep contraction
       (`checkZonalC4ContractChunk_sound`) + degree bound (`zonal4TotalMv_deg_le_20`),
    5. Clean `C1`..`C4` list-summation and `M = R R^T` PSD helpers for `VerifiedLasserreCert`.

  Pure kernel-checked proofs over standard Lean 4 foundations only.
-/

public import ProofrunSdpV2.ZonalEvalBridge

@[expose] public section

namespace ProofrunSdpV2

set_option maxHeartbeats 1200000

/-! ## 1. Direct Zero-Mirror-Table `C3` Type-A Evaluator (`|J1| = 1, |J2| = 2`) -/

/-- Exact 1-variable polynomial normalization (sort by degree, combine like degrees, drop zeros). -/
def insertPoly1 (e : Nat) (c : Int) : List (Nat × Int) → List (Nat × Int)
  | [] => if c == 0 then [] else [(e, c)]
  | (e', c') :: rest =>
    if e == e' then
      let s := c + c'
      if s == 0 then rest else (e', s) :: rest
    else if e < e' then
      if c == 0 then (e', c') :: rest else (e, c) :: (e', c') :: rest
    else
      (e', c') :: insertPoly1 e c rest

def normalizePoly1 (p : List (Nat × Int)) : List (Nat × Int) :=
  p.foldl (fun acc (e, c) => insertPoly1 e c acc) []

theorem evalPoly1R_insertPoly1 (e : Nat) (c : Int) (p : List (Nat × Int)) (x : ℝ) :
    evalPoly1R (insertPoly1 e c p) x = (c : ℝ) * x ^ e + evalPoly1R p x := by
  induction p with
  | nil =>
    unfold insertPoly1
    by_cases hc : c = 0
    · subst hc; simp [evalPoly1R]
    · simp [beq_false_of_ne hc, evalPoly1R]
  | cons hd tl ih =>
    rcases hd with ⟨e', c'⟩
    unfold insertPoly1
    by_cases he : e = e'
    · subst he; simp only [beq_self_eq_true, ite_true]
      by_cases hs : c + c' = 0
      · have hs' : (c : ℝ) + (c' : ℝ) = 0 := by exact_mod_cast hs
        simp only [hs, beq_self_eq_true, ite_true, evalPoly1R]
        linear_combination -hs' * x ^ e
      · simp only [beq_false_of_ne hs, Bool.false_eq_true, ite_false, evalPoly1R]
        push_cast; ring
    · simp only [beq_false_of_ne he, Bool.false_eq_true, ite_false]
      by_cases hlt : e < e'
      · simp only [hlt, ite_true]
        by_cases hc : c = 0
        · subst hc; simp [evalPoly1R]
        · simp [beq_false_of_ne hc, evalPoly1R]
      · simp only [hlt, ite_false, evalPoly1R, ih]; ring

theorem evalPoly1R_normalizePoly1 (p : List (Nat × Int)) (x : ℝ) :
    evalPoly1R (normalizePoly1 p) x = evalPoly1R p x := by
  have hgen : ∀ (l acc : List (Nat × Int)),
      evalPoly1R (l.foldl (fun a (e, c) => insertPoly1 e c a) acc) x =
      evalPoly1R acc x + evalPoly1R l x := by
    intro l; induction l with
    | nil => intro acc; simp [evalPoly1R]
    | cons hd tl ih =>
      rcases hd with ⟨e, c⟩; intro acc
      simp only [List.foldl_cons, ih, evalPoly1R_insertPoly1, evalPoly1R]; ring
  simpa [normalizePoly1, evalPoly1R] using hgen p []

/-- Single-term `C3` Type-A (`[u]` vs `[v, w]`) evaluator:
    given `c = 2 * delta * M(r1, r2) * t.num / t.den`, emits `((e_plus, e_minus), poly_in_x2)`. -/
def evalZonalC3ATerm (l : ℕ × ℕ) (k2 j2 : ℕ) (c : Int) (t : ZonalTerm) :
    Option ((ℕ × ℕ) × List (ℕ × ℤ)) :=
  let e0 := t.e.getD 0 0; let e1 := t.e.getD 1 0; let e2 := t.e.getD 2 0; let e3 := t.e.getD 3 0
  if k2 == 0 then
    let f0 := (l.1 - (e0 + e2)) / 2; let f1 := (l.2 - (e1 + e3)) / 2
    let f2 := (l.1 - (e0 + e1)) / 2; let f3 := (l.2 - (e2 + e3)) / 2
    if e1 == 0 && e3 == 0 && f1 == 0 then
      some ((e0, e2), applyPowLin1 2 2 f2 (applyPowLin1 2 (-2) f3 [(j2, c * (4 : Int) ^ f0)]))
    else none
  else
    let f0 := (l.1 - k2 - (e0 + e2)) / 2; let f1 := (l.2 + k2 - (e1 + e3)) / 2
    let f2 := (l.1 - (e0 + e1)) / 2; let f3 := (l.2 - (e2 + e3)) / 2
    if e2 == 0 && e3 == 0 && f3 == 0 then
      some ((e0, e1), applyPowLin1 2 2 f0 (applyPowLin1 2 (-2) f1 [(j2, c * (4 : Int) ^ f2)]))
    else none

theorem evalZonalC3ATerm_sound (l : ℕ × ℕ) (k2 j2 : ℕ) (scale c : Int) (t : ZonalTerm)
    (hc : scaleZonalCoeffExact scale t = some c) (x0 x1 x2 : ℝ) :
    let uv : Fin 6 → ℝ := ![1, x2, x0, x1, x0, x1]
    let (a, b, u0, u1, s0, s1, s2, s3) :=
      if k2 ≤ 0 then
        (0, k2, uv 0, uv 1, uv 2 + uv 3 + uv 4 + uv 5, uv 2 + uv 3 - uv 4 - uv 5,
         uv 2 - uv 3 + uv 4 - uv 5, uv 2 - uv 3 - uv 4 + uv 5)
      else
        (k2, 0, uv 1, uv 0, uv 2 + uv 3 + uv 4 + uv 5, uv 2 - uv 3 + uv 4 - uv 5,
         uv 2 + uv 3 - uv 4 - uv 5, uv 2 - uv 3 - uv 4 + uv 5)
    let e0 := t.e.getD 0 0; let e1 := t.e.getD 1 0; let e2 := t.e.getD 2 0; let e3 := t.e.getD 3 0
    let f0 := (l.1 - a - (e0 + e2)) / 2; let f1 := (l.2 + a - (e1 + e3)) / 2
    let f2 := (l.1 - b - (e0 + e1)) / 2; let f3 := (l.2 + b - (e2 + e3)) / 2
    (match evalZonalC3ATerm l k2 j2 c t with
     | none => (0 : ℝ)
     | some ((ep, em), p) => evalPoly1R p x2 * (2 * x0 + 2 * x1) ^ ep * (2 * x0 - 2 * x1) ^ em) =
      (scale : ℝ) * x2 ^ j2 * (((t.num : ℝ) / (t.den : ℝ)) *
        (∏ r : Fin 4, (![s0, s1, s2, s3] : Fin 4 → ℝ) r ^ (t.e.getD r.val 0)) *
        ((2 * (1 + u0)) ^ f0 * (2 * (1 - u0)) ^ f1 * (2 * (1 + u1)) ^ f2 * (2 * (1 - u1)) ^ f3)) := by
  have hcR := scaleZonalCoeffExact_sound scale t c hc
  by_cases hk : k2 = 0
  · subst hk
    unfold evalZonalC3ATerm
    simp only [Nat.le_refl, beq_self_eq_true, ite_true, Nat.sub_zero, Nat.add_zero,
      Fin.prod_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
      show (![(1 : ℝ), x2, x0, x1, x0, x1] : Fin 6 → ℝ) 5 = x1 from rfl]
    have hs0 : x0 + x1 + x0 + x1 = 2 * x0 + 2 * x1 := by ring
    have hs1 : x0 + x1 - x0 - x1 = 0 := by ring
    have hs2 : x0 - x1 + x0 - x1 = 2 * x0 - 2 * x1 := by ring
    have hs3 : x0 - x1 - x0 + x1 = 0 := by ring
    have hp0 : (2 : ℝ) * (1 + 1) = 4 := by norm_num
    have hp1 : (2 : ℝ) * (1 - 1) = 0 := by norm_num
    have hp2 : (2 : ℝ) * (1 + x2) = 2 + 2 * x2 := by ring
    have hp3 : (2 : ℝ) * (1 - x2) = 2 - 2 * x2 := by ring
    rw [hs0, hs1, hs2, hs3, hp0, hp1, hp2, hp3]
    by_cases hall : (t.e.getD 1 0 == 0 && t.e.getD 3 0 == 0 && (l.2 - (t.e.getD 1 0 + t.e.getD 3 0)) / 2 == 0) = true
    · simp only [hall, ite_true, evalPoly1R_applyPowLin1, evalPoly1R, add_zero]
      simp only [Bool.and_eq_true, beq_iff_eq] at hall
      rcases hall with ⟨⟨he1, he3⟩, hf1⟩
      push_cast; rw [hf1, he1, he3, hcR]
      have hneg : (2 : ℝ) + -2 * x2 = 2 - 2 * x2 := by ring
      rw [hneg]; ring
    · have hfb : (t.e.getD 1 0 == 0 && t.e.getD 3 0 == 0 && (l.2 - (t.e.getD 1 0 + t.e.getD 3 0)) / 2 == 0) = false :=
        Bool.eq_false_iff.mpr hall
      simp only [hfb, Bool.false_eq_true, ite_false]
      have hor : t.e.getD 1 0 ≠ 0 ∨ t.e.getD 3 0 ≠ 0 ∨ (l.2 - (t.e.getD 1 0 + t.e.getD 3 0)) / 2 ≠ 0 := by
        by_contra hcon; push Not at hcon; rcases hcon with ⟨he1, he3, hf1⟩
        exact hall (by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨he1, he3⟩, hf1⟩)
      rcases hor with hne | hne | hne <;> rw [zero_pow hne] <;> ring
  · have hnotle : ¬(k2 ≤ 0) := by omega
    unfold evalZonalC3ATerm
    simp only [hnotle, beq_false_of_ne hk, Bool.false_eq_true, ite_false, Nat.sub_zero, Nat.add_zero,
      Fin.prod_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
      show (![(1 : ℝ), x2, x0, x1, x0, x1] : Fin 6 → ℝ) 5 = x1 from rfl]
    have hs0 : x0 + x1 + x0 + x1 = 2 * x0 + 2 * x1 := by ring
    have hs1 : x0 - x1 + x0 - x1 = 2 * x0 - 2 * x1 := by ring
    have hs2 : x0 + x1 - x0 - x1 = 0 := by ring
    have hs3 : x0 - x1 - x0 + x1 = 0 := by ring
    have hp0 : (2 : ℝ) * (1 + x2) = 2 + 2 * x2 := by ring
    have hp1 : (2 : ℝ) * (1 - x2) = 2 - 2 * x2 := by ring
    have hp2 : (2 : ℝ) * (1 + 1) = 4 := by norm_num
    have hp3 : (2 : ℝ) * (1 - 1) = 0 := by norm_num
    rw [hs0, hs1, hs2, hs3, hp0, hp1, hp2, hp3]
    by_cases hall : (t.e.getD 2 0 == 0 && t.e.getD 3 0 == 0 && (l.2 - (t.e.getD 2 0 + t.e.getD 3 0)) / 2 == 0) = true
    · simp only [hall, ite_true, evalPoly1R_applyPowLin1, evalPoly1R, add_zero]
      simp only [Bool.and_eq_true, beq_iff_eq] at hall
      rcases hall with ⟨⟨he2, he3⟩, hf3⟩
      push_cast; rw [hf3, he2, he3, hcR]
      have hneg : (2 : ℝ) + -2 * x2 = 2 - 2 * x2 := by ring
      rw [hneg]; ring
    · have hfb : (t.e.getD 2 0 == 0 && t.e.getD 3 0 == 0 && (l.2 - (t.e.getD 2 0 + t.e.getD 3 0)) / 2 == 0) = false :=
        Bool.eq_false_iff.mpr hall
      simp only [hfb, Bool.false_eq_true, ite_false]
      have hor : t.e.getD 2 0 ≠ 0 ∨ t.e.getD 3 0 ≠ 0 ∨ (l.2 - (t.e.getD 2 0 + t.e.getD 3 0)) / 2 ≠ 0 := by
        by_contra hcon; push Not at hcon; rcases hcon with ⟨he2, he3, hf3⟩
        exact hall (by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨he2, he3⟩, hf3⟩)
      rcases hor with hne | hne | hne <;> rw [zero_pow hne] <;> ring

/-- Single-term fold step for `zonalBlockC3ARawTerms`. -/
def zonalC3ATermStep (l : ℕ × ℕ) (sc : Int) (j2 k2 : ℕ)
    (acc : Option (List ((ℕ × ℕ) × List (ℕ × ℤ)))) (t : ZonalTerm) :
    Option (List ((ℕ × ℕ) × List (ℕ × ℤ))) :=
  match acc, scaleZonalCoeffExact sc t with
  | some xs, some c =>
    match evalZonalC3ATerm l k2 j2 c t with
    | none => some xs
    | some item => some (item :: xs)
  | _, _ => none

/-- Direct zero-mirror-table `C3` Type-A raw term emitter for zonal block `(l, B)` on `[u]` vs `[v, w]`. -/
def zonalBlockC3ARawTerms (cfg : ZonalCfg) (delta : Int) (l : ℕ × ℕ) (M : ℕ → ℕ → ℤ) :
    Option (List ((ℕ × ℕ) × List (ℕ × ℤ))) :=
  if l.2 == 0 then
    let r1 := zonalRowIndex cfg.d2 l 1 (0, 0)
    (admTuples cfg.d2 l 2).foldl (fun a2 tup2 =>
      let r2 := zonalRowIndex cfg.d2 l 2 tup2
      let sc := 2 * delta * M r1 r2
      (zonalFile cfg.table l 0 tup2.2).foldl (zonalC3ATermStep l sc tup2.1 tup2.2) a2) (some [])
  else some []

theorem zonalBlockC3ARawTerms_sound {n : ℕ} (cfg : ZonalCfg) (delta : Int) (l : ℕ × ℕ)
    (B : ChunkedTriFactor) (u v w : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1)
    (x0 x1 x2 : ℝ) (hx0 : x0 = inner ℝ u v) (hx1 : x1 = inner ℝ u w) (hx2 : x2 = inner ℝ v w)
    (raw : List ((ℕ × ℕ) × List (ℕ × ℤ)))
    (hraw : zonalBlockC3ARawTerms cfg delta l
      (fun i j => sumFin B.dim (fun k => B.getEntry i k * B.getEntry j k)) = some raw) :
    (raw.map fun ((ep, em), p) => evalPoly1R p x2 * (2 * x0 + 2 * x1) ^ ep * (2 * x0 - 2 * x1) ^ em).sum =
      2 * (delta : ℝ) * zonalBlockPairVal cfg l B [u] [v, w] := by
  let M : ℕ → ℕ → ℤ := fun i j => sumFin B.dim (fun k => B.getEntry i k * B.getEntry j k)
  have hips : ipsPts [u] [v, w] = ![1, x2, x0, x1, x0, x1] := by
    funext r; fin_cases r <;> simp [ipsPts, eltPt, hu, hx0, hx1, hx2]
  unfold zonalBlockC3ARawTerms at hraw
  by_cases hl2 : l.2 = 0
  · have hl2b : (l.2 == 0) = true := beq_iff_eq.mpr hl2
    simp only [hl2b, ite_true] at hraw
    set evalItem : ((ℕ × ℕ) × List (ℕ × ℤ)) → ℝ :=
      fun ((ep, em), p) => evalPoly1R p x2 * (2 * x0 + 2 * x1) ^ ep * (2 * x0 - 2 * x1) ^ em
    have hnone_t : ∀ sc j2 k2 (ts : List ZonalTerm),
        ts.foldl (zonalC3ATermStep l sc j2 k2) none = none := fun sc j2 k2 ts => by
      induction ts with | nil => rfl | cons _ _ ih => exact ih
    have hts : ∀ (tup2 : ℕ × ℕ) (ts : List ZonalTerm) (acc out : List _),
        ts.foldl (zonalC3ATermStep l (2 * delta * M (zonalRowIndex cfg.d2 l 1 (0, 0)) (zonalRowIndex cfg.d2 l 2 tup2))
          tup2.1 tup2.2) (some acc) = some out →
        (out.map evalItem).sum = (acc.map evalItem).sum +
          ((2 * delta * M (zonalRowIndex cfg.d2 l 1 (0, 0)) (zonalRowIndex cfg.d2 l 2 tup2) : ℤ) : ℝ) * x2 ^ tup2.1 *
          (ts.map fun t =>
            let (a, b, u0, u1, s0, s1, s2, s3) :=
              if tup2.2 ≤ 0 then
                (0, tup2.2, (1 : ℝ), x2, x0 + x1 + x0 + x1, x0 + x1 - x0 - x1,
                 x0 - x1 + x0 - x1, x0 - x1 - x0 + x1)
              else
                (tup2.2, 0, x2, (1 : ℝ), x0 + x1 + x0 + x1, x0 - x1 + x0 - x1,
                 x0 + x1 - x0 - x1, x0 - x1 - x0 + x1)
            let e0 := t.e.getD 0 0; let e1 := t.e.getD 1 0; let e2 := t.e.getD 2 0; let e3 := t.e.getD 3 0
            let f0 := (l.1 - a - (e0 + e2)) / 2; let f1 := (l.2 + a - (e1 + e3)) / 2
            let f2 := (l.1 - b - (e0 + e1)) / 2; let f3 := (l.2 + b - (e2 + e3)) / 2
            ((t.num : ℝ) / (t.den : ℝ)) *
              (∏ r : Fin 4, (![s0, s1, s2, s3] : Fin 4 → ℝ) r ^ (t.e.getD r.val 0)) *
              ((2 * (1 + u0)) ^ f0 * (2 * (1 - u0)) ^ f1 * (2 * (1 + u1)) ^ f2 * (2 * (1 - u1)) ^ f3)).sum := by
      intro tup2 ts; induction ts with
      | nil =>
        intro acc out hf
        simp only [List.foldl_nil, Option.some.injEq] at hf; subst hf
        simp only [List.map_nil, List.sum_nil, mul_zero, add_zero]
      | cons t rest ih =>
        intro acc out hf
        simp only [List.foldl_cons] at hf
        conv_lhs at hf => arg 2; unfold zonalC3ATermStep
        cases hc : scaleZonalCoeffExact (2 * delta * M (zonalRowIndex cfg.d2 l 1 (0, 0)) (zonalRowIndex cfg.d2 l 2 tup2)) t with
        | none => rw [hc] at hf; dsimp only at hf; rw [hnone_t] at hf; cases hf
        | some c =>
          rw [hc] at hf; dsimp only at hf
          have hstep := evalZonalC3ATerm_sound l tup2.2 tup2.1 _ c t hc x0 x1 x2
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
            show (![(1 : ℝ), x2, x0, x1, x0, x1] : Fin 6 → ℝ) 5 = x1 from rfl] at hstep
          cases hit : evalZonalC3ATerm l tup2.2 tup2.1 c t with
          | none =>
            rw [hit] at hf hstep; dsimp only at hf hstep
            have hrec := ih acc out hf
            rw [hrec, List.map_cons, List.sum_cons]
            conv_rhs => arg 2; rw [mul_add]
            by_cases hle : tup2.2 ≤ 0 <;> simp only [hle, ite_true, ite_false] at hstep ⊢
            all_goals rw [← hstep, zero_add]
          | some item =>
            rw [hit] at hf hstep; dsimp only at hf hstep
            have hrec := ih (item :: acc) out hf
            rw [hrec, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
            rcases item with ⟨⟨ep, em⟩, p⟩
            dsimp only [evalItem] at hstep ⊢
            conv_rhs => arg 2; rw [mul_add]
            by_cases hle : tup2.2 ≤ 0 <;> simp only [hle, ite_true, ite_false] at hstep ⊢
            all_goals rw [hstep, add_comm _ ((acc.map evalItem).sum), add_assoc]
    have hfold : ∀ (l2 : List (ℕ × ℕ)) (acc out : List _),
        l2.foldl (fun a2 tup2 =>
          (zonalFile cfg.table l 0 tup2.2).foldl
            (zonalC3ATermStep l (2 * delta * M (zonalRowIndex cfg.d2 l 1 (0, 0)) (zonalRowIndex cfg.d2 l 2 tup2))
              tup2.1 tup2.2) a2) (some acc) = some out →
        (out.map evalItem).sum = (acc.map evalItem).sum +
          2 * (delta : ℝ) * (l2.map fun tup2 =>
            ((M (zonalRowIndex cfg.d2 l 1 (0, 0)) (zonalRowIndex cfg.d2 l 2 tup2) : ℤ) : ℝ) *
              zhat cfg l [u] [v, w] (0, 0) tup2).sum := by
      intro l2; induction l2 with
      | nil => intro acc out hf; simp at hf; subst hf; simp
      | cons tup2 rest ih =>
        intro acc out hf
        simp only [List.foldl_cons] at hf
        cases hm : (zonalFile cfg.table l 0 tup2.2).foldl
            (zonalC3ATermStep l (2 * delta * M (zonalRowIndex cfg.d2 l 1 (0, 0)) (zonalRowIndex cfg.d2 l 2 tup2))
              tup2.1 tup2.2) (some acc) with
        | none =>
          rw [hm] at hf
          have hnn : ∀ xs : List (ℕ × ℕ), xs.foldl (fun a2 t2 =>
              (zonalFile cfg.table l 0 t2.2).foldl
                (zonalC3ATermStep l (2 * delta * M (zonalRowIndex cfg.d2 l 1 (0, 0)) (zonalRowIndex cfg.d2 l 2 t2))
                  t2.1 t2.2) a2) none = none := fun xs => by
            induction xs with | nil => rfl | cons y ys ihy => simp only [List.foldl_cons, hnone_t, ihy]
          rw [hnn] at hf; cases hf
        | some mid =>
          rw [hm] at hf
          have h1 := hts tup2 (zonalFile cfg.table l 0 tup2.2) acc mid hm
          have h2 := ih mid out hf
          have hz_eq : ((2 * delta * M (zonalRowIndex cfg.d2 l 1 (0, 0)) (zonalRowIndex cfg.d2 l 2 tup2) : ℤ) : ℝ) *
              x2 ^ tup2.1 *
              ((zonalFile cfg.table l 0 tup2.2).map fun t =>
                let (a, b, u0, u1, s0, s1, s2, s3) :=
                  if tup2.2 ≤ 0 then
                    (0, tup2.2, (1 : ℝ), x2, x0 + x1 + x0 + x1, x0 + x1 - x0 - x1,
                     x0 - x1 + x0 - x1, x0 - x1 - x0 + x1)
                  else
                    (tup2.2, 0, x2, (1 : ℝ), x0 + x1 + x0 + x1, x0 - x1 + x0 - x1,
                     x0 + x1 - x0 - x1, x0 - x1 - x0 + x1)
                let e0 := t.e.getD 0 0; let e1 := t.e.getD 1 0; let e2 := t.e.getD 2 0; let e3 := t.e.getD 3 0
                let f0 := (l.1 - a - (e0 + e2)) / 2; let f1 := (l.2 + a - (e1 + e3)) / 2
                let f2 := (l.1 - b - (e0 + e1)) / 2; let f3 := (l.2 + b - (e2 + e3)) / 2
                ((t.num : ℝ) / (t.den : ℝ)) *
                  (∏ r : Fin 4, (![s0, s1, s2, s3] : Fin 4 → ℝ) r ^ (t.e.getD r.val 0)) *
                  ((2 * (1 + u0)) ^ f0 * (2 * (1 - u0)) ^ f1 * (2 * (1 + u1)) ^ f2 * (2 * (1 - u1)) ^ f3)).sum =
              2 * (delta : ℝ) * (((M (zonalRowIndex cfg.d2 l 1 (0, 0)) (zonalRowIndex cfg.d2 l 2 tup2) : ℤ) : ℝ) *
                zhat cfg l [u] [v, w] (0, 0) tup2) := by
            rcases tup2 with ⟨j2, k2⟩
            unfold zhat; rw [hips]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, one_mul]
            unfold evalZonal
            by_cases hle : k2 ≤ 0
            · have h0 : k2 = 0 := by omega
              subst h0
              have hle0 : (0 : ℕ) ≤ 0 := Nat.le_refl 0
              simp only [hle0, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
                show (![(1 : ℝ), x2, x0, x1, x0, x1] : Fin 6 → ℝ) 5 = x1 from rfl]
              push_cast; ring
            · have hzf : zonalFile cfg.table l 0 k2 = zonalFile cfg.table l k2 0 := by
                unfold zonalFile; simp only [hle, Nat.zero_le, ite_true, ite_false]
              simp only [hle, ite_false, hzf, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
                show (![(1 : ℝ), x2, x0, x1, x0, x1] : Fin 6 → ℝ) 5 = x1 from rfl]
              push_cast; ring
          rw [h2, h1, hz_eq, List.map_cons, List.sum_cons, mul_add]; ring
    have hmain := hfold (admTuples cfg.d2 l 2) [] raw hraw
    simp only [List.map_nil, List.sum_nil, zero_add] at hmain
    rw [hmain]
    unfold zonalBlockPairVal
    have ha1 : admTuples cfg.d2 l 1 = [(0, 0)] := by simp [admTuples, hl2b]
    simp only [List.length_cons, List.length_nil, ha1,
      List.map_singleton, List.sum_singleton]
    rfl
  · have hl2b : (l.2 == 0) = false := beq_false_of_ne hl2
    simp only [hl2b, Bool.false_eq_true, ite_false] at hraw
    cases hraw
    unfold zonalBlockPairVal
    have ha1 : admTuples cfg.d2 l 1 = [] := by simp [admTuples, hl2b]
    simp [ha1]

/-- Exact verifier for grouped `C3` Type-A targets `List ((ℕ × ℕ) × List (ℕ × ℤ))` (NO carry needed!). -/
def checkC3ATargets (cfg : ZonalCfg) (delta : Int) (l : ℕ × ℕ) (M : ℕ → ℕ → ℤ)
    (targets : List ((ℕ × ℕ) × List (ℕ × ℤ))) : Bool :=
  match zonalBlockC3ARawTerms cfg delta l M with
  | none => false
  | some raw =>
    let tgtKeys := targets.map Prod.fst
    let allCov := raw.all fun (ev, _) => tgtKeys.contains ev
    let noDup := isNoDupList tgtKeys
    let allEq := targets.all fun (ev, tgtPoly) =>
      let matching := (raw.filterMap fun (e, p) => if e == ev then some p else none).flatten
      normalizePoly1 matching == normalizePoly1 tgtPoly
    allCov && noDup && allEq

theorem checkC3ATargets_sound {n : ℕ} (cfg : ZonalCfg) (delta : Int) (l : ℕ × ℕ)
    (B : ChunkedTriFactor) (u v w : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1)
    (x0 x1 x2 : ℝ) (hx0 : x0 = inner ℝ u v) (hx1 : x1 = inner ℝ u w) (hx2 : x2 = inner ℝ v w)
    (targets : List ((ℕ × ℕ) × List (ℕ × ℤ)))
    (h : checkC3ATargets cfg delta l
      (fun i j => sumFin B.dim (fun k => B.getEntry i k * B.getEntry j k)) targets = true) :
    (targets.map fun ((ep, em), tgtPoly) =>
      evalPoly1R tgtPoly x2 * (2 * x0 + 2 * x1) ^ ep * (2 * x0 - 2 * x1) ^ em).sum =
      2 * (delta : ℝ) * zonalBlockPairVal cfg l B [u] [v, w] := by
  unfold checkC3ATargets at h
  cases hraw : zonalBlockC3ARawTerms cfg delta l
      (fun i j => sumFin B.dim (fun k => B.getEntry i k * B.getEntry j k)) with
  | none => rw [hraw] at h; cases h
  | some raw =>
    rw [hraw] at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    rcases h with ⟨⟨hallCov, hnoDupB⟩, hallEq⟩
    have hnodup : (targets.map Prod.fst).Nodup := isNoDupList_sound _ hnoDupB
    have hflat : ∀ (ps : List (List (ℕ × ℤ))), evalPoly1R ps.flatten x2 = (ps.map fun p => evalPoly1R p x2).sum := by
      intro ps; induction ps with
      | nil => simp [evalPoly1R]
      | cons p rest ih => simp [List.flatten_cons, evalPoly1R_append, ih]
    have hL_term : ∀ tp ∈ targets,
        (let ((ep, em), tgtPoly) := tp
         evalPoly1R tgtPoly x2 * (2 * x0 + 2 * x1) ^ ep * (2 * x0 - 2 * x1) ^ em) =
        (raw.map fun (e, p) =>
          if e == tp.1 then evalPoly1R p x2 * (2 * x0 + 2 * x1) ^ tp.1.1 * (2 * x0 - 2 * x1) ^ tp.1.2
          else 0).sum := by
      intro tp htp; rcases tp with ⟨⟨ep, em⟩, tgtPoly⟩
      have heq := beq_iff_eq.mp (hallEq ((ep, em), tgtPoly) htp)
      have hev : evalPoly1R tgtPoly x2 =
          evalPoly1R ((raw.filterMap fun (e, p) => if e == (ep, em) then some p else none).flatten) x2 := by
        rw [← evalPoly1R_normalizePoly1, ← heq, evalPoly1R_normalizePoly1]
      dsimp only; rw [hev, hflat]
      have hmul_r : ∀ (xs : List ℝ) (k : ℝ), xs.sum * k = (xs.map fun v => v * k).sum := fun xs k => by
        induction xs with | nil => simp | cons a t ih => simp [add_mul, ih]
      rw [hmul_r, hmul_r, List.map_map, List.map_map]
      have hflt : ∀ (rs : List ((ℕ × ℕ) × List (ℕ × ℤ))),
          ((rs.filterMap fun (e, p) => if e == (ep, em) then some p else none).map
            ((fun v => v * (2 * x0 - 2 * x1) ^ em) ∘ (fun v => v * (2 * x0 + 2 * x1) ^ ep) ∘
              fun p => evalPoly1R p x2)).sum =
          (rs.map fun (e, p) =>
            if e == (ep, em) then evalPoly1R p x2 * (2 * x0 + 2 * x1) ^ ep * (2 * x0 - 2 * x1) ^ em else 0).sum := by
        intro rs; induction rs with
        | nil => simp
        | cons hd tl ih =>
          rcases hd with ⟨e, p⟩
          simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
          by_cases hc : (e == (ep, em)) = true
          · simp only [hc, ite_true, List.map_cons, List.sum_cons, Function.comp_apply, ih]
          · have hcf := Bool.eq_false_iff.mpr hc
            simp only [hcf, Bool.false_eq_true, ite_false, zero_add, ih]
      exact hflt raw
    rw [List.map_congr_left hL_term]
    have hswap : ∀ (la : List ((ℕ × ℕ) × List (ℕ × ℤ))) (lb : List ((ℕ × ℕ) × List (ℕ × ℤ)))
        (f : ((ℕ × ℕ) × List (ℕ × ℤ)) → ((ℕ × ℕ) × List (ℕ × ℤ)) → ℝ),
        (la.map fun a => (lb.map fun b => f a b).sum).sum =
        (lb.map fun b => (la.map fun a => f a b).sum).sum := fun la lb f => by
      induction la with | nil => simp | cons hd tl ih => simp [ih]
    rw [hswap, ← zonalBlockC3ARawTerms_sound cfg delta l B u v w hu x0 x1 x2 hx0 hx1 hx2 raw hraw]
    congr 1; refine List.map_congr_left fun r hr => ?_
    rcases r with ⟨ev, p⟩
    have hmem : ev ∈ targets.map Prod.fst := List.elem_iff.mp (hallCov (ev, p) hr)
    have hpick : ∀ (ks : List (ℕ × ℕ)) (val : ℝ),
        ks.Nodup → ev ∈ ks → (ks.map fun k => if ev == k then val else 0).sum = val := by
      intro ks val; induction ks with
      | nil => intro _ hm; simp at hm
      | cons k tl ih =>
        intro hnd hm; rcases List.nodup_cons.mp hnd with ⟨hnot, htl⟩
        simp only [List.map_cons, List.sum_cons]
        by_cases he : ev = k
        · subst he
          have hz : (tl.map fun k' => if ev == k' then val else 0).sum = 0 := by
            have h0 : ∀ k' ∈ tl, (if ev == k' then val else 0) = 0 := fun k' hk' => by
              have hne : ev ≠ k' := fun h => hnot (h ▸ hk')
              simp [beq_false_of_ne hne]
            rw [List.map_congr_left h0]; simp
          simp only [beq_self_eq_true, ite_true, hz, add_zero]
        · have hmem' : ev ∈ tl := by simp [he] at hm; exact hm
          simp only [beq_false_of_ne he, Bool.false_eq_true, ite_false, zero_add, ih htl hmem']
    have hrew : (targets.map fun tp =>
        if ev == tp.1 then evalPoly1R p x2 * (2 * x0 + 2 * x1) ^ tp.1.1 * (2 * x0 - 2 * x1) ^ tp.1.2 else 0) =
        ((targets.map Prod.fst).map fun k =>
          if ev == k then evalPoly1R p x2 * (2 * x0 + 2 * x1) ^ ev.1 * (2 * x0 - 2 * x1) ^ ev.2 else 0) := by
      rw [List.map_map]; refine List.map_congr_left fun tp _ => ?_
      by_cases he : (ev == tp.1) = true
      · have heq := beq_iff_eq.mp he; simp only [heq, Function.comp_apply]
      · have hcf := Bool.eq_false_iff.mpr he; simp only [hcf, Bool.false_eq_true, ite_false, Function.comp_apply]
    rw [hrew, hpick (targets.map Prod.fst) _ hnodup hmem]

/-! ## 2. Unified Exact Recursive `S`-Power Table Verifier (`C3` Type-A/B & `C4`) -/

/-- Exact normalized `SparseIntPoly` check for degree `≤ d` and valid 6-byte keys. -/
def checkPolyDegLe (d : Nat) (p : SparseIntPoly) : Bool :=
  p.all fun (k, _) => isValidMonKey6 k && decide (monDeg6 k ≤ d)

theorem checkPolyDegLe_sound (d : Nat) (p : SparseIntPoly) (h : checkPolyDegLe d p = true) :
    ∀ t ∈ p, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ d := by
  intro t ht
  have h1 := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h t ht)
  exact ⟨h1.1, of_decide_eq_true h1.2⟩

theorem toMvPolyR_eq_of_sparsePolyEq (p q : SparseIntPoly) (h : sparsePolyEq p q = true) :
    toMvPolyR p = toMvPolyR q :=
  congrArg toMvPolyR (sparsePolyEq_sound p q h)

theorem toMvPolyR_mulPoly (p q : SparseIntPoly)
    (hno : ∀ t ∈ p, ∀ u ∈ q, noByteOverflow t.1 u.1 = true) :
    toMvPolyR (mulPoly p q) = toMvPolyR p * toMvPolyR q := by
  apply MvPolynomial.funext; intro x
  rw [map_mul, eval_toMvPolyR, eval_toMvPolyR, eval_toMvPolyR]
  exact evalPoly6R_mulPoly p q x hno

theorem toMvPolyR_addPolyNorm (p q : SparseIntPoly) :
    toMvPolyR (addPolyNorm p q) = toMvPolyR p + toMvPolyR q := by
  apply MvPolynomial.funext; intro x
  rw [map_add, eval_toMvPolyR, eval_toMvPolyR, eval_toMvPolyR, evalPoly6R_addPolyNorm]

theorem toMvPolyR_scalePoly (c : Int) (p : SparseIntPoly) :
    toMvPolyR (scalePoly c p) = MvPolynomial.C (c : ℝ) * toMvPolyR p := by
  apply MvPolynomial.funext; intro x
  rw [map_mul, MvPolynomial.eval_C, eval_toMvPolyR, eval_toMvPolyR, evalPoly6R_scalePoly]

/-- Recursive verifier for a table of powers `L0^e0 * L1^e1 * L2^e2 * L3^e3` (`e0+e1+e2+e3 ≤ maxDeg`). -/
def checkSPow4Table (maxDeg : Nat) (L0 L1 L2 L3 : SparseIntPoly)
    (tbl : List ((ℕ × ℕ × ℕ × ℕ) × SparseIntPoly)) : Bool :=
  let linOk := checkPolyDegLe 1 L0 && checkPolyDegLe 1 L1 && checkPolyDegLe 1 L2 && checkPolyDegLe 1 L3
  let lookup (k : ℕ × ℕ × ℕ × ℕ) : Option SparseIntPoly :=
    (tbl.find? fun e => e.1 == k).map Prod.snd
  let entriesOk := tbl.all fun ((e0, e1, e2, e3), P) =>
    checkPolyDegLe maxDeg P &&
    if e0 == 0 && e1 == 0 && e2 == 0 && e3 == 0 then
      sparsePolyEq P [(0, 1)]
    else if e0 > 0 then
      match lookup (e0 - 1, e1, e2, e3) with
      | some Q => sparsePolyEq P (mulPoly Q L0)
      | none => false
    else if e1 > 0 then
      match lookup (e0, e1 - 1, e2, e3) with
      | some Q => sparsePolyEq P (mulPoly Q L1)
      | none => false
    else if e2 > 0 then
      match lookup (e0, e1, e2 - 1, e3) with
      | some Q => sparsePolyEq P (mulPoly Q L2)
      | none => false
    else
      match lookup (e0, e1, e2, e3 - 1) with
      | some Q => sparsePolyEq P (mulPoly Q L3)
      | none => false
  decide (maxDeg ≤ 20) && linOk && entriesOk

theorem checkSPow4Table_sound (maxDeg : Nat) (L0 L1 L2 L3 : SparseIntPoly)
    (tbl : List ((ℕ × ℕ × ℕ × ℕ) × SparseIntPoly))
    (h : checkSPow4Table maxDeg L0 L1 L2 L3 tbl = true) :
    ∀ entry ∈ tbl,
      (∀ t ∈ entry.2, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ maxDeg) ∧
      toMvPolyR entry.2 =
        (toMvPolyR L0) ^ entry.1.1 * (toMvPolyR L1) ^ entry.1.2.1 *
        (toMvPolyR L2) ^ entry.1.2.2.1 * (toMvPolyR L3) ^ entry.1.2.2.2 := by
  unfold checkSPow4Table at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨hmaxD, ⟨⟨⟨hL0, hL1⟩, hL2⟩, hL3⟩⟩, hentAll⟩
  have hmd : maxDeg ≤ 20 := of_decide_eq_true hmaxD
  have hL0' := checkPolyDegLe_sound 1 L0 hL0
  have hL1' := checkPolyDegLe_sound 1 L1 hL1
  have hL2' := checkPolyDegLe_sound 1 L2 hL2
  have hL3' := checkPolyDegLe_sound 1 L3 hL3
  have hdeg_ent : ∀ e ∈ tbl, ∀ t ∈ e.2, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ maxDeg := fun e he =>
    checkPolyDegLe_sound maxDeg e.2 (hentAll e he).1
  have hno_mul : ∀ (Q L : SparseIntPoly),
      (∀ t ∈ Q, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ maxDeg) →
      (∀ u ∈ L, isValidMonKey6 u.1 = true ∧ monDeg6 u.1 ≤ 1) →
      ∀ t ∈ Q, ∀ u ∈ L, noByteOverflow t.1 u.1 = true := fun Q L hQ hL t ht u hu =>
    noByteOverflow_of_deg_le_20 t.1 u.1 (hQ t ht).1 (le_trans (hQ t ht).2 hmd)
      (hL u hu).1 (le_trans (hL u hu).2 (by omega))
  have hstrong : ∀ s : Nat, ∀ entry ∈ tbl,
      entry.1.1 + entry.1.2.1 + entry.1.2.2.1 + entry.1.2.2.2 = s →
      toMvPolyR entry.2 =
        (toMvPolyR L0) ^ entry.1.1 * (toMvPolyR L1) ^ entry.1.2.1 *
        (toMvPolyR L2) ^ entry.1.2.2.1 * (toMvPolyR L3) ^ entry.1.2.2.2 := by
    intro s; induction s with
    | zero =>
      intro entry he hsum
      rcases entry with ⟨⟨e0, e1, e2, e3⟩, P⟩; dsimp only at hsum ⊢
      have he0 : e0 = 0 := by omega
      have he1 : e1 = 0 := by omega
      have he2 : e2 = 0 := by omega
      have he3 : e3 = 0 := by omega
      subst he0; subst he1; subst he2; subst he3
      have hchk := (hentAll ((0, 0, 0, 0), P) he).2
      simp only [beq_self_eq_true, and_self, ite_true] at hchk
      rw [toMvPolyR_eq_of_sparsePolyEq P [(0, 1)] hchk]
      apply MvPolynomial.funext; intro x
      simp [toMvPolyR, MvPolynomial.eval_monomial, monToFinsupp_apply, monExp]
    | succ m ih =>
      intro entry he hsum
      rcases entry with ⟨⟨e0, e1, e2, e3⟩, P⟩; dsimp only at hsum ⊢
      have hchk := (hentAll ((e0, e1, e2, e3), P) he).2
      have hnz : ¬((((e0 == 0) = true ∧ (e1 == 0) = true) ∧ (e2 == 0) = true) ∧ (e3 == 0) = true) := by
        intro hc; simp only [beq_iff_eq] at hc; omega
      simp only [hnz, ite_false] at hchk
      by_cases h0 : e0 > 0
      · simp only [h0, ite_true] at hchk
        cases hfind : tbl.find? (fun e => e.1 == (e0 - 1, e1, e2, e3)) with
        | none => simp [hfind] at hchk
        | some qent =>
          simp only [hfind, Option.map_some] at hchk
          have hqmem := List.mem_of_find?_eq_some hfind
          have hqb := List.find?_some hfind
          have hqkey : qent.1 = (e0 - 1, e1, e2, e3) := beq_iff_eq.mp hqb
          have hqih := ih qent hqmem (by rw [hqkey]; dsimp only; omega)
          rw [hqkey] at hqih; dsimp only at hqih
          rw [toMvPolyR_eq_of_sparsePolyEq P (mulPoly qent.2 L0) hchk,
              toMvPolyR_mulPoly qent.2 L0 (hno_mul qent.2 L0 (hdeg_ent qent hqmem) hL0'), hqih]
          have he0' : e0 = (e0 - 1) + 1 := by omega
          conv_rhs => rw [he0', pow_succ]
          ring
      · simp only [h0, ite_false] at hchk
        by_cases h1 : e1 > 0
        · simp only [h1, ite_true] at hchk
          cases hfind : tbl.find? (fun e => e.1 == (e0, e1 - 1, e2, e3)) with
          | none => simp [hfind] at hchk
          | some qent =>
            simp only [hfind, Option.map_some] at hchk
            have hqmem := List.mem_of_find?_eq_some hfind
            have hqb := List.find?_some hfind
            have hqkey : qent.1 = (e0, e1 - 1, e2, e3) := beq_iff_eq.mp hqb
            have hqih := ih qent hqmem (by rw [hqkey]; dsimp only; omega)
            rw [hqkey] at hqih; dsimp only at hqih
            rw [toMvPolyR_eq_of_sparsePolyEq P (mulPoly qent.2 L1) hchk,
                toMvPolyR_mulPoly qent.2 L1 (hno_mul qent.2 L1 (hdeg_ent qent hqmem) hL1'), hqih]
            have he1' : e1 = (e1 - 1) + 1 := by omega
            conv_rhs => rw [he1', pow_succ]
            ring
        · simp only [h1, ite_false] at hchk
          by_cases h2 : e2 > 0
          · simp only [h2, ite_true] at hchk
            cases hfind : tbl.find? (fun e => e.1 == (e0, e1, e2 - 1, e3)) with
            | none => simp [hfind] at hchk
            | some qent =>
              simp only [hfind, Option.map_some] at hchk
              have hqmem := List.mem_of_find?_eq_some hfind
              have hqb := List.find?_some hfind
              have hqkey : qent.1 = (e0, e1, e2 - 1, e3) := beq_iff_eq.mp hqb
              have hqih := ih qent hqmem (by rw [hqkey]; dsimp only; omega)
              rw [hqkey] at hqih; dsimp only at hqih
              rw [toMvPolyR_eq_of_sparsePolyEq P (mulPoly qent.2 L2) hchk,
                  toMvPolyR_mulPoly qent.2 L2 (hno_mul qent.2 L2 (hdeg_ent qent hqmem) hL2'), hqih]
              have he2' : e2 = (e2 - 1) + 1 := by omega
              conv_rhs => rw [he2', pow_succ]
              ring
          · simp only [h2, ite_false] at hchk
            cases hfind : tbl.find? (fun e => e.1 == (e0, e1, e2, e3 - 1)) with
            | none => simp [hfind] at hchk
            | some qent =>
              simp only [hfind, Option.map_some] at hchk
              have hqmem := List.mem_of_find?_eq_some hfind
              have hqb := List.find?_some hfind
              have hqkey : qent.1 = (e0, e1, e2, e3 - 1) := beq_iff_eq.mp hqb
              have hqih := ih qent hqmem (by rw [hqkey]; dsimp only; omega)
              rw [hqkey] at hqih; dsimp only at hqih
              rw [toMvPolyR_eq_of_sparsePolyEq P (mulPoly qent.2 L3) hchk,
                  toMvPolyR_mulPoly qent.2 L3 (hno_mul qent.2 L3 (hdeg_ent qent hqmem) hL3'), hqih]
              have he3' : e3 = (e3 - 1) + 1 := by omega
              conv_rhs => rw [he3', pow_succ]
              ring
  intro entry he
  exact ⟨hdeg_ent entry he, hstrong _ entry he rfl⟩

/-! ## 3. Exact `C3` Zonal Contraction & 3-Permutation Symmetrization -/

/-- Embed a 2-variable polynomial `(e0, e1, c)` into variables `(v0, v1)` (`v0 ≠ v1`, `< 6`) of `SparseIntPoly`. -/
def embedPoly2To6 (v0 v1 : Nat) (p : List (ℕ × ℕ × ℤ)) : SparseIntPoly :=
  p.map fun (e0, e1, c) => ((e0 <<< (8 * v0)) + (e1 <<< (8 * v1)), c)

theorem evalPoly6R_embedPoly2To6_01 (p : List (ℕ × ℕ × ℤ))
    (hdeg : ∀ t ∈ p, t.1 < 256 ∧ t.2.1 < 256) (x : Fin 6 → ℝ) :
    evalPoly6R (embedPoly2To6 0 1 p) x = evalPoly2R (x 0) (x 1) p := by
  induction p with
  | nil => simp [embedPoly2To6, evalPoly6R, evalPoly2R]
  | cons hd tl ih =>
    rcases hd with ⟨e0, e1, c⟩
    have he0 : e0 < 256 := (hdeg (e0, e1, c) (List.Mem.head tl)).1
    have he1 : e1 < 256 := (hdeg (e0, e1, c) (List.Mem.head tl)).2
    change (c : ℝ) * evalMon6R x ((e0 <<< 0) + (e1 <<< 8)) + evalPoly6R (embedPoly2To6 0 1 tl) x =
      (c : ℝ) * (x 0) ^ e0 * (x 1) ^ e1 + evalPoly2R (x 0) (x 1) tl
    rw [ih (fun t ht => hdeg t (List.Mem.tail _ ht))]
    have hm : evalMon6R x ((e0 <<< 0) + (e1 <<< 8)) = (x 0) ^ e0 * (x 1) ^ e1 := by
      unfold evalMon6R monExp
      have hk : (e0 <<< 0) + (e1 <<< 8) = e0 + 256 * e1 := by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; norm_num; ring
      rw [hk]
      have h0 : (e0 + 256 * e1) >>> 0 % 256 = e0 := by
        rw [Nat.shiftRight_eq_div_pow]; norm_num; omega
      have h1 : (e0 + 256 * e1) >>> 8 % 256 = e1 := by
        rw [Nat.shiftRight_eq_div_pow]; norm_num; omega
      have h2 : (e0 + 256 * e1) >>> 16 % 256 = 0 := by
        rw [Nat.shiftRight_eq_div_pow]; norm_num; omega
      have h3 : (e0 + 256 * e1) >>> 24 % 256 = 0 := by
        rw [Nat.shiftRight_eq_div_pow]; norm_num; omega
      have h4 : (e0 + 256 * e1) >>> 32 % 256 = 0 := by
        rw [Nat.shiftRight_eq_div_pow]; norm_num; omega
      have h5 : (e0 + 256 * e1) >>> 40 % 256 = 0 := by
        rw [Nat.shiftRight_eq_div_pow]; norm_num; omega
      simp only [h0, h1, h2, h3, h4, h5, pow_zero, mul_one]
    rw [hm]; ring

private theorem monExp_packMon6_all (e0 e1 e2 e3 e4 e5 : Nat)
    (h0 : e0 < 256) (h1 : e1 < 256) (h2 : e2 < 256)
    (h3 : e3 < 256) (h4 : e4 < 256) (h5 : e5 < 256) :
    monExp (packMon6 e0 e1 e2 e3 e4 e5) 0 = e0 ∧
    monExp (packMon6 e0 e1 e2 e3 e4 e5) 1 = e1 ∧
    monExp (packMon6 e0 e1 e2 e3 e4 e5) 2 = e2 ∧
    monExp (packMon6 e0 e1 e2 e3 e4 e5) 3 = e3 ∧
    monExp (packMon6 e0 e1 e2 e3 e4 e5) 4 = e4 ∧
    monExp (packMon6 e0 e1 e2 e3 e4 e5) 5 = e5 := by
  unfold monExp packMon6
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  norm_num
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Permute a 3-variable `SparseIntPoly` (in `x0, x1, x2`) by `(x0, x1, x2) ↦ (x0, x2, x1)` (`p021`)
    or `(x1, x2, x0)` (`p120`). -/
def permMonC3 (mode : Nat) (k : MonKey6) : MonKey6 :=
  let e0 := monExp k 0; let e1 := monExp k 1; let e2 := monExp k 2
  if mode == 1 then packMon6 e0 e2 e1 0 0 0
  else packMon6 e2 e0 e1 0 0 0

def permPolyC3 (mode : Nat) (p : SparseIntPoly) : SparseIntPoly :=
  p.map fun (k, c) => (permMonC3 mode k, c)

theorem evalPoly6R_permPolyC3_1 (p : SparseIntPoly)
    (h3 : ∀ t ∈ p, monExp t.1 3 = 0 ∧ monExp t.1 4 = 0 ∧ monExp t.1 5 = 0)
    (x0 x1 x2 : ℝ) :
    evalPoly6R (permPolyC3 1 p) ![x0, x1, x2, 0, 0, 0] = evalPoly6R p ![x0, x2, x1, 0, 0, 0] := by
  induction p with
  | nil => simp [permPolyC3, evalPoly6R]
  | cons hd tl ih =>
    rcases hd with ⟨k, c⟩
    have hk := h3 (k, c) (List.Mem.head tl)
    change (c : ℝ) * evalMon6R ![x0, x1, x2, 0, 0, 0] (permMonC3 1 k) +
        evalPoly6R (permPolyC3 1 tl) ![x0, x1, x2, 0, 0, 0] =
      (c : ℝ) * evalMon6R ![x0, x2, x1, 0, 0, 0] k + evalPoly6R tl ![x0, x2, x1, 0, 0, 0]
    rw [ih (fun t ht => h3 t (List.Mem.tail _ ht))]
    congr 1; congr 1
    unfold evalMon6R permMonC3
    rcases monExp_packMon6_all (monExp k 0) (monExp k 2) (monExp k 1) 0 0 0
      (monExp_lt_256 k 0) (monExp_lt_256 k 2) (monExp_lt_256 k 1) (by decide) (by decide) (by decide) with
      ⟨hm0, hm1, hm2, hm3, hm4, hm5⟩
    simp only [beq_self_eq_true, ite_true, hm0, hm1, hm2, hm3, hm4, hm5, hk.1, hk.2.1, hk.2.2,
      pow_zero, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring

theorem evalPoly6R_permPolyC3_2 (p : SparseIntPoly)
    (h3 : ∀ t ∈ p, monExp t.1 3 = 0 ∧ monExp t.1 4 = 0 ∧ monExp t.1 5 = 0)
    (x0 x1 x2 : ℝ) :
    evalPoly6R (permPolyC3 2 p) ![x0, x1, x2, 0, 0, 0] = evalPoly6R p ![x1, x2, x0, 0, 0, 0] := by
  induction p with
  | nil => simp [permPolyC3, evalPoly6R]
  | cons hd tl ih =>
    rcases hd with ⟨k, c⟩
    have hk := h3 (k, c) (List.Mem.head tl)
    change (c : ℝ) * evalMon6R ![x0, x1, x2, 0, 0, 0] (permMonC3 2 k) +
        evalPoly6R (permPolyC3 2 tl) ![x0, x1, x2, 0, 0, 0] =
      (c : ℝ) * evalMon6R ![x1, x2, x0, 0, 0, 0] k + evalPoly6R tl ![x1, x2, x0, 0, 0, 0]
    rw [ih (fun t ht => h3 t (List.Mem.tail _ ht))]
    congr 1; congr 1
    unfold evalMon6R permMonC3
    rcases monExp_packMon6_all (monExp k 2) (monExp k 0) (monExp k 1) 0 0 0
      (monExp_lt_256 k 2) (monExp_lt_256 k 0) (monExp_lt_256 k 1) (by decide) (by decide) (by decide) with
      ⟨hm0, hm1, hm2, hm3, hm4, hm5⟩
    simp only [show ((2 : Nat) == 1) = false by decide, Bool.false_eq_true, ite_false,
      hm0, hm1, hm2, hm3, hm4, hm5, hk.1, hk.2.1, hk.2.2,
      pow_zero, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring

/-! ## 4. Exact `C4` Separable `mMid` (`0x00FFFFFFFF00`) Canonical-Rep Contraction -/

/-- Exact 2-variable coefficient lookup in a `List (ℕ × ℕ × ℤ)`. -/
def poly2Coeff (p : List (ℕ × ℕ × ℤ)) (a0 a5 : ℕ) : ℤ :=
  p.foldl (fun acc (e0, e5, c) => if e0 == a0 && e5 == a5 then acc + c else acc) 0

/-- Exact `x1..x4` middle-4-bytes mask of a `MonKey6` (zeroes byte 0 and byte 5). -/
def monMid4 (k : MonKey6) : MonKey6 :=
  packMon6 0 (monExp k 1) (monExp k 2) (monExp k 3) (monExp k 4) 0

theorem isValidMonKey6_monMid4 (k : MonKey6) : isValidMonKey6 (monMid4 k) = true :=
  isValidMonKey6_packMon6 0 (monExp k 1) (monExp k 2) (monExp k 3) (monExp k 4) 0
    (by decide) (monExp_lt_256 k 1) (monExp_lt_256 k 2) (monExp_lt_256 k 3) (monExp_lt_256 k 4) (by decide)

/-- **Separable `mMid` Coefficient Theorem (`coeff_poly2ToMv_mul_mid4`):**
    If `sPoly` depends ONLY on variables `x1, x2, x3, x4` (`monExp k 0 = 0 ∧ monExp k 5 = 0`),
    then the coefficient of `monToFinsupp m` in `poly2ToMv 0 5 tgt * toMvPolyR sPoly`
    is the EXACT product `poly2Coeff tgt (monExp m 0) (monExp m 5) * polyCoeff sPoly (monMid4 m)`!
    (Zero 6-var convolution needed!) -/
theorem coeff_poly2ToMv_mul_mid4 (tgt : List (ℕ × ℕ × ℤ)) (sPoly : SparseIntPoly)
    (hs_valid : ∀ t ∈ sPoly, isValidMonKey6 t.1 = true ∧ monExp t.1 0 = 0 ∧ monExp t.1 5 = 0)
    (m : MonKey6) (_hm : isValidMonKey6 m = true) :
    (poly2ToMv 0 5 tgt * toMvPolyR sPoly).coeff (monToFinsupp m) =
      ((poly2Coeff tgt (monExp m 0) (monExp m 5) * polyCoeff sPoly (monMid4 m) : ℤ) : ℝ) := by
  have hmid_val := isValidMonKey6_monMid4 m
  have hs_coeff : (toMvPolyR sPoly).coeff (monToFinsupp (monMid4 m)) = (polyCoeff sPoly (monMid4 m) : ℝ) :=
    coeff_toMvPolyR sPoly (fun t ht => (hs_valid t ht).1) (monMid4 m) hmid_val
  have hterm : ∀ (e0 e5 : ℕ) (c : ℤ),
      ((MvPolynomial.C (c : ℝ) * (MvPolynomial.X 0) ^ e0 * (MvPolynomial.X 5) ^ e5) * toMvPolyR sPoly).coeff (monToFinsupp m) =
        if e0 = monExp m 0 ∧ e5 = monExp m 5 then (c : ℝ) * (polyCoeff sPoly (monMid4 m) : ℝ) else 0 := by
    intro e0 e5 c
    have hmon_eq : MvPolynomial.C (c : ℝ) * (MvPolynomial.X (0 : Fin 6) : MvPolynomial (Fin 6) ℝ) ^ e0 *
        (MvPolynomial.X (5 : Fin 6)) ^ e5 =
        MvPolynomial.monomial (Finsupp.single 0 e0 + Finsupp.single 5 e5) (c : ℝ) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hmon_eq, MvPolynomial.coeff_monomial_mul']
    by_cases hcond : e0 = monExp m 0 ∧ e5 = monExp m 5
    · rcases hcond with ⟨rfl, rfl⟩
      have hle : Finsupp.single (0 : Fin 6) (monExp m 0) + Finsupp.single 5 (monExp m 5) ≤ monToFinsupp m := by
        intro r; fin_cases r <;> simp [monToFinsupp_apply]
      have hsub : monToFinsupp m - (Finsupp.single (0 : Fin 6) (monExp m 0) + Finsupp.single 5 (monExp m 5)) =
          monToFinsupp (monMid4 m) := by
        ext r
        rcases monExp_packMon6_all 0 (monExp m 1) (monExp m 2) (monExp m 3) (monExp m 4) 0
          (by decide) (monExp_lt_256 m 1) (monExp_lt_256 m 2) (monExp_lt_256 m 3) (monExp_lt_256 m 4) (by decide) with
          ⟨hm0, hm1, hm2, hm3, hm4, hm5⟩
        fin_cases r <;> simp [monToFinsupp_apply, monMid4, hm0, hm1, hm2, hm3, hm4, hm5]
      simp only [hle, ite_true, hsub, hs_coeff, and_self]
    · simp only [hcond, ite_false]
      split
      · next hle =>
        set dsub : Fin 6 →₀ ℕ := monToFinsupp m - (Finsupp.single (0 : Fin 6) e0 + Finsupp.single 5 e5)
        have hsub05 : dsub 0 ≠ 0 ∨ dsub 5 ≠ 0 := by
          have h0le : e0 ≤ monExp m 0 := by simpa [monToFinsupp_apply] using hle 0
          have h5le : e5 ≤ monExp m 5 := by simpa [monToFinsupp_apply] using hle 5
          have hne : e0 ≠ monExp m 0 ∨ e5 ≠ monExp m 5 := by tauto
          rcases hne with hne0 | hne5
          · left; dsimp only [dsub]; simp [monToFinsupp_apply]; omega
          · right; dsimp only [dsub]; simp [monToFinsupp_apply]; omega
        have hzero : ∀ (ps : SparseIntPoly),
            (∀ t ∈ ps, monExp t.1 0 = 0 ∧ monExp t.1 5 = 0) →
            ∀ d : Fin 6 →₀ ℕ, (d 0 ≠ 0 ∨ d 5 ≠ 0) → (toMvPolyR ps).coeff d = 0 := by
          intro ps; induction ps with
          | nil => intro _ _ _; simp [toMvPolyR]
          | cons hd tl ih =>
            intro hps d hd0; rcases hd with ⟨k', c'⟩
            have hk05 := hps (k', c') (List.Mem.head tl)
            simp only [toMvPolyR, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial]
            have hne : monToFinsupp k' ≠ d := fun heq => by
              rcases hd0 with h0 | h5
              · exact h0 (by rw [← heq]; exact hk05.1)
              · exact h5 (by rw [← heq]; exact hk05.2)
            simp only [hne, ite_false, zero_add]
            exact ih (fun t ht => hps t (List.Mem.tail _ ht)) d hd0
        rw [hzero sPoly (fun t ht => (hs_valid t ht).2) dsub hsub05, mul_zero]
      · rfl
  have hgen : ∀ (l : List (ℕ × ℕ × ℤ)) (acc : ℤ),
      (acc : ℝ) * (polyCoeff sPoly (monMid4 m) : ℝ) +
        (poly2ToMv 0 5 l * toMvPolyR sPoly).coeff (monToFinsupp m) =
      ((l.foldl (fun a (e0, e5, c) => if e0 == monExp m 0 && e5 == monExp m 5 then a + c else a) acc : ℤ) : ℝ) *
        (polyCoeff sPoly (monMid4 m) : ℝ) := by
    intro l; induction l with
    | nil => intro acc; simp [poly2ToMv]
    | cons hd tl ih =>
      rcases hd with ⟨e0, e5, c⟩; intro acc
      simp only [poly2ToMv, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, List.foldl_cons]
      rw [hterm e0 e5 c]
      by_cases hcond : e0 = monExp m 0 ∧ e5 = monExp m 5
      · have hcb : (e0 == monExp m 0 && e5 == monExp m 5) = true := by
          simp [hcond.1, hcond.2]
        have hih := ih (acc + c)
        rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn), ite_eq_left_iff.mpr (fun hn => absurd hcb hn)]
        rw [← hih]; push_cast; ring
      · have hcb : (e0 == monExp m 0 && e5 == monExp m 5) = false := by
          by_contra hc; simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hc; exact hcond hc
        rw [ite_eq_right_iff.mpr (fun hp => absurd hp hcond), ite_eq_right_iff.mpr (fun hp => by rw [hcb] at hp; cases hp)]
        rw [zero_add]; exact ih acc
  have h0 := hgen tgt 0
  rw [Int.cast_zero, zero_mul, zero_add] at h0
  rw [h0]; unfold poly2Coeff; push_cast; ring

/-- Exact involution coefficient theorem for `MvPolynomial.rename (edgePermOfVert p)` when `p` is an involution! -/
theorem coeff_rename_involution (p : Nat × Nat × Nat × Nat)
    (hp_inv : ∀ r : Fin 6, edgePermOfVert p (edgePermOfVert p r) = r)
    (P : MvPolynomial (Fin 6) ℝ) (m : MonKey6) :
    (MvPolynomial.rename (edgePermOfVert p) P).coeff (monToFinsupp m) =
      P.coeff (monToFinsupp (permMonByVert p m)) := by
  let e : Fin 6 ≃ Fin 6 := ⟨edgePermOfVert p, edgePermOfVert p, hp_inv, hp_inv⟩
  have hmap : Finsupp.mapDomain (edgePermOfVert p) (monToFinsupp (permMonByVert p m)) = monToFinsupp m := by
    ext r
    have hme : Finsupp.mapDomain e (monToFinsupp (permMonByVert p m)) r =
        monToFinsupp (permMonByVert p m) (e.symm r) :=
      Finsupp.mapDomain_equiv_apply (f := e) (monToFinsupp (permMonByVert p m)) r
    change Finsupp.mapDomain e (monToFinsupp (permMonByVert p m)) r = monExp m r.val
    rw [hme, monToFinsupp_apply, monExp_permMonByVert p m (e.symm r)]
    change monExp m (edgePermOfVert p (edgePermOfVert p r)).val = monExp m r.val
    rw [hp_inv r]
  rw [← hmap]
  exact MvPolynomial.coeff_rename_mapDomain _ e.injective P (monToFinsupp (permMonByVert p m))

theorem edgePerm_vertP1324_inv : ∀ r : Fin 6, edgePermOfVert vertP1324 (edgePermOfVert vertP1324 r) = r := by decide
theorem edgePerm_vertP1423_inv : ∀ r : Fin 6, edgePermOfVert vertP1423 (edgePermOfVert vertP1423 r) = r := by decide

/-- Prebuilt BTree lookup entry for fast `O(log |sPoly|)` separable `C4` zonal contraction! -/
structure ZonalS4Entry where
  ev4 : ℕ × ℕ × ℕ × ℕ
  poly : SparseIntPoly
  tree : BTree (MonKey6 × ℤ)
  len : Nat

def buildZonalS4Entries (sBase : List ((ℕ × ℕ × ℕ × ℕ) × SparseIntPoly)) : List ZonalS4Entry :=
  sBase.map fun (ev4, p) => ⟨ev4, p, buildPolyBTree p, p.length⟩

/-- Fast separable `C4` base coefficient at `m : MonKey6` (dot product of `poly2Coeff` and `lookupSortedTree`!). -/
def zonal4BaseCoeff (bTotal : List ((ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℤ)))
    (sEntries : List ZonalS4Entry) (m : MonKey6) : ℤ :=
  let a0 := monExp m 0
  let a5 := monExp m 5
  let mid := monMid4 m
  bTotal.foldl (fun acc (ev4, tgt) =>
    let c2 := poly2Coeff tgt a0 a5
    if c2 == 0 then acc
    else
      match sEntries.find? (fun e => e.ev4 == ev4) with
      | some e => acc + c2 * lookupSortedTree e.tree e.len mid
      | none => acc) 0

/-- Fast 3-partition `C4` zonal total coefficient at `m : MonKey6`! -/
def zonal4TotalCoeff (bTotal : List ((ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℤ)))
    (sEntries : List ZonalS4Entry) (m : MonKey6) : ℤ :=
  zonal4BaseCoeff bTotal sEntries m +
  zonal4BaseCoeff bTotal sEntries (permMonByVert vertP1324 m) +
  zonal4BaseCoeff bTotal sEntries (permMonByVert vertP1423 m)

/-- Verifier for one chunk of canonical reps `repsChunk` against `outChunk : SparseIntPoly`! -/
def checkZonalC4ContractChunk (bTotal : List ((ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℤ)))
    (sEntries : List ZonalS4Entry) (repsChunk : List MonKey6) (outPoly : SparseIntPoly) : Bool :=
  let outTree := buildPolyBTree outPoly
  let outLen := outPoly.length
  repsChunk.all fun m => zonal4TotalCoeff bTotal sEntries m == lookupSortedTree outTree outLen m

/-- Soundness of `zonal4TotalCoeff` for ANY valid `m : MonKey6`! -/
theorem zonal4BaseCoeff_sound (bTotal : List ((ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℤ)))
    (sBase : List ((ℕ × ℕ × ℕ × ℕ) × SparseIntPoly))
    (hs_sort : ∀ e ∈ sBase, isSortedNoDup e.2 = true ∧ e.2.length < 65536)
    (hs_mid : ∀ e ∈ sBase, ∀ t ∈ e.2, isValidMonKey6 t.1 = true ∧ monExp t.1 0 = 0 ∧ monExp t.1 5 = 0)
    (hs_pow : ∀ e ∈ sBase, toMvPolyR e.2 = zonalS4PowMv e.1)
    (hb_cov : ∀ b ∈ bTotal, (sBase.find? fun e => e.1 == b.1).isSome = true)
    (m : MonKey6) (hm : isValidMonKey6 m = true) :
    ((bTotal.map fun (ev4, tgt) => poly2ToMv 0 5 tgt * zonalS4PowMv ev4).sum).coeff (monToFinsupp m) =
      (zonal4BaseCoeff bTotal (buildZonalS4Entries sBase) m : ℝ) := by
  set sEntries := buildZonalS4Entries sBase
  have hfind_entry : ∀ ev4, (sBase.find? fun e => e.1 == ev4).isSome = true →
      ∃ e ∈ sBase, sEntries.find? (fun se => se.ev4 == ev4) = some ⟨e.1, e.2, buildPolyBTree e.2, e.2.length⟩ ∧ e.1 = ev4 := by
    intro ev4 hsome
    have hmap : ∀ (l : List ((ℕ × ℕ × ℕ × ℕ) × SparseIntPoly)),
        (l.find? fun e => e.1 == ev4).isSome = true →
        ∃ e ∈ l, (buildZonalS4Entries l).find? (fun se => se.ev4 == ev4) =
          some ⟨e.1, e.2, buildPolyBTree e.2, e.2.length⟩ ∧ e.1 = ev4 := by
      intro l; induction l with
      | nil => intro hc; simp at hc
      | cons hd tl ih =>
        intro hc
        simp only [buildZonalS4Entries, List.map_cons, List.find?_cons] at hc ⊢
        by_cases he : (hd.1 == ev4) = true
        · simp only [he]; exact ⟨hd, List.Mem.head tl, rfl, beq_iff_eq.mp he⟩
        · have hcf := Bool.eq_false_iff.mpr he
          simp only [hcf] at hc ⊢
          rcases ih hc with ⟨e, hmem, hf, heq⟩
          exact ⟨e, List.Mem.tail hd hmem, hf, heq⟩
    exact hmap sBase hsome
  have hgen : ∀ (bs : List ((ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℤ))) (acc : ℤ),
      (∀ b ∈ bs, (sBase.find? fun e => e.1 == b.1).isSome = true) →
      (acc : ℝ) + ((bs.map fun (ev4, tgt) => poly2ToMv 0 5 tgt * zonalS4PowMv ev4).sum).coeff (monToFinsupp m) =
      ((bs.foldl (fun a (ev4, tgt) =>
        let c2 := poly2Coeff tgt (monExp m 0) (monExp m 5)
        if c2 == 0 then a
        else match sEntries.find? (fun e => e.ev4 == ev4) with
             | some e => a + c2 * lookupSortedTree e.tree e.len (monMid4 m)
             | none => a) acc : ℤ) : ℝ) := by
    intro bs; induction bs with
    | nil => intro acc _; simp
    | cons hd tl ih =>
      rcases hd with ⟨ev4, tgt⟩; intro acc hcov
      have hhd := hcov (ev4, tgt) (List.Mem.head tl)
      have htl := fun b hb => hcov b (List.Mem.tail _ hb)
      rcases hfind_entry ev4 hhd with ⟨e, hemem, hefind, heeq⟩
      have hpow := hs_pow e hemem; rw [heeq] at hpow
      have hsort := hs_sort e hemem
      have hmid := hs_mid e hemem
      have hlk : lookupSortedTree (buildPolyBTree e.2) e.2.length (monMid4 m) = polyCoeff e.2 (monMid4 m) :=
        lookupSortedTree_sound e.2 (monMid4 m) hsort.1 hsort.2
      have hterm : (poly2ToMv 0 5 tgt * zonalS4PowMv ev4).coeff (monToFinsupp m) =
          ((poly2Coeff tgt (monExp m 0) (monExp m 5) * polyCoeff e.2 (monMid4 m) : ℤ) : ℝ) := by
        rw [← hpow]; exact coeff_poly2ToMv_mul_mid4 tgt e.2 hmid m hm
      simp only [List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, List.foldl_cons]
      rw [hterm]
      by_cases hc0 : poly2Coeff tgt (monExp m 0) (monExp m 5) = 0
      · simp only [hc0, beq_self_eq_true, ite_true, zero_mul, Int.cast_zero, zero_add]
        exact ih acc htl
      · simp only [beq_false_of_ne hc0, Bool.false_eq_true, ite_false, hefind, hlk]
        rw [← ih (acc + poly2Coeff tgt (monExp m 0) (monExp m 5) * polyCoeff e.2 (monMid4 m)) htl]
        push_cast; ring
  have h0 := hgen bTotal 0 hb_cov
  rw [Int.cast_zero, zero_add] at h0
  exact h0

theorem checkZonalC4ContractChunk_sound (bTotal : List ((ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℤ)))
    (sBase : List ((ℕ × ℕ × ℕ × ℕ) × SparseIntPoly))
    (hs_sort : ∀ e ∈ sBase, isSortedNoDup e.2 = true ∧ e.2.length < 65536)
    (hs_mid : ∀ e ∈ sBase, ∀ t ∈ e.2, isValidMonKey6 t.1 = true ∧ monExp t.1 0 = 0 ∧ monExp t.1 5 = 0)
    (hs_pow : ∀ e ∈ sBase, toMvPolyR e.2 = zonalS4PowMv e.1)
    (hb_cov : ∀ b ∈ bTotal, (sBase.find? fun e => e.1 == b.1).isSome = true)
    (repsChunk : List MonKey6) (outPoly : SparseIntPoly)
    (hout_sort : isSortedNoDup outPoly = true) (hout_len : outPoly.length < 65536)
    (hchk : checkZonalC4ContractChunk bTotal (buildZonalS4Entries sBase) repsChunk outPoly = true) :
    let base : MvPolynomial (Fin 6) ℝ := (bTotal.map fun (ev4, tgt) => poly2ToMv 0 5 tgt * zonalS4PowMv ev4).sum
    let total := base + MvPolynomial.rename (edgePermOfVert vertP1324) base +
      MvPolynomial.rename (edgePermOfVert vertP1423) base
    ∀ m ∈ repsChunk, isValidMonKey6 m = true →
      total.coeff (monToFinsupp m) = (polyCoeff outPoly m : ℝ) := by
  intro base total m hm hval
  unfold checkZonalC4ContractChunk at hchk
  have heq : zonal4TotalCoeff bTotal (buildZonalS4Entries sBase) m =
      lookupSortedTree (buildPolyBTree outPoly) outPoly.length m :=
    beq_iff_eq.mp (List.all_eq_true.mp hchk m hm)
  rw [lookupSortedTree_sound outPoly m hout_sort hout_len] at heq
  dsimp only [total]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rw [coeff_rename_involution vertP1324 edgePerm_vertP1324_inv base m,
      coeff_rename_involution vertP1423 edgePerm_vertP1423_inv base m,
      zonal4BaseCoeff_sound bTotal sBase hs_sort hs_mid hs_pow hb_cov m hval,
      zonal4BaseCoeff_sound bTotal sBase hs_sort hs_mid hs_pow hb_cov _ (isValidMonKey6_permMonByVert vertP1324 m),
      zonal4BaseCoeff_sound bTotal sBase hs_sort hs_mid hs_pow hb_cov _ (isValidMonKey6_permMonByVert vertP1423 m)]
  rw [← heq]; unfold zonal4TotalCoeff; push_cast; ring

/-! ## 5. Exact Degree-`≤ 20` Support Bounds for `C4` (`s4_eval_abs_le_orbit_l1`) -/

theorem support_toMvPolyR_deg_le (p : SparseIntPoly) (d : Nat)
    (hp : ∀ t ∈ p, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ d) :
    ∀ m ∈ (toMvPolyR p).support, ∑ r : Fin 6, m r ≤ d := by
  induction p with
  | nil => intro m hm; simp [toMvPolyR] at hm
  | cons hd tl ih =>
    rcases hd with ⟨k, c⟩
    intro m hm
    have hmem := MvPolynomial.support_add hm
    rcases Finset.mem_union.mp hmem with h1 | h2
    · have hkm := MvPolynomial.support_monomial_subset h1
      rw [Finset.mem_singleton] at hkm; subst hkm
      have hd' : monDeg6 k ≤ d := (hp (k, c) (List.Mem.head tl)).2
      have hdeq : ∑ r : Fin 6, (monToFinsupp k) r = monDeg6 k := by
        simp only [Fin.sum_univ_six, monToFinsupp_apply, monDeg6, Fin.val_zero, Fin.val_one,
          Fin.val_two, show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
          show (5 : Fin 6).val = 5 from rfl]
      omega
    · exact ih (fun t ht => hp t (List.Mem.tail _ ht)) m h2

theorem support_mul_deg_le (P Q : MvPolynomial (Fin 6) ℝ) (d1 d2 : Nat)
    (hP : ∀ m ∈ P.support, ∑ r : Fin 6, m r ≤ d1)
    (hQ : ∀ m ∈ Q.support, ∑ r : Fin 6, m r ≤ d2) :
    ∀ m ∈ (P * Q).support, ∑ r : Fin 6, m r ≤ d1 + d2 := by
  intro m hm
  have hmem := MvPolynomial.support_mul P Q hm
  rcases Finset.mem_add.mp hmem with ⟨m1, hm1, m2, hm2, rfl⟩
  have h1 := hP m1 hm1; have h2 := hQ m2 hm2
  simp only [Finsupp.add_apply, Finset.sum_add_distrib]
  omega

theorem support_add_deg_le (P Q : MvPolynomial (Fin 6) ℝ) (d : Nat)
    (hP : ∀ m ∈ P.support, ∑ r : Fin 6, m r ≤ d)
    (hQ : ∀ m ∈ Q.support, ∑ r : Fin 6, m r ≤ d) :
    ∀ m ∈ (P + Q).support, ∑ r : Fin 6, m r ≤ d := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · exact hP m h1
  · exact hQ m h2

theorem support_list_sum_deg_le (Ps : List (MvPolynomial (Fin 6) ℝ)) (d : Nat)
    (hPs : ∀ P ∈ Ps, ∀ m ∈ P.support, ∑ r : Fin 6, m r ≤ d) :
    ∀ m ∈ Ps.sum.support, ∑ r : Fin 6, m r ≤ d := by
  induction Ps with
  | nil => intro m hm; simp at hm
  | cons P rest ih =>
    simp only [List.sum_cons]
    exact support_add_deg_le P rest.sum d (hPs P (List.Mem.head rest))
      (ih (fun Q hQ => hPs Q (List.Mem.tail P hQ)))

theorem support_rename_perm_deg_le (p : Nat × Nat × Nat × Nat)
    (hp_inv : ∀ r : Fin 6, edgePermOfVert p (edgePermOfVert p r) = r)
    (P : MvPolynomial (Fin 6) ℝ) (d : Nat)
    (hP : ∀ m ∈ P.support, ∑ r : Fin 6, m r ≤ d) :
    ∀ m ∈ (MvPolynomial.rename (edgePermOfVert p) P).support, ∑ r : Fin 6, m r ≤ d := by
  let e : Fin 6 ≃ Fin 6 := ⟨edgePermOfVert p, edgePermOfVert p, hp_inv, hp_inv⟩
  intro m hm
  set m0 : Fin 6 →₀ ℕ := Finsupp.mapDomain e m
  have hmap : Finsupp.mapDomain (edgePermOfVert p) m0 = m := by
    ext r
    have h1 : Finsupp.mapDomain e m0 r = m0 (e.symm r) := Finsupp.mapDomain_equiv_apply (f := e) m0 r
    have h2 : m0 (e.symm r) = m (e.symm (e.symm r)) := Finsupp.mapDomain_equiv_apply (f := e) m (e.symm r)
    change Finsupp.mapDomain e m0 r = m r
    rw [h1, h2]
    change m (edgePermOfVert p (edgePermOfVert p r)) = m r
    rw [hp_inv r]
  have hcoeff : (MvPolynomial.rename (edgePermOfVert p) P).coeff m = P.coeff m0 := by
    rw [← hmap]
    exact MvPolynomial.coeff_rename_mapDomain _ e.injective P m0
  have hm0 : m0 ∈ P.support := MvPolynomial.mem_support_iff.mpr (by rw [← hcoeff]; exact MvPolynomial.mem_support_iff.mp hm)
  have hsum : ∑ r : Fin 6, m r = ∑ r : Fin 6, m0 r := by
    have heq : ∀ r : Fin 6, m0 r = m (e.symm r) := fun r => Finsupp.mapDomain_equiv_apply (f := e) m r
    simp_rw [heq]
    exact (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).symm
  rw [hsum]; exact hP m0 hm0

theorem support_poly2ToMv_deg_le (va vb : Fin 6) (p : List (ℕ × ℕ × ℤ)) (d : Nat)
    (hp : ∀ t ∈ p, t.1 + t.2.1 ≤ d) :
    ∀ m ∈ (poly2ToMv va vb p).support, ∑ r : Fin 6, m r ≤ d := by
  induction p with
  | nil => intro m hm; simp [poly2ToMv] at hm
  | cons hd tl ih =>
    rcases hd with ⟨e0, e5, c⟩
    have hhd : e0 + e5 ≤ d := hp (e0, e5, c) (List.Mem.head tl)
    have htl := ih (fun t ht => hp t (List.Mem.tail _ ht))
    unfold poly2ToMv
    refine support_add_deg_le _ _ d ?_ htl
    intro m hm
    have hmon_eq : MvPolynomial.C (c : ℝ) * (MvPolynomial.X va : MvPolynomial (Fin 6) ℝ) ^ e0 *
        (MvPolynomial.X vb) ^ e5 = MvPolynomial.monomial (Finsupp.single va e0 + Finsupp.single vb e5) (c : ℝ) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hmon_eq] at hm
    have hkm := MvPolynomial.support_monomial_subset hm
    rw [Finset.mem_singleton] at hkm; subst hkm
    simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    exact hhd

/-- `quadFormMvPoly` degree bound `≤ 2 * d` from `basis` degree bound `≤ d`! -/
theorem support_quadFormMvPoly_deg_le (s : Nat) (F : ChunkedTriFactor) (basis : Nat → SparseIntPoly) (d : Nat)
    (hb : ∀ i < s, ∀ t ∈ basis i, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ d) :
    ∀ m ∈ (quadFormMvPoly s F basis).support, ∑ r : Fin 6, m r ≤ d + d := by
  have hsum_deg : ∀ (S : Finset ℕ) (f : ℕ → MvPolynomial (Fin 6) ℝ) (bd : Nat),
      (∀ a ∈ S, ∀ m ∈ (f a).support, ∑ r : Fin 6, m r ≤ bd) →
      ∀ m ∈ (∑ a ∈ S, f a).support, ∑ r : Fin 6, m r ≤ bd := by
    intro S f bd hS m hm
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨a, ha, hma⟩
    exact hS a ha m hma
  unfold quadFormMvPoly
  refine hsum_deg (Finset.range s) _ (d + d) fun i hi => ?_
  refine hsum_deg (Finset.range s) _ (d + d) fun j hj => ?_
  have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_range.mp hj
  have h0 : ∀ m' ∈ (MvPolynomial.C ((sumFin F.dim (fun k => F.getEntry i k * F.getEntry j k) : ℤ) : ℝ) :
      MvPolynomial (Fin 6) ℝ).support, ∑ r : Fin 6, m' r ≤ 0 := fun m' hm' => by
    rw [MvPolynomial.C_apply] at hm'
    have := MvPolynomial.support_monomial_subset hm'
    rw [Finset.mem_singleton] at this; subst this; simp
  have hprod := support_mul_deg_le _ _ d d (support_toMvPolyR_deg_le _ d (hb i hi'))
    (support_toMvPolyR_deg_le _ d (hb j hj'))
  simpa using support_mul_deg_le _ _ 0 (d + d) h0 hprod

/-! ## 6. Fast Linear-Time Assembly Checkers (`mergeAddSorted`, `checkSumPoly{1,2}ByEv4`) -/

abbrev Ev4 := ℕ × ℕ × ℕ × ℕ

theorem polyCoeff_cons (k1 : MonKey6) (c1 : Int) (t1 : SparseIntPoly) (k : MonKey6) :
    polyCoeff ((k1, c1) :: t1) k = (if k1 == k then c1 else 0) + polyCoeff t1 k := by
  have hgen : ∀ (l : SparseIntPoly) (acc : Int),
      l.foldl (fun a (k', c) => if k' == k then a + c else a) acc =
        acc + l.foldl (fun a (k', c) => if k' == k then a + c else a) 0 := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      rcases hd with ⟨k', c'⟩; intro acc
      simp only [List.foldl_cons]
      by_cases h : (k' == k) = true
      · simp only [h, ite_true, zero_add]; rw [ih (acc + c'), ih c']; omega
      · simp only [h]; exact ih acc
  unfold polyCoeff
  simp only [List.foldl_cons]
  by_cases h : (k1 == k) = true
  · simp only [h, ite_true, zero_add]; exact hgen t1 c1
  · have hfb : (k1 == k) = false := Bool.eq_false_iff.mpr h
    simp only [hfb, Bool.false_eq_true, ite_false, zero_add]

/-- Linear-time `O(|a| + |b|)` sparse-polynomial addition (exact `polyCoeff` unconditionally!). -/
def mergeAddSorted : SparseIntPoly → SparseIntPoly → SparseIntPoly
  | [], b => b
  | a, [] => a
  | (k1, c1) :: t1, (k2, c2) :: t2 =>
    if k1 < k2 then (k1, c1) :: mergeAddSorted t1 ((k2, c2) :: t2)
    else if k2 < k1 then (k2, c2) :: mergeAddSorted ((k1, c1) :: t1) t2
    else
      let c := c1 + c2
      if c == 0 then mergeAddSorted t1 t2
      else (k1, c) :: mergeAddSorted t1 t2

theorem polyCoeff_mergeAddSorted (a b : SparseIntPoly) (k : MonKey6) :
    polyCoeff (mergeAddSorted a b) k = polyCoeff a k + polyCoeff b k := by
  induction a generalizing b with
  | nil => simp [mergeAddSorted, polyCoeff]
  | cons p1 t1 ih1 =>
    rcases p1 with ⟨k1, c1⟩
    induction b with
    | nil => simp [mergeAddSorted, polyCoeff]
    | cons p2 t2 ih2 =>
      rcases p2 with ⟨k2, c2⟩
      unfold mergeAddSorted
      split
      · rw [polyCoeff_cons, ih1 ((k2, c2) :: t2)]
        conv_rhs => arg 1; rw [polyCoeff_cons]
        ring
      · next h12 =>
        split
        · rw [polyCoeff_cons, ih2]
          conv_rhs => arg 2; rw [polyCoeff_cons]
          ring
        · next h21 =>
          have hkeq : k1 = k2 := Nat.le_antisymm (Nat.not_lt.mp h21) (Nat.not_lt.mp h12)
          subst hkeq
          dsimp only
          split
          · next hc0 =>
            have h0 : c1 + c2 = 0 := beq_iff_eq.mp hc0
            rw [ih1 t2, polyCoeff_cons, polyCoeff_cons]
            by_cases hk : (k1 == k) = true
            · simp [hk]; omega
            · simp [hk]
          · rw [polyCoeff_cons, ih1 t2, polyCoeff_cons, polyCoeff_cons]
            by_cases hk : (k1 == k) = true
            · simp [hk]; omega
            · simp [hk]

/-- Linear-time sum of a list of sparse polynomials. -/
def mergeAddSortedList : List SparseIntPoly → SparseIntPoly
  | [] => []
  | p :: ps => mergeAddSorted p (mergeAddSortedList ps)

theorem polyCoeff_mergeAddSortedList (ps : List SparseIntPoly) (k : MonKey6) :
    polyCoeff (mergeAddSortedList ps) k = (ps.map (fun p => polyCoeff p k)).sum := by
  induction ps with
  | nil => simp [mergeAddSortedList, polyCoeff]
  | cons p tl ih =>
    simp only [mergeAddSortedList, List.map_cons, List.sum_cons]
    rw [polyCoeff_mergeAddSorted, ih]

/-- Exact 2-variable polynomial normalization (`List (ℕ × ℕ × ℤ)`). -/
def insertPoly2Term (e0 e5 : ℕ) (c : ℤ) : List (ℕ × ℕ × ℤ) → List (ℕ × ℕ × ℤ)
  | [] => if c == 0 then [] else [(e0, e5, c)]
  | (k0, k5, c') :: rest =>
    if e0 < k0 || (e0 == k0 && e5 < k5) then
      if c == 0 then (k0, k5, c') :: rest else (e0, e5, c) :: (k0, k5, c') :: rest
    else if e0 == k0 && e5 == k5 then
      let s := c + c'
      if s == 0 then rest else (k0, k5, s) :: rest
    else (k0, k5, c') :: insertPoly2Term e0 e5 c rest

def normalizePoly2 (p : List (ℕ × ℕ × ℤ)) : List (ℕ × ℕ × ℤ) :=
  p.foldl (fun acc (e0, e5, c) => insertPoly2Term e0 e5 c acc) []

theorem poly2ToMv_insertPoly2Term (va vb : Fin 6) (e0 e5 : ℕ) (c : ℤ) (p : List (ℕ × ℕ × ℤ)) :
    poly2ToMv va vb (insertPoly2Term e0 e5 c p) =
      MvPolynomial.C (c : ℝ) * (MvPolynomial.X va) ^ e0 * (MvPolynomial.X vb) ^ e5 + poly2ToMv va vb p := by
  induction p with
  | nil =>
    unfold insertPoly2Term
    by_cases hc : c = 0
    · subst hc; simp [poly2ToMv]
    · have hcb : (c == 0) = false := beq_false_of_ne hc
      simp [hcb, poly2ToMv]
  | cons hd tl ih =>
    rcases hd with ⟨k0, k5, c'⟩
    unfold insertPoly2Term
    split
    · by_cases hc : c = 0
      · subst hc; simp [poly2ToMv]
      · have hcb : (c == 0) = false := beq_false_of_ne hc
        simp [hcb, poly2ToMv]
    · split
      · next hkeq =>
        have hk : e0 = k0 ∧ e5 = k5 := by simpa [Bool.and_eq_true, beq_iff_eq] using hkeq
        rcases hk with ⟨rfl, rfl⟩
        dsimp only
        by_cases hs : c + c' = 0
        · have hsb : (c + c' == 0) = true := beq_iff_eq.mpr hs
          simp only [hsb, ite_true, poly2ToMv]
          have hsR : (c : ℝ) + (c' : ℝ) = 0 := by exact_mod_cast hs
          have hsum0 : MvPolynomial.C (c : ℝ) * (MvPolynomial.X va) ^ e0 * (MvPolynomial.X vb) ^ e5 +
              MvPolynomial.C (c' : ℝ) * (MvPolynomial.X va) ^ e0 * (MvPolynomial.X vb) ^ e5 = 0 := by
            rw [← add_mul, ← add_mul, ← map_add, hsR, map_zero, zero_mul, zero_mul]
          symm; rw [← add_assoc, hsum0, zero_add]
        · have hsb : (c + c' == 0) = false := beq_false_of_ne hs
          simp only [hsb, Bool.false_eq_true, ite_false, poly2ToMv, Int.cast_add, map_add]
          ring
      · simp only [poly2ToMv, ih]; ring

theorem poly2ToMv_normalizePoly2 (va vb : Fin 6) (p : List (ℕ × ℕ × ℤ)) :
    poly2ToMv va vb (normalizePoly2 p) = poly2ToMv va vb p := by
  have hgen : ∀ (l acc : List (ℕ × ℕ × ℤ)),
      poly2ToMv va vb (l.foldl (fun a (e0, e5, c) => insertPoly2Term e0 e5 c a) acc) =
        poly2ToMv va vb acc + poly2ToMv va vb l := by
    intro l; induction l with
    | nil => intro acc; simp [poly2ToMv]
    | cons hd tl ih =>
      rcases hd with ⟨e0, e5, c⟩; intro acc
      simp only [List.foldl_cons, poly2ToMv]
      rw [ih, poly2ToMv_insertPoly2Term]; ring
  unfold normalizePoly2; rw [hgen p []]; simp [poly2ToMv]

theorem poly2ToMv_append (va vb : Fin 6) (a b : List (ℕ × ℕ × ℤ)) :
    poly2ToMv va vb (a ++ b) = poly2ToMv va vb a + poly2ToMv va vb b := by
  induction a with
  | nil => simp [poly2ToMv]
  | cons hd tl ih =>
    rcases hd with ⟨e0, e5, c⟩
    simp only [List.cons_append, poly2ToMv, ih]; ring

theorem poly2ToMv_flatMap {α : Type*} (va vb : Fin 6) (l : List α) (g : α → List (ℕ × ℕ × ℤ)) :
    poly2ToMv va vb (l.flatMap g) = (l.map fun x => poly2ToMv va vb (g x)).sum := by
  induction l with
  | nil => simp [poly2ToMv]
  | cons hd tl ih => simp only [List.flatMap_cons, List.map_cons, List.sum_cons, poly2ToMv_append, ih]

theorem poly2ToMv_scale (va vb : Fin 6) (k : ℤ) (p : List (ℕ × ℕ × ℤ)) :
    poly2ToMv va vb (p.map fun (e0, e5, c) => (e0, e5, k * c)) =
      MvPolynomial.C (k : ℝ) * poly2ToMv va vb p := by
  induction p with
  | nil => simp [poly2ToMv]
  | cons hd tl ih =>
    rcases hd with ⟨e0, e5, c⟩
    simp only [List.map_cons, poly2ToMv, ih, Int.cast_mul, map_mul]; ring

/-- Verify that `total : List (Ev4 × List (ℕ × ℕ × ℤ))` equals `kScale` times the exact sum of
    per-block `blockTargets` grouped by `Ev4`! Works for BOTH `C3` Type-B (`kScale = 1`) and `C4` (`kScale = 3456`)! -/
def checkSumPoly2ByEv4 (kScale : ℤ) (blockTargets : List (List (Ev4 × List (ℕ × ℕ × ℤ))))
    (total : List (Ev4 × List (ℕ × ℕ × ℤ))) : Bool :=
  let allKeys := total.map Prod.fst
  isNoDupList allKeys &&
  blockTargets.all (fun bt => bt.all (fun p => allKeys.contains p.1)) &&
  total.all (fun (ev4, tgt) =>
    let raw := blockTargets.flatMap (fun bt => (bt.filter (fun p => p.1 == ev4)).flatMap Prod.snd)
    normalizePoly2 (raw.map fun (e0, e5, c) => (e0, e5, kScale * c)) == normalizePoly2 tgt)

theorem checkSumPoly2ByEv4_sound (va vb : Fin 6) (kScale : ℤ)
    (blockTargets : List (List (Ev4 × List (ℕ × ℕ × ℤ))))
    (total : List (Ev4 × List (ℕ × ℕ × ℤ)))
    (f : Ev4 → MvPolynomial (Fin 6) ℝ)
    (hchk : checkSumPoly2ByEv4 kScale blockTargets total = true) :
    (total.map fun (ev4, tgt) => poly2ToMv va vb tgt * f ev4).sum =
      MvPolynomial.C (kScale : ℝ) *
        (blockTargets.map fun bt => (bt.map fun (ev4, tgt) => poly2ToMv va vb tgt * f ev4).sum).sum := by
  unfold checkSumPoly2ByEv4 at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hnd, hcov⟩, hsum⟩
  have hper_ev : ∀ ev4 tgt, (ev4, tgt) ∈ total →
      poly2ToMv va vb tgt =
        MvPolynomial.C (kScale : ℝ) *
          (blockTargets.map fun bt =>
            ((bt.filter (fun p => p.1 == ev4)).map fun p => poly2ToMv va vb p.2).sum).sum := by
    intro ev4 tgt hmem
    have heq := hsum (ev4, tgt) hmem
    have hmv : poly2ToMv va vb tgt =
        poly2ToMv va vb ((blockTargets.flatMap (fun bt => (bt.filter (fun p => p.1 == ev4)).flatMap Prod.snd)).map
          fun (e0, e5, c) => (e0, e5, kScale * c)) := by
      rw [← poly2ToMv_normalizePoly2 va vb tgt, ← heq, poly2ToMv_normalizePoly2]
    rw [hmv, poly2ToMv_scale, poly2ToMv_flatMap]
    congr 1; congr 1; apply List.map_congr_left; intro bt _
    exact poly2ToMv_flatMap va vb _ Prod.snd
  have hpart : ∀ (bt : List (Ev4 × List (ℕ × ℕ × ℤ))),
      (∀ p ∈ bt, (total.map Prod.fst).contains p.1 = true) →
      (total.map fun (ev4, _) =>
        ((bt.filter (fun p => p.1 == ev4)).map fun p => poly2ToMv va vb p.2).sum * f ev4).sum =
      (bt.map fun (ev4, tgt) => poly2ToMv va vb tgt * f ev4).sum := by
    intro bt hbt
    have hnodup_keys : (total.map Prod.fst).Nodup := isNoDupList_sound _ hnd
    induction bt with
    | nil =>
      simp only [List.filter_nil, List.map_nil, List.sum_nil, zero_mul]
      have : ∀ (l : List (Ev4 × List (ℕ × ℕ × ℤ))), (l.map (fun _ => (0 : MvPolynomial (Fin 6) ℝ))).sum = 0 := by
        intro l; induction l with | nil => rfl | cons _ tl ih => simp only [List.map_cons, List.sum_cons, zero_add, ih]
      exact this total
    | cons hd tl ih =>
      rcases hd with ⟨k0, tgt0⟩
      have hk0_mem : k0 ∈ total.map Prod.fst :=
        List.contains_iff_mem.mp (hbt (k0, tgt0) (List.Mem.head tl))
      have htl := ih (fun p hp => hbt p (List.Mem.tail _ hp))
      simp only [List.map_cons, List.sum_cons, ← htl]
      have hstep : ∀ (l : List (Ev4 × List (ℕ × ℕ × ℤ))),
          (l.map Prod.fst).Nodup →
          (l.map fun (ev4, _) =>
            ((((k0, tgt0) :: tl).filter (fun p => p.1 == ev4)).map fun p => poly2ToMv va vb p.2).sum * f ev4).sum =
          (if k0 ∈ l.map Prod.fst then poly2ToMv va vb tgt0 * f k0 else 0) +
          (l.map fun (ev4, _) =>
            ((tl.filter (fun p => p.1 == ev4)).map fun p => poly2ToMv va vb p.2).sum * f ev4).sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons x xs ihx =>
          intro hnd_x
          rcases x with ⟨evx, _⟩
          simp only [List.map_cons, List.nodup_cons] at hnd_x ⊢
          rcases hnd_x with ⟨hnotmem, hnd_xs⟩
          have hxs := ihx hnd_xs
          simp only [List.sum_cons]
          rw [hxs]
          simp only [List.filter_cons]
          by_cases hkx : k0 = evx
          · subst hkx
            simp only [beq_self_eq_true, List.map_cons, List.sum_cons, add_mul, List.mem_cons, true_or, ite_true]
            rw [ite_eq_right_iff.mpr (fun hm => absurd hm hnotmem), zero_add]; ring
          · have hkxb : (k0 == evx) = false := beq_false_of_ne hkx
            simp only [hkxb, Bool.false_eq_true, ite_false]
            have hmem_iff : (k0 ∈ evx :: xs.map Prod.fst) ↔ (k0 ∈ xs.map Prod.fst) := by
              simp [hkx]
            simp only [hmem_iff]; ring
      simpa [hk0_mem] using hstep total hnodup_keys
  have h1 : (total.map fun (ev4, tgt) => poly2ToMv va vb tgt * f ev4).sum =
      MvPolynomial.C (kScale : ℝ) *
        (total.map fun (ev4, _) =>
          (blockTargets.map fun bt =>
            ((bt.filter (fun p => p.1 == ev4)).map fun p => poly2ToMv va vb p.2).sum * f ev4).sum).sum := by
    rw [← List.sum_map_mul_left]
    congr 1; apply List.map_congr_left; intro p hp
    rcases p with ⟨ev4, tgt⟩; dsimp only
    rw [hper_ev ev4 tgt hp, mul_assoc]
    congr 1
    rw [List.sum_map_mul_right]
  rw [h1]; congr 1
  have hswap : ∀ (A : List (Ev4 × List (ℕ × ℕ × ℤ))) (B : List (List (Ev4 × List (ℕ × ℕ × ℤ))))
      (g : (Ev4 × List (ℕ × ℕ × ℤ)) → List (Ev4 × List (ℕ × ℕ × ℤ)) → MvPolynomial (Fin 6) ℝ),
      (A.map fun a => (B.map fun b => g a b).sum).sum =
      (B.map fun b => (A.map fun a => g a b).sum).sum := by
    intro A B g
    induction A with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      induction B with | nil => rfl | cons _ tl ih => simp only [List.map_cons, List.sum_cons, zero_add, ← ih]
    | cons a as iha =>
      simp only [List.map_cons, List.sum_cons, iha]
      clear iha
      induction B with
      | nil => simp
      | cons b bs ihb => simp only [List.map_cons, List.sum_cons]; rw [← ihb]; ring
  rw [hswap]
  congr 1; apply List.map_congr_left; intro bt hbt
  exact hpart bt (fun p hp => hcov bt hbt p hp)

/-- Verify `total : List (Ev4 × List (ℕ × ℤ))` equals exact sum of per-block `C3` Type-A 1-var targets by `Ev4`. -/
def checkSumPoly1ByEv4 (blockTargets : List (List (Ev4 × List (ℕ × ℤ))))
    (total : List (Ev4 × List (ℕ × ℤ))) : Bool :=
  let allKeys := total.map Prod.fst
  isNoDupList allKeys &&
  blockTargets.all (fun bt => bt.all (fun p => allKeys.contains p.1)) &&
  total.all (fun (ev4, tgt) =>
    let raw := blockTargets.flatMap (fun bt => (bt.filter (fun p => p.1 == ev4)).flatMap Prod.snd)
    normalizePoly1 raw == normalizePoly1 tgt)

theorem evalPoly1R_flatMap {α : Type*} (l : List α) (g : α → List (ℕ × ℤ)) (t : ℝ) :
    evalPoly1R (l.flatMap g) t = (l.map fun x => evalPoly1R (g x) t).sum := by
  induction l with
  | nil => simp [evalPoly1R]
  | cons hd tl ih => simp only [List.flatMap_cons, List.map_cons, List.sum_cons, evalPoly1R_append, ih]

theorem checkSumPoly1ByEv4_sound (blockTargets : List (List (Ev4 × List (ℕ × ℤ))))
    (total : List (Ev4 × List (ℕ × ℤ))) (t : ℝ) (f : Ev4 → ℝ)
    (hchk : checkSumPoly1ByEv4 blockTargets total = true) :
    (total.map fun (ev4, tgt) => evalPoly1R tgt t * f ev4).sum =
      (blockTargets.map fun bt => (bt.map fun (ev4, tgt) => evalPoly1R tgt t * f ev4).sum).sum := by
  unfold checkSumPoly1ByEv4 at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hnd, hcov⟩, hsum⟩
  have hper_ev : ∀ ev4 tgt, (ev4, tgt) ∈ total →
      evalPoly1R tgt t =
        (blockTargets.map fun bt =>
          ((bt.filter (fun p => p.1 == ev4)).map fun p => evalPoly1R p.2 t).sum).sum := by
    intro ev4 tgt hmem
    have heq := hsum (ev4, tgt) hmem
    have h1 : evalPoly1R tgt t =
        evalPoly1R (blockTargets.flatMap (fun bt => (bt.filter (fun p => p.1 == ev4)).flatMap Prod.snd)) t := by
      rw [← evalPoly1R_normalizePoly1 tgt t, ← heq, evalPoly1R_normalizePoly1]
    rw [h1, evalPoly1R_flatMap]
    congr 1; apply List.map_congr_left; intro bt _
    exact evalPoly1R_flatMap _ Prod.snd t
  have hpart : ∀ (bt : List (Ev4 × List (ℕ × ℤ))),
      (∀ p ∈ bt, (total.map Prod.fst).contains p.1 = true) →
      (total.map fun (ev4, _) =>
        ((bt.filter (fun p => p.1 == ev4)).map fun p => evalPoly1R p.2 t).sum * f ev4).sum =
      (bt.map fun (ev4, tgt) => evalPoly1R tgt t * f ev4).sum := by
    intro bt hbt
    have hnodup_keys : (total.map Prod.fst).Nodup := isNoDupList_sound _ hnd
    induction bt with
    | nil =>
      simp only [List.filter_nil, List.map_nil, List.sum_nil, zero_mul]
      have : ∀ (l : List (Ev4 × List (ℕ × ℤ))), (l.map (fun _ => (0 : ℝ))).sum = 0 := by
        intro l; induction l with | nil => rfl | cons _ tl ih => simp only [List.map_cons, List.sum_cons, zero_add, ih]
      exact this total
    | cons hd tl ih =>
      rcases hd with ⟨k0, tgt0⟩
      have hk0_mem : k0 ∈ total.map Prod.fst :=
        List.contains_iff_mem.mp (hbt (k0, tgt0) (List.Mem.head tl))
      have htl := ih (fun p hp => hbt p (List.Mem.tail _ hp))
      simp only [List.map_cons, List.sum_cons, ← htl]
      have hstep : ∀ (l : List (Ev4 × List (ℕ × ℤ))),
          (l.map Prod.fst).Nodup →
          (l.map fun (ev4, _) =>
            ((((k0, tgt0) :: tl).filter (fun p => p.1 == ev4)).map fun p => evalPoly1R p.2 t).sum * f ev4).sum =
          (if k0 ∈ l.map Prod.fst then evalPoly1R tgt0 t * f k0 else 0) +
          (l.map fun (ev4, _) =>
            ((tl.filter (fun p => p.1 == ev4)).map fun p => evalPoly1R p.2 t).sum * f ev4).sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons x xs ihx =>
          intro hnd_x
          rcases x with ⟨evx, _⟩
          simp only [List.map_cons, List.nodup_cons] at hnd_x ⊢
          rcases hnd_x with ⟨hnotmem, hnd_xs⟩
          have hxs := ihx hnd_xs
          simp only [List.sum_cons]
          rw [hxs]
          simp only [List.filter_cons]
          by_cases hkx : k0 = evx
          · subst hkx
            simp only [beq_self_eq_true, List.map_cons, List.sum_cons, add_mul, List.mem_cons, true_or, ite_true]
            rw [ite_eq_right_iff.mpr (fun hm => absurd hm hnotmem), zero_add]; ring
          · have hkxb : (k0 == evx) = false := beq_false_of_ne hkx
            simp only [hkxb, Bool.false_eq_true, ite_false]
            have hmem_iff : (k0 ∈ evx :: xs.map Prod.fst) ↔ (k0 ∈ xs.map Prod.fst) := by
              simp [hkx]
            simp only [hmem_iff]; ring
      simpa [hk0_mem] using hstep total hnodup_keys
  have h1 : (total.map fun (ev4, tgt) => evalPoly1R tgt t * f ev4).sum =
      (total.map fun (ev4, _) =>
        (blockTargets.map fun bt =>
          ((bt.filter (fun p => p.1 == ev4)).map fun p => evalPoly1R p.2 t).sum * f ev4).sum).sum := by
    congr 1; apply List.map_congr_left; intro p hp
    rcases p with ⟨ev4, tgt⟩; dsimp only
    rw [hper_ev ev4 tgt hp, List.sum_map_mul_right]
  rw [h1]
  have hswap : ∀ (A : List (Ev4 × List (ℕ × ℤ))) (B : List (List (Ev4 × List (ℕ × ℤ))))
      (g : (Ev4 × List (ℕ × ℤ)) → List (Ev4 × List (ℕ × ℤ)) → ℝ),
      (A.map fun a => (B.map fun b => g a b).sum).sum =
      (B.map fun b => (A.map fun a => g a b).sum).sum := by
    intro A B g
    induction A with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      induction B with | nil => rfl | cons _ tl ih => simp only [List.map_cons, List.sum_cons, zero_add, ← ih]
    | cons a as iha =>
      simp only [List.map_cons, List.sum_cons, iha]
      clear iha
      induction B with
      | nil => simp
      | cons b bs ihb => simp only [List.map_cons, List.sum_cons]; rw [← ihb]; ring
  rw [hswap]
  congr 1; apply List.map_congr_left; intro bt hbt
  exact hpart bt (fun p hp => hcov bt hbt p hp)

end ProofrunSdpV2
end
