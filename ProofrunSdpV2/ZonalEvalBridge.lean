module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors

  ProofrunSdpV2.ZonalEvalBridge
  =============================
  Complete real-analysis bridge linking `ZonalFibers` to:
    1. Direct zero-mirror-table evaluators from `cfg.table` + `ChunkedTriFactor`
       for `C1` (`zonalBlockC1Int`) and `C2` (`zonalBlockC2Poly`),
    2. Unified carry-guarded separable `|J1| = |J2| = 2` verifier
       (`checkZonalBlock22Targets`) for BOTH `C3` Type-B and `C4` Zonal blocks,
    3. Full `S_4`-invariance of `zonalBlockC4Mv` and separable `S`-power
       representation (`zonalBlockC4BaseMv_eq_separable`) over `MvPolynomial (Fin 6) ℝ`.

  Pure kernel-checked proofs over standard Lean 4 foundations only.
-/

public import ProofrunSdpV2.ZonalFibers

@[expose] public section

namespace ProofrunSdpV2

set_option maxHeartbeats 1200000

private theorem vec6_val_5 {α : Type*} (a b c d e f : α) :
    (![a, b, c, d, e, f] : Fin 6 → α) 5 = f := rfl

/-! ## 2. Exact 1-Variable Polynomial Arithmetic & Direct `C1` / `C2` / `C3` Type-A Evaluators -/

/-- Evaluate a sparse 1-variable integer polynomial `[(e, c), ...]` at `x : ℝ`. -/
def evalPoly1R (p : List (Nat × Int)) (x : ℝ) : ℝ :=
  match p with
  | [] => 0
  | (e, c) :: rest => (c : ℝ) * x ^ e + evalPoly1R rest x

/-- Multiply a 1-variable polynomial by `(a + b * x)` (exact, zero carry needed!). -/
def mulLin1 (a b : Int) (p : List (Nat × Int)) : List (Nat × Int) :=
  p.flatMap fun (e, c) =>
    let t1 := if a == 0 then [] else [(e, a * c)]
    let t2 := if b == 0 then [] else [(e + 1, b * c)]
    t1 ++ t2

/-- Apply `(a + b * x)^n` to a 1-variable polynomial `p`. -/
def applyPowLin1 (a b : Int) : Nat → List (Nat × Int) → List (Nat × Int)
  | 0, p => p
  | n + 1, p => applyPowLin1 a b n (mulLin1 a b p)

theorem evalPoly1R_append (p q : List (Nat × Int)) (x : ℝ) :
    evalPoly1R (p ++ q) x = evalPoly1R p x + evalPoly1R q x := by
  induction p with
  | nil => simp [evalPoly1R]
  | cons hd tl ih => rcases hd with ⟨e, c⟩; simp [evalPoly1R, ih]; ring

theorem evalPoly1R_mulLin1 (a b : Int) (p : List (Nat × Int)) (x : ℝ) :
    evalPoly1R (mulLin1 a b p) x = ((a : ℝ) + (b : ℝ) * x) * evalPoly1R p x := by
  induction p with
  | nil => simp [mulLin1, evalPoly1R]
  | cons hd tl ih =>
    rcases hd with ⟨e, c⟩
    conv_lhs => unfold mulLin1
    simp only [List.flatMap_cons, evalPoly1R_append]
    change evalPoly1R (if a == 0 then [] else [(e, a * c)]) x +
        evalPoly1R (if b == 0 then [] else [(e + 1, b * c)]) x +
        evalPoly1R (mulLin1 a b tl) x = ((a : ℝ) + (b : ℝ) * x) * ((c : ℝ) * x ^ e + evalPoly1R tl x)
    rw [ih]
    have ha : evalPoly1R (if a == 0 then [] else [(e, a * c)]) x = (a : ℝ) * ((c : ℝ) * x ^ e) := by
      by_cases h : a = 0
      · subst h; simp [evalPoly1R]
      · simp [beq_false_of_ne h, evalPoly1R]; ring
    have hb : evalPoly1R (if b == 0 then [] else [(e + 1, b * c)]) x = (b : ℝ) * x * ((c : ℝ) * x ^ e) := by
      by_cases h : b = 0
      · subst h; simp [evalPoly1R]
      · simp [beq_false_of_ne h, evalPoly1R, pow_succ]; ring
    rw [ha, hb]; ring

theorem evalPoly1R_applyPowLin1 (a b : Int) (n : Nat) (p : List (Nat × Int)) (x : ℝ) :
    evalPoly1R (applyPowLin1 a b n p) x = ((a : ℝ) + (b : ℝ) * x) ^ n * evalPoly1R p x := by
  induction n generalizing p with
  | zero => simp [applyPowLin1]
  | succ m ih =>
    unfold applyPowLin1
    rw [ih, evalPoly1R_mulLin1, pow_succ]; ring

/-- Embed a 1-variable polynomial in variable `varIdx < 6` into `SparseIntPoly`. -/
def embedPoly1To6 (varIdx : Nat) (p : List (Nat × Int)) : SparseIntPoly :=
  p.map fun (e, c) => (e <<< (8 * varIdx), c)

theorem evalPoly6R_embedPoly1To6 (varIdx : Nat) (hvar : varIdx < 6) (p : List (Nat × Int))
    (hdeg : ∀ t ∈ p, t.1 < 256) (x : Fin 6 → ℝ) :
    evalPoly6R (embedPoly1To6 varIdx p) x = evalPoly1R p (x ⟨varIdx, hvar⟩) := by
  induction p with
  | nil => simp [embedPoly1To6, evalPoly6R, evalPoly1R]
  | cons hd tl ih =>
    rcases hd with ⟨e, c⟩
    have he : e < 256 := hdeg (e, c) (List.Mem.head tl)
    change (c : ℝ) * evalMon6R x (e <<< (8 * varIdx)) + evalPoly6R (embedPoly1To6 varIdx tl) x =
      (c : ℝ) * (x ⟨varIdx, hvar⟩) ^ e + evalPoly1R tl (x ⟨varIdx, hvar⟩)
    rw [ih (fun t ht => hdeg t (List.Mem.tail _ ht))]
    have hmon : evalMon6R x (e <<< (8 * varIdx)) = (x ⟨varIdx, hvar⟩) ^ e := by
      unfold evalMon6R
      have hexp : ∀ r : Nat, r < 6 → monExp (e <<< (8 * varIdx)) r = if r = varIdx then e else 0 := by
        intro r hr6
        unfold monExp
        rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
        by_cases hr : r = varIdx
        · subst hr; simp only [ite_true]
          rw [Nat.mul_div_cancel e (Nat.pow_pos (by decide : 0 < 2)), Nat.mod_eq_of_lt he]
        · simp only [hr, ite_false]
          by_cases hlt : varIdx < r
          · have hmul : 8 * r = 8 * varIdx + 8 * (r - varIdx) := by omega
            have hge8 : 8 ≤ 8 * (r - varIdx) := by omega
            rw [hmul, Nat.pow_add, Nat.mul_comm e, Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide : 0 < 2))]
            have hpow : 256 ≤ 2 ^ (8 * (r - varIdx)) := by
              calc 256 = 2 ^ 8 := by norm_num
                _ ≤ 2 ^ (8 * (r - varIdx)) := Nat.pow_le_pow_right (by decide) hge8
            rw [Nat.div_eq_of_lt (lt_of_lt_of_le he hpow)]
          · have hgt : r < varIdx := by omega
            have hmul : 8 * varIdx = 8 * r + 8 + 8 * (varIdx - r - 1) := by omega
            rw [hmul, Nat.pow_add, Nat.pow_add]
            have hrew : e * (2 ^ (8 * r) * 2 ^ 8 * 2 ^ (8 * (varIdx - r - 1))) =
                (e * 2 ^ (8 * (varIdx - r - 1)) * 256) * 2 ^ (8 * r) := by
              have : (2 : Nat) ^ 8 = 256 := by norm_num
              rw [this]; ring
            rw [hrew, Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2)), Nat.mul_mod_left]
      rw [hexp 0 (by decide), hexp 1 (by decide), hexp 2 (by decide),
          hexp 3 (by decide), hexp 4 (by decide), hexp 5 (by decide)]
      interval_cases varIdx <;> simp
    rw [hmon]

/-- Exact integer scaling of `t.num / t.den` by `scale : Int` (checks `t.den > 0 ∧ (scale * t.num) % t.den == 0`). -/
def scaleZonalCoeffExact (scale : Int) (t : ZonalTerm) : Option Int :=
  if t.den > 0 && (scale * t.num) % (t.den : Int) == 0 then
    some ((scale * t.num) / (t.den : Int))
  else none

theorem scaleZonalCoeffExact_sound (scale : Int) (t : ZonalTerm) (v : Int)
    (h : scaleZonalCoeffExact scale t = some v) :
    (v : ℝ) = (scale : ℝ) * ((t.num : ℝ) / (t.den : ℝ)) := by
  unfold scaleZonalCoeffExact at h
  split at h
  · next hc =>
    cases h
    have hsp := Bool.and_eq_true _ _ |>.mp hc
    have hpos : 0 < t.den := of_decide_eq_true hsp.1
    have hmod : (scale * t.num) % (t.den : Int) = 0 := beq_iff_eq.mp hsp.2
    have hdiv : (scale * t.num) / (t.den : Int) * (t.den : Int) = scale * t.num :=
      Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hmod)
    have hdenR : (t.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdivR : (((scale * t.num) / (t.den : Int) : Int) : ℝ) * (t.den : ℝ) = (scale : ℝ) * (t.num : ℝ) := by
      exact_mod_cast hdiv
    rw [mul_div_assoc', eq_div_iff hdenR]
    exact hdivR
  · cases h

/-- Helper for `zonalBlockC1Int`: evaluates `scale * evalZonal cfg l 0 0` at constant `u = (1, 1, u2, u2, u2, u2)`. -/
def evalZonalC1Const (cfg : ZonalCfg) (l : ℕ × ℕ) (scale u2 : Int) : Option Int :=
  (zonalFile cfg.table l 0 0).foldl (fun acc t =>
    match acc, scaleZonalCoeffExact scale t with
    | some a, some c =>
      let e0 := t.e.getD 0 0
      let e1 := t.e.getD 1 0
      let e2 := t.e.getD 2 0
      let e3 := t.e.getD 3 0
      let f0 := (l.1 - (e0 + e2)) / 2
      let f1 := (l.2 - (e1 + e3)) / 2
      let f2 := (l.1 - (e0 + e1)) / 2
      let f3 := (l.2 - (e2 + e3)) / 2
      if e1 == 0 && e2 == 0 && e3 == 0 && f1 == 0 && f3 == 0 then
        some (a + c * (4 * u2) ^ e0 * (4 : Int) ^ (f0 + f2))
      else some a
    | _, _ => none) (some (0 : Int))

/-- Direct zero-mirror-table `C1` evaluator for a single zonal block `(l, B)` on `S = {u}`!
    Computes `delta * (2 * zVal [] [u] + zVal [u] [u])` directly from `cfg.table` and `M`. -/
def zonalBlockC1Int (cfg : ZonalCfg) (delta : Int) (l : ℕ × ℕ) (M : ℕ → ℕ → ℤ) : Option Int :=
  let part01 :=
    if l.1 + l.2 == 0 then
      let r0 := zonalRowIndex cfg.d2 l 0 (0, 0)
      let r1 := zonalRowIndex cfg.d2 l 1 (0, 0)
      evalZonalC1Const cfg l (2 * delta * M r0 r1) 0
    else some 0
  let part11 :=
    if l.2 == 0 then
      let r1 := zonalRowIndex cfg.d2 l 1 (0, 0)
      evalZonalC1Const cfg l (delta * M r1 r1) 1
    else some 0
  match part01, part11 with
  | some a, some b => some (a + b)
  | _, _ => none

theorem zonalBlockC1Int_sound {n : ℕ} (cfg : ZonalCfg) (hcfg : checkZonalCfgValid cfg = true)
    (delta : Int) (l : ℕ × ℕ) (B : ChunkedTriFactor) (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1)
    (v : Int)
    (h : zonalBlockC1Int cfg delta l (fun i j => sumFin B.dim (fun k => B.getEntry i k * B.getEntry j k)) = some v) :
    (delta : ℝ) * zonalBlockFiber cfg l B {u} = (v : ℝ) := by
  let M : ℕ → ℕ → ℤ := fun i j => sumFin B.dim (fun k => B.getEntry i k * B.getEntry j k)
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have heval_const : ∀ (scale : Int) (u2 : Int) (out : Int) (uv : Fin 6 → ℝ),
      uv 0 = 1 → uv 1 = 1 → uv 2 = (u2 : ℝ) → uv 3 = (u2 : ℝ) → uv 4 = (u2 : ℝ) → uv 5 = (u2 : ℝ) →
      evalZonalC1Const cfg l scale u2 = some out →
      (scale : ℝ) * evalZonal cfg l 0 0 uv = (out : ℝ) := by
    intro scale u2 out uv h0 h1 h2 h3 h4 h5 hfold
    unfold evalZonalC1Const at hfold
    have hgen : ∀ (ts : List ZonalTerm) (acc out' : Int),
        ts.foldl (fun acc t =>
          match acc, scaleZonalCoeffExact scale t with
          | some a, some c =>
            let e0 := t.e.getD 0 0; let e1 := t.e.getD 1 0; let e2 := t.e.getD 2 0; let e3 := t.e.getD 3 0
            let f0 := (l.1 - (e0 + e2)) / 2; let f1 := (l.2 - (e1 + e3)) / 2
            let f2 := (l.1 - (e0 + e1)) / 2; let f3 := (l.2 - (e2 + e3)) / 2
            if e1 == 0 && e2 == 0 && e3 == 0 && f1 == 0 && f3 == 0 then
              some (a + c * (4 * u2) ^ e0 * (4 : Int) ^ (f0 + f2))
            else some a
          | _, _ => none) (some acc) = some out' →
        (acc : ℝ) + (scale : ℝ) * (ts.map fun t =>
          let e0 := t.e.getD 0 0; let e1 := t.e.getD 1 0; let e2 := t.e.getD 2 0; let e3 := t.e.getD 3 0
          let f0 := (l.1 - (e0 + e2)) / 2; let f1 := (l.2 - (e1 + e3)) / 2
          let f2 := (l.1 - (e0 + e1)) / 2; let f3 := (l.2 - (e2 + e3)) / 2
          ((t.num : ℝ) / (t.den : ℝ)) *
            (∏ r : Fin 4, (![uv 2 + uv 3 + uv 4 + uv 5, uv 2 + uv 3 - uv 4 - uv 5,
                             uv 2 - uv 3 + uv 4 - uv 5, uv 2 - uv 3 - uv 4 + uv 5] : Fin 4 → ℝ) r ^ (t.e.getD r.val 0)) *
            ((2 * (1 + uv 0)) ^ f0 * (2 * (1 - uv 0)) ^ f1 * (2 * (1 + uv 1)) ^ f2 * (2 * (1 - uv 1)) ^ f3)).sum =
        (out' : ℝ) := by
      intro ts; induction ts with
      | nil => intro acc out' hf; simp at hf; subst hf; simp
      | cons t rest ih =>
        intro acc out' hf
        simp only [List.foldl_cons] at hf
        cases hc : scaleZonalCoeffExact scale t with
        | none =>
          rw [hc] at hf; dsimp only at hf
          have hnone : ∀ ts' : List ZonalTerm, ts'.foldl (fun acc t =>
              match acc, scaleZonalCoeffExact scale t with
              | some a, some c =>
                let e0 := t.e.getD 0 0; let e1 := t.e.getD 1 0; let e2 := t.e.getD 2 0; let e3 := t.e.getD 3 0
                let f0 := (l.1 - (e0 + e2)) / 2; let f1 := (l.2 - (e1 + e3)) / 2
                let f2 := (l.1 - (e0 + e1)) / 2; let f3 := (l.2 - (e2 + e3)) / 2
                if e1 == 0 && e2 == 0 && e3 == 0 && f1 == 0 && f3 == 0 then
                  some (a + c * (4 * u2) ^ e0 * (4 : Int) ^ (f0 + f2))
                else some a
              | _, _ => none) none = none := fun ts' => by
            induction ts' with | nil => rfl | cons _ _ ih' => exact ih'
          rw [hnone] at hf; cases hf
        | some c =>
          rw [hc] at hf; dsimp only at hf
          have hcR := scaleZonalCoeffExact_sound scale t c hc
          simp only [List.map_cons, List.sum_cons]
          rw [mul_add]
          set e0 := t.e.getD 0 0; set e1 := t.e.getD 1 0; set e2 := t.e.getD 2 0; set e3 := t.e.getD 3 0
          set f0 := (l.1 - (e0 + e2)) / 2; set f1 := (l.2 - (e1 + e3)) / 2
          set f2 := (l.1 - (e0 + e1)) / 2; set f3 := (l.2 - (e2 + e3)) / 2
          have hterm_eq : (scale : ℝ) * (((t.num : ℝ) / (t.den : ℝ)) *
              (∏ r : Fin 4, (![uv 2 + uv 3 + uv 4 + uv 5, uv 2 + uv 3 - uv 4 - uv 5,
                               uv 2 - uv 3 + uv 4 - uv 5, uv 2 - uv 3 - uv 4 + uv 5] : Fin 4 → ℝ) r ^ (t.e.getD r.val 0)) *
              ((2 * (1 + uv 0)) ^ f0 * (2 * (1 - uv 0)) ^ f1 * (2 * (1 + uv 1)) ^ f2 * (2 * (1 - uv 1)) ^ f3)) =
              if (e1 == 0 && e2 == 0 && e3 == 0 && f1 == 0 && f3 == 0) = true then
                ((c * (4 * u2) ^ e0 * (4 : Int) ^ (f0 + f2) : Int) : ℝ)
              else 0 := by
            have hreassoc : (scale : ℝ) * (((t.num : ℝ) / (t.den : ℝ)) *
                (∏ r : Fin 4, (![uv 2 + uv 3 + uv 4 + uv 5, uv 2 + uv 3 - uv 4 - uv 5,
                                 uv 2 - uv 3 + uv 4 - uv 5, uv 2 - uv 3 - uv 4 + uv 5] : Fin 4 → ℝ) r ^ (t.e.getD r.val 0)) *
                ((2 * (1 + uv 0)) ^ f0 * (2 * (1 - uv 0)) ^ f1 * (2 * (1 + uv 1)) ^ f2 * (2 * (1 - uv 1)) ^ f3)) =
                ((scale : ℝ) * ((t.num : ℝ) / (t.den : ℝ))) *
                (∏ r : Fin 4, (![uv 2 + uv 3 + uv 4 + uv 5, uv 2 + uv 3 - uv 4 - uv 5,
                                 uv 2 - uv 3 + uv 4 - uv 5, uv 2 - uv 3 - uv 4 + uv 5] : Fin 4 → ℝ) r ^ (t.e.getD r.val 0)) *
                ((2 * (1 + uv 0)) ^ f0 * (2 * (1 - uv 0)) ^ f1 * (2 * (1 + uv 1)) ^ f2 * (2 * (1 - uv 1)) ^ f3) := by ring
            rw [hreassoc, ← hcR]
            simp only [Fin.prod_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
              show (3 : Fin 4).val = 3 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
              h0, h1, h2, h3, h4, h5]
            have hz1 : (u2 : ℝ) + (u2 : ℝ) - (u2 : ℝ) - (u2 : ℝ) = 0 := by ring
            have hz2 : (u2 : ℝ) - (u2 : ℝ) + (u2 : ℝ) - (u2 : ℝ) = 0 := by ring
            have hz3 : (u2 : ℝ) - (u2 : ℝ) - (u2 : ℝ) + (u2 : ℝ) = 0 := by ring
            have h4u : (u2 : ℝ) + (u2 : ℝ) + (u2 : ℝ) + (u2 : ℝ) = 4 * (u2 : ℝ) := by ring
            have hp0 : (2 : ℝ) * (1 + 1) = 4 := by norm_num
            have hp1 : (2 : ℝ) * (1 - 1) = 0 := by norm_num
            rw [hz1, hz2, hz3, h4u, hp0, hp1]
            by_cases hall : (e1 == 0 && e2 == 0 && e3 == 0 && f1 == 0 && f3 == 0) = true
            · simp only [hall, ite_true]
              simp only [Bool.and_eq_true, beq_iff_eq] at hall
              rcases hall with ⟨⟨⟨⟨he1, he2⟩, he3⟩, hf1⟩, hf3⟩
              change (c : ℝ) * ((4 * (u2 : ℝ)) ^ e0 * (0 : ℝ) ^ e1 * (0 : ℝ) ^ e2 * (0 : ℝ) ^ e3) *
                ((4 : ℝ) ^ f0 * (0 : ℝ) ^ f1 * (4 : ℝ) ^ f2 * (0 : ℝ) ^ f3) = _
              rw [he1, he2, he3, hf1, hf3]; push_cast; rw [pow_add]; ring
            · simp only [hall]
              have hor : e1 ≠ 0 ∨ e2 ≠ 0 ∨ e3 ≠ 0 ∨ f1 ≠ 0 ∨ f3 ≠ 0 := by
                by_contra hcon; push Not at hcon
                rcases hcon with ⟨he1, he2, he3, hf1, hf3⟩
                exact hall (by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨⟨⟨he1, he2⟩, he3⟩, hf1⟩, hf3⟩)
              change (c : ℝ) * ((4 * (u2 : ℝ)) ^ e0 * (0 : ℝ) ^ e1 * (0 : ℝ) ^ e2 * (0 : ℝ) ^ e3) *
                ((4 : ℝ) ^ f0 * (0 : ℝ) ^ f1 * (4 : ℝ) ^ f2 * (0 : ℝ) ^ f3) = 0
              rcases hor with hne | hne | hne | hne | hne <;> simp [zero_pow hne]
          split at hf
          · next hall =>
            have hstep := ih _ out' hf
            have hte : (scale : ℝ) * (((t.num : ℝ) / (t.den : ℝ)) *
                (∏ r : Fin 4, (![uv 2 + uv 3 + uv 4 + uv 5, uv 2 + uv 3 - uv 4 - uv 5,
                                 uv 2 - uv 3 + uv 4 - uv 5, uv 2 - uv 3 - uv 4 + uv 5] : Fin 4 → ℝ) r ^ (t.e.getD r.val 0)) *
                ((2 * (1 + uv 0)) ^ f0 * (2 * (1 - uv 0)) ^ f1 * (2 * (1 + uv 1)) ^ f2 * (2 * (1 - uv 1)) ^ f3)) =
                ((c * (4 * u2) ^ e0 * (4 : Int) ^ (f0 + f2) : Int) : ℝ) := by
              rw [hterm_eq]; simp only [hall, ite_true]
            dsimp only [e0, e1, e2, e3, f0, f1, f2, f3] at hte
            rw [hte, ← hstep]; push_cast; ring
          · next hall =>
            have hstep := ih _ out' hf
            have hte : (scale : ℝ) * (((t.num : ℝ) / (t.den : ℝ)) *
                (∏ r : Fin 4, (![uv 2 + uv 3 + uv 4 + uv 5, uv 2 + uv 3 - uv 4 - uv 5,
                                 uv 2 - uv 3 + uv 4 - uv 5, uv 2 - uv 3 - uv 4 + uv 5] : Fin 4 → ℝ) r ^ (t.e.getD r.val 0)) *
                ((2 * (1 + uv 0)) ^ f0 * (2 * (1 - uv 0)) ^ f1 * (2 * (1 + uv 1)) ^ f2 * (2 * (1 - uv 1)) ^ f3)) = 0 := by
              rw [hterm_eq, ite_eq_right_iff.mpr (fun hc => absurd hc hall)]
            dsimp only [e0, e1, e2, e3, f0, f1, f2, f3] at hte
            rw [hte, zero_add]; exact hstep
    unfold evalZonal
    simp only [Nat.le_refl, ite_true]
    have h0' := hgen (zonalFile cfg.table l 0 0) 0 out hfold
    rw [Int.cast_zero, zero_add] at h0'
    simpa only [Nat.sub_zero, Nat.add_zero] using h0'
  rw [zonalBlockFiber_card1 hcfg l B u]
  unfold zonalBlockC1Int at h
  dsimp only at h
  cases hp01 : (if (l.1 + l.2 == 0) = true then
      evalZonalC1Const cfg l (2 * delta * M (zonalRowIndex cfg.d2 l 0 (0, 0)) (zonalRowIndex cfg.d2 l 1 (0, 0))) 0
    else some 0) with
  | none => rw [hp01] at h; cases h
  | some a =>
    cases hp11 : (if (l.2 == 0) = true then
        evalZonalC1Const cfg l (delta * M (zonalRowIndex cfg.d2 l 1 (0, 0)) (zonalRowIndex cfg.d2 l 1 (0, 0))) 1
      else some 0) with
    | none => rw [hp01, hp11] at h; cases h
    | some b =>
      rw [hp01, hp11] at h; cases h
      have hA : (delta : ℝ) * (2 * zonalBlockPairVal cfg l B [] [u]) = (a : ℝ) := by
        by_cases h00 : l.1 + l.2 = 0
        · have hl2 : l.2 = 0 := by omega
          have h00b : (l.1 + l.2 == 0) = true := beq_iff_eq.mpr h00
          have hl2b : (l.2 == 0) = true := beq_iff_eq.mpr hl2
          simp only [h00b, ite_true] at hp01
          unfold zonalBlockPairVal
          have ha0 : admTuples cfg.d2 l 0 = [(0, 0)] := by simp [admTuples, h00b]
          have ha1 : admTuples cfg.d2 l 1 = [(0, 0)] := by simp [admTuples, hl2b]
          simp only [List.length_nil, List.length_singleton, ha0, ha1,
            List.map_singleton, List.sum_singleton, zhat, pow_zero, one_mul]
          have hsc := heval_const (2 * delta * M (zonalRowIndex cfg.d2 l 0 (0, 0)) (zonalRowIndex cfg.d2 l 1 (0, 0)))
            0 a (ipsPts [] [u]) (by simp [ipsPts]) (by simp [ipsPts, eltPt, hu])
            (by simp [ipsPts]) (by simp [ipsPts]) (by simp [ipsPts]) (by simp [ipsPts]) hp01
          rw [← hsc]; dsimp only [M]; push_cast; ring
        · have h00b : (l.1 + l.2 == 0) = false := beq_false_of_ne h00
          simp only [h00b, Bool.false_eq_true, ite_false] at hp01
          cases hp01
          unfold zonalBlockPairVal
          simp [admTuples, h00b]
      have hB : (delta : ℝ) * zonalBlockPairVal cfg l B [u] [u] = (b : ℝ) := by
        by_cases hl2 : l.2 = 0
        · have hl2b : (l.2 == 0) = true := beq_iff_eq.mpr hl2
          simp only [hl2b, ite_true] at hp11
          unfold zonalBlockPairVal
          have ha1 : admTuples cfg.d2 l 1 = [(0, 0)] := by simp [admTuples, hl2b]
          simp only [List.length_singleton, ha1,
            List.map_singleton, List.sum_singleton, zhat, pow_zero, one_mul]
          have hsc := heval_const (delta * M (zonalRowIndex cfg.d2 l 1 (0, 0)) (zonalRowIndex cfg.d2 l 1 (0, 0)))
            1 b (ipsPts [u] [u]) (by simp [ipsPts, eltPt, hu]) (by simp [ipsPts, eltPt, hu])
            (by simp [ipsPts, eltPt, hu]) (by simp [ipsPts, eltPt, hu])
            (by simp [ipsPts, eltPt, hu]) (by simp [ipsPts, eltPt, hu]) hp11
          rw [← hsc]; dsimp only [M]; push_cast; ring
        · have hl2b : (l.2 == 0) = false := beq_false_of_ne hl2
          simp only [hl2b, Bool.false_eq_true, ite_false] at hp11
          cases hp11
          unfold zonalBlockPairVal
          simp [admTuples, hl2b]
      rw [mul_add, hA, hB]; push_cast; ring

/-! ## 3. Direct Zero-Mirror-Table `C2` & `C3`-TypeA Evaluators -/

/-- Exact 1-variable polynomial for `scale * zhat cfg l J1 J2 (j1, k1) (j2, k2)` on ALL 4 `C2` pair types:
    - `mode = 0`: `([], [u, v])`, `u = (1, x, 0, 0, 0, 0)` (only `l = (0,0)`)
    - `mode = 1`: `([u], [v])`, `u = (1, 1, x, x, x, x)`
    - `mode = 2`: `([u], [u, v])`, `u = (1, x, 1, x, 1, x)`
    - `mode = 3`: `([u, v], [u, v])`, `u = (x, x, 1, x, x, 1)`. -/
def evalZonal1VarTerm (l : ℕ × ℕ) (k1 k2 : ℕ) (mode : ℕ) (baseDeg : ℕ) (c : Int) (t : ZonalTerm) :
    List (Nat × Int) :=
  let (a, b) := if k2 ≤ k1 then (k1, k2) else (k2, k1)
  let e0 := t.e.getD 0 0; let e1 := t.e.getD 1 0; let e2 := t.e.getD 2 0; let e3 := t.e.getD 3 0
  let f0 := (l.1 - a - (e0 + e2)) / 2; let f1 := (l.2 + a - (e1 + e3)) / 2
  let f2 := (l.1 - b - (e0 + e1)) / 2; let f3 := (l.2 + b - (e2 + e3)) / 2
  if mode == 0 then
    if e0 == 0 && e1 == 0 && e2 == 0 && e3 == 0 && f1 == 0 && f0 == 0 then
      applyPowLin1 2 2 f2 (applyPowLin1 2 (-2) f3 [(baseDeg, c)])
    else []
  else if mode == 1 then
    if e1 == 0 && e2 == 0 && e3 == 0 && f1 == 0 && f3 == 0 then
      [(baseDeg + e0, c * (4 : Int) ^ (e0 + f0 + f2))]
    else []
  else if mode == 2 then
    if k2 ≤ k1 then
      if e1 == 0 && e3 == 0 && f1 == 0 then
        applyPowLin1 2 2 (e0 + f2) (applyPowLin1 2 (-2) (e2 + f3) [(baseDeg, c * (4 : Int) ^ f0)])
      else []
    else
      if e2 == 0 && e3 == 0 && f3 == 0 then
        applyPowLin1 2 2 (e0 + f0) (applyPowLin1 2 (-2) (e1 + f1) [(baseDeg, c * (4 : Int) ^ f2)])
      else []
  else -- mode == 3
    if e1 == 0 && e2 == 0 then
      applyPowLin1 2 2 (e0 + f0 + f2) (applyPowLin1 2 (-2) (e3 + f1 + f3) [(baseDeg, c)])
    else []

theorem evalZonal1VarTerm_sound (l : ℕ × ℕ) (k1 k2 mode baseDeg : ℕ) (scale c : Int) (t : ZonalTerm)
    (hc : scaleZonalCoeffExact scale t = some c) (x : ℝ)
    (uv : Fin 6 → ℝ)
    (hmode :
      (mode = 0 ∧ uv 0 = 1 ∧ uv 1 = x ∧ uv 2 = 0 ∧ uv 3 = 0 ∧ uv 4 = 0 ∧ uv 5 = 0 ∧ k1 = 0 ∧ k2 = 0 ∧ l = (0, 0)) ∨
      (mode = 1 ∧ uv 0 = 1 ∧ uv 1 = 1 ∧ uv 2 = x ∧ uv 3 = x ∧ uv 4 = x ∧ uv 5 = x) ∨
      (mode = 2 ∧ uv 0 = 1 ∧ uv 1 = x ∧ uv 2 = 1 ∧ uv 3 = x ∧ uv 4 = 1 ∧ uv 5 = x) ∨
      (mode = 3 ∧ uv 0 = x ∧ uv 1 = x ∧ uv 2 = 1 ∧ uv 3 = x ∧ uv 4 = x ∧ uv 5 = 1)) :
    let (a, b, u0, u1, s0, s1, s2, s3) :=
      if k2 ≤ k1 then
        (k1, k2, uv 0, uv 1, uv 2 + uv 3 + uv 4 + uv 5, uv 2 + uv 3 - uv 4 - uv 5,
         uv 2 - uv 3 + uv 4 - uv 5, uv 2 - uv 3 - uv 4 + uv 5)
      else
        (k2, k1, uv 1, uv 0, uv 2 + uv 3 + uv 4 + uv 5, uv 2 - uv 3 + uv 4 - uv 5,
         uv 2 + uv 3 - uv 4 - uv 5, uv 2 - uv 3 - uv 4 + uv 5)
    let e0 := t.e.getD 0 0; let e1 := t.e.getD 1 0; let e2 := t.e.getD 2 0; let e3 := t.e.getD 3 0
    let f0 := (l.1 - a - (e0 + e2)) / 2; let f1 := (l.2 + a - (e1 + e3)) / 2
    let f2 := (l.1 - b - (e0 + e1)) / 2; let f3 := (l.2 + b - (e2 + e3)) / 2
    evalPoly1R (evalZonal1VarTerm l k1 k2 mode baseDeg c t) x =
      (scale : ℝ) * x ^ baseDeg * (((t.num : ℝ) / (t.den : ℝ)) *
        (∏ r : Fin 4, (![s0, s1, s2, s3] : Fin 4 → ℝ) r ^ (t.e.getD r.val 0)) *
        ((2 * (1 + u0)) ^ f0 * (2 * (1 - u0)) ^ f1 * (2 * (1 + u1)) ^ f2 * (2 * (1 - u1)) ^ f3)) := by
  have hcR := scaleZonalCoeffExact_sound scale t c hc
  set e0 := t.e.getD 0 0; set e1 := t.e.getD 1 0; set e2 := t.e.getD 2 0; set e3 := t.e.getD 3 0
  rcases hmode with ⟨rfl, h0, h1, h2, h3, h4, h5, hk1, hk2, hl⟩ |
                    ⟨rfl, h0, h1, h2, h3, h4, h5⟩ |
                    ⟨rfl, h0, h1, h2, h3, h4, h5⟩ |
                    ⟨rfl, h0, h1, h2, h3, h4, h5⟩
  · -- mode 0: l=(0,0), k1=k2=0, u=(1,x,0,0,0,0)
    subst hk1; subst hk2; subst hl
    simp only [Nat.le_refl, ite_true, Fin.prod_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      h0, h1, h2, h3, h4, h5, add_zero, sub_self, mul_zero]
    unfold evalZonal1VarTerm
    simp only [Nat.le_refl, ite_true, beq_self_eq_true]
    split
    · next hall =>
      simp only [evalPoly1R_applyPowLin1, evalPoly1R, add_zero]
      simp only [Bool.and_eq_true, beq_iff_eq] at hall
      rcases hall with ⟨⟨⟨⟨⟨he0, he1⟩, he2⟩, he3⟩, hf1⟩, hf0⟩
      change ((2 : ℝ) + (2 : ℝ) * x) ^ _ * (((2 : ℝ) + ((-2 : Int) : ℝ) * x) ^ _ * ((c : ℝ) * x ^ baseDeg)) =
        (scale : ℝ) * x ^ baseDeg * (((t.num : ℝ) / (t.den : ℝ)) *
          ((0 : ℝ) ^ t.e.getD 0 0 * (0 : ℝ) ^ t.e.getD 1 0 * (0 : ℝ) ^ t.e.getD 2 0 * (0 : ℝ) ^ t.e.getD 3 0) *
          ((2 * (1 + 1)) ^ ((0 - 0 - (e0 + e2)) / 2) * (0 : ℝ) ^ ((0 - (e1 + e3)) / 2) *
           (2 * (1 + x)) ^ ((0 - 0 - (e0 + e1)) / 2) * (2 * (1 - x)) ^ ((0 - (e2 + e3)) / 2)))
      have he0' : e0 = 0 := he0; have he1' : e1 = 0 := he1; have he2' : e2 = 0 := he2; have he3' : e3 = 0 := he3
      push_cast; rw [he0, he1, he2, he3, he0', he1', he2', he3', hcR]; ring
    · next hall =>
      simp only [evalPoly1R]
      have hor : t.e.getD 0 0 ≠ 0 ∨ t.e.getD 1 0 ≠ 0 ∨ t.e.getD 2 0 ≠ 0 ∨ t.e.getD 3 0 ≠ 0 := by
        by_contra hc'; push Not at hc'; rcases hc' with ⟨he0, he1, he2, he3⟩
        exact hall (by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨⟨⟨⟨he0, he1⟩, he2⟩, he3⟩, by omega⟩, by omega⟩)
      change 0 = (scale : ℝ) * x ^ baseDeg * (((t.num : ℝ) / (t.den : ℝ)) *
        ((0 : ℝ) ^ t.e.getD 0 0 * (0 : ℝ) ^ t.e.getD 1 0 * (0 : ℝ) ^ t.e.getD 2 0 * (0 : ℝ) ^ t.e.getD 3 0) * _)
      rcases hor with hne | hne | hne | hne <;> rw [zero_pow hne] <;> ring
  · -- mode 1: u=(1,1,x,x,x,x)
    unfold evalZonal1VarTerm
    simp only [show ((1 : Nat) == 0) = false by decide, show ((1 : Nat) == 1) = true by decide,
      Bool.false_eq_true, ite_false, ite_true]
    by_cases hle : k2 ≤ k1 <;> simp only [hle, ite_true, ite_false]
    all_goals
      simp only [Fin.prod_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        h0, h1, h2, h3, h4, h5]
      have hs0 : x + x + x + x = 4 * x := by ring
      have hs1 : x + x - x - x = 0 := by ring
      have hs2 : x - x + x - x = 0 := by ring
      have hs3 : x - x - x + x = 0 := by ring
      have hp0 : (2 : ℝ) * (1 + 1) = 4 := by norm_num
      have hp1 : (2 : ℝ) * (1 - 1) = 0 := by norm_num
      rw [hs0, hs1, hs2, hs3, hp0, hp1]
      split
      · next hall =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hall
        rcases hall with ⟨⟨⟨⟨he1, he2⟩, he3⟩, hf1⟩, hf3⟩
        simp only [evalPoly1R, add_zero]
        have he1' : e1 = 0 := he1; have he2' : e2 = 0 := he2; have he3' : e3 = 0 := he3
        change ((c * (4 : Int) ^ (e0 + _ + _) : Int) : ℝ) * x ^ (baseDeg + e0) =
          (scale : ℝ) * x ^ baseDeg * (((t.num : ℝ) / (t.den : ℝ)) *
            ((4 * x) ^ e0 * (0 : ℝ) ^ e1 * (0 : ℝ) ^ e2 * (0 : ℝ) ^ e3) *
            ((4 : ℝ) ^ _ * (0 : ℝ) ^ _ * (4 : ℝ) ^ _ * (0 : ℝ) ^ _))
        push_cast; rw [hf1, hf3, he1', he2', he3', he1, he2, hcR, pow_add, pow_add, pow_add, mul_pow]; ring
      · next hall =>
        simp only [evalPoly1R]
        have hor : e1 ≠ 0 ∨ e2 ≠ 0 ∨ e3 ≠ 0 ∨
            (l.2 + (if k2 ≤ k1 then k1 else k2) - (e1 + e3)) / 2 ≠ 0 ∨
            (l.2 + (if k2 ≤ k1 then k2 else k1) - (e2 + e3)) / 2 ≠ 0 := by
          by_contra hc'; push Not at hc'; rcases hc' with ⟨he1, he2, he3, hf1, hf3⟩
          simp only [hle, ite_true, ite_false] at hf1 hf3
          exact hall (by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨⟨⟨he1, he2⟩, he3⟩, hf1⟩, hf3⟩)
        simp only [hle, ite_true, ite_false] at hor
        change 0 = (scale : ℝ) * x ^ baseDeg * (((t.num : ℝ) / (t.den : ℝ)) *
          ((4 * x) ^ e0 * (0 : ℝ) ^ e1 * (0 : ℝ) ^ e2 * (0 : ℝ) ^ e3) *
          ((4 : ℝ) ^ _ * (0 : ℝ) ^ _ * (4 : ℝ) ^ _ * (0 : ℝ) ^ _))
        rcases hor with hne | hne | hne | hne | hne <;> simp [zero_pow hne]
  · -- mode 2: u=(1,x,1,x,1,x)
    unfold evalZonal1VarTerm
    simp only [show ((2 : Nat) == 0) = false by decide, show ((2 : Nat) == 1) = false by decide,
      show ((2 : Nat) == 2) = true by decide, Bool.false_eq_true, ite_false, ite_true]
    by_cases hle : k2 ≤ k1 <;> simp only [hle, ite_true, ite_false]
    · simp only [Fin.prod_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        h0, h1, h2, h3, h4, h5]
      have hs0 : (1 : ℝ) + x + 1 + x = 2 + 2 * x := by ring
      have hs1 : (1 : ℝ) + x - 1 - x = 0 := by ring
      have hs2 : (1 : ℝ) - x + 1 - x = 2 - 2 * x := by ring
      have hs3 : (1 : ℝ) - x - 1 + x = 0 := by ring
      have hp0 : (2 : ℝ) * (1 + 1) = 4 := by norm_num
      have hp1 : (2 : ℝ) * (1 - 1) = 0 := by norm_num
      have hp2 : (2 : ℝ) * (1 + x) = 2 + 2 * x := by ring
      have hp3 : (2 : ℝ) * (1 - x) = 2 - 2 * x := by ring
      rw [hs0, hs1, hs2, hs3, hp0, hp1, hp2, hp3]
      split
      · next hall =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hall
        rcases hall with ⟨⟨he1, he3⟩, hf1⟩
        simp only [evalPoly1R_applyPowLin1, evalPoly1R, add_zero]
        have he1' : e1 = 0 := he1; have he3' : e3 = 0 := he3
        change ((2 : ℝ) + (2 : ℝ) * x) ^ _ * (((2 : ℝ) + ((-2 : Int) : ℝ) * x) ^ _ * (((c * (4 : Int) ^ _ : Int) : ℝ) * x ^ baseDeg)) =
          (scale : ℝ) * x ^ baseDeg * (((t.num : ℝ) / (t.den : ℝ)) *
            ((2 + 2 * x) ^ e0 * (0 : ℝ) ^ e1 * (2 - 2 * x) ^ e2 * (0 : ℝ) ^ e3) *
            ((4 : ℝ) ^ _ * (0 : ℝ) ^ _ * (2 + 2 * x) ^ _ * (2 - 2 * x) ^ _))
        push_cast; rw [hf1, he1', he3', he1, he3, hcR]
        have hneg : (2 : ℝ) + -2 * x = 2 - 2 * x := by ring
        rw [hneg, pow_add, pow_add]; ring
      · next hall =>
        simp only [evalPoly1R]
        have hor : e1 ≠ 0 ∨ e3 ≠ 0 ∨ (l.2 + k1 - (e1 + e3)) / 2 ≠ 0 := by
          by_contra hc'; push Not at hc'; rcases hc' with ⟨he1, he3, hf1⟩
          exact hall (by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨he1, he3⟩, hf1⟩)
        change 0 = (scale : ℝ) * x ^ baseDeg * (((t.num : ℝ) / (t.den : ℝ)) *
          ((2 + 2 * x) ^ e0 * (0 : ℝ) ^ e1 * (2 - 2 * x) ^ e2 * (0 : ℝ) ^ e3) *
          ((4 : ℝ) ^ _ * (0 : ℝ) ^ _ * (2 + 2 * x) ^ _ * (2 - 2 * x) ^ _))
        rcases hor with hne | hne | hne <;> simp [zero_pow hne]
    · simp only [Fin.prod_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        h0, h1, h2, h3, h4, h5]
      have hs0 : (1 : ℝ) + x + 1 + x = 2 + 2 * x := by ring
      have hs1 : (1 : ℝ) - x + 1 - x = 2 - 2 * x := by ring
      have hs2 : (1 : ℝ) + x - 1 - x = 0 := by ring
      have hs3 : (1 : ℝ) - x - 1 + x = 0 := by ring
      have hp0 : (2 : ℝ) * (1 + x) = 2 + 2 * x := by ring
      have hp1 : (2 : ℝ) * (1 - x) = 2 - 2 * x := by ring
      have hp2 : (2 : ℝ) * (1 + 1) = 4 := by norm_num
      have hp3 : (2 : ℝ) * (1 - 1) = 0 := by norm_num
      rw [hs0, hs1, hs2, hs3, hp0, hp1, hp2, hp3]
      split
      · next hall =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hall
        rcases hall with ⟨⟨he2, he3⟩, hf3⟩
        simp only [evalPoly1R_applyPowLin1, evalPoly1R, add_zero]
        have he2' : e2 = 0 := he2; have he3' : e3 = 0 := he3
        change ((2 : ℝ) + (2 : ℝ) * x) ^ _ * (((2 : ℝ) + ((-2 : Int) : ℝ) * x) ^ _ * (((c * (4 : Int) ^ _ : Int) : ℝ) * x ^ baseDeg)) =
          (scale : ℝ) * x ^ baseDeg * (((t.num : ℝ) / (t.den : ℝ)) *
            ((2 + 2 * x) ^ e0 * (2 - 2 * x) ^ e1 * (0 : ℝ) ^ e2 * (0 : ℝ) ^ e3) *
            ((2 + 2 * x) ^ _ * (2 - 2 * x) ^ _ * (4 : ℝ) ^ _ * (0 : ℝ) ^ _))
        push_cast; rw [hf3, he2', he3', he2, he3, hcR]
        have hneg : (2 : ℝ) + -2 * x = 2 - 2 * x := by ring
        rw [hneg, pow_add, pow_add]; ring
      · next hall =>
        simp only [evalPoly1R]
        have hor : e2 ≠ 0 ∨ e3 ≠ 0 ∨ (l.2 + k1 - (e2 + e3)) / 2 ≠ 0 := by
          by_contra hc'; push Not at hc'; rcases hc' with ⟨he2, he3, hf3⟩
          exact hall (by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨he2, he3⟩, hf3⟩)
        change 0 = (scale : ℝ) * x ^ baseDeg * (((t.num : ℝ) / (t.den : ℝ)) *
          ((2 + 2 * x) ^ e0 * (2 - 2 * x) ^ e1 * (0 : ℝ) ^ e2 * (0 : ℝ) ^ e3) *
          ((2 + 2 * x) ^ _ * (2 - 2 * x) ^ _ * (4 : ℝ) ^ _ * (0 : ℝ) ^ _))
        rcases hor with hne | hne | hne <;> simp [zero_pow hne]
  · -- mode 3: u=(x,x,1,x,x,1)
    unfold evalZonal1VarTerm
    simp only [show ((3 : Nat) == 0) = false by decide, show ((3 : Nat) == 1) = false by decide,
      show ((3 : Nat) == 2) = false by decide, Bool.false_eq_true, ite_false]
    by_cases hle : k2 ≤ k1 <;> simp only [hle, ite_true, ite_false]
    all_goals
      simp only [Fin.prod_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        h0, h1, h2, h3, h4, h5]
      have hs0 : (1 : ℝ) + x + x + 1 = 2 + 2 * x := by ring
      have hs1 : (1 : ℝ) + x - x - 1 = 0 := by ring
      have hs2 : (1 : ℝ) - x + x - 1 = 0 := by ring
      have hs3 : (1 : ℝ) - x - x + 1 = 2 - 2 * x := by ring
      have hp0 : (2 : ℝ) * (1 + x) = 2 + 2 * x := by ring
      have hp1 : (2 : ℝ) * (1 - x) = 2 - 2 * x := by ring
      rw [hs0, hs1, hs2, hs3, hp0, hp1]
      split
      · next hall =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hall
        rcases hall with ⟨he1, he2⟩
        simp only [evalPoly1R_applyPowLin1, evalPoly1R, add_zero]
        have he1' : e1 = 0 := he1; have he2' : e2 = 0 := he2
        change ((2 : ℝ) + (2 : ℝ) * x) ^ _ * (((2 : ℝ) + ((-2 : Int) : ℝ) * x) ^ _ * ((c : ℝ) * x ^ baseDeg)) =
          (scale : ℝ) * x ^ baseDeg * (((t.num : ℝ) / (t.den : ℝ)) *
            ((2 + 2 * x) ^ e0 * (0 : ℝ) ^ e1 * (0 : ℝ) ^ e2 * (2 - 2 * x) ^ e3) *
            ((2 + 2 * x) ^ _ * (2 - 2 * x) ^ _ * (2 + 2 * x) ^ _ * (2 - 2 * x) ^ _))
        push_cast; rw [he1', he2', he1, he2, hcR]
        have hneg : (2 : ℝ) + -2 * x = 2 - 2 * x := by ring
        rw [hneg, pow_add, pow_add, pow_add, pow_add]; ring
      · next hall =>
        simp only [evalPoly1R]
        have hor : e1 ≠ 0 ∨ e2 ≠ 0 := by
          by_contra hc'; push Not at hc'
          exact hall (by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨hc'.1, hc'.2⟩)
        change 0 = (scale : ℝ) * x ^ baseDeg * (((t.num : ℝ) / (t.den : ℝ)) *
          ((2 + 2 * x) ^ e0 * (0 : ℝ) ^ e1 * (0 : ℝ) ^ e2 * (2 - 2 * x) ^ e3) * _)
        rcases hor with hne | hne <;> simp [zero_pow hne]

/-- Helper for `zonalBlockC2Poly`: evaluates one pair mode `(i1, i2, mode, mult)` into a 1-var polynomial. -/
private theorem evalPoly1R_insertTerm (k : Nat) (c : Int) (p : List (Nat × Int)) (x : ℝ) :
    evalPoly1R (insertTerm k c p) x = (c : ℝ) * x ^ k + evalPoly1R p x := by
  induction p with
  | nil =>
    unfold insertTerm
    by_cases hc : c = 0
    · subst hc; simp [evalPoly1R]
    · have hbf : (c == 0) = false := beq_false_of_ne hc
      simp [hbf, evalPoly1R]
  | cons hd tl ih =>
    rcases hd with ⟨k', c'⟩
    unfold insertTerm
    by_cases heq : k = k'
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hs : c + c' = 0
      · have hbt : (c + c' == 0) = true := beq_iff_eq.mpr hs
        simp only [hbt, ↓reduceIte, evalPoly1R]
        have hsR : (c : ℝ) + (c' : ℝ) = 0 := by exact_mod_cast hs
        linear_combination -x ^ k * hsR
      · have hbf : (c + c' == 0) = false := beq_false_of_ne hs
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, evalPoly1R, Int.cast_add]; ring
    · have hbfk : (k == k') = false := beq_false_of_ne heq
      simp only [hbfk, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : k < k'
      · simp only [hlt, ↓reduceIte]
        by_cases hc : c = 0
        · subst hc; simp [evalPoly1R]
        · have hbf : (c == 0) = false := beq_false_of_ne hc
          simp [hbf, evalPoly1R]
      · simp only [hlt, ↓reduceIte, evalPoly1R, ih]; ring

private theorem evalPoly1R_normalizePoly (p : List (Nat × Int)) (x : ℝ) :
    evalPoly1R (normalizePoly p) x = evalPoly1R p x := by
  have hgen : ∀ (l acc : List (Nat × Int)),
      evalPoly1R (l.foldl (fun a (k, c) => insertTerm k c a) acc) x =
      evalPoly1R acc x + evalPoly1R l x := by
    intro l; induction l with
    | nil => intro acc; simp [evalPoly1R]
    | cons hd tl ih =>
      intro acc; rcases hd with ⟨k, c⟩
      simp only [List.foldl_cons, evalPoly1R, ih, evalPoly1R_insertTerm]; ring
  unfold normalizePoly
  simpa [evalPoly1R] using hgen p []

def c2TermStep (l : ℕ × ℕ) (k1 k2 mode bd : ℕ) (sc : Int)
    (a3 : Option (List (Nat × Int))) (t : ZonalTerm) : Option (List (Nat × Int)) :=
  match a3, scaleZonalCoeffExact sc t with
  | some p, some c => some (normalizePoly (evalZonal1VarTerm l k1 k2 mode bd c t ++ p))
  | _, _ => none

def evalZonalC2Mode (cfg : ZonalCfg) (delta : Int) (l : ℕ × ℕ) (M : ℕ → ℕ → ℤ)
    (i1 i2 mode : ℕ) (mult : Int) (acc : Option (List (Nat × Int))) : Option (List (Nat × Int)) :=
  (admTuples cfg.d2 l i1).foldl (fun a1 tup1 =>
    (admTuples cfg.d2 l i2).foldl (fun a2 tup2 =>
      let r1 := zonalRowIndex cfg.d2 l i1 tup1
      let r2 := zonalRowIndex cfg.d2 l i2 tup2
      let sc := mult * delta * M r1 r2
      let baseDeg := (if i1 == 2 then tup1.1 else 0) + (if i2 == 2 then tup2.1 else 0)
      let ts := zonalFile cfg.table l tup1.2 tup2.2
      ts.foldl (c2TermStep l tup1.2 tup2.2 mode baseDeg sc) a2) a1) acc

/-- Direct zero-mirror-table `C2` polynomial evaluator for zonal block `(l, B)` on `{u, v}`!
    Reads directly from `cfg.table` and `M`, checks exact divisibility, and normalizes into `SparseIntPoly` in `x0`. -/
def zonalBlockC2Poly (cfg : ZonalCfg) (delta : Int) (l : ℕ × ℕ) (M : ℕ → ℕ → ℤ) : Option SparseIntPoly :=
  let p0 := if l.1 + l.2 == 0 then evalZonalC2Mode cfg delta l M 0 2 0 2 (some []) else some []
  let p1 := evalZonalC2Mode cfg delta l M 1 1 1 2 p0
  let p2 := evalZonalC2Mode cfg delta l M 1 2 2 4 p1
  let p3 := evalZonalC2Mode cfg delta l M 2 2 3 1 p2
  match p3 with
  | some raw =>
    if raw.all (fun t => decide (t.1 < 256)) then some (normalizePoly (embedPoly1To6 0 raw))
    else none
  | none => none

private theorem evalMode_c2_sound {n : ℕ} (cfg : ZonalCfg) (delta : Int) (l : ℕ × ℕ) (B : ChunkedTriFactor)
    (i1 i2 mode : ℕ) (mult : Int) (J1 J2 : List (EuclideanSpace ℝ (Fin n))) (x : ℝ)
    (hi1 : J1.length = i1) (hi2 : J2.length = i2)
    (hmode :
      (mode = 0 ∧ ipsPts J1 J2 0 = 1 ∧ ipsPts J1 J2 1 = x ∧ ipsPts J1 J2 2 = 0 ∧ ipsPts J1 J2 3 = 0 ∧ ipsPts J1 J2 4 = 0 ∧ ipsPts J1 J2 5 = 0 ∧ l = (0, 0) ∧ i1 = 0 ∧ i2 = 2) ∨
      (mode = 1 ∧ ipsPts J1 J2 0 = 1 ∧ ipsPts J1 J2 1 = 1 ∧ ipsPts J1 J2 2 = x ∧ ipsPts J1 J2 3 = x ∧ ipsPts J1 J2 4 = x ∧ ipsPts J1 J2 5 = x ∧ i1 = 1 ∧ i2 = 1) ∨
      (mode = 2 ∧ ipsPts J1 J2 0 = 1 ∧ ipsPts J1 J2 1 = x ∧ ipsPts J1 J2 2 = 1 ∧ ipsPts J1 J2 3 = x ∧ ipsPts J1 J2 4 = 1 ∧ ipsPts J1 J2 5 = x ∧ i1 = 1 ∧ i2 = 2) ∨
      (mode = 3 ∧ ipsPts J1 J2 0 = x ∧ ipsPts J1 J2 1 = x ∧ ipsPts J1 J2 2 = 1 ∧ ipsPts J1 J2 3 = x ∧ ipsPts J1 J2 4 = x ∧ ipsPts J1 J2 5 = 1 ∧ i1 = 2 ∧ i2 = 2))
    (acc out : List (Nat × Int))
    (hfold : evalZonalC2Mode cfg delta l (fun i j => sumFin B.dim (fun k => B.getEntry i k * B.getEntry j k))
      i1 i2 mode mult (some acc) = some out) :
    evalPoly1R out x = evalPoly1R acc x + (mult : ℝ) * (delta : ℝ) * zonalBlockPairVal cfg l B J1 J2 := by
  unfold evalZonalC2Mode at hfold
  let M : ℕ → ℕ → ℤ := fun i j => sumFin B.dim (fun k => B.getEntry i k * B.getEntry j k)
  have hnone_t : ∀ (sc : Int) (k1 k2 bd : ℕ) (ts : List ZonalTerm),
      ts.foldl (c2TermStep l k1 k2 mode bd sc) none = none := fun sc k1 k2 bd ts => by
    induction ts with | nil => rfl | cons _ _ ih => simp only [List.foldl_cons, c2TermStep, ih]
  have hts_fold : ∀ (tup1 tup2 : ℕ × ℕ) (ts : List ZonalTerm) (p0 p1 : List (Nat × Int)),
      (mode = 0 → tup1.2 = 0 ∧ tup2.2 = 0) →
      ts.foldl (c2TermStep l tup1.2 tup2.2 mode ((if i1 == 2 then tup1.1 else 0) + (if i2 == 2 then tup2.1 else 0))
        (mult * delta * M (zonalRowIndex cfg.d2 l i1 tup1) (zonalRowIndex cfg.d2 l i2 tup2))) (some p0) = some p1 →
      evalPoly1R p1 x = evalPoly1R p0 x + ((mult * delta * M (zonalRowIndex cfg.d2 l i1 tup1) (zonalRowIndex cfg.d2 l i2 tup2) : ℤ) : ℝ) *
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
      conv_lhs at hf => arg 2; unfold c2TermStep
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
        have hrec := ih _ p1 hk0 hf
        by_cases hle : tup2.2 ≤ tup1.2 <;> simp only [hle, ite_true, ite_false] at hstep
        all_goals
          rw [hrec, evalPoly1R_normalizePoly, evalPoly1R_append, hstep, List.map_cons, List.sum_cons, add_comm _ (evalPoly1R p0 x), add_assoc]
          conv_rhs => arg 2; rw [mul_add]
          simp only [hle, ite_true, ite_false]
  have hinner : ∀ (tup1 : ℕ × ℕ) (l2 : List (ℕ × ℕ)) (p0 p1 : List (Nat × Int)),
      (i1 ≠ 2 → tup1.1 = 0) →
      (i2 ≠ 2 → ∀ t2 ∈ l2, t2.1 = 0) →
      (mode = 0 → tup1.2 = 0 ∧ ∀ t2 ∈ l2, t2.2 = 0) →
      l2.foldl (fun a2 tup2 =>
        let r1 := zonalRowIndex cfg.d2 l i1 tup1
        let r2 := zonalRowIndex cfg.d2 l i2 tup2
        let sc := mult * delta * M r1 r2
        let baseDeg := (if i1 == 2 then tup1.1 else 0) + (if i2 == 2 then tup2.1 else 0)
        (zonalFile cfg.table l tup1.2 tup2.2).foldl (c2TermStep l tup1.2 tup2.2 mode baseDeg sc) a2) (some p0) = some p1 →
      evalPoly1R p1 x = evalPoly1R p0 x + (mult : ℝ) * (delta : ℝ) *
        (l2.map fun tup2 => ((M (zonalRowIndex cfg.d2 l i1 tup1) (zonalRowIndex cfg.d2 l i2 tup2) : ℤ) : ℝ) *
          zhat cfg l J1 J2 tup1 tup2).sum := by
    intro tup1 l2; induction l2 with
    | nil => intro p0 p1 _ _ _ hf; simp at hf; subst hf; simp
    | cons tup2 rest ih =>
      intro p0 p1 ht1 ht2 hk0 hf
      simp only [List.foldl_cons] at hf
      cases hmid : (zonalFile cfg.table l tup1.2 tup2.2).foldl
          (c2TermStep l tup1.2 tup2.2 mode ((if i1 == 2 then tup1.1 else 0) + (if i2 == 2 then tup2.1 else 0))
            (mult * delta * M (zonalRowIndex cfg.d2 l i1 tup1) (zonalRowIndex cfg.d2 l i2 tup2))) (some p0) with
      | none =>
        rw [hmid] at hf
        have hnn : ∀ xs : List (ℕ × ℕ), xs.foldl (fun a2 tup2 =>
            (zonalFile cfg.table l tup1.2 tup2.2).foldl
              (c2TermStep l tup1.2 tup2.2 mode ((if i1 == 2 then tup1.1 else 0) + (if i2 == 2 then tup2.1 else 0))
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
        have hts_ez : evalPoly1R pm x = evalPoly1R p0 x +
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
  have houter : ∀ (l1 : List (ℕ × ℕ)) (p0 p1 : List (Nat × Int)),
      (i1 ≠ 2 → ∀ t1 ∈ l1, t1.1 = 0) →
      (i2 ≠ 2 → ∀ t2 ∈ admTuples cfg.d2 l i2, t2.1 = 0) →
      (mode = 0 → (∀ t1 ∈ l1, t1.2 = 0) ∧ ∀ t2 ∈ admTuples cfg.d2 l i2, t2.2 = 0) →
      l1.foldl (fun a1 tup1 =>
        (admTuples cfg.d2 l i2).foldl (fun a2 tup2 =>
          let r1 := zonalRowIndex cfg.d2 l i1 tup1
          let r2 := zonalRowIndex cfg.d2 l i2 tup2
          let sc := mult * delta * M r1 r2
          let baseDeg := (if i1 == 2 then tup1.1 else 0) + (if i2 == 2 then tup2.1 else 0)
          (zonalFile cfg.table l tup1.2 tup2.2).foldl (c2TermStep l tup1.2 tup2.2 mode baseDeg sc) a2) a1) (some p0) = some p1 →
      evalPoly1R p1 x = evalPoly1R p0 x + (mult : ℝ) * (delta : ℝ) *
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
          (zonalFile cfg.table l tup1.2 tup2.2).foldl (c2TermStep l tup1.2 tup2.2 mode baseDeg sc) a2) (some p0) with
      | none =>
        rw [hmid] at hf
        have hnn_in : ∀ t1 (xs : List (ℕ × ℕ)), xs.foldl (fun a2 tup2 =>
            (zonalFile cfg.table l t1.2 tup2.2).foldl
              (c2TermStep l t1.2 tup2.2 mode ((if i1 == 2 then t1.1 else 0) + (if i2 == 2 then tup2.1 else 0))
                (mult * delta * M (zonalRowIndex cfg.d2 l i1 t1) (zonalRowIndex cfg.d2 l i2 tup2))) a2) none = none := fun t1 xs => by
          induction xs with | nil => rfl | cons y ys ihy => simp only [List.foldl_cons, hnone_t, ihy]
        have hnn_out : ∀ xs : List (ℕ × ℕ), xs.foldl (fun a1 t1 =>
            (admTuples cfg.d2 l i2).foldl (fun a2 tup2 =>
              (zonalFile cfg.table l t1.2 tup2.2).foldl
                (c2TermStep l t1.2 tup2.2 mode ((if i1 == 2 then t1.1 else 0) + (if i2 == 2 then tup2.1 else 0))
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

/-- **Soundness of Direct Zero-Mirror-Table `zonalBlockC2Poly` (`B5` Sealed for `C2`!):** -/
theorem zonalBlockC2Poly_sound {n : ℕ} (cfg : ZonalCfg) (hcfg : checkZonalCfgValid cfg = true)
    (delta : Int) (l : ℕ × ℕ) (B : ChunkedTriFactor)
    (u v : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v)
    (x : Fin 6 → ℝ) (hx0 : x 0 = inner ℝ u v) (p : SparseIntPoly)
    (h : zonalBlockC2Poly cfg delta l (fun i j => sumFin B.dim (fun k => B.getEntry i k * B.getEntry j k)) = some p) :
    (delta : ℝ) * zonalBlockFiber cfg l B {u, v} = evalPoly6R p x := by
  let M : ℕ → ℕ → ℤ := fun i j => sumFin B.dim (fun k => B.getEntry i k * B.getEntry j k)
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hvu : inner ℝ v u = x 0 := by rw [real_inner_comm, hx0]
  rw [zonalBlockFiber_card2 hcfg l B u v huv, zonalBlockPairVal_single_pair_symm hcfg l B u v hu hv]
  unfold zonalBlockC2Poly at h
  dsimp only at h
  have hnone_em : ∀ i1 i2 mode mult, evalZonalC2Mode cfg delta l M i1 i2 mode mult none = none := by
    intro i1 i2 mode mult
    unfold evalZonalC2Mode
    have hnone_t : ∀ (sc : Int) (k1 k2 bd : ℕ) (ts : List ZonalTerm),
        ts.foldl (c2TermStep l k1 k2 mode bd sc) none = none := fun sc k1 k2 bd ts => by
      induction ts with | nil => rfl | cons _ _ ih => simp only [List.foldl_cons, c2TermStep, ih]
    have hnn_in : ∀ t1 (xs : List (ℕ × ℕ)), xs.foldl (fun a2 tup2 =>
        (zonalFile cfg.table l t1.2 tup2.2).foldl
          (c2TermStep l t1.2 tup2.2 mode ((if i1 == 2 then t1.1 else 0) + (if i2 == 2 then tup2.1 else 0))
            (mult * delta * M (zonalRowIndex cfg.d2 l i1 t1) (zonalRowIndex cfg.d2 l i2 tup2))) a2) none = none := fun t1 xs => by
      induction xs with | nil => rfl | cons y ys ihy => simp only [List.foldl_cons, hnone_t, ihy]
    have hnn_out : ∀ xs : List (ℕ × ℕ), xs.foldl (fun a1 t1 =>
        (admTuples cfg.d2 l i2).foldl (fun a2 tup2 =>
          (zonalFile cfg.table l t1.2 tup2.2).foldl
            (c2TermStep l t1.2 tup2.2 mode ((if i1 == 2 then t1.1 else 0) + (if i2 == 2 then tup2.1 else 0))
              (mult * delta * M (zonalRowIndex cfg.d2 l i1 t1) (zonalRowIndex cfg.d2 l i2 tup2))) a2) a1) none = none := fun xs => by
      induction xs with | nil => rfl | cons y ys ihy => simp only [List.foldl_cons, hnn_in, ihy]
    exact hnn_out (admTuples cfg.d2 l i1)
  cases hp0 : (if (l.1 + l.2 == 0) = true then evalZonalC2Mode cfg delta l M 0 2 0 2 (some []) else some []) with
  | none => rw [hp0, hnone_em, hnone_em, hnone_em] at h; cases h
  | some r0 =>
    cases hp1 : evalZonalC2Mode cfg delta l M 1 1 1 2 (some r0) with
    | none => rw [hp0, hp1, hnone_em, hnone_em] at h; cases h
    | some r1 =>
      cases hp2 : evalZonalC2Mode cfg delta l M 1 2 2 4 (some r1) with
      | none => rw [hp0, hp1, hp2, hnone_em] at h; cases h
      | some r2 =>
        cases hp3 : evalZonalC2Mode cfg delta l M 2 2 3 1 (some r2) with
        | none => rw [hp0, hp1, hp2, hp3] at h; cases h
        | some r3 =>
          rw [hp0, hp1, hp2, hp3] at h
          by_cases hdeg : (r3.all fun t => decide (t.1 < 256)) = true
          · simp only [hdeg, ite_true, Option.some.injEq] at h; subst h
            have hdeg' : ∀ t ∈ r3, t.1 < 256 := fun t ht => of_decide_eq_true (List.all_eq_true.mp hdeg t ht)
            rw [evalPoly6R_normalizePoly, evalPoly6R_embedPoly1To6 0 (by decide) r3 hdeg' x]
            have hE0 : evalPoly1R r0 (x 0) = 2 * (delta : ℝ) * zonalBlockPairVal cfg l B [] [u, v] := by
              by_cases h00 : l.1 + l.2 = 0
              · have hl00 : l = (0, 0) := by cases l; simp at h00 ⊢; omega
                have h00b : (l.1 + l.2 == 0) = true := beq_iff_eq.mpr h00
                simp only [h00b, ite_true] at hp0
                have hs0 := evalMode_c2_sound cfg delta l B 0 2 0 2 [] [u, v] (x 0) rfl rfl
                  (Or.inl ⟨rfl, by simp [ipsPts], by simp [ipsPts, eltPt, hx0], by simp [ipsPts],
                    by simp [ipsPts], by simp [ipsPts], by simp [ipsPts], hl00, rfl, rfl⟩) [] r0 hp0
                simpa [evalPoly1R] using hs0
              · have h00b : (l.1 + l.2 == 0) = false := beq_false_of_ne h00
                simp only [h00b, Bool.false_eq_true, ite_false] at hp0; cases hp0
                unfold zonalBlockPairVal; simp [admTuples, h00b, evalPoly1R]
            have hE1 := evalMode_c2_sound cfg delta l B 1 1 1 2 [u] [v] (x 0) rfl rfl
              (Or.inr (Or.inl ⟨rfl, by simp [ipsPts, eltPt, hu], by simp [ipsPts, eltPt, hv],
                by simp [ipsPts, eltPt, hx0], by simp [ipsPts, eltPt, hx0],
                by simp [ipsPts, eltPt, hx0], by simp [ipsPts, eltPt, hx0], rfl, rfl⟩)) r0 r1 hp1
            have hE2 := evalMode_c2_sound cfg delta l B 1 2 2 4 [u] [u, v] (x 0) rfl rfl
              (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [ipsPts, eltPt, hu], by simp [ipsPts, eltPt, hx0],
                by simp [ipsPts, eltPt, hu], by simp [ipsPts, eltPt, hx0],
                by simp [ipsPts, eltPt, hu], by simp [ipsPts, eltPt, hx0], rfl, rfl⟩))) r1 r2 hp2
            have hE3 := evalMode_c2_sound cfg delta l B 2 2 3 1 [u, v] [u, v] (x 0) rfl rfl
              (Or.inr (Or.inr (Or.inr ⟨rfl, by simp [ipsPts, eltPt, hx0], by simp [ipsPts, eltPt, hx0],
                by simp [ipsPts, eltPt, hu], by simp [ipsPts, eltPt, hx0],
                by simp [ipsPts, eltPt, hvu], by simp [ipsPts, eltPt, hv], rfl, rfl⟩))) r2 r3 hp3
            change _ = evalPoly1R r3 (x 0)
            rw [hE3, hE2, hE1, hE0]; push_cast; ring
          · simp only [hdeg] at h; cases h

/-! ## 4. Unified Carry-Guarded Separable `|J1| = |J2| = 2` Bridge (`C3` Type-B & `C4`) -/

/-- Exact 2-variable `A_{k1,k2}(u0, u1)` polynomial for block `(l, B)` computed directly from `M`. -/
def buildZonalAPolyM (d2 : ℕ) (l : ℕ × ℕ) (M : ℕ → ℕ → ℤ) (k1 k2 : ℕ) : List (ℕ × ℕ × ℤ) :=
  let dt := dTensor d2 l
  (List.range (dt + 1)).flatMap fun j1 =>
    (List.range (dt + 1)).filterMap fun j2 =>
      let r1 := zonalRowIndex d2 l 2 (j1, k1)
      let r2 := zonalRowIndex d2 l 2 (j2, k2)
      let v := M r1 r2
      if v == 0 then none else some (j1, j2, v)

theorem evalPoly2R_buildZonalAPolyM (d2 : ℕ) (l : ℕ × ℕ) (M : ℕ → ℕ → ℤ) (k1 k2 : ℕ) (u0 u1 : ℝ) :
    evalPoly2R u0 u1 (buildZonalAPolyM d2 l M k1 k2) =
      ((List.range (dTensor d2 l + 1)).map fun j1 =>
        ((List.range (dTensor d2 l + 1)).map fun j2 =>
          ((M (zonalRowIndex d2 l 2 (j1, k1)) (zonalRowIndex d2 l 2 (j2, k2)) : ℤ) : ℝ) *
            u0 ^ j1 * u1 ^ j2).sum).sum := by
  have happ : ∀ a b : List (ℕ × ℕ × ℤ), evalPoly2R u0 u1 (a ++ b) = evalPoly2R u0 u1 a + evalPoly2R u0 u1 b := by
    intro a b; induction a with
    | nil => simp [evalPoly2R]
    | cons hd tl ih => rcases hd with ⟨e0, e5, c⟩; simp [evalPoly2R, ih]; ring
  have hflt : ∀ (j1 : ℕ) (js : List ℕ),
      evalPoly2R u0 u1 (js.filterMap fun j2 =>
        let v := M (zonalRowIndex d2 l 2 (j1, k1)) (zonalRowIndex d2 l 2 (j2, k2))
        if v == 0 then none else some (j1, j2, v)) =
      (js.map fun j2 => ((M (zonalRowIndex d2 l 2 (j1, k1)) (zonalRowIndex d2 l 2 (j2, k2)) : ℤ) : ℝ) *
        u0 ^ j1 * u1 ^ j2).sum := by
    intro j1 js; induction js with
    | nil => simp [evalPoly2R]
    | cons j2 tl ih =>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      by_cases hv : M (zonalRowIndex d2 l 2 (j1, k1)) (zonalRowIndex d2 l 2 (j2, k2)) = 0
      · simp only [hv, beq_self_eq_true, ite_true, Int.cast_zero, zero_mul, zero_add, ih]
      · simp only [beq_false_of_ne hv, Bool.false_eq_true, ite_false, evalPoly2R, ih]
  have hfm : ∀ (js : List ℕ),
      evalPoly2R u0 u1 (js.flatMap fun j1 =>
        (List.range (dTensor d2 l + 1)).filterMap fun j2 =>
          let v := M (zonalRowIndex d2 l 2 (j1, k1)) (zonalRowIndex d2 l 2 (j2, k2))
          if v == 0 then none else some (j1, j2, v)) =
      (js.map fun j1 => ((List.range (dTensor d2 l + 1)).map fun j2 =>
        ((M (zonalRowIndex d2 l 2 (j1, k1)) (zonalRowIndex d2 l 2 (j2, k2)) : ℤ) : ℝ) *
          u0 ^ j1 * u1 ^ j2).sum).sum := by
    intro js; induction js with
    | nil => simp [evalPoly2R]
    | cons j1 tl ih =>
      simp only [List.flatMap_cons, happ, List.map_cons, List.sum_cons, hflt, ih]
  exact hfm (List.range (dTensor d2 l + 1))

/-- Single-term fold step for `zonalBlock22Terms` (hoisted for zero-mismatch induction). -/
def zonal22TermStep (cfg : ZonalCfg) (delta : Int) (l : ℕ × ℕ) (M : ℕ → ℕ → ℤ) (k1 k2 : ℕ)
    (a3 : Option (List ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × Int × List (ℕ × ℕ × ℤ))))
    (t : ZonalTerm) :
    Option (List ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × Int × List (ℕ × ℕ × ℤ))) :=
  let (a, b) := if k2 ≤ k1 then (k1, k2) else (k2, k1)
  match a3, scaleZonalCoeffExact (2 * delta) t with
  | some acc, some c =>
    let e0 := t.e.getD 0 0; let e1 := t.e.getD 1 0; let e2 := t.e.getD 2 0; let e3 := t.e.getD 3 0
    let f0 := (l.1 - a - (e0 + e2)) / 2; let f1 := (l.2 + a - (e1 + e3)) / 2
    let f2 := (l.1 - b - (e0 + e1)) / 2; let f3 := (l.2 + b - (e2 + e3)) / 2
    let ev4 := if !(k2 ≤ k1) then (e0, e2, e1, e3) else (e0, e1, e2, e3)
    let fs := if !(k2 ≤ k1) then (f2, f3, f0, f1) else (f0, f1, f2, f3)
    some ((ev4, fs, c, buildZonalAPolyM cfg.d2 l M k1 k2) :: acc)
  | _, _ => none

/-- Raw separable `(ev4, f0', f1', f2', f3', c_int, A_poly)` term list for a zonal block `(l, B)`
    at `|J1| = |J2| = 2`, computed DIRECTLY from `cfg.table` and `M`! -/
def zonalBlock22Terms (cfg : ZonalCfg) (delta : Int) (l : ℕ × ℕ) (M : ℕ → ℕ → ℤ) :
    Option (List ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × Int × List (ℕ × ℕ × ℤ))) :=
  let ws := weven l
  ws.foldl (fun a1 k1 =>
    ws.foldl (fun a2 k2 =>
      let (a, b) := if k2 ≤ k1 then (k1, k2) else (k2, k1)
      (zonalFile cfg.table l a b).foldl (zonal22TermStep cfg delta l M k1 k2) a2) a1) (some [])

/-- Exact `MvPolynomial (Fin 6) ℝ` expression for `evalZonal cfg l k1 k2` applied to symbolic `u : Fin 6 → MvPolynomial (Fin 6) ℝ`. -/
noncomputable def evalZonalMv (cfg : ZonalCfg) (l : ℕ × ℕ) (k1 k2 : ℕ)
    (u : Fin 6 → MvPolynomial (Fin 6) ℝ) : MvPolynomial (Fin 6) ℝ :=
  let (a, b, u0, u1, s0, s1, s2, s3) :=
    if k2 ≤ k1 then
      (k1, k2, u 0, u 1,
       u 2 + u 3 + u 4 + u 5,
       u 2 + u 3 - u 4 - u 5,
       u 2 - u 3 + u 4 - u 5,
       u 2 - u 3 - u 4 + u 5)
    else
      (k2, k1, u 1, u 0,
       u 2 + u 3 + u 4 + u 5,
       u 2 - u 3 + u 4 - u 5,
       u 2 + u 3 - u 4 - u 5,
       u 2 - u 3 - u 4 + u 5)
  let p0 := MvPolynomial.C 2 * (1 + u0)
  let p1 := MvPolynomial.C 2 * (1 - u0)
  let p2 := MvPolynomial.C 2 * (1 + u1)
  let p3 := MvPolynomial.C 2 * (1 - u1)
  let svec : Fin 4 → MvPolynomial (Fin 6) ℝ := ![s0, s1, s2, s3]
  ((zonalFile cfg.table l a b).map fun t =>
    let e0 := t.e.getD 0 0; let e1 := t.e.getD 1 0; let e2 := t.e.getD 2 0; let e3 := t.e.getD 3 0
    let f0 := (l.1 - a - (e0 + e2)) / 2; let f1 := (l.2 + a - (e1 + e3)) / 2
    let f2 := (l.1 - b - (e0 + e1)) / 2; let f3 := (l.2 + b - (e2 + e3)) / 2
    MvPolynomial.C ((t.num : ℝ) / (t.den : ℝ)) *
      (∏ r : Fin 4, (svec r) ^ (t.e.getD r.val 0)) *
      (p0 ^ f0 * p1 ^ f1 * p2 ^ f2 * p3 ^ f3)).sum

theorem eval_evalZonalMv (cfg : ZonalCfg) (l : ℕ × ℕ) (k1 k2 : ℕ)
    (u : Fin 6 → MvPolynomial (Fin 6) ℝ) (x : Fin 6 → ℝ) :
    MvPolynomial.eval x (evalZonalMv cfg l k1 k2 u) =
      evalZonal cfg l k1 k2 (fun r => MvPolynomial.eval x (u r)) := by
  unfold evalZonalMv evalZonal
  by_cases hle : k2 ≤ k1 <;> simp only [hle, ite_true, ite_false]
  all_goals
    rw [map_list_sum, List.map_map]
    congr 1; refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, map_mul, map_pow, map_add, map_sub, map_one,
      MvPolynomial.eval_C, Fin.prod_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

/-- Symbolic `|J1| = |J2| = 2` zonal block polynomial in `MvPolynomial (Fin 6) ℝ` for `C4`
    (`u = (x0, x5, x1, x2, x3, x4)` representing `J1 = [p0, p1]`, `J2 = [p2, p3]`). -/
noncomputable def zonalBlockC4BaseMv (cfg : ZonalCfg) (delta : Int) (l : ℕ × ℕ) (B : ChunkedTriFactor) :
    MvPolynomial (Fin 6) ℝ :=
  let u : Fin 6 → MvPolynomial (Fin 6) ℝ :=
    ![MvPolynomial.X 0, MvPolynomial.X 5, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4]
  MvPolynomial.C ((2 * delta : ℤ) : ℝ) *
    ((admTuples cfg.d2 l 2).map fun a =>
      ((admTuples cfg.d2 l 2).map fun b =>
        MvPolynomial.C ((sumFin B.dim (fun k =>
            B.getEntry (zonalRowIndex cfg.d2 l 2 a) k *
            B.getEntry (zonalRowIndex cfg.d2 l 2 b) k) : ℤ) : ℝ) *
          (u 0) ^ a.1 * (u 1) ^ b.1 * evalZonalMv cfg l a.2 b.2 u).sum).sum

theorem eval_zonalBlockC4BaseMv {n : ℕ} (cfg : ZonalCfg) (delta : Int) (l : ℕ × ℕ) (B : ChunkedTriFactor)
    (u v w z : EuclideanSpace ℝ (Fin n)) (x : Fin 6 → ℝ)
    (hx0 : x 0 = inner ℝ u v) (hx1 : x 1 = inner ℝ u w) (hx2 : x 2 = inner ℝ u z)
    (hx3 : x 3 = inner ℝ v w) (hx4 : x 4 = inner ℝ v z) (hx5 : x 5 = inner ℝ w z) :
    MvPolynomial.eval x (zonalBlockC4BaseMv cfg delta l B) =
      (2 * delta : ℝ) * zonalBlockPairVal cfg l B [u, v] [w, z] := by
  unfold zonalBlockC4BaseMv zonalBlockPairVal
  have hu_eval : (fun r : Fin 6 => MvPolynomial.eval x
      (![MvPolynomial.X 0, MvPolynomial.X 5, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4] r)) =
      ipsPts [u, v] [w, z] := by
    funext r; fin_cases r <;> simp [ipsPts, eltPt, hx0, hx1, hx2, hx3, hx4, hx5]
  simp only [List.length_cons, List.length_nil, map_mul, MvPolynomial.eval_C, map_list_sum, List.map_map]
  push_cast; congr 1
  congr 1; refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_apply, map_list_sum, List.map_map]
  congr 1; refine List.map_congr_left fun b _ => ?_
  simp only [Function.comp_apply, map_mul, map_pow, MvPolynomial.eval_C, eval_evalZonalMv, hu_eval]
  have h0 : MvPolynomial.eval x (MvPolynomial.X (0 : Fin 6) : MvPolynomial (Fin 6) ℝ) = ipsPts [u, v] [w, z] 0 := by
    simp [ipsPts, eltPt, hx0]
  have h5 : MvPolynomial.eval x (MvPolynomial.X (5 : Fin 6) : MvPolynomial (Fin 6) ℝ) = ipsPts [u, v] [w, z] 1 := by
    simp [ipsPts, eltPt, hx5]
  unfold zhat
  simp only [h0, h5]; ring

/-- The 3 disjoint-pair partitions of `{0,1,2,3}` via `edgePermOfVert`:
    - `id = (0,1,2,3)` (`(01|23)`): `(x0, x1, x2, x3, x4, x5)`
    - `vertP1324 = (0,2,1,3)` (`(02|13)`): swaps vertices 1 ↔ 2
    - `vertP1423 = (0,3,2,1)` (`(03|12)`): swaps vertices 1 ↔ 3. -/
def vertP1324 : Nat × Nat × Nat × Nat := (0, 2, 1, 3)
def vertP1423 : Nat × Nat × Nat × Nat := (0, 3, 2, 1)

/-- Full 3-partition Zonal C4 polynomial for a single block `(l, B)` in `MvPolynomial (Fin 6) ℝ`! -/
noncomputable def zonalBlockC4Mv (cfg : ZonalCfg) (delta : Int) (l : ℕ × ℕ) (B : ChunkedTriFactor) :
    MvPolynomial (Fin 6) ℝ :=
  let base := zonalBlockC4BaseMv cfg delta l B
  base + MvPolynomial.rename (edgePermOfVert vertP1324) base +
    MvPolynomial.rename (edgePermOfVert vertP1423) base

theorem eval_zonalBlockC4Mv {n : ℕ} (cfg : ZonalCfg) (hcfg : checkZonalCfgValid cfg = true)
    (delta : Int) (l : ℕ × ℕ) (B : ChunkedTriFactor)
    (u v w z : EuclideanSpace ℝ (Fin n))
    (huv : u ≠ v) (huw : u ≠ w) (huz : u ≠ z) (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z)
    (x : Fin 6 → ℝ)
    (hx0 : x 0 = inner ℝ u v) (hx1 : x 1 = inner ℝ u w) (hx2 : x 2 = inner ℝ u z)
    (hx3 : x 3 = inner ℝ v w) (hx4 : x 4 = inner ℝ v z) (hx5 : x 5 = inner ℝ w z) :
    MvPolynomial.eval x (zonalBlockC4Mv cfg delta l B) =
      (delta : ℝ) * zonalBlockFiber cfg l B {u, v, w, z} := by
  rw [zonalBlockFiber_card4 hcfg l B u v w z huv huw huz hvw hvz hwz]
  unfold zonalBlockC4Mv
  simp only [map_add, MvPolynomial.eval_rename]
  have hp1 : ∀ r : Fin 6, edgePermOfVert vertP1324 r = (![1, 0, 2, 3, 5, 4] : Fin 6 → Fin 6) r := by decide
  have hp2 : ∀ r : Fin 6, edgePermOfVert vertP1423 r = (![2, 1, 0, 5, 4, 3] : Fin 6 → Fin 6) r := by decide
  have h1 := eval_zonalBlockC4BaseMv cfg delta l B u v w z x hx0 hx1 hx2 hx3 hx4 hx5
  have h2 := eval_zonalBlockC4BaseMv cfg delta l B u w v z (x ∘ edgePermOfVert vertP1324)
    (by simp [hp1, hx1])
    (by simp [hp1, hx0])
    (by simp [hp1, hx2])
    (by simp [hp1, hx3, real_inner_comm])
    (by simp [hp1, hx5])
    (by simp [hp1, hx4])
  have h3 := eval_zonalBlockC4BaseMv cfg delta l B u z w v (x ∘ edgePermOfVert vertP1423)
    (by simp [hp2, hx2])
    (by simp [hp2, hx1])
    (by simp [hp2, hx0])
    (by simp [hp2, hx5, real_inner_comm])
    (by simp [hp2, hx4, real_inner_comm])
    (by simp [hp2, hx3, real_inner_comm])
  rw [h1, h2, h3, zonalBlockPairVal_reverse_right hcfg l B [u, z] v w]
  ring

private theorem swapTermE1E2_involutive' (t : ZonalTerm) (hlen : t.e.length = 4) :
    swapTermE1E2 (swapTermE1E2 t) = t := by
  rcases t with ⟨e, num, den⟩
  simp only [List.length_eq_four] at hlen
  rcases hlen with ⟨e0, e1, e2, e3, rfl⟩
  rfl

private theorem list_sum_map_swapTermE1E2' (ts : List ZonalTerm) (h : checkDiagPaired ts = true)
    (g : ZonalTerm → ℝ) :
    (ts.map fun t => g (swapTermE1E2 t)).sum = (ts.map g).sum := by
  induction ts using checkDiagPaired.induct with
  | case1 => simp
  | case2 t =>
    unfold checkDiagPaired at h
    have heq : t = swapTermE1E2 t := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2
    simp [← heq]
  | case3 t1 t2 rest hself ih =>
    unfold checkDiagPaired at h
    simp only [hself, ↓reduceIte] at h
    have heq : t1 = swapTermE1E2 t1 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hself).2
    change g (swapTermE1E2 t1) + ((t2 :: rest).map fun t => g (swapTermE1E2 t)).sum =
           g t1 + ((t2 :: rest).map g).sum
    rw [← heq, ih h]
  | case4 t1 t2 rest hnself ih =>
    unfold checkDiagPaired at h
    simp only [hnself, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨hl1, _⟩, ht2⟩, hrest⟩
    have hsw : swapTermE1E2 t2 = t1 := by rw [ht2, swapTermE1E2_involutive' t1 hl1]
    simp only [List.map_cons, List.sum_cons, ← ht2, hsw, ih hrest]; ring

private theorem zonalFile_mem_table' (tbl : List ((ℕ × ℕ) × ℕ × ℕ × List ZonalTerm))
    (l : ℕ × ℕ) (k1 k2 : ℕ) :
    zonalFile tbl l k1 k2 = [] ∨
    ∃ entry ∈ tbl, entry.1 = l ∧
      entry.2.1 = (if k2 ≤ k1 then k1 else k2) ∧
      entry.2.2.1 = (if k2 ≤ k1 then k2 else k1) ∧
      zonalFile tbl l k1 k2 = entry.2.2.2 := by
  unfold zonalFile
  split
  next a b hab =>
    have ha : a = if k2 ≤ k1 then k1 else k2 := by
      by_cases hle : k2 ≤ k1 <;> simp only [hle, ↓reduceIte] at hab ⊢ <;> cases hab <;> rfl
    have hb : b = if k2 ≤ k1 then k2 else k1 := by
      by_cases hle : k2 ≤ k1 <;> simp only [hle, ↓reduceIte] at hab ⊢ <;> cases hab <;> rfl
    cases hfind : tbl.find? (fun entry => entry.1 == l && entry.2.1 == a && entry.2.2.1 == b) with
    | none => left; rfl
    | some entry =>
      right
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      exact ⟨entry, hmem, hpred.1.1, by rw [hpred.1.2, ha], by rw [hpred.2, hb], rfl⟩

/-- `evalZonal` satisfies all 3 `D_4` symmetries for ANY `u : Fin 6 → ℝ` (not just unit vectors!). -/
private theorem evalZonal_d4_invariance (cfg : ZonalCfg) (hcfg : checkZonalCfgValid cfg = true)
    (l : ℕ × ℕ) (k1 k2 : ℕ) (u : Fin 6 → ℝ) :
    evalZonal cfg l k1 k2 ![u 0, u 1, u 4, u 5, u 2, u 3] = evalZonal cfg l k1 k2 u ∧
    evalZonal cfg l k2 k1 ![u 1, u 0, u 2, u 4, u 3, u 5] = evalZonal cfg l k1 k2 u := by
  have hneg : ∀ a b : ℕ, (a + b) % 2 = 0 → (-1 : ℝ) ^ a * (-1 : ℝ) ^ b = 1 := fun a b h => by
    rw [← pow_add]; exact Even.neg_one_pow (Nat.even_iff.mpr h)
  constructor
  · -- Swap left endpoints: u2↔u4, u3↔u5
    unfold evalZonal
    rcases zonalFile_mem_table' cfg.table l k1 k2 with hnil | ⟨entry, hmem, _, _, _, hzf⟩
    · by_cases hle : k2 ≤ k1
      · have hz : zonalFile cfg.table l k1 k2 = [] := hnil
        simp only [hle, ite_true, hz, List.map_nil, List.sum_nil]
      · have hle2 : k1 ≤ k2 := by omega
        have hz : zonalFile cfg.table l k2 k1 = [] := by
          unfold zonalFile at hnil ⊢; simp only [hle, hle2, ite_true, ite_false] at hnil ⊢; exact hnil
        simp only [hle, ite_false, hz, List.map_nil, List.sum_nil]
    · have hent := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hcfg entry hmem)
      have hpar := List.all_eq_true.mp hent.1
      by_cases hle : k2 ≤ k1
      · simp only [hle, ite_true, hzf]
        congr 1; refine List.map_congr_left fun t ht => ?_
        have hpt := hpar t ht; unfold checkZonalTermParity at hpt
        simp only [Bool.and_eq_true, beq_iff_eq] at hpt
        simp only [Fin.prod_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 4).val = 3 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, vec6_val_5,
          Matrix.head_cons, Matrix.tail_cons]
        have hs0 : u 4 + u 5 + u 2 + u 3 = u 2 + u 3 + u 4 + u 5 := by ring
        have hs1 : u 4 + u 5 - u 2 - u 3 = (-1 : ℝ) * (u 2 + u 3 - u 4 - u 5) := by ring
        have hs2 : u 4 - u 5 + u 2 - u 3 = u 2 - u 3 + u 4 - u 5 := by ring
        have hs3 : u 4 - u 5 - u 2 + u 3 = (-1 : ℝ) * (u 2 - u 3 - u 4 + u 5) := by ring
        rw [hs0, hs1, hs2, hs3, mul_pow, mul_pow]
        have hsign := hneg (t.e.getD 1 0) (t.e.getD 3 0) hpt.1.2
        linear_combination hsign * (((t.num : ℝ) / (t.den : ℝ)) *
          (u 2 + u 3 + u 4 + u 5) ^ t.e.getD 0 0 * (u 2 + u 3 - u 4 - u 5) ^ t.e.getD 1 0 *
          (u 2 - u 3 + u 4 - u 5) ^ t.e.getD 2 0 * (u 2 - u 3 - u 4 + u 5) ^ t.e.getD 3 0 *
          ((2 * (1 + u 0)) ^ ((l.1 - k1 - (t.e.getD 0 0 + t.e.getD 2 0)) / 2) *
           (2 * (1 - u 0)) ^ ((l.2 + k1 - (t.e.getD 1 0 + t.e.getD 3 0)) / 2) *
           (2 * (1 + u 1)) ^ ((l.1 - k2 - (t.e.getD 0 0 + t.e.getD 1 0)) / 2) *
           (2 * (1 - u 1)) ^ ((l.2 + k2 - (t.e.getD 2 0 + t.e.getD 3 0)) / 2)))
      · have hle2 : k1 ≤ k2 := by omega
        have hzf' : zonalFile cfg.table l k2 k1 = entry.2.2.2 := by
          unfold zonalFile at hzf ⊢; simp only [hle, hle2, ite_true, ite_false] at hzf ⊢; exact hzf
        simp only [hle, ite_false, hzf']
        congr 1; refine List.map_congr_left fun t ht => ?_
        have hpt := hpar t ht; unfold checkZonalTermParity at hpt
        simp only [Bool.and_eq_true, beq_iff_eq] at hpt
        simp only [Fin.prod_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 4).val = 3 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, vec6_val_5,
          Matrix.head_cons, Matrix.tail_cons]
        have hs0 : u 4 + u 5 + u 2 + u 3 = u 2 + u 3 + u 4 + u 5 := by ring
        have hs1 : u 4 - u 5 + u 2 - u 3 = u 2 - u 3 + u 4 - u 5 := by ring
        have hs2 : u 4 + u 5 - u 2 - u 3 = (-1 : ℝ) * (u 2 + u 3 - u 4 - u 5) := by ring
        have hs3 : u 4 - u 5 - u 2 + u 3 = (-1 : ℝ) * (u 2 - u 3 - u 4 + u 5) := by ring
        rw [hs0, hs1, hs2, hs3, mul_pow, mul_pow]
        have hsign := hneg (t.e.getD 2 0) (t.e.getD 3 0) hpt.2
        linear_combination hsign * (((t.num : ℝ) / (t.den : ℝ)) *
          (u 2 + u 3 + u 4 + u 5) ^ t.e.getD 0 0 * (u 2 - u 3 + u 4 - u 5) ^ t.e.getD 1 0 *
          (u 2 + u 3 - u 4 - u 5) ^ t.e.getD 2 0 * (u 2 - u 3 - u 4 + u 5) ^ t.e.getD 3 0 *
          ((2 * (1 + u 1)) ^ ((l.1 - k2 - (t.e.getD 0 0 + t.e.getD 2 0)) / 2) *
           (2 * (1 - u 1)) ^ ((l.2 + k2 - (t.e.getD 1 0 + t.e.getD 3 0)) / 2) *
           (2 * (1 + u 0)) ^ ((l.1 - k1 - (t.e.getD 0 0 + t.e.getD 1 0)) / 2) *
           (2 * (1 - u 0)) ^ ((l.2 + k1 - (t.e.getD 2 0 + t.e.getD 3 0)) / 2)))
  · -- Swap J1 ↔ J2: k1↔k2, u0↔u1, u3↔u4
    unfold evalZonal
    by_cases hlt : k1 < k2
    · have h1 : k1 ≤ k2 := by omega
      have h2 : ¬(k2 ≤ k1) := by omega
      simp only [h1, h2, ite_true, ite_false]
      congr 1; refine List.map_congr_left fun t _ => ?_
      simp only [Fin.prod_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, vec6_val_5,
        Matrix.head_cons, Matrix.tail_cons]
      have hs0 : u 2 + u 4 + u 3 + u 5 = u 2 + u 3 + u 4 + u 5 := by ring
      have hs1 : u 2 + u 4 - u 3 - u 5 = u 2 - u 3 + u 4 - u 5 := by ring
      have hs2 : u 2 - u 4 + u 3 - u 5 = u 2 + u 3 - u 4 - u 5 := by ring
      have hs3 : u 2 - u 4 - u 3 + u 5 = u 2 - u 3 - u 4 + u 5 := by ring
      rw [hs0, hs1, hs2, hs3]
    · by_cases hgt : k2 < k1
      · have h1 : ¬(k1 ≤ k2) := by omega
        have h2 : k2 ≤ k1 := by omega
        simp only [h1, h2, ite_true, ite_false]
        congr 1; refine List.map_congr_left fun t _ => ?_
        simp only [Fin.prod_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 4).val = 3 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, vec6_val_5,
          Matrix.head_cons, Matrix.tail_cons]
        have hs0 : u 2 + u 4 + u 3 + u 5 = u 2 + u 3 + u 4 + u 5 := by ring
        have hs1 : u 2 - u 4 + u 3 - u 5 = u 2 + u 3 - u 4 - u 5 := by ring
        have hs2 : u 2 + u 4 - u 3 - u 5 = u 2 - u 3 + u 4 - u 5 := by ring
        have hs3 : u 2 - u 4 - u 3 + u 5 = u 2 - u 3 - u 4 + u 5 := by ring
        rw [hs0, hs1, hs2, hs3]
      · have heq : k1 = k2 := by omega
        subst heq
        simp only [Nat.le_refl, ite_true]
        rcases zonalFile_mem_table' cfg.table l k1 k1 with hnil | ⟨entry, hmem, _, hae, hbe, hzf⟩
        · simp [hnil]
        · have hent := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hcfg entry hmem)
          simp only [Nat.le_refl, ite_true] at hae hbe
          have hab : entry.2.1 = entry.2.2.1 := hae.trans hbe.symm
          have hdp : checkDiagPaired entry.2.2.2 = true := by
            have := hent.2; rw [beq_iff_eq.mpr hab] at this; exact this
          rw [hzf]
          rw [← list_sum_map_swapTermE1E2' entry.2.2.2 hdp]
          congr 1; refine List.map_congr_left fun t _ => ?_
          simp only [swapTermE1E2, List.getD_cons_zero, List.getD_cons_succ,
            Fin.prod_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
            show (3 : Fin 4).val = 3 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, vec6_val_5,
            Matrix.head_cons, Matrix.tail_cons]
          have hs0 : u 2 + u 4 + u 3 + u 5 = u 2 + u 3 + u 4 + u 5 := by ring
          have hs1 : u 2 + u 4 - u 3 - u 5 = u 2 - u 3 + u 4 - u 5 := by ring
          have hs2 : u 2 - u 4 + u 3 - u 5 = u 2 + u 3 - u 4 - u 5 := by ring
          have hs3 : u 2 - u 4 - u 3 + u 5 = u 2 - u 3 - u 4 + u 5 := by ring
          rw [hs0, hs1, hs2, hs3]
          have ha1 : t.e.getD 0 0 + t.e.getD 1 0 = t.e.getD 0 0 + t.e.getD 1 0 := rfl
          have ha2 : t.e.getD 2 0 + t.e.getD 3 0 = t.e.getD 2 0 + t.e.getD 3 0 := rfl
          have ha3 : t.e.getD 0 0 + t.e.getD 2 0 = t.e.getD 0 0 + t.e.getD 2 0 := rfl
          have ha4 : t.e.getD 1 0 + t.e.getD 3 0 = t.e.getD 1 0 + t.e.getD 3 0 := rfl
          ring

private theorem zonalBlockC4BaseMv_d4_inv (cfg : ZonalCfg) (hcfg : checkZonalCfgValid cfg = true)
    (delta : Int) (l : ℕ × ℕ) (B : ChunkedTriFactor) (x : Fin 6 → ℝ) :
    MvPolynomial.eval ![x 0, x 3, x 4, x 1, x 2, x 5] (zonalBlockC4BaseMv cfg delta l B) =
      MvPolynomial.eval x (zonalBlockC4BaseMv cfg delta l B) ∧
    MvPolynomial.eval ![x 5, x 1, x 3, x 2, x 4, x 0] (zonalBlockC4BaseMv cfg delta l B) =
      MvPolynomial.eval x (zonalBlockC4BaseMv cfg delta l B) := by
  have hev : ∀ y : Fin 6 → ℝ,
      MvPolynomial.eval y (zonalBlockC4BaseMv cfg delta l B) =
        ((2 * delta : ℤ) : ℝ) *
          ((admTuples cfg.d2 l 2).map fun a =>
            ((admTuples cfg.d2 l 2).map fun b =>
              ((sumFin B.dim (fun k =>
                  B.getEntry (zonalRowIndex cfg.d2 l 2 a) k *
                  B.getEntry (zonalRowIndex cfg.d2 l 2 b) k) : ℤ) : ℝ) *
                (y 0) ^ a.1 * (y 5) ^ b.1 *
                evalZonal cfg l a.2 b.2 ![y 0, y 5, y 1, y 2, y 3, y 4]).sum).sum := fun y => by
    unfold zonalBlockC4BaseMv
    simp only [map_mul, MvPolynomial.eval_C, map_list_sum, List.map_map]
    congr 1; congr 1; refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp_apply, map_list_sum, List.map_map]
    congr 1; refine List.map_congr_left fun b _ => ?_
    simp only [Function.comp_apply, map_mul, map_pow, MvPolynomial.eval_C, eval_evalZonalMv]
    have hu : (fun r : Fin 6 => MvPolynomial.eval y
        (![MvPolynomial.X 0, MvPolynomial.X 5, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4] r)) =
        ![y 0, y 5, y 1, y 2, y 3, y 4] := by funext r; fin_cases r <;> simp
    rw [hu]; simp
  constructor
  · rw [hev, hev]; congr 1; congr 1; refine List.map_congr_left fun a _ => ?_
    congr 1; refine List.map_congr_left fun b _ => ?_
    have hu : ![x 0, x 5, x 3, x 4, x 1, x 2] =
        ![(![x 0, x 5, x 1, x 2, x 3, x 4] : Fin 6 → ℝ) 0, (![x 0, x 5, x 1, x 2, x 3, x 4] : Fin 6 → ℝ) 1,
          (![x 0, x 5, x 1, x 2, x 3, x 4] : Fin 6 → ℝ) 4, (![x 0, x 5, x 1, x 2, x 3, x 4] : Fin 6 → ℝ) 5,
          (![x 0, x 5, x 1, x 2, x 3, x 4] : Fin 6 → ℝ) 2, (![x 0, x 5, x 1, x 2, x 3, x 4] : Fin 6 → ℝ) 3] := by
      funext r; fin_cases r <;> rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, vec6_val_5, Matrix.head_cons, Matrix.tail_cons]
    rw [hu, (evalZonal_d4_invariance cfg hcfg l a.2 b.2 ![x 0, x 5, x 1, x 2, x 3, x 4]).1]
  · rw [hev, hev]; congr 1
    have hswap : ∀ (la lb : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ × ℕ → ℝ),
        (la.map fun a => (lb.map fun b => f a b).sum).sum =
        (lb.map fun b => (la.map fun a => f a b).sum).sum := fun la lb f => by
      induction la with | nil => simp | cons hd tl ih => simp [ih]
    rw [hswap]
    congr 1; refine List.map_congr_left fun a _ => ?_
    congr 1; refine List.map_congr_left fun b _ => ?_
    have hu : ![x 5, x 0, x 1, x 3, x 2, x 4] =
        ![(![x 0, x 5, x 1, x 2, x 3, x 4] : Fin 6 → ℝ) 1, (![x 0, x 5, x 1, x 2, x 3, x 4] : Fin 6 → ℝ) 0,
          (![x 0, x 5, x 1, x 2, x 3, x 4] : Fin 6 → ℝ) 2, (![x 0, x 5, x 1, x 2, x 3, x 4] : Fin 6 → ℝ) 4,
          (![x 0, x 5, x 1, x 2, x 3, x 4] : Fin 6 → ℝ) 3, (![x 0, x 5, x 1, x 2, x 3, x 4] : Fin 6 → ℝ) 5] := by
      funext r; fin_cases r <;> rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, vec6_val_5, Matrix.head_cons, Matrix.tail_cons]
    rw [hu, (evalZonal_d4_invariance cfg hcfg l a.2 b.2 ![x 0, x 5, x 1, x 2, x 3, x 4]).2]
    have hM : sumFin B.dim (fun k => B.getEntry (zonalRowIndex cfg.d2 l 2 b) k * B.getEntry (zonalRowIndex cfg.d2 l 2 a) k) =
        sumFin B.dim (fun k => B.getEntry (zonalRowIndex cfg.d2 l 2 a) k * B.getEntry (zonalRowIndex cfg.d2 l 2 b) k) :=
      sumFin_congr fun k _ => Int.mul_comm _ _
    rw [hM]; ring

/-- **Full `S_4`-Invariance of `zonalBlockC4Mv` over `ℝ` (`MvPolynomial (Fin 6) ℝ`)!** -/
theorem zonalBlockC4Mv_s4_invariant (cfg : ZonalCfg) (hcfg : checkZonalCfgValid cfg = true)
    (delta : Int) (l : ℕ × ℕ) (B : ChunkedTriFactor) :
    ∀ p ∈ allS4VertPerms, ∀ x : Fin 6 → ℝ,
      MvPolynomial.eval (permVec6 p x) (zonalBlockC4Mv cfg delta l B) =
      MvPolynomial.eval x (zonalBlockC4Mv cfg delta l B) := by
  set F := zonalBlockC4BaseMv cfg delta l B
  have hd1 : ∀ y : Fin 6 → ℝ, MvPolynomial.eval ![y 0, y 3, y 4, y 1, y 2, y 5] F = MvPolynomial.eval y F :=
    fun y => (zonalBlockC4BaseMv_d4_inv cfg hcfg delta l B y).1
  have hd2 : ∀ y : Fin 6 → ℝ, MvPolynomial.eval ![y 5, y 1, y 3, y 2, y 4, y 0] F = MvPolynomial.eval y F :=
    fun y => (zonalBlockC4BaseMv_d4_inv cfg hcfg delta l B y).2
  have hd_rev_r : ∀ y : Fin 6 → ℝ, MvPolynomial.eval ![y 0, y 2, y 1, y 4, y 3, y 5] F = MvPolynomial.eval y F := fun y => by
    have h := hd1 ![y 5, y 1, y 3, y 2, y 4, y 0]
    have h' := hd2 ![y 5, y 2, y 4, y 1, y 3, y 0]
    have h_eq1 : ![y 0, y 2, y 1, y 4, y 3, y 5] = ![(![y 5, y 2, y 4, y 1, y 3, y 0] : Fin 6 → ℝ) 5,
        (![y 5, y 2, y 4, y 1, y 3, y 0] : Fin 6 → ℝ) 1, (![y 5, y 2, y 4, y 1, y 3, y 0] : Fin 6 → ℝ) 3,
        (![y 5, y 2, y 4, y 1, y 3, y 0] : Fin 6 → ℝ) 2, (![y 5, y 2, y 4, y 1, y 3, y 0] : Fin 6 → ℝ) 4,
        (![y 5, y 2, y 4, y 1, y 3, y 0] : Fin 6 → ℝ) 0] := by funext r; fin_cases r <;> rfl
    have h_eq2 : (![y 5, y 2, y 4, y 1, y 3, y 0] : Fin 6 → ℝ) =
        ![(![y 5, y 1, y 3, y 2, y 4, y 0] : Fin 6 → ℝ) 0, (![y 5, y 1, y 3, y 2, y 4, y 0] : Fin 6 → ℝ) 3,
          (![y 5, y 1, y 3, y 2, y 4, y 0] : Fin 6 → ℝ) 4, (![y 5, y 1, y 3, y 2, y 4, y 0] : Fin 6 → ℝ) 1,
          (![y 5, y 1, y 3, y 2, y 4, y 0] : Fin 6 → ℝ) 2, (![y 5, y 1, y 3, y 2, y 4, y 0] : Fin 6 → ℝ) 5] := by
      funext r; fin_cases r <;> rfl
    rw [h_eq1, h', h_eq2, h, hd2]
  have hd_d2d1 : ∀ y : Fin 6 → ℝ, MvPolynomial.eval ![y 5, y 2, y 4, y 1, y 3, y 0] F = MvPolynomial.eval y F := fun y => by
    have h := hd2 y
    have h' := hd1 ![y 5, y 1, y 3, y 2, y 4, y 0]
    have heq : ![y 5, y 2, y 4, y 1, y 3, y 0] =
        ![(![y 5, y 1, y 3, y 2, y 4, y 0] : Fin 6 → ℝ) 0, (![y 5, y 1, y 3, y 2, y 4, y 0] : Fin 6 → ℝ) 3,
          (![y 5, y 1, y 3, y 2, y 4, y 0] : Fin 6 → ℝ) 4, (![y 5, y 1, y 3, y 2, y 4, y 0] : Fin 6 → ℝ) 1,
          (![y 5, y 1, y 3, y 2, y 4, y 0] : Fin 6 → ℝ) 2, (![y 5, y 1, y 3, y 2, y 4, y 0] : Fin 6 → ℝ) 5] := by
      funext r; fin_cases r <;> rfl
    rw [heq, h', h]
  have hd_d1d2 : ∀ y : Fin 6 → ℝ, MvPolynomial.eval ![y 5, y 3, y 1, y 4, y 2, y 0] F = MvPolynomial.eval y F := fun y => by
    have h := hd1 y
    have h' := hd2 ![y 0, y 3, y 4, y 1, y 2, y 5]
    have heq : ![y 5, y 3, y 1, y 4, y 2, y 0] =
        ![(![y 0, y 3, y 4, y 1, y 2, y 5] : Fin 6 → ℝ) 5, (![y 0, y 3, y 4, y 1, y 2, y 5] : Fin 6 → ℝ) 1,
          (![y 0, y 3, y 4, y 1, y 2, y 5] : Fin 6 → ℝ) 3, (![y 0, y 3, y 4, y 1, y 2, y 5] : Fin 6 → ℝ) 2,
          (![y 0, y 3, y 4, y 1, y 2, y 5] : Fin 6 → ℝ) 4, (![y 0, y 3, y 4, y 1, y 2, y 5] : Fin 6 → ℝ) 0] := by
      funext r; fin_cases r <;> rfl
    rw [heq, h', h]
  have hd_d1d2d1 : ∀ y : Fin 6 → ℝ, MvPolynomial.eval ![y 5, y 4, y 2, y 3, y 1, y 0] F = MvPolynomial.eval y F := fun y => by
    have h := hd_d1d2 y
    have h' := hd1 ![y 5, y 3, y 1, y 4, y 2, y 0]
    have heq : ![y 5, y 4, y 2, y 3, y 1, y 0] =
        ![(![y 5, y 3, y 1, y 4, y 2, y 0] : Fin 6 → ℝ) 0, (![y 5, y 3, y 1, y 4, y 2, y 0] : Fin 6 → ℝ) 3,
          (![y 5, y 3, y 1, y 4, y 2, y 0] : Fin 6 → ℝ) 4, (![y 5, y 3, y 1, y 4, y 2, y 0] : Fin 6 → ℝ) 1,
          (![y 5, y 3, y 1, y 4, y 2, y 0] : Fin 6 → ℝ) 2, (![y 5, y 3, y 1, y 4, y 2, y 0] : Fin 6 → ℝ) 5] := by
      funext r; fin_cases r <;> rfl
    rw [heq, h', h]
  have hd_d1dr : ∀ y : Fin 6 → ℝ, MvPolynomial.eval ![y 0, y 4, y 3, y 2, y 1, y 5] F = MvPolynomial.eval y F := fun y => by
    have h := hd_rev_r y
    have h' := hd1 ![y 0, y 2, y 1, y 4, y 3, y 5]
    have heq : ![y 0, y 4, y 3, y 2, y 1, y 5] =
        ![(![y 0, y 2, y 1, y 4, y 3, y 5] : Fin 6 → ℝ) 0, (![y 0, y 2, y 1, y 4, y 3, y 5] : Fin 6 → ℝ) 3,
          (![y 0, y 2, y 1, y 4, y 3, y 5] : Fin 6 → ℝ) 4, (![y 0, y 2, y 1, y 4, y 3, y 5] : Fin 6 → ℝ) 1,
          (![y 0, y 2, y 1, y 4, y 3, y 5] : Fin 6 → ℝ) 2, (![y 0, y 2, y 1, y 4, y 3, y 5] : Fin 6 → ℝ) 5] := by
      funext r; fin_cases r <;> rfl
    rw [heq, h', h]
  apply s4_invariance_of_generators (fun x => MvPolynomial.eval x (zonalBlockC4Mv cfg delta l B))
  · -- Generator 1: vertS12 = (1, 0, 2, 3)
    intro x
    unfold zonalBlockC4Mv
    simp only [map_add, MvPolynomial.eval_rename]
    have ha : permVec6 vertS12 x = ![x 0, x 3, x 4, x 1, x 2, x 5] := by
      funext r; fin_cases r <;> rfl
    have hb : (permVec6 vertS12 x) ∘ edgePermOfVert vertP1324 =
        ![(x ∘ edgePermOfVert vertP1423) 5, (x ∘ edgePermOfVert vertP1423) 2,
          (x ∘ edgePermOfVert vertP1423) 4, (x ∘ edgePermOfVert vertP1423) 1,
          (x ∘ edgePermOfVert vertP1423) 3, (x ∘ edgePermOfVert vertP1423) 0] := by
      funext r; fin_cases r <;> rfl
    have hc : (permVec6 vertS12 x) ∘ edgePermOfVert vertP1423 =
        ![(x ∘ edgePermOfVert vertP1324) 5, (x ∘ edgePermOfVert vertP1324) 3,
          (x ∘ edgePermOfVert vertP1324) 1, (x ∘ edgePermOfVert vertP1324) 4,
          (x ∘ edgePermOfVert vertP1324) 2, (x ∘ edgePermOfVert vertP1324) 0] := by
      funext r; fin_cases r <;> rfl
    change MvPolynomial.eval (permVec6 vertS12 x) F +
        MvPolynomial.eval ((permVec6 vertS12 x) ∘ edgePermOfVert vertP1324) F +
        MvPolynomial.eval ((permVec6 vertS12 x) ∘ edgePermOfVert vertP1423) F =
      MvPolynomial.eval x F + MvPolynomial.eval (x ∘ edgePermOfVert vertP1324) F +
        MvPolynomial.eval (x ∘ edgePermOfVert vertP1423) F
    rw [hb, hc, ha, hd1, hd_d2d1, hd_d1d2]; ring
  · -- Generator 2: vertC1234 = (1, 2, 3, 0)
    intro x
    unfold zonalBlockC4Mv
    simp only [map_add, MvPolynomial.eval_rename]
    have ha : permVec6 vertC1234 x =
        ![(x ∘ edgePermOfVert vertP1423) 5, (x ∘ edgePermOfVert vertP1423) 4,
          (x ∘ edgePermOfVert vertP1423) 2, (x ∘ edgePermOfVert vertP1423) 3,
          (x ∘ edgePermOfVert vertP1423) 1, (x ∘ edgePermOfVert vertP1423) 0] := by
      funext r; fin_cases r <;> rfl
    have hb : (permVec6 vertC1234 x) ∘ edgePermOfVert vertP1324 =
        ![(x ∘ edgePermOfVert vertP1324) 5, (x ∘ edgePermOfVert vertP1324) 3,
          (x ∘ edgePermOfVert vertP1324) 1, (x ∘ edgePermOfVert vertP1324) 4,
          (x ∘ edgePermOfVert vertP1324) 2, (x ∘ edgePermOfVert vertP1324) 0] := by
      funext r; fin_cases r <;> rfl
    have hc : (permVec6 vertC1234 x) ∘ edgePermOfVert vertP1423 =
        ![x 0, x 4, x 3, x 2, x 1, x 5] := by
      funext r; fin_cases r <;> rfl
    change MvPolynomial.eval (permVec6 vertC1234 x) F +
        MvPolynomial.eval ((permVec6 vertC1234 x) ∘ edgePermOfVert vertP1324) F +
        MvPolynomial.eval ((permVec6 vertC1234 x) ∘ edgePermOfVert vertP1423) F =
      MvPolynomial.eval x F + MvPolynomial.eval (x ∘ edgePermOfVert vertP1324) F +
        MvPolynomial.eval (x ∘ edgePermOfVert vertP1423) F
    rw [hb, hc, ha, hd_d1d2d1, hd_d1d2, hd_d1dr]; ring

/-! ## 5. Unified Carry-Guarded `checkZonalBlock22Band` Soundness + `S`-Power Contraction -/

/-- Exact 2-variable `MvPolynomial (Fin 6) ℝ` embedded into variables `(va, vb)`. -/
noncomputable def poly2ToMv (va vb : Fin 6) (p : List (ℕ × ℕ × ℤ)) : MvPolynomial (Fin 6) ℝ :=
  match p with
  | [] => 0
  | (e0, e5, c) :: rest =>
    MvPolynomial.C (c : ℝ) * (MvPolynomial.X va) ^ e0 * (MvPolynomial.X vb) ^ e5 +
      poly2ToMv va vb rest

theorem eval_poly2ToMv (va vb : Fin 6) (p : List (ℕ × ℕ × ℤ)) (x : Fin 6 → ℝ) :
    MvPolynomial.eval x (poly2ToMv va vb p) = evalPoly2R (x va) (x vb) p := by
  induction p with
  | nil => simp [poly2ToMv, evalPoly2R]
  | cons hd tl ih => rcases hd with ⟨e0, e5, c⟩; simp [poly2ToMv, evalPoly2R, ih]

/-- Carry-guarded verifier for ONE `ev4` target polynomial `tgtPoly` against a list of
    `(f0, f1, f2, f3, c_int, A_poly)` separable terms in radix-21 `SignedBand` (width `W`). -/
def checkZonalEv4Band (W : Nat) (terms : List ((ℕ × ℕ × ℕ × ℕ) × Int × List (ℕ × ℕ × ℤ)))
    (tgtPoly : List (ℕ × ℕ × ℤ)) : Bool :=
  let termsOk := terms.all fun ((f0, f1, f2, f3), _, A) =>
    let l1A := A.foldl (fun a (_, _, v) => a + v.natAbs) 0
    let termBd := 2 * (4 ^ (f0 + f1 + f2 + f3) * l1A)
    checkZonalPFactorsBandSafe W f0 f1 f2 f3 A &&
      checkBandExactPacked W 441 termBd (applyZonalPFactorsBand W f0 f1 f2 f3 (packPoly2Radix21 W A))
  let tgtDegOk := tgtPoly.all fun (e0, e5, _) => decide (e0 ≤ 20) && decide (e5 ≤ 20)
  let accBound : Nat := terms.foldl (fun b ((f0, f1, f2, f3), c, A) =>
    let l1A : Nat := A.foldl (fun a (_, _, v) => a + v.natAbs) 0
    b + c.natAbs * (2 * (4 ^ (f0 + f1 + f2 + f3) * l1A))) 0
  let tgtBound : Nat := tgtPoly.foldl (fun b (_, _, v) => b + v.natAbs) 0
  let accBand := terms.foldl (fun acc ((f0, f1, f2, f3), c, A) =>
    SignedBand.addScaled acc c (applyZonalPFactorsBand W f0 f1 f2 f3 (packPoly2Radix21 W A))) (0, 0)
  let tgtBand := packPoly2Radix21 W tgtPoly
  termsOk && tgtDegOk && decide (accBound < 2 ^ W) && decide (tgtBound < 2 ^ W) &&
    SignedBand.sameValChecked W 441 accBound tgtBound accBand tgtBand

theorem checkZonalEv4Band_sound (W : Nat)
    (terms : List ((ℕ × ℕ × ℕ × ℕ) × Int × List (ℕ × ℕ × ℤ)))
    (tgtPoly : List (ℕ × ℕ × ℤ))
    (h : checkZonalEv4Band W terms tgtPoly = true) (u0 u1 : ℝ) :
    evalPoly2R u0 u1 tgtPoly =
      (terms.map fun ((f0, f1, f2, f3), c, A) =>
        (c : ℝ) * ((2 + 2 * u0) ^ f0 * (2 - 2 * u0) ^ f1 * (2 + 2 * u1) ^ f2 * (2 - 2 * u1) ^ f3 *
          evalPoly2R u0 u1 A)).sum := by
  unfold checkZonalEv4Band at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨htermsOk, htgtDegOk⟩, haccLt⟩, htgtLt⟩, hsame⟩
  have htermsAll := List.all_eq_true.mp htermsOk
  have htgtDegAll := List.all_eq_true.mp htgtDegOk
  have haccLt' : terms.foldl (fun b ((f0, f1, f2, f3), c, A) =>
      b + c.natAbs * (2 * (4 ^ (f0 + f1 + f2 + f3) * A.foldl (fun a (_, _, v) => a + v.natAbs) 0))) 0 < 2 ^ W :=
    of_decide_eq_true haccLt
  have htgtLt' : tgtPoly.foldl (fun b (_, _, v) => b + v.natAbs) 0 < 2 ^ W := of_decide_eq_true htgtLt
  have hlanes := SignedBand.sameValChecked_sound W 441 _ _ _ _ hsame
  have heval_eq : evalRadix21BandR W
      (terms.foldl (fun acc ((f0, f1, f2, f3), c, A) =>
        SignedBand.addScaled acc c (applyZonalPFactorsBand W f0 f1 f2 f3 (packPoly2Radix21 W A))) (0, 0)) u0 u1 =
      evalRadix21BandR W (packPoly2Radix21 W tgtPoly) u0 u1 := by
    unfold evalRadix21BandR
    refine Finset.sum_congr rfl fun e0 he0 => Finset.sum_congr rfl fun e5 he5 => ?_
    have hk : e0 + 21 * e5 < 441 := by
      have := Finset.mem_range.mp he0; have := Finset.mem_range.mp he5; omega
    rw [hlanes _ hk]
  have htgt_safe : checkZonalPFactorsBandSafe W 0 0 0 0 tgtPoly = true := by
    unfold checkZonalPFactorsBandSafe
    simp only [Bool.and_eq_true, List.all_eq_true, Nat.add_zero, pow_zero, Nat.one_mul, decide_eq_true_eq]
    exact ⟨fun t ht => by
      have h1 := Bool.and_eq_true _ _ |>.mp (htgtDegAll t ht)
      exact ⟨of_decide_eq_true h1.1, of_decide_eq_true h1.2⟩, htgtLt'⟩
  have htgt_ev : evalRadix21BandR W (packPoly2Radix21 W tgtPoly) u0 u1 = evalPoly2R u0 u1 tgtPoly := by
    have h0 := applyZonalPFactorsBand_sound W 0 0 0 0 tgtPoly htgt_safe u0 u1
    simpa [applyZonalPFactorsBand, applyZonalPFactorsBand.repPos, applyZonalPFactorsBand.repNeg] using h0
  have hfold_mono : ∀ (ts : List ((ℕ × ℕ × ℕ × ℕ) × Int × List (ℕ × ℕ × ℤ))) (a : Nat),
      a ≤ ts.foldl (fun acc ((f0, f1, f2, f3), c, A) =>
        acc + c.natAbs * (2 * (4 ^ (f0 + f1 + f2 + f3) * A.foldl (fun a (_, _, v) => a + v.natAbs) 0))) a := by
    intro ts; induction ts with
    | nil => intro a; exact le_refl a
    | cons _ tl ih => intro a; simp only [List.foldl_cons]; exact le_trans (Nat.le_add_right _ _) (ih _)
  have hfold_acc : ∀ (ts : List ((ℕ × ℕ × ℕ × ℕ) × Int × List (ℕ × ℕ × ℤ)))
      (fp fn : Nat → Nat) (b : Nat),
      (∀ t ∈ ts,
        let ((f0, f1, f2, f3), _, A) := t
        let termBd := 2 * (4 ^ (f0 + f1 + f2 + f3) * A.foldl (fun a (_, _, v) => a + v.natAbs) 0)
        checkZonalPFactorsBandSafe W f0 f1 f2 f3 A = true ∧
        checkBandExactPacked W 441 termBd (applyZonalPFactorsBand W f0 f1 f2 f3 (packPoly2Radix21 W A)) = true) →
      (∀ k < 441, fp k ≤ b ∧ fn k ≤ b) →
      ts.foldl (fun acc ((f0, f1, f2, f3), c, A) =>
        acc + c.natAbs * (2 * (4 ^ (f0 + f1 + f2 + f3) * A.foldl (fun a (_, _, v) => a + v.natAbs) 0))) b < 2 ^ W →
      ∃ fp' fn' : Nat → Nat,
        ts.foldl (fun acc ((f0, f1, f2, f3), c, A) =>
          SignedBand.addScaled acc c (applyZonalPFactorsBand W f0 f1 f2 f3 (packPoly2Radix21 W A)))
          (packLanes W 441 fp, packLanes W 441 fn) = (packLanes W 441 fp', packLanes W 441 fn') ∧
        evalRadix21BandR W (packLanes W 441 fp', packLanes W 441 fn') u0 u1 =
          evalRadix21BandR W (packLanes W 441 fp, packLanes W 441 fn) u0 u1 +
          (ts.map fun ((f0, f1, f2, f3), c, A) =>
            (c : ℝ) * ((2 + 2 * u0) ^ f0 * (2 - 2 * u0) ^ f1 * (2 + 2 * u1) ^ f2 * (2 - 2 * u1) ^ f3 *
              evalPoly2R u0 u1 A)).sum := by
    intro ts; induction ts with
    | nil => intro fp fn b _ _ _; exact ⟨fp, fn, rfl, by simp⟩
    | cons hd tl ih =>
      rcases hd with ⟨⟨f0, f1, f2, f3⟩, c, A⟩
      intro fp fn b hok hb hlt
      have hhd := hok ((f0, f1, f2, f3), c, A) (List.Mem.head tl)
      dsimp only at hhd
      have htl := fun t ht => hok t (List.Mem.tail _ ht)
      set B_term := applyZonalPFactorsBand W f0 f1 f2 f3 (packPoly2Radix21 W A)
      set termBd := 2 * (4 ^ (f0 + f1 + f2 + f3) * A.foldl (fun a (_, _, v) => a + v.natAbs) 0)
      rcases checkBandExactPacked_sound W 441 termBd B_term hhd.2 with ⟨hB_pack, hB_bd⟩
      have hlt_cur : b + c.natAbs * termBd < 2 ^ W :=
        Nat.lt_of_le_of_lt (hfold_mono tl (b + c.natAbs * termBd)) hlt
      have hb_lt : b < 2 ^ W := by omega
      rcases SignedBand.addScaled_pack W 441 c fp fn (getLane W B_term.1) (getLane W B_term.2) with
        ⟨fp1, fn1, hadd_eq, hdiff1, hbd1⟩
      have hbd1' : ∀ k < 441, fp1 k ≤ b + c.natAbs * termBd ∧ fn1 k ≤ b + c.natAbs * termBd := fun k hk => by
        have h1 := hb k hk; have h2 := hB_bd k hk; have h3 := hbd1 k
        have hm := Nat.mul_le_mul_left c.natAbs h2
        constructor <;> omega
      have hev1 : evalRadix21BandR W (packLanes W 441 fp1, packLanes W 441 fn1) u0 u1 =
          evalRadix21BandR W (packLanes W 441 fp, packLanes W 441 fn) u0 u1 +
          (c : ℝ) * evalRadix21BandR W B_term u0 u1 := by
        unfold evalRadix21BandR
        have hterm : ∀ e0 ∈ Finset.range 21, ∀ e5 ∈ Finset.range 21,
            ((SignedBand.lane W (packLanes W 441 fp1, packLanes W 441 fn1) (e0 + 21 * e5) : Int) : ℝ) * u0 ^ e0 * u1 ^ e5 =
            ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * e5) : Int) : ℝ) * u0 ^ e0 * u1 ^ e5 +
            (c : ℝ) * (((SignedBand.lane W B_term (e0 + 21 * e5) : Int) : ℝ) * u0 ^ e0 * u1 ^ e5) := by
          intro e0 he0 e5 he5
          have hk : e0 + 21 * e5 < 441 := by
            have := Finset.mem_range.mp he0; have := Finset.mem_range.mp he5; omega
          unfold SignedBand.lane
          rw [getLane_packLanes W 441 fp1 (fun i hi => by have := (hbd1' i hi).1; omega) _ hk,
              getLane_packLanes W 441 fn1 (fun i hi => by have := (hbd1' i hi).2; omega) _ hk,
              getLane_packLanes W 441 fp (fun i hi => by have := (hb i hi).1; omega) _ hk,
              getLane_packLanes W 441 fn (fun i hi => by have := (hb i hi).2; omega) _ hk]
          have hdR : ((fp1 (e0 + 21 * e5) : Int) - (fn1 (e0 + 21 * e5) : Int) : ℝ) =
              ((fp (e0 + 21 * e5) : Int) - (fn (e0 + 21 * e5) : Int) : ℝ) +
              (c : ℝ) * ((getLane W B_term.1 (e0 + 21 * e5) : Int) - (getLane W B_term.2 (e0 + 21 * e5) : Int) : ℝ) := by
            exact_mod_cast hdiff1 (e0 + 21 * e5)
          have hdR' : (fp1 (e0 + 21 * e5) : ℝ) - (fn1 (e0 + 21 * e5) : ℝ) =
              (fp (e0 + 21 * e5) : ℝ) - (fn (e0 + 21 * e5) : ℝ) +
              (c : ℝ) * ((getLane W B_term.1 (e0 + 21 * e5) : ℝ) - (getLane W B_term.2 (e0 + 21 * e5) : ℝ)) := by
            simpa [Int.cast_sub, Int.cast_natCast] using hdR
          push_cast; rw [hdR']; ring
        have hsp : (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
              ((SignedBand.lane W (packLanes W 441 fp1, packLanes W 441 fn1) (e0 + 21 * e5) : Int) : ℝ) * u0 ^ e0 * u1 ^ e5) =
            (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
              ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * e5) : Int) : ℝ) * u0 ^ e0 * u1 ^ e5) +
            (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
              (c : ℝ) * (((SignedBand.lane W B_term (e0 + 21 * e5) : Int) : ℝ) * u0 ^ e0 * u1 ^ e5)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e0 he0 => ?_
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun e5 he5 => hterm e0 he0 e5 he5
        rw [hsp]; congr 1
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e0 _ => ?_
        rw [Finset.mul_sum]
      rcases ih fp1 fn1 (b + c.natAbs * termBd) htl hbd1' hlt with ⟨fp', fn', hfl', hev'⟩
      refine ⟨fp', fn', ?_, ?_⟩
      · simp only [List.foldl_cons]
        change tl.foldl _ (SignedBand.addScaled (packLanes W 441 fp, packLanes W 441 fn) c B_term) = _
        rw [hB_pack, hadd_eq]; exact hfl'
      · rw [hev', hev1, applyZonalPFactorsBand_sound W f0 f1 f2 f3 A hhd.1 u0 u1]
        simp only [List.map_cons, List.sum_cons]; ring
  have hok_all : ∀ t ∈ terms,
      let ((f0, f1, f2, f3), _, A) := t
      let termBd := 2 * (4 ^ (f0 + f1 + f2 + f3) * A.foldl (fun a (_, _, v) => a + v.natAbs) 0)
      checkZonalPFactorsBandSafe W f0 f1 f2 f3 A = true ∧
      checkBandExactPacked W 441 termBd (applyZonalPFactorsBand W f0 f1 f2 f3 (packPoly2Radix21 W A)) = true := fun t ht => by
    have h1 := htermsAll t ht
    rcases t with ⟨⟨f0, f1, f2, f3⟩, c, A⟩
    exact Bool.and_eq_true _ _ |>.mp h1
  rcases hfold_acc terms (fun _ => 0) (fun _ => 0) 0 hok_all (fun _ _ => ⟨by omega, by omega⟩) haccLt' with
    ⟨fp', fn', hfl', hev'⟩
  have h0_eq : ((0 : Nat), (0 : Nat)) = (packLanes W 441 (fun _ => 0), packLanes W 441 (fun _ => 0)) := by
    simp [packLanes_zero]
  have h0_ev : evalRadix21BandR W (packLanes W 441 (fun _ => 0), packLanes W 441 (fun _ => 0)) u0 u1 = 0 := by
    unfold evalRadix21BandR; simp [packLanes_zero, SignedBand.lane, getLane]
  rw [← htgt_ev, ← heval_eq, h0_eq, hfl', hev', h0_ev, zero_add]

/-- Simple decidable no-duplicates checker for `List α`. -/
def isNoDupList {α : Type*} [BEq α] : List α → Bool
  | [] => true
  | a :: tl => !tl.contains a && isNoDupList tl

theorem isNoDupList_sound {α : Type*} [BEq α] [LawfulBEq α] (l : List α)
    (h : isNoDupList l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    unfold isNoDupList at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih h.2⟩
    have hc : tl.contains a = true := List.elem_iff.mpr hmem
    rw [hc] at h; cases h.1

/-- Group all raw terms of `zonalBlock22Terms` by `ev4` and verify EVERY `ev4` against `targets`! -/
def checkZonalBlock22Targets (W : Nat) (cfg : ZonalCfg) (delta : Int) (l : ℕ × ℕ)
    (M : ℕ → ℕ → ℤ)
    (targets : List ((ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℤ))) : Bool :=
  match zonalBlock22Terms cfg delta l M with
  | none => false
  | some rawTerms =>
    let tgtKeys := targets.map Prod.fst
    let allCovered := rawTerms.all fun (ev4, _, _, _) => tgtKeys.contains ev4
    let noDup := isNoDupList tgtKeys
    let allBandsOk := targets.all fun (ev4, tgtPoly) =>
      let matching := rawTerms.filterMap fun (e, fs, c, A) =>
        if e == ev4 then some (fs, c, A) else none
      checkZonalEv4Band W matching tgtPoly
    allCovered && noDup && allBandsOk

/-- **Unified Master Soundness Theorem for `checkZonalBlock22Targets` (BOTH `C3` Type-B AND `C4`!):** -/
theorem checkZonalBlock22Targets_sound (W : Nat) (cfg : ZonalCfg) (delta : Int) (l : ℕ × ℕ)
    (B : ChunkedTriFactor)
    (targets : List ((ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℤ)))
    (h : checkZonalBlock22Targets W cfg delta l
      (fun i j => sumFin B.dim (fun k => B.getEntry i k * B.getEntry j k)) targets = true)
    (u : Fin 6 → ℝ) :
    let s0 := u 2 + u 3 + u 4 + u 5
    let s1 := u 2 + u 3 - u 4 - u 5
    let s2 := u 2 - u 3 + u 4 - u 5
    let s3 := u 2 - u 3 - u 4 + u 5
    (targets.map fun ((e0, e1, e2, e3), tgtPoly) =>
      evalPoly2R (u 0) (u 1) tgtPoly * s0 ^ e0 * s1 ^ e1 * s2 ^ e2 * s3 ^ e3).sum =
    ((2 * delta : ℤ) : ℝ) *
      ((admTuples cfg.d2 l 2).map fun a =>
        ((admTuples cfg.d2 l 2).map fun b =>
          ((sumFin B.dim (fun k =>
              B.getEntry (zonalRowIndex cfg.d2 l 2 a) k *
              B.getEntry (zonalRowIndex cfg.d2 l 2 b) k) : ℤ) : ℝ) *
            (u 0) ^ a.1 * (u 1) ^ b.1 * evalZonal cfg l a.2 b.2 u).sum).sum := by
  let M : ℕ → ℕ → ℤ := fun i j => sumFin B.dim (fun k => B.getEntry i k * B.getEntry j k)
  let s0 := u 2 + u 3 + u 4 + u 5
  let s1 := u 2 + u 3 - u 4 - u 5
  let s2 := u 2 - u 3 + u 4 - u 5
  let s3 := u 2 - u 3 - u 4 + u 5
  unfold checkZonalBlock22Targets at h
  cases hraw : zonalBlock22Terms cfg delta l M with
  | none => rw [hraw] at h; cases h
  | some rawTerms =>
    rw [hraw] at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    rcases h with ⟨⟨hallCov, hnoDupB⟩, hallBands⟩
    have hnodup : (targets.map Prod.fst).Nodup := isNoDupList_sound _ hnoDupB
    have hL_term : ∀ tp ∈ targets,
        (let ((e0, e1, e2, e3), tgtPoly) := tp
         evalPoly2R (u 0) (u 1) tgtPoly * s0 ^ e0 * s1 ^ e1 * s2 ^ e2 * s3 ^ e3) =
        (rawTerms.map fun (e, (f0, f1, f2, f3), c, A) =>
          if e == tp.1 then
            (c : ℝ) * ((2 + 2 * u 0) ^ f0 * (2 - 2 * u 0) ^ f1 * (2 + 2 * u 1) ^ f2 * (2 - 2 * u 1) ^ f3 *
              evalPoly2R (u 0) (u 1) A) * s0 ^ tp.1.1 * s1 ^ tp.1.2.1 * s2 ^ tp.1.2.2.1 * s3 ^ tp.1.2.2.2
          else 0).sum := by
      intro tp htp
      rcases tp with ⟨⟨e0, e1, e2, e3⟩, tgtPoly⟩
      have hbk := checkZonalEv4Band_sound W _ tgtPoly (hallBands ((e0, e1, e2, e3), tgtPoly) htp) (u 0) (u 1)
      dsimp only
      rw [hbk]
      have hmul_r : ∀ (xs : List ℝ) (k : ℝ), xs.sum * k = (xs.map fun v => v * k).sum := fun xs k => by
        induction xs with | nil => simp | cons x t ih => simp [add_mul, ih]
      have hmul4 : ∀ (xs : List ℝ), xs.sum * s0 ^ e0 * s1 ^ e1 * s2 ^ e2 * s3 ^ e3 =
          (xs.map fun v => v * s0 ^ e0 * s1 ^ e1 * s2 ^ e2 * s3 ^ e3).sum := fun xs => by
        rw [hmul_r, hmul_r, hmul_r, hmul_r]; simp only [List.map_map]; congr 1
      rw [hmul4, List.map_map]
      have hflt : ∀ (rs : List ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × Int × List (ℕ × ℕ × ℤ))),
          ((rs.filterMap fun (e, fs, c, A) => if e == (e0, e1, e2, e3) then some (fs, c, A) else none).map
            ((fun v => v * s0 ^ e0 * s1 ^ e1 * s2 ^ e2 * s3 ^ e3) ∘
              fun ((f0, f1, f2, f3), c, A) =>
                (c : ℝ) * ((2 + 2 * u 0) ^ f0 * (2 - 2 * u 0) ^ f1 * (2 + 2 * u 1) ^ f2 * (2 - 2 * u 1) ^ f3 *
                  evalPoly2R (u 0) (u 1) A))).sum =
          (rs.map fun (e, (f0, f1, f2, f3), c, A) =>
            if e == (e0, e1, e2, e3) then
              (c : ℝ) * ((2 + 2 * u 0) ^ f0 * (2 - 2 * u 0) ^ f1 * (2 + 2 * u 1) ^ f2 * (2 - 2 * u 1) ^ f3 *
                evalPoly2R (u 0) (u 1) A) * s0 ^ e0 * s1 ^ e1 * s2 ^ e2 * s3 ^ e3
            else 0).sum := by
        intro rs; induction rs with
        | nil => simp
        | cons hd tl ih =>
          rcases hd with ⟨e, ⟨f0, f1, f2, f3⟩, c, A⟩
          simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
          by_cases hc : (e == (e0, e1, e2, e3)) = true
          · simp only [hc, ite_true, List.map_cons, List.sum_cons, Function.comp_apply, ih]
          · have hcf := Bool.eq_false_iff.mpr hc
            simp only [hcf, Bool.false_eq_true, ite_false, zero_add, ih]
      exact hflt rawTerms
    have hL_sum : (targets.map fun ((e0, e1, e2, e3), tgtPoly) =>
        evalPoly2R (u 0) (u 1) tgtPoly * s0 ^ e0 * s1 ^ e1 * s2 ^ e2 * s3 ^ e3).sum =
      (rawTerms.map fun ((e0, e1, e2, e3), (f0, f1, f2, f3), c, A) =>
        (c : ℝ) * ((2 + 2 * u 0) ^ f0 * (2 - 2 * u 0) ^ f1 * (2 + 2 * u 1) ^ f2 * (2 - 2 * u 1) ^ f3 *
          evalPoly2R (u 0) (u 1) A) * s0 ^ e0 * s1 ^ e1 * s2 ^ e2 * s3 ^ e3).sum := by
      rw [List.map_congr_left hL_term]
      have hswap : ∀ (la : List ((ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℤ)))
          (lb : List ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × Int × List (ℕ × ℕ × ℤ)))
          (f : ((ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℤ)) → ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × Int × List (ℕ × ℕ × ℤ)) → ℝ),
          (la.map fun a => (lb.map fun b => f a b).sum).sum =
          (lb.map fun b => (la.map fun a => f a b).sum).sum := fun la lb f => by
        induction la with | nil => simp | cons hd tl ih => simp [ih]
      rw [hswap]
      congr 1; refine List.map_congr_left fun r hr => ?_
      rcases r with ⟨ev, ⟨f0, f1, f2, f3⟩, c, A⟩
      have hmem : ev ∈ targets.map Prod.fst := List.elem_iff.mp (hallCov (ev, (f0, f1, f2, f3), c, A) hr)
      have hpick : ∀ (ks : List (ℕ × ℕ × ℕ × ℕ)) (val : ℝ),
          ks.Nodup → ev ∈ ks → (ks.map fun k => if ev == k then val else 0).sum = val := by
        intro ks val; induction ks with
        | nil => intro _ hm; simp at hm
        | cons k tl ih =>
          intro hnd hm
          rcases List.nodup_cons.mp hnd with ⟨hnot, htl⟩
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
      have hrewrite : (targets.map fun tp =>
          if ev == tp.1 then
            (c : ℝ) * ((2 + 2 * u 0) ^ f0 * (2 - 2 * u 0) ^ f1 * (2 + 2 * u 1) ^ f2 * (2 - 2 * u 1) ^ f3 *
              evalPoly2R (u 0) (u 1) A) * s0 ^ tp.1.1 * s1 ^ tp.1.2.1 * s2 ^ tp.1.2.2.1 * s3 ^ tp.1.2.2.2
          else 0) =
          ((targets.map Prod.fst).map fun k =>
            if ev == k then
              (c : ℝ) * ((2 + 2 * u 0) ^ f0 * (2 - 2 * u 0) ^ f1 * (2 + 2 * u 1) ^ f2 * (2 - 2 * u 1) ^ f3 *
                evalPoly2R (u 0) (u 1) A) * s0 ^ ev.1 * s1 ^ ev.2.1 * s2 ^ ev.2.2.1 * s3 ^ ev.2.2.2
            else 0) := by
        rw [List.map_map]; refine List.map_congr_left fun tp _ => ?_
        by_cases he : (ev == tp.1) = true
        · have heq := beq_iff_eq.mp he; simp only [heq, Function.comp_apply]
        · have hcf := Bool.eq_false_iff.mpr he; simp only [hcf, Bool.false_eq_true, ite_false, Function.comp_apply]
      rw [hrewrite, hpick (targets.map Prod.fst) _ hnodup hmem]
    dsimp only; rw [hL_sum]
    set evalT : ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × Int × List (ℕ × ℕ × ℤ)) → ℝ :=
      fun ((e0, e1, e2, e3), (f0, f1, f2, f3), c, A) =>
        (c : ℝ) * ((2 + 2 * u 0) ^ f0 * (2 - 2 * u 0) ^ f1 * (2 + 2 * u 1) ^ f2 * (2 - 2 * u 1) ^ f3 *
          evalPoly2R (u 0) (u 1) A) * s0 ^ e0 * s1 ^ e1 * s2 ^ e2 * s3 ^ e3
    have hnone_t : ∀ (k1 k2 : ℕ) (ts : List ZonalTerm),
        ts.foldl (zonal22TermStep cfg delta l M k1 k2) none = none := fun k1 k2 ts => by
      induction ts with | nil => rfl | cons _ _ ih' => exact ih'
    have hts : ∀ (k1 k2 : ℕ) (ts : List ZonalTerm) (acc out : List _),
        ts.foldl (zonal22TermStep cfg delta l M k1 k2) (some acc) = some out →
        (out.map evalT).sum = (acc.map evalT).sum +
          ((2 * delta : ℤ) : ℝ) * evalPoly2R (u 0) (u 1) (buildZonalAPolyM cfg.d2 l M k1 k2) *
          (ts.map fun t =>
            let (a', b', u0', u1', s0', s1', s2', s3') :=
              if k2 ≤ k1 then (k1, k2, u 0, u 1, s0, s1, s2, s3)
              else (k2, k1, u 1, u 0, s0, s2, s1, s3)
            let e0 := t.e.getD 0 0; let e1 := t.e.getD 1 0; let e2 := t.e.getD 2 0; let e3 := t.e.getD 3 0
            let f0 := (l.1 - a' - (e0 + e2)) / 2; let f1 := (l.2 + a' - (e1 + e3)) / 2
            let f2 := (l.1 - b' - (e0 + e1)) / 2; let f3 := (l.2 + b' - (e2 + e3)) / 2
            ((t.num : ℝ) / (t.den : ℝ)) *
              (∏ r : Fin 4, (![s0', s1', s2', s3'] : Fin 4 → ℝ) r ^ (t.e.getD r.val 0)) *
              ((2 * (1 + u0')) ^ f0 * (2 * (1 - u0')) ^ f1 * (2 * (1 + u1')) ^ f2 * (2 * (1 - u1')) ^ f3)).sum := by
      intro k1 k2 ts; induction ts with
      | nil => intro acc out hf; simp at hf; subst hf; simp
      | cons t rest ih =>
        intro acc out hf
        simp only [List.foldl_cons] at hf
        conv_lhs at hf => arg 2; unfold zonal22TermStep
        cases hc : scaleZonalCoeffExact (2 * delta) t with
        | none =>
          rw [hc] at hf; dsimp only at hf; rw [hnone_t] at hf; cases hf
        | some c =>
          rw [hc] at hf; dsimp only at hf
          have hrec := ih _ out hf
          have hcR := scaleZonalCoeffExact_sound (2 * delta) t c hc
          rw [hrec]; simp only [List.map_cons, List.sum_cons, mul_add]
          have h2 : (2 : ℝ) * (1 - u 0) = 2 - 2 * u 0 := by ring
          have h4 : (2 : ℝ) * (1 - u 1) = 2 - 2 * u 1 := by ring
          by_cases hle : k2 ≤ k1
          · simp only [hle, decide_true, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, evalT,
              Fin.prod_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
              Matrix.head_cons, Matrix.tail_cons, hcR, h2, h4]
            push_cast; ring
          · simp only [hle, decide_false, Bool.not_false, ite_true, ite_false, evalT,
              Fin.prod_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
              Matrix.head_cons, Matrix.tail_cons, hcR, h2, h4]
            push_cast; ring
    have hk2_fold : ∀ (k1 : ℕ) (ws2 : List ℕ) (acc out : List _),
        ws2.foldl (fun a2 k2 =>
          let (a, b) := if k2 ≤ k1 then (k1, k2) else (k2, k1)
          (zonalFile cfg.table l a b).foldl (zonal22TermStep cfg delta l M k1 k2) a2) (some acc) = some out →
        (out.map evalT).sum = (acc.map evalT).sum +
          ((2 * delta : ℤ) : ℝ) * (ws2.map fun k2 =>
            evalPoly2R (u 0) (u 1) (buildZonalAPolyM cfg.d2 l M k1 k2) * evalZonal cfg l k1 k2 u).sum := by
      intro k1 ws2; induction ws2 with
      | nil => intro acc out hf; simp at hf; subst hf; simp
      | cons k2 rest ih =>
        intro acc out hf
        simp only [List.foldl_cons] at hf
        cases hm : (zonalFile cfg.table l (if k2 ≤ k1 then k1 else k2) (if k2 ≤ k1 then k2 else k1)).foldl
            (zonal22TermStep cfg delta l M k1 k2) (some acc) with
        | none =>
          have hm' : (zonalFile cfg.table l (if k2 ≤ k1 then (k1, k2) else (k2, k1)).1
              (if k2 ≤ k1 then (k1, k2) else (k2, k1)).2).foldl
              (zonal22TermStep cfg delta l M k1 k2) (some acc) = none := by
            by_cases hle : k2 ≤ k1 <;> simp only [hle, ite_true, ite_false] at hm ⊢ <;> exact hm
          rw [hm'] at hf
          have hnn : ∀ xs : List ℕ, xs.foldl (fun a2 k2' =>
              let (a, b) := if k2' ≤ k1 then (k1, k2') else (k2', k1)
              (zonalFile cfg.table l a b).foldl (zonal22TermStep cfg delta l M k1 k2') a2) none = none := fun xs => by
            induction xs with | nil => rfl | cons y ys ihy =>
              simp only [List.foldl_cons]; rw [hnone_t k1 y, ihy]
          rw [hnn] at hf; cases hf
        | some mid =>
          have hm' : (zonalFile cfg.table l (if k2 ≤ k1 then (k1, k2) else (k2, k1)).1
              (if k2 ≤ k1 then (k1, k2) else (k2, k1)).2).foldl
              (zonal22TermStep cfg delta l M k1 k2) (some acc) = some mid := by
            by_cases hle : k2 ≤ k1 <;> simp only [hle, ite_true, ite_false] at hm ⊢ <;> exact hm
          rw [hm'] at hf
          have h1 := hts k1 k2 (zonalFile cfg.table l (if k2 ≤ k1 then k1 else k2) (if k2 ≤ k1 then k2 else k1)) acc mid hm
          have h2 := ih mid out hf
          have hez : ((zonalFile cfg.table l (if k2 ≤ k1 then k1 else k2) (if k2 ≤ k1 then k2 else k1)).map fun t =>
              let (a', b', u0', u1', s0', s1', s2', s3') :=
                if k2 ≤ k1 then (k1, k2, u 0, u 1, s0, s1, s2, s3)
                else (k2, k1, u 1, u 0, s0, s2, s1, s3)
              let e0 := t.e.getD 0 0; let e1 := t.e.getD 1 0; let e2 := t.e.getD 2 0; let e3 := t.e.getD 3 0
              let f0 := (l.1 - a' - (e0 + e2)) / 2; let f1 := (l.2 + a' - (e1 + e3)) / 2
              let f2 := (l.1 - b' - (e0 + e1)) / 2; let f3 := (l.2 + b' - (e2 + e3)) / 2
              ((t.num : ℝ) / (t.den : ℝ)) *
                (∏ r : Fin 4, (![s0', s1', s2', s3'] : Fin 4 → ℝ) r ^ (t.e.getD r.val 0)) *
                ((2 * (1 + u0')) ^ f0 * (2 * (1 - u0')) ^ f1 * (2 * (1 + u1')) ^ f2 * (2 * (1 - u1')) ^ f3)).sum =
              evalZonal cfg l k1 k2 u := by
            unfold evalZonal
            by_cases hle : k2 ≤ k1 <;> simp only [hle, ite_true, ite_false] <;> rfl
          rw [h2, h1, hez]; simp only [List.map_cons, List.sum_cons, mul_add]; ring
    have hk1_fold : ∀ (ws1 : List ℕ) (acc out : List _),
        ws1.foldl (fun a1 k1 =>
          (weven l).foldl (fun a2 k2 =>
            let (a, b) := if k2 ≤ k1 then (k1, k2) else (k2, k1)
            (zonalFile cfg.table l a b).foldl (zonal22TermStep cfg delta l M k1 k2) a2) a1) (some acc) = some out →
        (out.map evalT).sum = (acc.map evalT).sum +
          ((2 * delta : ℤ) : ℝ) * (ws1.map fun k1 => ((weven l).map fun k2 =>
            evalPoly2R (u 0) (u 1) (buildZonalAPolyM cfg.d2 l M k1 k2) * evalZonal cfg l k1 k2 u).sum).sum := by
      intro ws1; induction ws1 with
      | nil => intro acc out hf; simp at hf; subst hf; simp
      | cons k1 rest ih =>
        intro acc out hf
        simp only [List.foldl_cons] at hf
        cases hm : (weven l).foldl (fun a2 k2 =>
          let (a, b) := if k2 ≤ k1 then (k1, k2) else (k2, k1)
          (zonalFile cfg.table l a b).foldl (zonal22TermStep cfg delta l M k1 k2) a2) (some acc) with
        | none =>
          rw [hm] at hf
          have hnn2 : ∀ k1' (xs : List ℕ), xs.foldl (fun a2 k2 =>
              let (a, b) := if k2 ≤ k1' then (k1', k2) else (k2, k1')
              (zonalFile cfg.table l a b).foldl (zonal22TermStep cfg delta l M k1' k2) a2) none = none := fun k1' xs => by
            induction xs with | nil => rfl | cons y ys ihy =>
              simp only [List.foldl_cons]; rw [hnone_t k1' y, ihy]
          have hnn1 : ∀ xs : List ℕ, xs.foldl (fun a1 k1' =>
              (weven l).foldl (fun a2 k2 =>
                let (a, b) := if k2 ≤ k1' then (k1', k2) else (k2, k1')
                (zonalFile cfg.table l a b).foldl (zonal22TermStep cfg delta l M k1' k2) a2) a1) none = none := fun xs => by
            induction xs with | nil => rfl | cons y ys ihy =>
              simp only [List.foldl_cons]; rw [hnn2 y, ihy]
          rw [hnn1] at hf; cases hf
        | some mid =>
          rw [hm] at hf
          have h1 := hk2_fold k1 (weven l) acc mid hm
          have h2 := ih mid out hf
          rw [h2, h1]; simp only [List.map_cons, List.sum_cons, mul_add]; ring
    unfold zonalBlock22Terms at hraw
    have hmain := hk1_fold (weven l) [] rawTerms hraw
    simp only [List.map_nil, List.sum_nil, zero_add] at hmain
    rw [hmain]; congr 1
    unfold admTuples; simp only [beq_self_eq_true, ite_true]
    have hsum_fm : ∀ (la : List ℕ) (f : ℕ → List (ℕ × ℕ)) (g : ℕ × ℕ → ℝ),
        ((la.flatMap f).map g).sum = (la.map fun a => ((f a).map g).sum).sum := fun la f g => by
      induction la with | nil => simp | cons hd tl ih => simp [List.flatMap_cons, ih]
    have hswap : ∀ (la lb : List ℕ) (f : ℕ → ℕ → ℝ),
        (la.map fun a => (lb.map fun b => f a b).sum).sum =
        (lb.map fun b => (la.map fun a => f a b).sum).sum := fun la lb f => by
      induction la with | nil => simp | cons hd tl ih => simp [ih]
    have hmul_r : ∀ (la : List ℕ) (f : ℕ → ℝ) (c : ℝ),
        (la.map f).sum * c = (la.map fun a => f a * c).sum := fun la f c => by
      induction la with | nil => simp | cons hd tl ih => simp [add_mul, ih]
    simp_rw [hsum_fm, List.map_map, Function.comp_def, evalPoly2R_buildZonalAPolyM, hmul_r]
    have hstep1 : ((weven l).map fun k1 =>
        ((weven l).map fun k2 =>
          ((List.range (dTensor cfg.d2 l + 1)).map fun j1 =>
            ((List.range (dTensor cfg.d2 l + 1)).map fun j2 =>
              ((M (zonalRowIndex cfg.d2 l 2 (j1, k1)) (zonalRowIndex cfg.d2 l 2 (j2, k2)) : ℤ) : ℝ) *
                u 0 ^ j1 * u 1 ^ j2 * evalZonal cfg l k1 k2 u).sum).sum).sum).sum =
        ((weven l).map fun k1 =>
          ((List.range (dTensor cfg.d2 l + 1)).map fun j1 =>
            ((weven l).map fun k2 =>
              ((List.range (dTensor cfg.d2 l + 1)).map fun j2 =>
                ((M (zonalRowIndex cfg.d2 l 2 (j1, k1)) (zonalRowIndex cfg.d2 l 2 (j2, k2)) : ℤ) : ℝ) *
                  u 0 ^ j1 * u 1 ^ j2 * evalZonal cfg l k1 k2 u).sum).sum).sum).sum := by
      congr 1; refine List.map_congr_left fun k1 _ => hswap (weven l) (List.range (dTensor cfg.d2 l + 1)) _
    rw [hstep1, hswap (weven l) (List.range (dTensor cfg.d2 l + 1))]
    congr 1; refine List.map_congr_left fun j1 _ => ?_
    congr 1; refine List.map_congr_left fun k1 _ => ?_
    rw [hswap (weven l) (List.range (dTensor cfg.d2 l + 1))]

/-! ## 6. Exact `C4` Separable `S`-Power Base & 3-Partition Canonical Contraction -/

/-- Exact symbolic `S_0^e0 S_1^e1 S_2^e2 S_3^e3` in `MvPolynomial (Fin 6) ℝ` for `C4` (`x1,x2,x3,x4`). -/
noncomputable def zonalS4PowMv (ev4 : ℕ × ℕ × ℕ × ℕ) : MvPolynomial (Fin 6) ℝ :=
  (MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.X 3 + MvPolynomial.X 4) ^ ev4.1 *
  (MvPolynomial.X 1 + MvPolynomial.X 2 - MvPolynomial.X 3 - MvPolynomial.X 4) ^ ev4.2.1 *
  (MvPolynomial.X 1 - MvPolynomial.X 2 + MvPolynomial.X 3 - MvPolynomial.X 4) ^ ev4.2.2.1 *
  (MvPolynomial.X 1 - MvPolynomial.X 2 - MvPolynomial.X 3 + MvPolynomial.X 4) ^ ev4.2.2.2

theorem zonalBlockC4BaseMv_eq_separable (W : Nat) (cfg : ZonalCfg) (delta : Int) (l : ℕ × ℕ)
    (B : ChunkedTriFactor) (targets : List ((ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℤ)))
    (h : checkZonalBlock22Targets W cfg delta l
      (fun i j => sumFin B.dim (fun k => B.getEntry i k * B.getEntry j k)) targets = true) :
    zonalBlockC4BaseMv cfg delta l B =
      (targets.map fun (ev4, tgtPoly) => poly2ToMv 0 5 tgtPoly * zonalS4PowMv ev4).sum := by
  apply MvPolynomial.funext; intro x
  rw [map_list_sum, List.map_map]
  have hL : MvPolynomial.eval x (zonalBlockC4BaseMv cfg delta l B) =
      ((2 * delta : ℤ) : ℝ) *
        ((admTuples cfg.d2 l 2).map fun a =>
          ((admTuples cfg.d2 l 2).map fun b =>
            ((sumFin B.dim (fun k =>
                B.getEntry (zonalRowIndex cfg.d2 l 2 a) k *
                B.getEntry (zonalRowIndex cfg.d2 l 2 b) k) : ℤ) : ℝ) *
              (x 0) ^ a.1 * (x 5) ^ b.1 *
              evalZonal cfg l a.2 b.2 ![x 0, x 5, x 1, x 2, x 3, x 4]).sum).sum := by
    unfold zonalBlockC4BaseMv
    simp only [map_mul, MvPolynomial.eval_C, map_list_sum, List.map_map]
    congr 1; congr 1; refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp_apply, map_list_sum, List.map_map]
    congr 1; refine List.map_congr_left fun b _ => ?_
    simp only [Function.comp_apply, map_mul, map_pow, MvPolynomial.eval_C, eval_evalZonalMv]
    have hu : (fun r : Fin 6 => MvPolynomial.eval x
        (![MvPolynomial.X 0, MvPolynomial.X 5, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4] r)) =
        ![x 0, x 5, x 1, x 2, x 3, x 4] := by funext r; fin_cases r <;> simp
    rw [hu]; simp
  have hck := checkZonalBlock22Targets_sound W cfg delta l B targets h ![x 0, x 5, x 1, x 2, x 3, x 4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hck
  rw [hL, ← hck]
  congr 1; refine List.map_congr_left fun tp _ => ?_
  rcases tp with ⟨⟨e0, e1, e2, e3⟩, tgtPoly⟩
  simp only [Function.comp_apply, map_mul, eval_poly2ToMv, zonalS4PowMv, map_pow, map_add, map_sub,
    MvPolynomial.eval_X, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    vec6_val_5, Matrix.head_cons, Matrix.tail_cons]
  ring

end ProofrunSdpV2
end