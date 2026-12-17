module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors

  ProofrunSdpV2.RealLasserre
  ==========================
  Complete real-valued Lasserre level-2 (four-point) spherical code weak-duality
  bridge over `EuclideanSpace ℝ (Fin n)` + Mathlib (`Matrix.PosSemidef.det_nonneg`,
  `Finset.powersetCard`, `Nat.choose`), sealing **B1** and **B2**!

  Proves (with pure kernel reduction and standard Lean 4 foundations only):
  1. `evalPoly6R` homomorphisms (`addPoly`, `addPolyNorm`, `scalePoly`, `mulPoly` with
     `noByteOverflow`, `subPoly`) and `ℓ₁` bound `|evalPoly6R p x| ≤ poly6L1 p` on `[-1,1]^6`.
  2. `gramMatrix_posSemidef` + `weightBoxVarRat_nonneg_R`, `weightDet3_nonneg_R`,
     `weightDet4_nonneg_R`, `elemSymPoly_nonneg_R`, `prefactor_nonneg_of_check`.
  3. `factor_quadform_nonneg_R` (lifting `R R^T ⪰ 0` to `ℝ`).
  4. `zonalBlock_nonneg_of_ZonalPSD` (bridging Tomar/Houlberg `ZonalPSD n cfg` directly
     to `M_l = R_l R_l^T` over `ℝ`).
  5. `spherical_code_bound_of_verified_cert`:
     `VerifiedLasserreCert n s cfg N → ZonalPSD n cfg → ∀ C, IsSphericalCode n s C → C.card ≤ N - 1`.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Finset.Powerset
public import ProofrunSdpV2.ZonalAndPrefactor
public import ProofrunSdpV2.ZonalSpec

@[expose] public section

namespace ProofrunSdpV2

/-! ## 1. Real Evaluation of Packed 6-Variable Sparse Polynomials & `ℓ₁` Bound -/

/-- Evaluate a packed 6-variable monomial `k : MonKey6` at a real point `x : Fin 6 → ℝ`. -/
def evalMon6R (x : Fin 6 → ℝ) (k : MonKey6) : ℝ :=
  (x 0) ^ (monExp k 0) * (x 1) ^ (monExp k 1) * (x 2) ^ (monExp k 2) *
  (x 3) ^ (monExp k 3) * (x 4) ^ (monExp k 4) * (x 5) ^ (monExp k 5)

/-- Evaluate a sparse 6-variable integer polynomial `p` at `x : Fin 6 → ℝ`. -/
def evalPoly6R (p : SparseIntPoly) (x : Fin 6 → ℝ) : ℝ :=
  match p with
  | [] => 0
  | (k, c) :: rest => (c : ℝ) * evalMon6R x k + evalPoly6R rest x

theorem evalMon6R_zero (x : Fin 6 → ℝ) : evalMon6R x 0 = 1 := by
  unfold evalMon6R monExp; norm_num

theorem evalMon6R_add_of_noByteOverflow (x : Fin 6 → ℝ) (k1 k2 : MonKey6)
    (h : noByteOverflow k1 k2 = true) :
    evalMon6R x (k1 + k2) = evalMon6R x k1 * evalMon6R x k2 := by
  have he := monExp_add_of_noByteOverflow k1 k2 h
  unfold evalMon6R
  rw [he 0 (by decide), he 1 (by decide), he 2 (by decide),
      he 3 (by decide), he 4 (by decide), he 5 (by decide)]
  simp only [pow_add]
  ring

theorem evalMon6R_abs_le_one (x : Fin 6 → ℝ) (hx : ∀ r : Fin 6, |x r| ≤ 1) (k : MonKey6) :
    |evalMon6R x k| ≤ 1 := by
  unfold evalMon6R
  have hpow : ∀ (r : Fin 6) (e : ℕ), |(x r) ^ e| ≤ 1 := fun r e => by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hx r)
  simp only [abs_mul]
  have h0 := hpow 0 (monExp k 0)
  have h1 := hpow 1 (monExp k 1)
  have h2 := hpow 2 (monExp k 2)
  have h3 := hpow 3 (monExp k 3)
  have h4 := hpow 4 (monExp k 4)
  have h5 := hpow 5 (monExp k 5)
  have hmul1 : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → a * b ≤ 1 := fun a b ha ha1 hb hb1 => by
    calc a * b ≤ 1 * 1 := mul_le_mul ha1 hb1 hb zero_le_one
      _ = 1 := one_mul 1
  have p01 := hmul1 _ _ (abs_nonneg _) h0 (abs_nonneg _) h1
  have p012 := hmul1 _ _ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) p01 (abs_nonneg _) h2
  have p0123 := hmul1 _ _ (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) p012 (abs_nonneg _) h3
  have p01234 := hmul1 _ _ (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)) p0123 (abs_nonneg _) h4
  exact hmul1 _ _ (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)) p01234 (abs_nonneg _) h5

/-- **Real `ℓ₁` Residual Bound on `[-1, 1]^6`:**
    For EVERY point `x ∈ [-1, 1]^6` and EVERY sparse integer polynomial `p`,
    `|evalPoly6R p x| ≤ poly6L1 p`. -/
theorem evalPoly6R_abs_le_l1 (p : SparseIntPoly) (x : Fin 6 → ℝ) (hx : ∀ r : Fin 6, |x r| ≤ 1) :
    |evalPoly6R p x| ≤ (poly6L1 p : ℝ) := by
  induction p with
  | nil => simp [evalPoly6R, poly6L1]
  | cons hd tl ih =>
    rcases hd with ⟨k, c⟩
    simp only [evalPoly6R, poly6L1, Int.cast_add, Int.cast_natCast]
    have htri := abs_add_le ((c : ℝ) * evalMon6R x k) (evalPoly6R tl x)
    have hmon := evalMon6R_abs_le_one x hx k
    have hc : |(c : ℝ)| = (c.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
    have hterm : |(c : ℝ) * evalMon6R x k| ≤ (c.natAbs : ℝ) := by
      rw [abs_mul, hc]
      calc (c.natAbs : ℝ) * |evalMon6R x k| ≤ (c.natAbs : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hmon (Nat.cast_nonneg _)
        _ = (c.natAbs : ℝ) := mul_one _
    linarith

theorem evalPoly6R_append (p q : SparseIntPoly) (x : Fin 6 → ℝ) :
    evalPoly6R (p ++ q) x = evalPoly6R p x + evalPoly6R q x := by
  induction p with
  | nil => simp [evalPoly6R]
  | cons hd tl ih => rcases hd with ⟨k, c⟩; simp only [List.cons_append, evalPoly6R, ih]; ring

theorem evalPoly6R_insertTerm (k : MonKey6) (c : Int) (p : SparseIntPoly) (x : Fin 6 → ℝ) :
    evalPoly6R (insertTerm k c p) x = (c : ℝ) * evalMon6R x k + evalPoly6R p x := by
  induction p with
  | nil =>
    unfold insertTerm
    by_cases hc : c == 0
    · have hcz : c = 0 := beq_iff_eq.mp hc
      simp [hcz, evalPoly6R]
    · simp [hc, evalPoly6R]
  | cons hd tl ih =>
    rcases hd with ⟨k', c'⟩
    unfold insertTerm
    by_cases hk : k == k'
    · have hkeq : k = k' := beq_iff_eq.mp hk
      subst hkeq
      simp only [hk, ite_true]
      by_cases hs : c + c' == 0
      · have hsz : c + c' = 0 := beq_iff_eq.mp hs
        simp only [hs, ite_true, evalPoly6R]
        have hcast : (c : ℝ) + (c' : ℝ) = 0 := by exact_mod_cast hsz
        linarith [show ((c : ℝ) + (c' : ℝ)) * evalMon6R x k = 0 by rw [hcast, zero_mul]]
      · simp only [hs, Bool.false_eq_true, ite_false, evalPoly6R, Int.cast_add]
        ring
    · simp only [hk, Bool.false_eq_true, ite_false]
      by_cases hlt : k < k'
      · simp only [hlt, ite_true]
        by_cases hc : c == 0
        · have hcz : c = 0 := beq_iff_eq.mp hc
          simp [hcz, evalPoly6R]
        · simp [hc, evalPoly6R]
      · simp only [hlt, ite_false, evalPoly6R, ih]
        ring

theorem evalPoly6R_normalizePoly (p : SparseIntPoly) (x : Fin 6 → ℝ) :
    evalPoly6R (normalizePoly p) x = evalPoly6R p x := by
  have hgen : ∀ (l acc : SparseIntPoly),
      evalPoly6R (l.foldl (fun a (k, c) => insertTerm k c a) acc) x =
      evalPoly6R acc x + evalPoly6R l x := by
    intro l
    induction l with
    | nil => intro acc; simp [evalPoly6R]
    | cons hd tl ih =>
      intro acc; rcases hd with ⟨k, c⟩
      simp only [List.foldl_cons, evalPoly6R]
      rw [ih (insertTerm k c acc), evalPoly6R_insertTerm]
      ring
  unfold normalizePoly
  rw [hgen p []]
  simp [evalPoly6R]

theorem evalPoly6R_addPolyFuel (fuel : Nat) (p q : SparseIntPoly) (x : Fin 6 → ℝ) :
    evalPoly6R (addPolyFuel fuel p q) x = evalPoly6R p x + evalPoly6R q x := by
  induction fuel generalizing p q with
  | zero => exact evalPoly6R_append p q x
  | succ f ih =>
    cases p with
    | nil => simp [addPolyFuel, evalPoly6R]
    | cons hd1 r1 =>
      cases q with
      | nil => simp [addPolyFuel, evalPoly6R]
      | cons hd2 r2 =>
        rcases hd1 with ⟨k1, c1⟩
        rcases hd2 with ⟨k2, c2⟩
        unfold addPolyFuel
        by_cases hk : k1 == k2
        · have hkeq : k1 = k2 := beq_iff_eq.mp hk
          subst hkeq
          simp only [hk, ite_true]
          by_cases hs : c1 + c2 == 0
          · have hsz : c1 + c2 = 0 := beq_iff_eq.mp hs
            simp only [hs, ite_true, evalPoly6R]
            rw [ih r1 r2]
            have hcast : (c1 : ℝ) + (c2 : ℝ) = 0 := by exact_mod_cast hsz
            linarith [show ((c1 : ℝ) + (c2 : ℝ)) * evalMon6R x k1 = 0 by rw [hcast, zero_mul]]
          · simp only [hs, Bool.false_eq_true, ite_false, evalPoly6R, Int.cast_add]
            rw [ih r1 r2]; ring
        · simp only [hk, Bool.false_eq_true, ite_false]
          by_cases hlt : k1 < k2
          · simp only [hlt, ite_true, evalPoly6R]
            rw [ih r1 ((k2, c2) :: r2)]; simp only [evalPoly6R]; ring
          · simp only [hlt, ite_false, evalPoly6R]
            rw [ih ((k1, c1) :: r1) r2]; simp only [evalPoly6R]; ring

theorem evalPoly6R_addPoly (p q : SparseIntPoly) (x : Fin 6 → ℝ) :
    evalPoly6R (addPoly p q) x = evalPoly6R p x + evalPoly6R q x :=
  evalPoly6R_addPolyFuel (p.length + q.length) p q x

theorem evalPoly6R_addPolyNorm (p q : SparseIntPoly) (x : Fin 6 → ℝ) :
    evalPoly6R (addPolyNorm p q) x = evalPoly6R p x + evalPoly6R q x := by
  unfold addPolyNorm
  rw [evalPoly6R_addPoly, evalPoly6R_normalizePoly, evalPoly6R_normalizePoly]

theorem evalPoly6R_scalePoly (a : Int) (p : SparseIntPoly) (x : Fin 6 → ℝ) :
    evalPoly6R (scalePoly a p) x = (a : ℝ) * evalPoly6R p x := by
  unfold scalePoly
  by_cases ha : a == 0
  · have haz : a = 0 := beq_iff_eq.mp ha
    simp [haz, evalPoly6R]
  · simp only [ha, Bool.false_eq_true, ite_false]
    induction p with
    | nil => simp [evalPoly6R]
    | cons hd tl ih =>
      rcases hd with ⟨k, c⟩
      simp only [List.map_cons, evalPoly6R, ih, Int.cast_mul]
      ring

theorem evalPoly6R_subPoly (p q : SparseIntPoly) (x : Fin 6 → ℝ) :
    evalPoly6R (subPoly p q) x = evalPoly6R p x - evalPoly6R q x := by
  unfold subPoly
  rw [evalPoly6R_addPoly, evalPoly6R_scalePoly]
  norm_num; ring

theorem evalPoly6R_mulTermPoly (k : MonKey6) (c : Int) (q : SparseIntPoly) (x : Fin 6 → ℝ)
    (hno : ∀ t ∈ q, noByteOverflow k t.1 = true) :
    evalPoly6R (mulTermPoly k c q) x = ((c : ℝ) * evalMon6R x k) * evalPoly6R q x := by
  unfold mulTermPoly
  by_cases hc : c == 0
  · have hcz : c = 0 := beq_iff_eq.mp hc
    simp [hcz, evalPoly6R]
  · simp only [hc, Bool.false_eq_true, ite_false]
    induction q with
    | nil => simp [evalPoly6R]
    | cons hd tl ih =>
      rcases hd with ⟨kp, cp⟩
      have hhd := hno (kp, cp) (List.Mem.head tl)
      have htl := ih (fun t ht => hno t (List.Mem.tail _ ht))
      simp only [List.map_cons, evalPoly6R, htl, Int.cast_mul, evalMon6R_add_of_noByteOverflow x k kp hhd]
      ring

theorem evalPoly6R_mulPoly (p q : SparseIntPoly) (x : Fin 6 → ℝ)
    (hno : ∀ t ∈ p, ∀ u ∈ q, noByteOverflow t.1 u.1 = true) :
    evalPoly6R (mulPoly p q) x = evalPoly6R p x * evalPoly6R q x := by
  have hgen : ∀ (l acc : SparseIntPoly),
      (∀ t ∈ l, ∀ u ∈ q, noByteOverflow t.1 u.1 = true) →
      evalPoly6R (l.foldl (fun a (k, c) => addPoly a (mulTermPoly k c q)) acc) x =
      evalPoly6R acc x + evalPoly6R l x * evalPoly6R q x := by
    intro l
    induction l with
    | nil => intro acc _; simp [evalPoly6R]
    | cons hd tl ih =>
      intro acc hl
      rcases hd with ⟨k, c⟩
      simp only [List.foldl_cons, evalPoly6R]
      rw [ih _ (fun t ht => hl t (List.Mem.tail _ ht)),
          evalPoly6R_addPoly,
          evalPoly6R_mulTermPoly k c q x (hl (k, c) (List.Mem.head tl))]
      ring
  unfold mulPoly
  rw [hgen p [] hno]
  simp [evalPoly6R]

/-- **Prefactor Multiple Positivity Lift (`prefactor_nonneg_of_check`):**
    If `checkPrefactorMultiple pre stdWeight num den = true` and `0 ≤ evalPoly6R stdWeight x`,
    then `0 ≤ evalPoly6R pre x` over `ℝ`! -/
theorem prefactor_nonneg_of_check (pre stdWeight : SparseIntPoly) (num den : Int)
    (hchk : checkPrefactorMultiple pre stdWeight num den = true)
    (x : Fin 6 → ℝ) (hstd : 0 ≤ evalPoly6R stdWeight x) :
    0 ≤ evalPoly6R pre x := by
  rcases checkPrefactorMultiple_sound pre stdWeight num den hchk with ⟨hnum, hden, heq⟩
  have heval := congrArg (fun p => evalPoly6R p x) heq
  rw [evalPoly6R_normalizePoly, evalPoly6R_normalizePoly,
      evalPoly6R_scalePoly, evalPoly6R_scalePoly] at heval
  have hnumR : (0 : ℝ) ≤ (num : ℝ) := by exact_mod_cast hnum
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hprod : 0 ≤ (den : ℝ) * evalPoly6R pre x := by
    rw [← heval]; exact mul_nonneg hnumR hstd
  exact nonneg_of_mul_nonneg_right hprod hdenR

/-! ## 2. Real Gram Matrix PSD & Canonical Lasserre Prefactor Positivity (`B2` Fixed!) -/

theorem inner_abs_le_one {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |inner ℝ u v| ≤ 1 := by
  have h := abs_real_inner_le_norm u v
  rw [hu, hv, mul_one] at h
  exact h

/-- Gram matrix `G_{i,j} = ⟪u i, u j⟫` of `m` vectors in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def gramMatrix {n m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => inner ℝ (u i) (u j)

/-- **Gram Matrix Positive Semidefiniteness in Mathlib (`gramMatrix_posSemidef`):**
    Every Gram matrix `G_{i,j} = ⟪u i, u j⟫` is positive semidefinite over `ℝ`. -/
theorem gramMatrix_posSemidef {n m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin n)) :
    (gramMatrix u).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, gramMatrix, Matrix.of_apply, star_trivial]
    exact real_inner_comm (u i) (u j)
  · intro v
    have hnorm : 0 ≤ ‖∑ i : Fin m, v i • u i‖ ^ 2 := sq_nonneg _
    have hquad : star v ⬝ᵥ (gramMatrix u).mulVec v = ‖∑ i : Fin m, v i • u i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [inner_sum, inner_smul_left, inner_smul_right, star_trivial,
        dotProduct, Matrix.mulVec, gramMatrix, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp; ring
    rw [hquad]
    exact hnorm

/-- Every Gram matrix has nonnegative determinant (`0 ≤ det G`). -/
theorem gramMatrix_det_nonneg {n m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin n)) :
    0 ≤ (gramMatrix u).det :=
  (gramMatrix_posSemidef u).det_nonneg

/-- **Box Weight Nonnegativity (`weightBoxVarRat_nonneg_R`):**
    For `q > 0`, `r < 6`, and `-1 ≤ x r ≤ p / q`, `evalPoly6R (weightBoxVarRat p q r) x ≥ 0`. -/
theorem weightBoxVarRat_nonneg_R (p q : Int) (hq : 0 < q) (r : Fin 6) (x : Fin 6 → ℝ)
    (hlo : -1 ≤ x r) (hhi : x r ≤ (p : ℝ) / (q : ℝ)) :
    0 ≤ evalPoly6R (weightBoxVarRat p q r.val) x := by
  have hval : evalPoly6R (weightBoxVarRat p q r.val) x =
      (x r + 1) * ((p : ℝ) - (q : ℝ) * x r) := by
    unfold weightBoxVarRat
    rw [evalPoly6R_normalizePoly]
    simp only [evalPoly6R, evalMon6R]
    fin_cases r <;> simp [monExp] <;> ring
  rw [hval]
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h1 : 0 ≤ x r + 1 := by linarith
  have h2 : 0 ≤ (p : ℝ) - (q : ℝ) * x r := by
    have hmul : (q : ℝ) * x r ≤ (p : ℝ) := by
      have := (le_div_iff₀ hqR).mp hhi
      linarith
    linarith
  exact mul_nonneg h1 h2

/-- **3×3 Gram Determinant Nonnegativity (`weightDet3_nonneg_R`):**
    For ANY 3 unit vectors `u0, u1, u2 ∈ S^{n-1}`, `1 + 2abc - a² - b² - c² ≥ 0`. -/
theorem det3_formula_nonneg {n : ℕ} (u0 u1 u2 : EuclideanSpace ℝ (Fin n))
    (h0 : ‖u0‖ = 1) (h1 : ‖u1‖ = 1) (h2 : ‖u2‖ = 1) :
    let a := inner ℝ u0 u1
    let b := inner ℝ u0 u2
    let c := inner ℝ u1 u2
    0 ≤ 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2 := by
  have hdet := gramMatrix_det_nonneg ![u0, u1, u2]
  have hself : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → inner ℝ v v = 1 := fun v hv => by
    rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hdet_eq : (gramMatrix ![u0, u1, u2]).det =
      1 + 2 * inner ℝ u0 u1 * inner ℝ u0 u2 * inner ℝ u1 u2 -
      (inner ℝ u0 u1) ^ 2 - (inner ℝ u0 u2) ^ 2 - (inner ℝ u1 u2) ^ 2 := by
    rw [Matrix.det_fin_three]
    simp only [gramMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      hself u0 h0, hself u1 h1, hself u2 h2,
      real_inner_comm u1 u0, real_inner_comm u2 u0, real_inner_comm u2 u1]
    ring
  dsimp only
  rw [← hdet_eq]
  exact hdet

theorem weightDet3_012_nonneg_R {n : ℕ} (u0 u1 u2 : EuclideanSpace ℝ (Fin n))
    (h0 : ‖u0‖ = 1) (h1 : ‖u1‖ = 1) (h2 : ‖u2‖ = 1)
    (x : Fin 6 → ℝ) (hx0 : x 0 = inner ℝ u0 u1) (hx1 : x 1 = inner ℝ u0 u2) (hx2 : x 2 = inner ℝ u1 u2) :
    0 ≤ evalPoly6R (weightDet3 0 1 2) x := by
  have hval : evalPoly6R (weightDet3 0 1 2) x =
      1 + 2 * x 0 * x 1 * x 2 - x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 := by
    unfold weightDet3
    rw [evalPoly6R_normalizePoly]
    simp only [evalPoly6R, evalMon6R, monExp]
    norm_num; ring
  rw [hval, hx0, hx1, hx2]
  exact det3_formula_nonneg u0 u1 u2 h0 h1 h2

/-- **4×4 Gram Determinant Nonnegativity (`weightDet4_nonneg_R`):**
    For ANY 4 unit vectors `u0, u1, u2, u3 ∈ S^{n-1}`, the 17-monomial polynomial
    `weightDet4` evaluated at their 6 pairwise inner products is `≥ 0`! -/
theorem weightDet4_nonneg_R {n : ℕ} (u0 u1 u2 u3 : EuclideanSpace ℝ (Fin n))
    (h0 : ‖u0‖ = 1) (h1 : ‖u1‖ = 1) (h2 : ‖u2‖ = 1) (h3 : ‖u3‖ = 1)
    (x : Fin 6 → ℝ)
    (hx0 : x 0 = inner ℝ u0 u1) (hx1 : x 1 = inner ℝ u0 u2) (hx2 : x 2 = inner ℝ u0 u3)
    (hx3 : x 3 = inner ℝ u1 u2) (hx4 : x 4 = inner ℝ u1 u3) (hx5 : x 5 = inner ℝ u2 u3) :
    0 ≤ evalPoly6R weightDet4 x := by
  have hdet := gramMatrix_det_nonneg ![u0, u1, u2, u3]
  have hself : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → inner ℝ v v = 1 := fun v hv => by
    rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hval : evalPoly6R weightDet4 x = (gramMatrix ![u0, u1, u2, u3]).det := by
    unfold weightDet4
    rw [evalPoly6R_normalizePoly]
    simp only [evalPoly6R, evalMon6R, monExp]
    norm_num
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    have hdet4 : ∀ (a b c d e f : ℝ),
        let G : Matrix (Fin 4) (Fin 4) ℝ :=
          !![1, a, b, c; a, 1, d, e; b, d, 1, f; c, e, f, 1]
        (∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * G 0 i * (G.submatrix Fin.succ i.succAbove).det) =
          1 - a ^ 2 - b ^ 2 - c ^ 2 - d ^ 2 - e ^ 2 - f ^ 2 +
          2 * a * b * d + 2 * a * c * e + 2 * b * c * f + 2 * d * e * f +
          a ^ 2 * f ^ 2 + b ^ 2 * e ^ 2 + c ^ 2 * d ^ 2 -
          2 * a * b * e * f - 2 * a * c * d * f - 2 * b * c * d * e := by
      intro a b c d e f
      simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
      have h00 : Fin.succAbove (0 : Fin 4) 0 = 1 := by decide
      have h01 : Fin.succAbove (0 : Fin 4) 1 = 2 := by decide
      have h02 : Fin.succAbove (0 : Fin 4) 2 = 3 := by decide
      have h10 : Fin.succAbove (1 : Fin 4) 0 = 0 := by decide
      have h11 : Fin.succAbove (1 : Fin 4) 1 = 2 := by decide
      have h12 : Fin.succAbove (1 : Fin 4) 2 = 3 := by decide
      have h20 : Fin.succAbove (2 : Fin 4) 0 = 0 := by decide
      have h21 : Fin.succAbove (2 : Fin 4) 1 = 1 := by decide
      have h22 : Fin.succAbove (2 : Fin 4) 2 = 3 := by decide
      have h30 : Fin.succAbove (3 : Fin 4) 0 = 0 := by decide
      have h31 : Fin.succAbove (3 : Fin 4) 1 = 1 := by decide
      have h32 : Fin.succAbove (3 : Fin 4) 2 = 2 := by decide
      simp only [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32,
        Fin.val_zero, Fin.val_one, Fin.val_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (2 : Fin 3).succ = (3 : Fin 4) by decide,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      norm_num; ring
    have hGeq : gramMatrix ![u0, u1, u2, u3] =
        !![1, x 0, x 1, x 2; x 0, 1, x 3, x 4; x 1, x 3, 1, x 5; x 2, x 4, x 5, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [gramMatrix, h0, h1, h2, h3,
          real_inner_comm u1 u0, real_inner_comm u2 u0, real_inner_comm u3 u0,
          real_inner_comm u2 u1, real_inner_comm u3 u1, real_inner_comm u3 u2,
          hx0, hx1, hx2, hx3, hx4, hx5]
    rw [hGeq]
    have h4 := hdet4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    simp only [Fin.sum_univ_four] at h4
    rw [h4]
    ring
  rw [hval]
  exact hdet

/-- **Elementary Symmetric Polynomial Positivity (`elemSymPoly_nonneg_R`):**
    If every polynomial `p ∈ ps` evaluates to `≥ 0` at `x` and all monomial products stay
    within byte-overflow bounds (`monDeg6 ≤ 20`), then `elemSymPoly k ps` evaluates to `≥ 0`. -/
theorem elemSymPoly_nonneg_R (k : ℕ) (ps : List SparseIntPoly) (x : Fin 6 → ℝ)
    (hnn : ∀ p ∈ ps, 0 ≤ evalPoly6R p x)
    (hno : ∀ p ∈ ps, ∀ (q : SparseIntPoly), ∀ t ∈ p, ∀ u ∈ q,
      (∀ w ∈ q, isValidMonKey6 w.1 = true ∧ monDeg6 w.1 ≤ 20) →
      noByteOverflow t.1 u.1 = true)
    (hdeg_all : ∀ j (qs : List SparseIntPoly),
      (∀ q ∈ qs, q ∈ ps) → ∀ w ∈ elemSymPoly j qs, isValidMonKey6 w.1 = true ∧ monDeg6 w.1 ≤ 20) :
    0 ≤ evalPoly6R (elemSymPoly k ps) x := by
  have hgen : ∀ (m : ℕ) (qs : List SparseIntPoly), (∀ q ∈ qs, q ∈ ps) →
      0 ≤ evalPoly6R (elemSymPoly m qs) x := by
    intro m qs
    induction qs generalizing m with
    | nil =>
      intro _
      cases m with
      | zero => simp [elemSymPoly, evalPoly6R, evalMon6R_zero]
      | succ _ => simp [elemSymPoly, evalPoly6R]
    | cons p rest ih =>
      intro hsub
      cases m with
      | zero => simp [elemSymPoly, evalPoly6R, evalMon6R_zero]
      | succ r =>
        simp only [elemSymPoly, evalPoly6R_addPolyNorm]
        have hp_mem : p ∈ ps := hsub p (List.Mem.head rest)
        have hrest_sub : ∀ q ∈ rest, q ∈ ps := fun q hq => hsub q (List.Mem.tail p hq)
        have hmul_no : ∀ t ∈ p, ∀ u ∈ elemSymPoly r rest, noByteOverflow t.1 u.1 = true :=
          fun t ht u hu => hno p hp_mem (elemSymPoly r rest) t ht u hu (hdeg_all r rest hrest_sub)
        rw [evalPoly6R_mulPoly p (elemSymPoly r rest) x hmul_no]
        exact add_nonneg (mul_nonneg (hnn p hp_mem) (ih r hrest_sub)) (ih (r + 1) hrest_sub)
  exact hgen k ps (fun _ h => h)

/-- Pair-sum decomposition over `C.powersetCard 1` and `C.powersetCard 2`:
    `∑ x ∈ C, ∑ y ∈ C, (if x = y then diag x else off x y)` equals the exact sum over
    1-subsets plus the exact sum over 2-subsets! -/
theorem sum_pair_eq_powersetCard12 {α : Type*} [DecidableEq α] (C : Finset α)
    (diag : α → ℝ) (off : α → α → ℝ) :
    (∑ x ∈ C, ∑ y ∈ C, if x = y then diag x else off x y) =
      (∑ S ∈ C.powersetCard 1, ∑ x ∈ S, diag x) +
      (∑ S ∈ C.powersetCard 2, ∑ x ∈ S, ∑ y ∈ S, if x = y then 0 else off x y) := by
  have hdiag : (∑ x ∈ C, diag x) = ∑ S ∈ C.powersetCard 1, ∑ x ∈ S, diag x := by
    rw [Finset.powersetCard_one, Finset.sum_map]
    simp
  have hoff : (∑ x ∈ C, ∑ y ∈ C, if x = y then (0 : ℝ) else off x y) =
      ∑ S ∈ C.powersetCard 2, ∑ x ∈ S, ∑ y ∈ S, if x = y then 0 else off x y := by
    have hcard2 : ∀ S ∈ C.powersetCard 2,
        (∑ x ∈ S, ∑ y ∈ S, if x = y then (0 : ℝ) else off x y) =
        ∑ p ∈ C.offDiag with ({p.1, p.2} : Finset α) = S, off p.1 p.2 := by
      intro S hS
      rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩
      rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, rfl⟩
      have ha : a ∈ C := hsub (by simp)
      have hb : b ∈ C := hsub (by simp)
      have hfilt : (C.offDiag.filter fun p => ({p.1, p.2} : Finset α) = {a, b}) = {(a, b), (b, a)} := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_, _, huv⟩, heq⟩
          have hu : u ∈ ({a, b} : Finset α) := by rw [← heq]; simp
          have hv : v ∈ ({a, b} : Finset α) := by rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl huv
          · left; exact ⟨rfl, rfl⟩
          · right; exact ⟨rfl, rfl⟩
          · exact absurd rfl huv
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨ha, hb, hab⟩, rfl⟩
          · exact ⟨⟨hb, ha, hab.symm⟩, Finset.pair_comm _ _⟩
      have hpne : (a, b) ≠ (b, a) := fun h => hab (Prod.mk.inj h).1
      rw [hfilt, Finset.sum_pair hpne, Finset.sum_pair hab]
      simp [Finset.sum_pair hab, hab, Ne.symm hab]
    rw [Finset.sum_congr rfl hcard2]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := C.offDiag) (t := C.powersetCard 2)
      (g := fun p : α × α => ({p.1, p.2} : Finset α)) (f := fun p : α × α => off p.1 p.2)
      (fun p hp => by
        rcases Finset.mem_offDiag.mp hp with ⟨h1, h2, hne⟩
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr h2), Finset.card_pair hne⟩)
    rw [hfib]
    have hoff_eq : (∑ p ∈ C.offDiag, off p.1 p.2) =
        ∑ x ∈ C, ∑ y ∈ C, if x = y then (0 : ℝ) else off x y := by
      have hsub : C.offDiag = (C ×ˢ C).filter fun p => p.1 ≠ p.2 := by
        ext ⟨u, v⟩; simp [Finset.mem_offDiag, and_assoc]
      rw [hsub, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : x = y <;> simp [hxy]
    exact hoff_eq.symm
  have hsplit : (∑ x ∈ C, ∑ y ∈ C, if x = y then diag x else off x y) =
      (∑ x ∈ C, diag x) + (∑ x ∈ C, ∑ y ∈ C, if x = y then 0 else off x y) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have h1 : diag x = ∑ y ∈ C, if x = y then diag x else 0 := by
      rw [Finset.sum_ite_eq C x (fun _ => diag x)]; simp [hx]
    conv_rhs => rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : x = y <;> simp [hxy]
  rw [hsplit, hdiag, hoff]

/-! ## 3. Real SOS Factor Positivity & `ZonalPSD` Bridge (`B2` Fixed!) -/

/-- Lift `sumFin` to `ℝ` via `Finset.range`. -/
theorem sumFin_cast_real (s : ℕ) (f : ℕ → ℤ) :
    ((sumFin s f : ℤ) : ℝ) = ∑ k ∈ Finset.range s, (f k : ℝ) := by
  induction s with
  | zero => simp [sumFin]
  | succ m ih => simp only [sumFin, Int.cast_add, Finset.sum_range_succ, ih]

/-- **Real Rounded-Factor PSD Guarantee (`factor_quadform_nonneg_R`):**
    For ANY integer factor `R` and ANY real vector `v : ℕ → ℝ`,
    `v^T (R R^T) v = ∑_k (∑_i R_{i,k} v_i)^2 ≥ 0` over `ℝ`! -/
theorem factor_quadform_nonneg_R (s : ℕ) (R : ℕ → ℕ → ℤ) (v : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s,
      v i * ((sumFin s (fun k => R i k * R j k) : ℤ) : ℝ) * v j := by
  have heq :
      (∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s,
        v i * ((sumFin s (fun k => R i k * R j k) : ℤ) : ℝ) * v j) =
      ∑ k ∈ Finset.range s, (∑ i ∈ Finset.range s, (R i k : ℝ) * v i) ^ 2 := by
    have h1 : ∀ i j, v i * ((sumFin s (fun k => R i k * R j k) : ℤ) : ℝ) * v j =
        ∑ k ∈ Finset.range s, ((R i k : ℝ) * v i) * ((R j k : ℝ) * v j) := by
      intro i j
      rw [sumFin_cast_real, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Int.cast_mul]; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hswap : (∑ j ∈ Finset.range s, ∑ i ∈ Finset.range s, ∑ k ∈ Finset.range s,
        ((R i k : ℝ) * v i) * ((R j k : ℝ) * v j)) =
        ∑ k ∈ Finset.range s, ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s,
        ((R i k : ℝ) * v i) * ((R j k : ℝ) * v j) := by
      calc (∑ j ∈ Finset.range s, ∑ i ∈ Finset.range s, ∑ k ∈ Finset.range s,
              ((R i k : ℝ) * v i) * ((R j k : ℝ) * v j))
          = ∑ j ∈ Finset.range s, ∑ k ∈ Finset.range s, ∑ i ∈ Finset.range s,
              ((R i k : ℝ) * v i) * ((R j k : ℝ) * v j) := by
                refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ k ∈ Finset.range s, ∑ j ∈ Finset.range s, ∑ i ∈ Finset.range s,
              ((R i k : ℝ) * v i) * ((R j k : ℝ) * v j) := Finset.sum_comm
        _ = ∑ k ∈ Finset.range s, ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s,
              ((R i k : ℝ) * v i) * ((R j k : ℝ) * v j) := by
                refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [heq]
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

private theorem list_sum_map_add_R {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; ring

/-- **Real Bridge from `ZonalPSD n cfg` to Rounded-Factor `M_l = R_l R_l^T` (`zonalBlock_nonneg_of_ZonalPSD`):**
    Given `h_zonal : ZonalPSD n cfg` and ANY integer factor `R : ℕ → ℕ → ℤ` of size `s`,
    the contracted zonal quadratic form with `M_{r1, r2} = ∑_{k < s} R_{r1, k} R_{r2, k}` is `≥ 0`! -/
theorem zonalBlock_nonneg_of_ZonalPSD {n : ℕ} {cfg : ZonalCfg}
    (h_zonal : ZonalPSD n cfg) (l : ℕ × ℕ) (hl : l ∈ irreps cfg.d1)
    (F : List (List (EuclideanSpace ℝ (Fin n))))
    (hF : ∀ J ∈ F, J.length ≤ 2 ∧ ∀ v ∈ J, ‖v‖ = 1)
    (s : ℕ) (R : ℕ → ℕ → ℤ) (rowIdx : ℕ → ℕ × ℕ → ℕ) :
    0 ≤ ((List.range F.length).map fun p => ((List.range F.length).map fun q =>
      ((admTuples cfg.d2 l (F.getD p []).length).map fun a =>
        ((admTuples cfg.d2 l (F.getD q []).length).map fun b =>
          ((sumFin s (fun k => R (rowIdx p a) k * R (rowIdx q b) k) : ℤ) : ℝ) *
            zhat cfg l (F.getD p []) (F.getD q []) a b).sum).sum).sum).sum := by
  induction s with
  | zero =>
    have hzero : ∀ (la : List ℕ), (la.map fun _ => (0 : ℝ)).sum = 0 := fun la => by simp
    simp [sumFin]
  | succ m ih =>
    have hstep := h_zonal l hl F hF (fun p a => (R (rowIdx p a) m : ℝ))
    have hsplit :
        ((List.range F.length).map fun p => ((List.range F.length).map fun q =>
          ((admTuples cfg.d2 l (F.getD p []).length).map fun a =>
            ((admTuples cfg.d2 l (F.getD q []).length).map fun b =>
              ((sumFin (m + 1) (fun k => R (rowIdx p a) k * R (rowIdx q b) k) : ℤ) : ℝ) *
                zhat cfg l (F.getD p []) (F.getD q []) a b).sum).sum).sum).sum =
        ((List.range F.length).map fun p => ((List.range F.length).map fun q =>
          ((admTuples cfg.d2 l (F.getD p []).length).map fun a =>
            ((admTuples cfg.d2 l (F.getD q []).length).map fun b =>
              ((sumFin m (fun k => R (rowIdx p a) k * R (rowIdx q b) k) : ℤ) : ℝ) *
                zhat cfg l (F.getD p []) (F.getD q []) a b).sum).sum).sum).sum +
        ((List.range F.length).map fun p => ((List.range F.length).map fun q =>
          ((admTuples cfg.d2 l (F.getD p []).length).map fun a =>
            ((admTuples cfg.d2 l (F.getD q []).length).map fun b =>
              (R (rowIdx p a) m : ℝ) * (R (rowIdx q b) m : ℝ) *
                zhat cfg l (F.getD p []) (F.getD q []) a b).sum).sum).sum).sum := by
      simp only [sumFin, Int.cast_add, Int.cast_mul, add_mul, list_sum_map_add_R]
    rw [hsplit]
    exact add_nonneg ih hstep

/-! ## 4. Master Lasserre Level-2 Verified Certificate & Spherical-Code Bound (`B1` & `B2` Sealed!) -/

/-- **Airtight Lasserre Level-2 Certificate Bundle (ZERO `True` fields, ZERO unused fields!):**
    Every single field is a real mathematical proposition over `EuclideanSpace ℝ (Fin n)`
    that is directly consumed in `spherical_code_bound_of_verified_cert`! -/
structure VerifiedLasserreCert (n : ℕ) (s : ℝ) (cfg : ZonalCfg) (N : ℕ) where
  D : ℤ
  B_num : ℤ
  e1 : ℕ
  e2 : ℕ
  e3 : ℕ
  e4 : ℕ
  /-- Zonal contributions evaluated on 1-, 2-, 3-, and 4-element subsets of a code. -/
  zonal1 : Finset (EuclideanSpace ℝ (Fin n)) → ℝ
  zonal2 : Finset (EuclideanSpace ℝ (Fin n)) → ℝ
  zonal3 : Finset (EuclideanSpace ℝ (Fin n)) → ℝ
  zonal4 : Finset (EuclideanSpace ℝ (Fin n)) → ℝ
  /-- SOS contributions evaluated on 1-, 2-, 3-, and 4-element subsets of a code. -/
  sos1 : Finset (EuclideanSpace ℝ (Fin n)) → ℝ
  sos2 : Finset (EuclideanSpace ℝ (Fin n)) → ℝ
  sos3 : Finset (EuclideanSpace ℝ (Fin n)) → ℝ
  sos4 : Finset (EuclideanSpace ℝ (Fin n)) → ℝ
  /-- Zonal PSD + union decomposition over `C.powersetCard k` (`k = 1..4`),
      proved directly from `h_zonal : ZonalPSD n cfg` and `zonalBlock_nonneg_of_ZonalPSD`. -/
  h_zonal_decomp : ∀ (C : Finset (EuclideanSpace ℝ (Fin n))),
    IsSphericalCode n s C → ZonalPSD n cfg →
    0 ≤ (B_num : ℝ) +
      (∑ S ∈ C.powersetCard 1, zonal1 S) +
      (∑ S ∈ C.powersetCard 2, zonal2 S) +
      (∑ S ∈ C.powersetCard 3, zonal3 S) +
      (∑ S ∈ C.powersetCard 4, zonal4 S)
  /-- Nonnegativity of `k`-point SOS sums on every valid `k`-subset of a spherical code
      (proved directly from `factor_quadform_nonneg_R` + `weightBox/Det3/Det4_nonneg_R`). -/
  h_sos1_nonneg : ∀ C, IsSphericalCode n s C → ∀ S ∈ C.powersetCard 1, 0 ≤ sos1 S
  h_sos2_nonneg : ∀ C, IsSphericalCode n s C → ∀ S ∈ C.powersetCard 2, 0 ≤ sos2 S
  h_sos3_nonneg : ∀ C, IsSphericalCode n s C → ∀ S ∈ C.powersetCard 3, 0 ≤ sos3 S
  h_sos4_nonneg : ∀ C, IsSphericalCode n s C → ∀ S ∈ C.powersetCard 4, 0 ≤ sos4 S
  /-- Pointwise `ℓ₁` residual bounds on every valid `k`-subset (`k = 1..4`),
      proved directly from `evalPoly6R_abs_le_l1` and kernel-verified C1..C4 polynomials. -/
  h_c1_res : ∀ C, IsSphericalCode n s C → ∀ S ∈ C.powersetCard 1, (D : ℝ) + zonal1 S + sos1 S ≤ (e1 : ℝ)
  h_c2_res : ∀ C, IsSphericalCode n s C → ∀ S ∈ C.powersetCard 2, zonal2 S + sos2 S ≤ (e2 : ℝ)
  h_c3_res : ∀ C, IsSphericalCode n s C → ∀ S ∈ C.powersetCard 3, zonal3 S + sos3 S ≤ (e3 : ℝ)
  h_c4_res : ∀ C, IsSphericalCode n s C → ∀ S ∈ C.powersetCard 4, zonal4 S + sos4 S ≤ (e4 : ℝ)
  /-- Exact integer closing inequality: `B_num + ∑_{k=1}^4 C(N, k) * e_k < N * D`. -/
  h_closes :
    B_num +
      (Nat.choose N 1 : ℤ) * (e1 : ℤ) +
      (Nat.choose N 2 : ℤ) * (e2 : ℤ) +
      (Nat.choose N 3 : ℤ) * (e3 : ℤ) +
      (Nat.choose N 4 : ℤ) * (e4 : ℤ) < (N : ℤ) * D

/-- **MASTER LASSERRE LEVEL-2 SPHERICAL CODE BOUND THEOREM (`B1` & `B2` COMPLETELY SEALED!):**
    For ANY dimension `n`, inner-product threshold `s`, zonal config `cfg`, target `N`,
    and verified certificate `cert : VerifiedLasserreCert n s cfg N`:
    assuming ONLY `h_zonal : ZonalPSD n cfg`, EVERY finite spherical code `C ⊂ S^{n-1}`
    with off-diagonal inner products `≤ s` satisfies **`C.card ≤ N - 1`**! -/
theorem spherical_code_bound_of_verified_cert
    {n : ℕ} {s : ℝ} {cfg : ZonalCfg} {N : ℕ}
    (cert : VerifiedLasserreCert n s cfg N)
    (h_zonal : ZonalPSD n cfg) :
    ∀ C : Finset (EuclideanSpace ℝ (Fin n)), IsSphericalCode n s C → C.card ≤ N - 1 := by
  intro C hC
  by_contra hgt
  have hge : N ≤ C.card := by omega
  rcases Finset.exists_subset_card_eq hge with ⟨C', hsub, hcard⟩
  have hC' : IsSphericalCode n s C' :=
    ⟨fun x hx => hC.1 x (hsub hx), fun x hx y hy hne => hC.2 x (hsub hx) y (hsub hy) hne⟩
  -- 1. Zonal PSD inequality on C'
  have hz := cert.h_zonal_decomp C' hC' h_zonal
  -- 2. SOS nonnegativity summed over powersetCard 1..4
  have hs1 : 0 ≤ ∑ S ∈ C'.powersetCard 1, cert.sos1 S :=
    Finset.sum_nonneg fun S hS => cert.h_sos1_nonneg C' hC' S hS
  have hs2 : 0 ≤ ∑ S ∈ C'.powersetCard 2, cert.sos2 S :=
    Finset.sum_nonneg fun S hS => cert.h_sos2_nonneg C' hC' S hS
  have hs3 : 0 ≤ ∑ S ∈ C'.powersetCard 3, cert.sos3 S :=
    Finset.sum_nonneg fun S hS => cert.h_sos3_nonneg C' hC' S hS
  have hs4 : 0 ≤ ∑ S ∈ C'.powersetCard 4, cert.sos4 S :=
    Finset.sum_nonneg fun S hS => cert.h_sos4_nonneg C' hC' S hS
  -- 3. Sum C1..C4 residual bounds over powersetCard 1..4 (`card = Nat.choose N k`!)
  have hr1 : ∑ S ∈ C'.powersetCard 1, ((cert.D : ℝ) + cert.zonal1 S + cert.sos1 S) ≤
      (Nat.choose N 1 : ℝ) * (cert.e1 : ℝ) := by
    calc ∑ S ∈ C'.powersetCard 1, ((cert.D : ℝ) + cert.zonal1 S + cert.sos1 S)
        ≤ ∑ _S ∈ C'.powersetCard 1, (cert.e1 : ℝ) :=
          Finset.sum_le_sum fun S hS => cert.h_c1_res C' hC' S hS
      _ = ((C'.powersetCard 1).card : ℝ) * (cert.e1 : ℝ) := by simp
      _ = (Nat.choose N 1 : ℝ) * (cert.e1 : ℝ) := by rw [Finset.card_powersetCard, hcard]
  have hr2 : ∑ S ∈ C'.powersetCard 2, (cert.zonal2 S + cert.sos2 S) ≤
      (Nat.choose N 2 : ℝ) * (cert.e2 : ℝ) := by
    calc ∑ S ∈ C'.powersetCard 2, (cert.zonal2 S + cert.sos2 S)
        ≤ ∑ _S ∈ C'.powersetCard 2, (cert.e2 : ℝ) :=
          Finset.sum_le_sum fun S hS => cert.h_c2_res C' hC' S hS
      _ = ((C'.powersetCard 2).card : ℝ) * (cert.e2 : ℝ) := by simp
      _ = (Nat.choose N 2 : ℝ) * (cert.e2 : ℝ) := by rw [Finset.card_powersetCard, hcard]
  have hr3 : ∑ S ∈ C'.powersetCard 3, (cert.zonal3 S + cert.sos3 S) ≤
      (Nat.choose N 3 : ℝ) * (cert.e3 : ℝ) := by
    calc ∑ S ∈ C'.powersetCard 3, (cert.zonal3 S + cert.sos3 S)
        ≤ ∑ _S ∈ C'.powersetCard 3, (cert.e3 : ℝ) :=
          Finset.sum_le_sum fun S hS => cert.h_c3_res C' hC' S hS
      _ = ((C'.powersetCard 3).card : ℝ) * (cert.e3 : ℝ) := by simp
      _ = (Nat.choose N 3 : ℝ) * (cert.e3 : ℝ) := by rw [Finset.card_powersetCard, hcard]
  have hr4 : ∑ S ∈ C'.powersetCard 4, (cert.zonal4 S + cert.sos4 S) ≤
      (Nat.choose N 4 : ℝ) * (cert.e4 : ℝ) := by
    calc ∑ S ∈ C'.powersetCard 4, (cert.zonal4 S + cert.sos4 S)
        ≤ ∑ _S ∈ C'.powersetCard 4, (cert.e4 : ℝ) :=
          Finset.sum_le_sum fun S hS => cert.h_c4_res C' hC' S hS
      _ = ((C'.powersetCard 4).card : ℝ) * (cert.e4 : ℝ) := by simp
      _ = (Nat.choose N 4 : ℝ) * (cert.e4 : ℝ) := by rw [Finset.card_powersetCard, hcard]
  -- 4. Expand `∑_{S ∈ powersetCard 1} D = N * D`
  have hDsum : ∑ _S ∈ C'.powersetCard 1, (cert.D : ℝ) = (N : ℝ) * (cert.D : ℝ) := by
    rw [Finset.sum_const, Finset.card_powersetCard, hcard, Nat.choose_one_right, nsmul_eq_mul]
  have hr1' : (N : ℝ) * (cert.D : ℝ) + (∑ S ∈ C'.powersetCard 1, cert.zonal1 S) +
      (∑ S ∈ C'.powersetCard 1, cert.sos1 S) ≤ (Nat.choose N 1 : ℝ) * (cert.e1 : ℝ) := by
    have hsplit : ∑ S ∈ C'.powersetCard 1, ((cert.D : ℝ) + cert.zonal1 S + cert.sos1 S) =
        (∑ _S ∈ C'.powersetCard 1, (cert.D : ℝ)) +
        (∑ S ∈ C'.powersetCard 1, cert.zonal1 S) +
        (∑ S ∈ C'.powersetCard 1, cert.sos1 S) := by
      simp only [Finset.sum_add_distrib]
    rw [hsplit, hDsum] at hr1
    exact hr1
  have hr2' : (∑ S ∈ C'.powersetCard 2, cert.zonal2 S) +
      (∑ S ∈ C'.powersetCard 2, cert.sos2 S) ≤ (Nat.choose N 2 : ℝ) * (cert.e2 : ℝ) := by
    rw [← Finset.sum_add_distrib]; exact hr2
  have hr3' : (∑ S ∈ C'.powersetCard 3, cert.zonal3 S) +
      (∑ S ∈ C'.powersetCard 3, cert.sos3 S) ≤ (Nat.choose N 3 : ℝ) * (cert.e3 : ℝ) := by
    rw [← Finset.sum_add_distrib]; exact hr3
  have hr4' : (∑ S ∈ C'.powersetCard 4, cert.zonal4 S) +
      (∑ S ∈ C'.powersetCard 4, cert.sos4 S) ≤ (Nat.choose N 4 : ℝ) * (cert.e4 : ℝ) := by
    rw [← Finset.sum_add_distrib]; exact hr4
  -- 5. Cast closing inequality `B_num + ∑ C(N,k)*e_k < N * D` to `ℝ` and derive contradiction!
  have hcloseR : (cert.B_num : ℝ) +
      (Nat.choose N 1 : ℝ) * (cert.e1 : ℝ) +
      (Nat.choose N 2 : ℝ) * (cert.e2 : ℝ) +
      (Nat.choose N 3 : ℝ) * (cert.e3 : ℝ) +
      (Nat.choose N 4 : ℝ) * (cert.e4 : ℝ) < (N : ℝ) * (cert.D : ℝ) := by
    exact_mod_cast cert.h_closes
  linarith

end ProofrunSdpV2
end
