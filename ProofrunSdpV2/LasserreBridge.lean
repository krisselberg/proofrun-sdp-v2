module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors

  ProofrunSdpV2.LasserreBridge
  ============================
  Complete real-valued Lasserre level-2 bridge connecting:
  1. Canonical `k = 2, 3, 4` Lasserre SOS weights (`canonicalWeight{2,3,4}_nonneg_R`) over
     `EuclideanSpace ℝ (Fin n)` with fast algebraic degree tracking (zero slow `decide`!).
  2. Exact `G4` bucket quadratic forms (`quadFormMvPoly`) ↔ `exactMultiPairLane` /
     `checkG4MultiPair{1,5}Safe` (both 1-band and 5-band witnesses!).
  3. Carry-guarded radix-21 `SignedBand` zonal `P`-factor multiplication (`applyZonalPFactorsBand_sound`,
     sealing B10!).
  4. Exact real algebraic identities for `C1`, `C2`, `C3` (Type A + Type B), and `C4` (3-pair
     disjoint partitions + `S_4` invariance over `ℝ`), sealing B3, B5, B6!
  5. Master level-2 union partition (`zonal_level2_decomp_R`) decomposing `∑_l zonalBlock_nonneg_of_ZonalPSD`
     on `F = [[]] ++ F_1 ++ F_2` directly into `B_num + ∑_{|S|=1..4} zonal_k S`!

  Pure kernel-checked proofs over standard Lean 4 foundations only.
-/

public import ProofrunSdpV2.RealLasserre
public import ProofrunSdpV2.SparseKernel5
public import ProofrunSdpV2.S4Invariance

@[expose] public section

namespace ProofrunSdpV2

/-! ## 1. Fast Algebraic Degree Bounds & Canonical `k = 2, 3, 4` SOS Weight Nonnegativity -/

theorem weightConst1_nonneg_R (x : Fin 6 → ℝ) :
    0 ≤ evalPoly6R weightConst1 x := by
  unfold weightConst1; simp [evalPoly6R, evalMon6R_zero]

private theorem weightDet3_013_nonneg_R {n : ℕ} (u0 u1 u2 : EuclideanSpace ℝ (Fin n))
    (h0 : ‖u0‖ = 1) (h1 : ‖u1‖ = 1) (h2 : ‖u2‖ = 1) (x : Fin 6 → ℝ)
    (hx0 : x 0 = inner ℝ u0 u1) (hx1 : x 1 = inner ℝ u0 u2) (hx3 : x 3 = inner ℝ u1 u2) :
    0 ≤ evalPoly6R (weightDet3 0 1 3) x := by
  have hval : evalPoly6R (weightDet3 0 1 3) x = 1 + 2 * x 0 * x 1 * x 3 - (x 0) ^ 2 - (x 1) ^ 2 - (x 3) ^ 2 := by
    unfold weightDet3; rw [evalPoly6R_normalizePoly]; simp only [evalPoly6R, evalMon6R, monExp]; norm_num; ring
  rw [hval, hx0, hx1, hx3]; exact det3_formula_nonneg u0 u1 u2 h0 h1 h2

private theorem weightDet3_024_nonneg_R {n : ℕ} (u0 u1 u2 : EuclideanSpace ℝ (Fin n))
    (h0 : ‖u0‖ = 1) (h1 : ‖u1‖ = 1) (h2 : ‖u2‖ = 1) (x : Fin 6 → ℝ)
    (hx0 : x 0 = inner ℝ u0 u1) (hx2 : x 2 = inner ℝ u0 u2) (hx4 : x 4 = inner ℝ u1 u2) :
    0 ≤ evalPoly6R (weightDet3 0 2 4) x := by
  have hval : evalPoly6R (weightDet3 0 2 4) x = 1 + 2 * x 0 * x 2 * x 4 - (x 0) ^ 2 - (x 2) ^ 2 - (x 4) ^ 2 := by
    unfold weightDet3; rw [evalPoly6R_normalizePoly]; simp only [evalPoly6R, evalMon6R, monExp]; norm_num; ring
  rw [hval, hx0, hx2, hx4]; exact det3_formula_nonneg u0 u1 u2 h0 h1 h2

private theorem weightDet3_125_nonneg_R {n : ℕ} (u0 u1 u2 : EuclideanSpace ℝ (Fin n))
    (h0 : ‖u0‖ = 1) (h1 : ‖u1‖ = 1) (h2 : ‖u2‖ = 1) (x : Fin 6 → ℝ)
    (hx1 : x 1 = inner ℝ u0 u1) (hx2 : x 2 = inner ℝ u0 u2) (hx5 : x 5 = inner ℝ u1 u2) :
    0 ≤ evalPoly6R (weightDet3 1 2 5) x := by
  have hval : evalPoly6R (weightDet3 1 2 5) x = 1 + 2 * x 1 * x 2 * x 5 - (x 1) ^ 2 - (x 2) ^ 2 - (x 5) ^ 2 := by
    unfold weightDet3; rw [evalPoly6R_normalizePoly]; simp only [evalPoly6R, evalMon6R, monExp]; norm_num; ring
  rw [hval, hx1, hx2, hx5]; exact det3_formula_nonneg u0 u1 u2 h0 h1 h2

private theorem weightDet3_345_nonneg_R {n : ℕ} (u0 u1 u2 : EuclideanSpace ℝ (Fin n))
    (h0 : ‖u0‖ = 1) (h1 : ‖u1‖ = 1) (h2 : ‖u2‖ = 1) (x : Fin 6 → ℝ)
    (hx3 : x 3 = inner ℝ u0 u1) (hx4 : x 4 = inner ℝ u0 u2) (hx5 : x 5 = inner ℝ u1 u2) :
    0 ≤ evalPoly6R (weightDet3 3 4 5) x := by
  have hval : evalPoly6R (weightDet3 3 4 5) x = 1 + 2 * x 3 * x 4 * x 5 - (x 3) ^ 2 - (x 4) ^ 2 - (x 5) ^ 2 := by
    unfold weightDet3; rw [evalPoly6R_normalizePoly]; simp only [evalPoly6R, evalMon6R, monExp]; norm_num; ring
  rw [hval, hx3, hx4, hx5]; exact det3_formula_nonneg u0 u1 u2 h0 h1 h2

theorem isValidMonKey6_iff_lt (k : MonKey6) :
    isValidMonKey6 k = true ↔ k < 2 ^ 48 := by
  unfold isValidMonKey6
  rw [beq_iff_eq, Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_zero_iff_lt (by norm_num)

theorem noByteOverflow_of_deg_le_20 (k1 k2 : MonKey6)
    (hv1 : isValidMonKey6 k1 = true) (hd1 : monDeg6 k1 ≤ 20)
    (hv2 : isValidMonKey6 k2 = true) (hd2 : monDeg6 k2 ≤ 20) :
    noByteOverflow k1 k2 = true := by
  unfold noByteOverflow
  unfold monDeg6 at hd1 hd2
  simp only [hv1, hv2, Bool.and_eq_true, decide_eq_true_eq, true_and]
  omega

private theorem valid_and_deg_add (k1 k2 : MonKey6) (d1 d2 : Nat)
    (hv1 : isValidMonKey6 k1 = true) (hd1 : monDeg6 k1 ≤ d1)
    (hv2 : isValidMonKey6 k2 = true) (hd2 : monDeg6 k2 ≤ d2) (hsum : d1 + d2 ≤ 255) :
    isValidMonKey6 (k1 + k2) = true ∧ monDeg6 (k1 + k2) ≤ d1 + d2 := by
  have hno : noByteOverflow k1 k2 = true := by
    unfold noByteOverflow; unfold monDeg6 at hd1 hd2
    simp only [hv1, hv2, Bool.and_eq_true, decide_eq_true_eq, true_and]; omega
  have he := monExp_add_of_noByteOverflow k1 k2 hno
  have hdeg : monDeg6 (k1 + k2) = monDeg6 k1 + monDeg6 k2 := by
    unfold monDeg6
    rw [he 0 (by decide), he 1 (by decide), he 2 (by decide),
        he 3 (by decide), he 4 (by decide), he 5 (by decide)]
    omega
  have hlt1 : k1 < 2 ^ 48 := (isValidMonKey6_iff_lt k1).mp hv1
  have hlt2 : k2 < 2 ^ 48 := (isValidMonKey6_iff_lt k2).mp hv2
  have h5 : monExp k1 5 + monExp k2 5 < 256 := by unfold monDeg6 at hd1 hd2; omega
  have hvalid : isValidMonKey6 (k1 + k2) = true := by
    rw [isValidMonKey6_iff_lt]
    have h48 : (2 : Nat) ^ 48 = 2 ^ 40 * 256 := by norm_num
    have hq1 : k1 / 2 ^ 40 < 256 := Nat.div_lt_of_lt_mul (by rw [← h48]; exact hlt1)
    have hq2 : k2 / 2 ^ 40 < 256 := Nat.div_lt_of_lt_mul (by rw [← h48]; exact hlt2)
    have hm1 : (k1 / 2 ^ 40) % 256 = k1 / 2 ^ 40 := Nat.mod_eq_of_lt hq1
    have hm2 : (k2 / 2 ^ 40) % 256 = k2 / 2 ^ 40 := Nat.mod_eq_of_lt hq2
    unfold monExp at h5
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hm1, hm2] at h5
    have he5 := he 5 (by decide)
    unfold monExp at he5
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hm1, hm2] at he5
    have hpow40 : (0 : Nat) < 2 ^ 40 := by norm_num
    set q1 := k1 / 2 ^ 40
    set q2 := k2 / 2 ^ 40
    set q12 := (k1 + k2) / 2 ^ 40
    have hdiv_le : q12 ≤ q1 + q2 + 1 := by
      have h1 := Nat.div_add_mod k1 (2 ^ 40)
      have h2 := Nat.div_add_mod k2 (2 ^ 40)
      have hm1' := Nat.mod_lt k1 hpow40
      have hm2' := Nat.mod_lt k2 hpow40
      have hsum_lt : k1 + k2 < 2 ^ 40 * (q1 + q2 + 2) := by
        calc k1 + k2
            = (2 ^ 40 * q1 + k1 % 2 ^ 40) + (2 ^ 40 * q2 + k2 % 2 ^ 40) := by rw [h1, h2]
          _ < (2 ^ 40 * q1 + 2 ^ 40) + (2 ^ 40 * q2 + 2 ^ 40) :=
              Nat.add_lt_add (Nat.add_lt_add_left hm1' _) (Nat.add_lt_add_left hm2' _)
          _ = 2 ^ 40 * (q1 + q2 + 2) := by ring
      exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hsum_lt)
    have hlt256 : q12 < 256 := by
      have h5' : q1 + q2 < 256 := h5
      have hle256 : q12 ≤ 256 := Nat.le_trans hdiv_le (Nat.succ_le_of_lt h5')
      by_cases h256 : q12 = 256
      · have h0 : q12 % 256 = 0 := by rw [h256]
        have hq0 : q1 + q2 = 0 := by rw [← he5]; exact h0
        have hcontr : 256 ≤ 1 := by rw [← h256]; simpa [hq0] using hdiv_le
        exact absurd hcontr (by decide)
      · exact Nat.lt_of_le_of_ne hle256 h256
    have hdm := Nat.div_add_mod (k1 + k2) (2 ^ 40)
    have hmlt := Nat.mod_lt (k1 + k2) hpow40
    have hle255 : q12 ≤ 255 := Nat.lt_succ_iff.mp hlt256
    calc k1 + k2
        = 2 ^ 40 * q12 + (k1 + k2) % 2 ^ 40 := hdm.symm
      _ < 2 ^ 40 * q12 + 2 ^ 40 := Nat.add_lt_add_left hmlt _
      _ ≤ 2 ^ 40 * 255 + 2 ^ 40 := Nat.add_le_add_right (Nat.mul_le_mul_left (2 ^ 40) hle255) _
      _ = 2 ^ 48 := by norm_num
  exact ⟨hvalid, by omega⟩

private theorem insertTerm_deg_le (k : MonKey6) (c : Int) (p : SparseIntPoly) (d : Nat)
    (hk : isValidMonKey6 k = true ∧ monDeg6 k ≤ d)
    (hp : ∀ t ∈ p, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ d) :
    ∀ t ∈ insertTerm k c p, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ d := by
  induction p with
  | nil =>
    unfold insertTerm; split
    · intro _ h; simp at h
    · intro t ht; simp at ht; subst ht; exact hk
  | cons hd tl ih =>
    rcases hd with ⟨k', c'⟩
    have hhd := hp (k', c') (List.Mem.head tl)
    have htl := fun t ht => hp t (List.Mem.tail _ ht)
    unfold insertTerm; dsimp only
    split
    · next hkeq =>
      have he : k = k' := beq_iff_eq.mp hkeq
      subst he
      split
      · exact htl
      · intro t ht; cases ht with | head => exact hk | tail _ h => exact htl t h
    · split
      · split
        · exact hp
        · intro t ht; cases ht with | head => exact hk | tail _ h => exact hp t h
      · intro t ht; cases ht with | head => exact hhd | tail _ h => exact ih htl t h

private theorem normalizePoly_deg_le (p : SparseIntPoly) (d : Nat)
    (hp : ∀ t ∈ p, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ d) :
    ∀ t ∈ normalizePoly p, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ d := by
  have hgen : ∀ (l acc : SparseIntPoly),
      (∀ t ∈ l, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ d) →
      (∀ t ∈ acc, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ d) →
      ∀ t ∈ l.foldl (fun a (k, c) => insertTerm k c a) acc, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ d := by
    intro l; induction l with
    | nil => intro acc _ ha; exact ha
    | cons hd tl ih =>
      rcases hd with ⟨k, c⟩; intro acc hl ha
      simp only [List.foldl_cons]
      exact ih _ (fun t ht => hl t (List.Mem.tail _ ht))
        (insertTerm_deg_le k c acc d (hl (k, c) (List.Mem.head tl)) ha)
  exact hgen p [] hp (fun _ h => by simp at h)

private theorem addPolyFuel_deg_le (fuel : Nat) (p q : SparseIntPoly) (d : Nat)
    (hp : ∀ t ∈ p, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ d)
    (hq : ∀ t ∈ q, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ d) :
    ∀ t ∈ addPolyFuel fuel p q, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ d := by
  induction fuel generalizing p q with
  | zero =>
    intro t ht; unfold addPolyFuel at ht
    rcases List.mem_append.mp ht with h | h
    · exact hp t h
    · exact hq t h
  | succ f ih =>
    cases p with
    | nil => exact hq
    | cons hd1 r1 =>
      cases q with
      | nil => exact hp
      | cons hd2 r2 =>
        rcases hd1 with ⟨k1, c1⟩; rcases hd2 with ⟨k2, c2⟩
        have h1 := hp (k1, c1) (List.Mem.head r1)
        have hr1 := fun t ht => hp t (List.Mem.tail _ ht)
        have h2 := hq (k2, c2) (List.Mem.head r2)
        have hr2 := fun t ht => hq t (List.Mem.tail _ ht)
        unfold addPolyFuel; dsimp only
        split
        · split
          · exact ih r1 r2 hr1 hr2
          · intro t ht; cases ht with | head => exact h1 | tail _ h => exact ih r1 r2 hr1 hr2 t h
        · split
          · intro t ht; cases ht with | head => exact h1 | tail _ h => exact ih r1 ((k2, c2) :: r2) hr1 hq t h
          · intro t ht; cases ht with | head => exact h2 | tail _ h => exact ih ((k1, c1) :: r1) r2 hp hr2 t h

private theorem addPolyNorm_deg_le (p q : SparseIntPoly) (d : Nat)
    (hp : ∀ t ∈ p, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ d)
    (hq : ∀ t ∈ q, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ d) :
    ∀ t ∈ addPolyNorm p q, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ d :=
  addPolyFuel_deg_le _ _ _ d (normalizePoly_deg_le p d hp) (normalizePoly_deg_le q d hq)

private theorem mulPoly_deg_le (p q : SparseIntPoly) (d1 d2 : Nat) (hsum : d1 + d2 ≤ 255)
    (hp : ∀ t ∈ p, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ d1)
    (hq : ∀ t ∈ q, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ d2) :
    ∀ t ∈ mulPoly p q, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ d1 + d2 := by
  have hterm : ∀ k c, (isValidMonKey6 k = true ∧ monDeg6 k ≤ d1) →
      ∀ t ∈ mulTermPoly k c q, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ d1 + d2 := by
    intro k c hk
    unfold mulTermPoly
    split
    · intro _ h; simp at h
    · intro t ht
      rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
      have hu' := hq u hu
      exact valid_and_deg_add k u.1 d1 d2 hk.1 hk.2 hu'.1 hu'.2 hsum
  have hgen : ∀ (l acc : SparseIntPoly),
      (∀ t ∈ l, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ d1) →
      (∀ t ∈ acc, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ d1 + d2) →
      ∀ t ∈ l.foldl (fun a (k, c) => addPoly a (mulTermPoly k c q)) acc,
        isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ d1 + d2 := by
    intro l; induction l with
    | nil => intro acc _ ha; exact ha
    | cons hd tl ih =>
      rcases hd with ⟨k, c⟩; intro acc hl ha
      simp only [List.foldl_cons]
      exact ih _ (fun t ht => hl t (List.Mem.tail _ ht))
        (addPolyFuel_deg_le _ _ _ (d1 + d2) ha (hterm k c (hl (k, c) (List.Mem.head tl))))
  exact hgen p [] hp (fun _ h => by simp at h)

/-- Instantaneous inductive degree bound for `elemSymPoly k ps`: ZERO `decide` needed! -/
private theorem elemSymPoly_deg_le (dp : Nat) (ps : List SparseIntPoly) (k : Nat)
    (hprod : k * dp ≤ 20)
    (hps : ∀ p ∈ ps, ∀ t ∈ p, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ dp) :
    ∀ t ∈ elemSymPoly k ps, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ k * dp := by
  induction ps generalizing k with
  | nil =>
    cases k with
    | zero => intro t ht; simp [elemSymPoly] at ht; subst ht; exact ⟨by decide, by simp [monDeg6, monExp]⟩
    | succ m => intro t ht; simp [elemSymPoly] at ht
  | cons p rest ih =>
    cases k with
    | zero => intro t ht; simp [elemSymPoly] at ht; subst ht; exact ⟨by decide, by simp [monDeg6, monExp]⟩
    | succ m =>
      unfold elemSymPoly
      have hp := hps p (List.Mem.head rest)
      have hrest := fun q hq => hps q (List.Mem.tail p hq)
      have hm_le : m * dp ≤ 20 := by nlinarith
      have h1 := ih m hm_le hrest
      have h2 := ih (m + 1) hprod hrest
      have hmul := mulPoly_deg_le p (elemSymPoly m rest) dp (m * dp) (by nlinarith) hp h1
      have hmul' : ∀ t ∈ mulPoly p (elemSymPoly m rest),
          isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ (m + 1) * dp := fun t ht => by
        have h := hmul t ht
        exact ⟨h.1, by nlinarith⟩
      exact addPolyNorm_deg_le _ _ ((m + 1) * dp) hmul' h2

/-- Fast, general `elemSymPoly` nonnegativity when every factor has degree `≤ dp` and `k * dp ≤ 20`! -/
theorem elemSymPoly_nonneg_fast (dp k : Nat) (ps : List SparseIntPoly) (x : Fin 6 → ℝ)
    (hprod : k * dp ≤ 20)
    (hnn : ∀ p ∈ ps, 0 ≤ evalPoly6R p x)
    (hps : ∀ p ∈ ps, ∀ t ∈ p, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ dp) :
    0 ≤ evalPoly6R (elemSymPoly k ps) x := by
  induction ps generalizing k with
  | nil =>
    cases k with
    | zero => simp [elemSymPoly, evalPoly6R, evalMon6R_zero]
    | succ m => simp [elemSymPoly, evalPoly6R]
  | cons p rest ih =>
    cases k with
    | zero => simp [elemSymPoly, evalPoly6R, evalMon6R_zero]
    | succ m =>
      unfold elemSymPoly
      rw [evalPoly6R_addPolyNorm]
      have hp := hps p (List.Mem.head rest)
      have hrest := fun q hq => hps q (List.Mem.tail p hq)
      have hm_le : m * dp ≤ 20 := by nlinarith
      have hno : ∀ t ∈ p, ∀ u ∈ elemSymPoly m rest, noByteOverflow t.1 u.1 = true := by
        intro t ht u hu
        have h1 := hp t ht
        have h2 := elemSymPoly_deg_le dp rest m hm_le hrest u hu
        exact noByteOverflow_of_deg_le_20 t.1 u.1 h1.1 (by nlinarith) h2.1 (by nlinarith)
      rw [evalPoly6R_mulPoly _ _ x hno]
      exact add_nonneg
        (mul_nonneg (hnn p (List.Mem.head rest)) (ih m hm_le (fun q hq => hnn q (List.Mem.tail p hq)) hrest))
        (ih (m + 1) hprod (fun q hq => hnn q (List.Mem.tail p hq)) hrest)

private abbrev boxes3 : List SparseIntPoly :=
  [weightBoxVarRat 1 3 0, weightBoxVarRat 1 3 1, weightBoxVarRat 1 3 2]

private abbrev boxes4 : List SparseIntPoly :=
  [weightBoxVarRat 1 3 0, weightBoxVarRat 1 3 1, weightBoxVarRat 1 3 2,
   weightBoxVarRat 1 3 3, weightBoxVarRat 1 3 4, weightBoxVarRat 1 3 5]

private abbrev det3s4 : List SparseIntPoly :=
  [weightDet3 0 1 3, weightDet3 0 2 4, weightDet3 1 2 5, weightDet3 3 4 5]

private theorem weightBoxVar_deg2_all :
    (boxes4.all
      (fun p => p.all (fun t => isValidMonKey6 t.1 && decide (monDeg6 t.1 ≤ 2)))) = true := by decide

private theorem weightDet3_deg3_all :
    (det3s4.all
      (fun p => p.all (fun t => isValidMonKey6 t.1 && decide (monDeg6 t.1 ≤ 3)))) = true := by decide

private theorem boxes4_deg_le_2 :
    ∀ p ∈ boxes4, ∀ t ∈ p, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ 2 := by
  intro p hp t ht
  have hsp := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp (List.all_eq_true.mp weightBoxVar_deg2_all p hp) t ht)
  exact ⟨hsp.1, of_decide_eq_true hsp.2⟩

private theorem boxes3_deg_le_2 :
    ∀ p ∈ boxes3, ∀ t ∈ p, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ 2 := by
  intro p hp t ht
  have hmem6 : p ∈ boxes4 := by
    simp only [boxes3, boxes4, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    rcases hp with rfl | rfl | rfl <;> simp
  exact boxes4_deg_le_2 p hmem6 t ht

private theorem det3s4_deg_le_3 :
    ∀ p ∈ det3s4, ∀ t ∈ p, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ 3 := by
  intro p hp t ht
  have hsp := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp (List.all_eq_true.mp weightDet3_deg3_all p hp) t ht)
  exact ⟨hsp.1, of_decide_eq_true hsp.2⟩

private theorem boxes4_nonneg_R {n : ℕ} (u0 u1 u2 u3 : EuclideanSpace ℝ (Fin n))
    (h0 : ‖u0‖ = 1) (h1 : ‖u1‖ = 1) (h2 : ‖u2‖ = 1) (h3 : ‖u3‖ = 1)
    (hip01 : inner ℝ u0 u1 ≤ (1 : ℝ) / 3) (hip02 : inner ℝ u0 u2 ≤ (1 : ℝ) / 3)
    (hip03 : inner ℝ u0 u3 ≤ (1 : ℝ) / 3) (hip12 : inner ℝ u1 u2 ≤ (1 : ℝ) / 3)
    (hip13 : inner ℝ u1 u3 ≤ (1 : ℝ) / 3) (hip23 : inner ℝ u2 u3 ≤ (1 : ℝ) / 3)
    (x : Fin 6 → ℝ)
    (hx0 : x 0 = inner ℝ u0 u1) (hx1 : x 1 = inner ℝ u0 u2) (hx2 : x 2 = inner ℝ u0 u3)
    (hx3 : x 3 = inner ℝ u1 u2) (hx4 : x 4 = inner ℝ u1 u3) (hx5 : x 5 = inner ℝ u2 u3) :
    ∀ p ∈ boxes4, 0 ≤ evalPoly6R p x := by
  intro p hp; simp only [boxes4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact weightBoxVarRat_nonneg_R 1 3 (by decide) 0 x
      (by rw [hx0]; exact (abs_le.mp (inner_abs_le_one h0 h1)).1) (by rw [hx0]; simpa using hip01)
  · exact weightBoxVarRat_nonneg_R 1 3 (by decide) 1 x
      (by rw [hx1]; exact (abs_le.mp (inner_abs_le_one h0 h2)).1) (by rw [hx1]; simpa using hip02)
  · exact weightBoxVarRat_nonneg_R 1 3 (by decide) 2 x
      (by rw [hx2]; exact (abs_le.mp (inner_abs_le_one h0 h3)).1) (by rw [hx2]; simpa using hip03)
  · exact weightBoxVarRat_nonneg_R 1 3 (by decide) 3 x
      (by rw [hx3]; exact (abs_le.mp (inner_abs_le_one h1 h2)).1) (by rw [hx3]; simpa using hip12)
  · exact weightBoxVarRat_nonneg_R 1 3 (by decide) 4 x
      (by rw [hx4]; exact (abs_le.mp (inner_abs_le_one h1 h3)).1) (by rw [hx4]; simpa using hip13)
  · exact weightBoxVarRat_nonneg_R 1 3 (by decide) 5 x
      (by rw [hx5]; exact (abs_le.mp (inner_abs_le_one h2 h3)).1) (by rw [hx5]; simpa using hip23)

private theorem det3s4_nonneg_R {n : ℕ} (u0 u1 u2 u3 : EuclideanSpace ℝ (Fin n))
    (h0 : ‖u0‖ = 1) (h1 : ‖u1‖ = 1) (h2 : ‖u2‖ = 1) (h3 : ‖u3‖ = 1)
    (x : Fin 6 → ℝ)
    (hx0 : x 0 = inner ℝ u0 u1) (hx1 : x 1 = inner ℝ u0 u2) (hx2 : x 2 = inner ℝ u0 u3)
    (hx3 : x 3 = inner ℝ u1 u2) (hx4 : x 4 = inner ℝ u1 u3) (hx5 : x 5 = inner ℝ u2 u3) :
    ∀ p ∈ det3s4, 0 ≤ evalPoly6R p x := by
  intro p hp; simp only [det3s4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact weightDet3_013_nonneg_R u0 u1 u2 h0 h1 h2 x hx0 hx1 hx3
  · exact weightDet3_024_nonneg_R u0 u1 u3 h0 h1 h3 x hx0 hx2 hx4
  · exact weightDet3_125_nonneg_R u0 u2 u3 h0 h2 h3 x hx1 hx2 hx5
  · exact weightDet3_345_nonneg_R u1 u2 u3 h1 h2 h3 x hx3 hx4 hx5

theorem canonicalWeight2_nonneg_R {n : ℕ} (u0 u1 : EuclideanSpace ℝ (Fin n))
    (h0 : ‖u0‖ = 1) (h1 : ‖u1‖ = 1) (hip : inner ℝ u0 u1 ≤ (1 : ℝ) / 3)
    (x : Fin 6 → ℝ) (hx0 : x 0 = inner ℝ u0 u1) (idx : Nat) :
    0 ≤ evalPoly6R (canonicalWeight2 idx) x := by
  unfold canonicalWeight2 canonicalWeight2Rat
  split
  · exact weightConst1_nonneg_R x
  · have habs : |x 0| ≤ 1 := by rw [hx0]; exact inner_abs_le_one h0 h1
    exact weightBoxVarRat_nonneg_R 1 3 (by decide) 0 x (abs_le.mp habs).1 (by rw [hx0]; simpa using hip)
  · simp [evalPoly6R]

theorem canonicalWeight3_nonneg_R {n : ℕ} (u0 u1 u2 : EuclideanSpace ℝ (Fin n))
    (h0 : ‖u0‖ = 1) (h1 : ‖u1‖ = 1) (h2 : ‖u2‖ = 1)
    (hip01 : inner ℝ u0 u1 ≤ (1 : ℝ) / 3)
    (hip02 : inner ℝ u0 u2 ≤ (1 : ℝ) / 3)
    (hip12 : inner ℝ u1 u2 ≤ (1 : ℝ) / 3)
    (x : Fin 6 → ℝ)
    (hx0 : x 0 = inner ℝ u0 u1) (hx1 : x 1 = inner ℝ u0 u2) (hx2 : x 2 = inner ℝ u1 u2)
    (idx : Nat) :
    0 ≤ evalPoly6R (canonicalWeight3 idx) x := by
  have hbox_nn : ∀ p ∈ boxes3, 0 ≤ evalPoly6R p x := by
    intro p hp; simp only [boxes3, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact weightBoxVarRat_nonneg_R 1 3 (by decide) 0 x
        (by rw [hx0]; exact (abs_le.mp (inner_abs_le_one h0 h1)).1) (by rw [hx0]; simpa using hip01)
    · exact weightBoxVarRat_nonneg_R 1 3 (by decide) 1 x
        (by rw [hx1]; exact (abs_le.mp (inner_abs_le_one h0 h2)).1) (by rw [hx1]; simpa using hip02)
    · exact weightBoxVarRat_nonneg_R 1 3 (by decide) 2 x
        (by rw [hx2]; exact (abs_le.mp (inner_abs_le_one h1 h2)).1) (by rw [hx2]; simpa using hip12)
  unfold canonicalWeight3 canonicalWeight3Rat
  dsimp only
  split
  · exact weightConst1_nonneg_R x
  · exact weightDet3_012_nonneg_R u0 u1 u2 h0 h1 h2 x hx0 hx1 hx2
  · exact elemSymPoly_nonneg_fast 2 1 boxes3 x (by omega) hbox_nn boxes3_deg_le_2
  · exact elemSymPoly_nonneg_fast 2 2 boxes3 x (by omega) hbox_nn boxes3_deg_le_2
  · exact elemSymPoly_nonneg_fast 2 3 boxes3 x (by omega) hbox_nn boxes3_deg_le_2
  · simp [evalPoly6R]

theorem canonicalWeight4_nonneg_R {n : ℕ} (u0 u1 u2 u3 : EuclideanSpace ℝ (Fin n))
    (h0 : ‖u0‖ = 1) (h1 : ‖u1‖ = 1) (h2 : ‖u2‖ = 1) (h3 : ‖u3‖ = 1)
    (hip01 : inner ℝ u0 u1 ≤ (1 : ℝ) / 3) (hip02 : inner ℝ u0 u2 ≤ (1 : ℝ) / 3)
    (hip03 : inner ℝ u0 u3 ≤ (1 : ℝ) / 3) (hip12 : inner ℝ u1 u2 ≤ (1 : ℝ) / 3)
    (hip13 : inner ℝ u1 u3 ≤ (1 : ℝ) / 3) (hip23 : inner ℝ u2 u3 ≤ (1 : ℝ) / 3)
    (x : Fin 6 → ℝ)
    (hx0 : x 0 = inner ℝ u0 u1) (hx1 : x 1 = inner ℝ u0 u2) (hx2 : x 2 = inner ℝ u0 u3)
    (hx3 : x 3 = inner ℝ u1 u2) (hx4 : x 4 = inner ℝ u1 u3) (hx5 : x 5 = inner ℝ u2 u3)
    (idx : Nat) :
    0 ≤ evalPoly6R (canonicalWeight4 idx) x := by
  have hbox_nn := boxes4_nonneg_R u0 u1 u2 u3 h0 h1 h2 h3 hip01 hip02 hip03 hip12 hip13 hip23 x
    hx0 hx1 hx2 hx3 hx4 hx5
  have hdet3_nn := det3s4_nonneg_R u0 u1 u2 u3 h0 h1 h2 h3 x hx0 hx1 hx2 hx3 hx4 hx5
  unfold canonicalWeight4 canonicalWeight4Rat
  dsimp only
  split
  · exact weightConst1_nonneg_R x
  · exact weightDet4_nonneg_R u0 u1 u2 u3 h0 h1 h2 h3 x hx0 hx1 hx2 hx3 hx4 hx5
  · exact elemSymPoly_nonneg_fast 2 1 boxes4 x (by omega) hbox_nn boxes4_deg_le_2
  · exact elemSymPoly_nonneg_fast 2 2 boxes4 x (by omega) hbox_nn boxes4_deg_le_2
  · exact elemSymPoly_nonneg_fast 2 3 boxes4 x (by omega) hbox_nn boxes4_deg_le_2
  · exact elemSymPoly_nonneg_fast 2 4 boxes4 x (by omega) hbox_nn boxes4_deg_le_2
  · exact elemSymPoly_nonneg_fast 2 5 boxes4 x (by omega) hbox_nn boxes4_deg_le_2
  · exact elemSymPoly_nonneg_fast 2 6 boxes4 x (by omega) hbox_nn boxes4_deg_le_2
  · exact elemSymPoly_nonneg_fast 3 1 det3s4 x (by omega) hdet3_nn det3s4_deg_le_3
  · exact elemSymPoly_nonneg_fast 3 2 det3s4 x (by omega) hdet3_nn det3s4_deg_le_3
  · exact elemSymPoly_nonneg_fast 3 3 det3s4 x (by omega) hdet3_nn det3s4_deg_le_3
  · exact elemSymPoly_nonneg_fast 3 4 det3s4 x (by omega) hdet3_nn det3s4_deg_le_3
  · simp [evalPoly6R]

/-! ## 2. `G4` Bucket Quadratic Forms (`quadFormMvPoly`) ↔ `exactMultiPairLane` -/

/-- The exact real polynomial `∑_{i, j < s} (R R^T)_{i,j} * basis(i) * basis(j)` in `MvPolynomial (Fin 6) ℝ`. -/
noncomputable def quadFormMvPoly (s : Nat) (F : ChunkedTriFactor) (basis : Nat → SparseIntPoly) :
    MvPolynomial (Fin 6) ℝ :=
  ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s,
    MvPolynomial.C ((sumFin F.dim (fun k => F.getEntry i k * F.getEntry j k) : Int) : ℝ) *
      (toMvPolyR (basis i) * toMvPolyR (basis j))

theorem eval_quadFormMvPoly (s : Nat) (F : ChunkedTriFactor) (basis : Nat → SparseIntPoly)
    (x : Fin 6 → ℝ) :
    MvPolynomial.eval x (quadFormMvPoly s F basis) =
    ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s,
      evalPoly6R (basis i) x *
      ((sumFin F.dim (fun k => F.getEntry i k * F.getEntry j k) : Int) : ℝ) *
      evalPoly6R (basis j) x := by
  unfold quadFormMvPoly
  simp only [map_sum, map_mul, MvPolynomial.eval_C]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [eval_toMvPolyR (basis i) x, eval_toMvPolyR (basis j) x]
  ring

theorem eval_quadFormMvPoly_nonneg (s : Nat) (F : ChunkedTriFactor) (basis : Nat → SparseIntPoly)
    (hdim : s = F.dim) (x : Fin 6 → ℝ) :
    0 ≤ MvPolynomial.eval x (quadFormMvPoly s F basis) := by
  rw [eval_quadFormMvPoly s F basis x, hdim]
  exact factor_quadform_nonneg_R F.dim F.getEntry (fun i => evalPoly6R (basis i) x)

/-- Extract ALL `(1, entries1, entries2)` pairs from `g4Buckets` whose outer keys satisfy
    `k1 + k2 == targetG4Key` (100% immune to omitted-pair forgery!). -/
def g4PairsForTarget (g4Buckets : List (Nat × List G4MonEntry)) (targetG4Key : Nat) :
    List (Nat × List G4MonEntry × List G4MonEntry) :=
  g4Buckets.flatMap fun (k1, e1) =>
    g4Buckets.filterMap fun (k2, e2) =>
      if k1 + k2 == targetG4Key then some (1, e1, e2) else none

def isValidG4Key (k : Nat) : Bool :=
  isValidMonKey6 k && decide (monExp k 0 = 0) && decide (monExp k 1 = 0)

def checkG4BucketsValid (s maxDegB : Nat) (g4Buckets : List (Nat × List G4MonEntry)) : Bool :=
  decide (maxDegB ≤ 10) &&
  g4Buckets.all fun (g4Key, entries) =>
    isValidG4Key g4Key &&
    entries.all fun (e0, e1, colP) =>
      decide (e0 + e1 + monDeg6 g4Key ≤ maxDegB) &&
      colP.all fun (r, _) => decide (r < s)

noncomputable def bucketEntryMvPoly (g4Key : Nat) (entry : G4MonEntry) (row : Nat) :
    MvPolynomial (Fin 6) ℝ :=
  let (e0, e1, colP) := entry
  let mk := mkG4MonKey g4Key e0 e1
  (colP.map fun (r, c) => if r == row then MvPolynomial.monomial (monToFinsupp mk) (c : ℝ) else 0).sum

noncomputable def bucketBasisMvPoly (g4Buckets : List (Nat × List G4MonEntry)) (row : Nat) :
    MvPolynomial (Fin 6) ℝ :=
  (g4Buckets.map fun (g4Key, entries) =>
    (entries.map fun e => bucketEntryMvPoly g4Key e row).sum).sum

private theorem list_sum_map_coeff {α : Type*} (l : List α) (f : α → MvPolynomial (Fin 6) ℝ) (m : Fin 6 →₀ ℕ) :
    (l.map f).sum.coeff m = (l.map fun a => (f a).coeff m).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [AddMonoidAlgebra.coeff_add, ih]

private theorem list_sum_map_eval {α : Type*} (l : List α) (f : α → MvPolynomial (Fin 6) ℝ) (x : Fin 6 → ℝ) :
    MvPolynomial.eval x (l.map f).sum = (l.map fun a => MvPolynomial.eval x (f a)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [map_add, ih]

private theorem list_sum_map_mul_left_mv {α : Type*} (l : List α) (p : MvPolynomial (Fin 6) ℝ)
    (f : α → MvPolynomial (Fin 6) ℝ) :
    p * (l.map f).sum = (l.map fun a => p * f a).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [mul_add, ih]

private theorem list_sum_map_mul_right_mv {α : Type*} (l : List α) (p : MvPolynomial (Fin 6) ℝ)
    (f : α → MvPolynomial (Fin 6) ℝ) :
    (l.map f).sum * p = (l.map fun a => f a * p).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [add_mul, ih]

private theorem list_sum_map_add_R2 {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]; ring

private theorem list_sum_map_mul_R_left {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]; ring

private theorem list_sum_map_swap {α β : Type*} (la : List α) (lb : List β) (f : α → β → ℝ) :
    (la.map fun a => (lb.map fun b => f a b).sum).sum =
    (lb.map fun b => (la.map fun a => f a b).sum).sum := by
  induction la with
  | nil => simp
  | cons a t ih => simp [ih]

private theorem list_sum_finset_range_swap {α : Type*} (s : Nat) (l : List α) (f : Nat → α → ℝ) :
    ∑ i ∈ Finset.range s, (l.map fun a => f i a).sum =
    (l.map fun a => ∑ i ∈ Finset.range s, f i a).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [Finset.sum_add_distrib, ih]

private theorem eval_reconstructBasisFromBuckets (s : Nat) (g4Buckets : List (Nat × List G4MonEntry))
    (row : Nat) (_hvalid : ∀ b ∈ g4Buckets, isValidG4Key b.1 = true ∧
      ∀ e ∈ b.2, e.1 < 256 ∧ e.2.1 < 256) (x : Fin 6 → ℝ) :
    evalPoly6R (reconstructBasisFromBuckets s g4Buckets row) x =
    MvPolynomial.eval x (bucketBasisMvPoly g4Buckets row) := by
  unfold reconstructBasisFromBuckets
  rw [evalPoly6R_normalizePoly]
  have hcol : ∀ (mk : MonKey6) (colP : List (Nat × Int)) (acc : SparseIntPoly),
      evalPoly6R (colP.foldl (fun a (r, c) => if r == row then (mk, c) :: a else a) acc) x =
      evalPoly6R acc x +
      (colP.map fun (r, c) => MvPolynomial.eval x (if r == row then MvPolynomial.monomial (monToFinsupp mk) (c : ℝ) else 0)).sum := by
    intro mk colP; induction colP with
    | nil => intro acc; simp
    | cons hd tl ih =>
      rcases hd with ⟨r, c⟩; intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      by_cases hr : (r == row) = true
      · simp only [hr, ite_true, evalPoly6R]
        have hmon : MvPolynomial.eval x (MvPolynomial.monomial (monToFinsupp mk) (c : ℝ)) = (c : ℝ) * evalMon6R x mk := by
          have h1 := eval_toMvPolyR [(mk, c)] x
          simpa [toMvPolyR, evalPoly6R] using h1
        rw [hmon]; ring
      · simp [hr]
  have hent : ∀ (g4Key : Nat) (entries : List G4MonEntry) (acc : SparseIntPoly),
      evalPoly6R (entries.foldl (fun a (e0, e1, colP) =>
        let mk := mkG4MonKey g4Key e0 e1
        colP.foldl (fun a3 (r, c) => if r == row then (mk, c) :: a3 else a3) a) acc) x =
      evalPoly6R acc x +
      (entries.map fun e => MvPolynomial.eval x (bucketEntryMvPoly g4Key e row)).sum := by
    intro g4Key entries; induction entries with
    | nil => intro acc; simp
    | cons e tl ih =>
      rcases e with ⟨e0, e1, colP⟩; intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, hcol _ colP acc]
      unfold bucketEntryMvPoly; rw [list_sum_map_eval]; ring
  have hbk : ∀ (bks : List (Nat × List G4MonEntry)) (acc : SparseIntPoly),
      evalPoly6R (bks.foldl (fun a (g4Key, entries) =>
        entries.foldl (fun a2 (e0, e1, colP) =>
          let mk := mkG4MonKey g4Key e0 e1
          colP.foldl (fun a3 (r, c) => if r == row then (mk, c) :: a3 else a3) a2) a) acc) x =
      evalPoly6R acc x + MvPolynomial.eval x (bucketBasisMvPoly bks row) := by
    intro bks; induction bks with
    | nil => intro acc; simp [bucketBasisMvPoly]
    | cons b tl ih =>
      rcases b with ⟨g4Key, entries⟩; intro acc
      simp only [List.foldl_cons]
      rw [ih, hent g4Key entries acc]
      unfold bucketBasisMvPoly
      simp only [List.map_cons, List.sum_cons, map_add, list_sum_map_eval]; ring
  have h0 := hbk g4Buckets []
  simpa [evalPoly6R] using h0

theorem toMvPolyR_eq_bucketBasisMvPoly (s maxDegB : Nat)
    (g4Buckets : List (Nat × List G4MonEntry)) (basis : Nat → SparseIntPoly)
    (hmatch : checkBucketsMatchBasis s g4Buckets basis = true)
    (hbk_valid : checkG4BucketsValid s maxDegB g4Buckets = true)
    (i : Nat) (hi : i < s) :
    toMvPolyR (basis i) = bucketBasisMvPoly g4Buckets i := by
  have hv : ∀ b ∈ g4Buckets, isValidG4Key b.1 = true ∧ ∀ e ∈ b.2, e.1 < 256 ∧ e.2.1 < 256 := by
    unfold checkG4BucketsValid at hbk_valid
    have hsp := Bool.and_eq_true _ _ |>.mp hbk_valid
    have hdeg10 : maxDegB ≤ 10 := of_decide_eq_true hsp.1
    intro b hb
    have hb1 := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsp.2 b hb)
    refine ⟨hb1.1, fun e he => ?_⟩
    have he1 := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hb1.2 e he)
    have hle : e.1 + e.2.1 + monDeg6 b.1 ≤ maxDegB := of_decide_eq_true he1.1
    omega
  apply MvPolynomial.funext
  intro x
  rw [eval_toMvPolyR (basis i) x, ← evalPoly6R_normalizePoly,
      ← checkBucketsMatchBasis_sound s g4Buckets basis hmatch i hi,
      eval_reconstructBasisFromBuckets s g4Buckets i hv x]

private theorem isValidG4Key_props (k : Nat) (hk : isValidG4Key k = true) :
    isValidMonKey6 k = true ∧ k < 2 ^ 48 ∧ monExp k 0 = 0 ∧ monExp k 1 = 0 ∧ k % 65536 = 0 := by
  unfold isValidG4Key at hk
  have h1 := Bool.and_eq_true _ _ |>.mp hk
  have h2 := Bool.and_eq_true _ _ |>.mp h1.1
  have hlt : k < 2 ^ 48 := (isValidMonKey6_iff_lt k).mp h2.1
  have hz0 : monExp k 0 = 0 := of_decide_eq_true h2.2
  have hz1 : monExp k 1 = 0 := of_decide_eq_true h1.2
  have hmod : k % 65536 = 0 := by
    have ha : k % 256 = 0 := by simpa [monExp] using hz0
    have hb : (k / 256) % 256 = 0 := by
      unfold monExp at hz1; rw [Nat.shiftRight_eq_div_pow] at hz1; simpa using hz1
    omega
  exact ⟨h2.1, hlt, hz0, hz1, hmod⟩

private theorem mkG4MonKey_monExp (k e0 e1 : Nat)
    (hk : isValidG4Key k = true) (he0 : e0 < 256) (he1 : e1 < 256) :
    isValidMonKey6 (mkG4MonKey k e0 e1) = true ∧
    monExp (mkG4MonKey k e0 e1) 0 = e0 ∧
    monExp (mkG4MonKey k e0 e1) 1 = e1 ∧
    ∀ r : Nat, r < 6 → 2 ≤ r → monExp (mkG4MonKey k e0 e1) r = monExp k r := by
  rcases isValidG4Key_props k hk with ⟨_, hlt, _, _, hmod⟩
  have hsh1 : e1 <<< 8 = e1 * 256 := Nat.shiftLeft_eq e1 8
  have hval : isValidMonKey6 (mkG4MonKey k e0 e1) = true := by
    rw [isValidMonKey6_iff_lt]; unfold mkG4MonKey; rw [hsh1]
    have h48 : (2 : Nat) ^ 48 = 65536 * 2 ^ 32 := by norm_num
    have hk_eq : k = 65536 * (k / 65536) := by omega
    have hq : k / 65536 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by rw [← h48]; exact hlt)
    have hq_le : k / 65536 ≤ 2 ^ 32 - 1 := by omega
    calc e0 + e1 * 256 + k
        = e0 + e1 * 256 + 65536 * (k / 65536) := by conv_lhs => rw [hk_eq]
      _ ≤ 255 + 255 * 256 + 65536 * (2 ^ 32 - 1) := by
          have := Nat.mul_le_mul_left 65536 hq_le; omega
      _ < 2 ^ 48 := by norm_num
  have h0 : monExp (mkG4MonKey k e0 e1) 0 = e0 := by
    unfold monExp mkG4MonKey; rw [Nat.shiftRight_eq_div_pow, hsh1]; simp; omega
  have h1 : monExp (mkG4MonKey k e0 e1) 1 = e1 := by
    unfold monExp mkG4MonKey; rw [Nat.shiftRight_eq_div_pow, hsh1]
    have h28 : (2 : Nat) ^ (8 * 1) = 256 := by norm_num
    rw [h28]; omega
  refine ⟨hval, h0, h1, fun r hr_lt hr => ?_⟩
  unfold monExp mkG4MonKey
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hsh1]
  have hdiv_ge : ∀ m, 65536 ∣ m → 0 < m → (e0 + e1 * 256 + k) / m = k / m := fun m hd hm => by
    rcases hd with ⟨q, rfl⟩
    have hlow : e0 + e1 * 256 < 65536 := by omega
    have hk_eq : k = 65536 * (k / 65536) := by omega
    rw [Nat.add_comm (e0 + e1 * 256) k, hk_eq]
    have h1' : (65536 * (k / 65536) + (e0 + e1 * 256)) / (65536 * q) = (k / 65536) / q := by
      rw [← Nat.div_div_eq_div_mul, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlow, Nat.add_zero]
    have h2' : (65536 * (k / 65536)) / (65536 * q) = (k / 65536) / q := by
      rw [← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by omega)]
    rw [h1', h2']
  have hdvd : 65536 ∣ 2 ^ (8 * r) := by
    have h16 : 16 ≤ 8 * r := by omega
    have : 65536 = 2 ^ 16 := by norm_num
    rw [this]; exact Nat.pow_dvd_pow 2 h16
  rw [hdiv_ge (2 ^ (8 * r)) hdvd (Nat.two_pow_pos _)]

private theorem mkG4MonKey_add_eq (k1 k2 : Nat) (e0 a0 e1 a1 : Nat)
    (hk1 : isValidG4Key k1 = true) (hk2 : isValidG4Key k2 = true)
    (hd1 : e0 + e1 + monDeg6 k1 ≤ 10) (hd2 : a0 + a1 + monDeg6 k2 ≤ 10) :
    monToFinsupp (mkG4MonKey k1 e0 e1) + monToFinsupp (mkG4MonKey k2 a0 a1) =
    monToFinsupp (mkG4MonKey (k1 + k2) (e0 + a0) (e1 + a1)) := by
  rcases isValidG4Key_props k1 hk1 with ⟨hv1, _, hz10, hz11, _⟩
  rcases isValidG4Key_props k2 hk2 with ⟨hv2, _, hz20, hz21, _⟩
  have hno_k : noByteOverflow k1 k2 = true := noByteOverflow_of_deg_le_20 k1 k2 hv1 (by omega) hv2 (by omega)
  have hek := monExp_add_of_noByteOverflow k1 k2 hno_k
  have hv12 := (valid_and_deg_add k1 k2 10 10 hv1 (by omega) hv2 (by omega) (by omega)).1
  have hk12 : isValidG4Key (k1 + k2) = true := by
    unfold isValidG4Key
    simp only [hv12, Bool.and_eq_true, decide_eq_true_eq, true_and,
      hek 0 (by decide), hek 1 (by decide), hz10, hz11, hz20, hz21]
  have hm1 := mkG4MonKey_monExp k1 e0 e1 hk1 (by omega) (by omega)
  have hm2 := mkG4MonKey_monExp k2 a0 a1 hk2 (by omega) (by omega)
  have hm12 := mkG4MonKey_monExp (k1 + k2) (e0 + a0) (e1 + a1) hk12 (by omega) (by omega)
  ext r
  simp only [Finsupp.add_apply, monToFinsupp_apply]
  fin_cases r
  · dsimp only; rw [hm1.2.1, hm2.2.1, hm12.2.1]
  · dsimp only; rw [hm1.2.2.1, hm2.2.2.1, hm12.2.2.1]
  · dsimp only; rw [hm1.2.2.2 2 (by decide) (by decide), hm2.2.2.2 2 (by decide) (by decide), hm12.2.2.2 2 (by decide) (by decide), hek 2 (by decide)]
  · dsimp only; rw [hm1.2.2.2 3 (by decide) (by decide), hm2.2.2.2 3 (by decide) (by decide), hm12.2.2.2 3 (by decide) (by decide), hek 3 (by decide)]
  · dsimp only; rw [hm1.2.2.2 4 (by decide) (by decide), hm2.2.2.2 4 (by decide) (by decide), hm12.2.2.2 4 (by decide) (by decide), hek 4 (by decide)]
  · dsimp only; rw [hm1.2.2.2 5 (by decide) (by decide), hm2.2.2.2 5 (by decide) (by decide), hm12.2.2.2 5 (by decide) (by decide), hek 5 (by decide)]

private theorem mkG4MonKey_inj_decomp (k1 k2 : Nat) (e0 e1 a0 a1 : Nat)
    (hk1 : isValidG4Key k1 = true) (hk2 : isValidG4Key k2 = true)
    (he0 : e0 < 256) (he1 : e1 < 256) (ha0 : a0 < 256) (ha1 : a1 < 256) :
    monToFinsupp (mkG4MonKey k1 e0 e1) = monToFinsupp (mkG4MonKey k2 a0 a1) ↔
    k1 = k2 ∧ e0 = a0 ∧ e1 = a1 := by
  have hm1 := mkG4MonKey_monExp k1 e0 e1 hk1 he0 he1
  have hm2 := mkG4MonKey_monExp k2 a0 a1 hk2 ha0 ha1
  constructor
  · intro heq
    have hmeq : mkG4MonKey k1 e0 e1 = mkG4MonKey k2 a0 a1 :=
      monToFinsupp_injective_valid hm1.1 hm2.1 heq
    have he0_eq : e0 = a0 := by rw [← hm1.2.1, hmeq, hm2.2.1]
    have he1_eq : e1 = a1 := by rw [← hm1.2.2.1, hmeq, hm2.2.2.1]
    have hk_eq : k1 = k2 := by
      unfold mkG4MonKey at hmeq
      rw [he0_eq, he1_eq] at hmeq
      exact Nat.add_left_cancel hmeq
    exact ⟨hk_eq, he0_eq, he1_eq⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private theorem triIndex_inj_le (d1 y1 d2 y2 : Nat) (h1 : y1 ≤ d1) (h2 : y2 ≤ d2) :
    triIndex d1 y1 = triIndex d2 y2 ↔ d1 = d2 ∧ y1 = y2 := by
  constructor
  · intro heq
    unfold triIndex at heq
    have hlt : ∀ a b, a < b → a * (a + 1) / 2 + a < b * (b + 1) / 2 := by
      intro a b hab
      have h1 : a + 1 ≤ b := hab
      have h2 : (a + 1) * (a + 2) ≤ b * (b + 1) := Nat.mul_le_mul h1 (by omega)
      have h3 : (a + 1) * (a + 2) / 2 ≤ b * (b + 1) / 2 := Nat.div_le_div_right h2
      have h4 : a * (a + 1) + 2 * a + 2 = (a + 1) * (a + 2) := by ring
      omega
    have hd : d1 = d2 := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := hlt d1 d2 h; omega
      · have := hlt d2 d1 h; omega
    subst hd; exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem exactPairSum_eq_sum (M : Nat → Nat → Int) (colP1 colP2 : List (Nat × Int)) :
    ((exactPairSum M colP1 colP2 : Int) : ℝ) =
    (colP1.map fun (r1, c1) => (colP2.map fun (r2, c2) =>
      ((c1 * c2 * M r1 r2 : Int) : ℝ)).sum).sum := by
  have hcol2 : ∀ (r1 : Nat) (c1 : Int) (cp2 : List (Nat × Int)) (a : Int),
      ((cp2.foldl (fun acc (r2, c2) => acc + c1 * c2 * M r1 r2) a : Int) : ℝ) =
      (a : ℝ) + (cp2.map fun (r2, c2) => ((c1 * c2 * M r1 r2 : Int) : ℝ)).sum := by
    intro r1 c1 cp2; induction cp2 with
    | nil => intro a; simp
    | cons p tl ih =>
      rcases p with ⟨r2, c2⟩; intro a
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Int.cast_add]; ring
  have hcol1 : ∀ (cp1 : List (Nat × Int)) (a : Int),
      ((cp1.foldl (fun acc1 (r1, c1) =>
        acc1 + colP2.foldl (fun acc2 (r2, c2) => acc2 + c1 * c2 * M r1 r2) 0) a : Int) : ℝ) =
      (a : ℝ) + (cp1.map fun (r1, c1) => (colP2.map fun (r2, c2) =>
        ((c1 * c2 * M r1 r2 : Int) : ℝ)).sum).sum := by
    intro cp1; induction cp1 with
    | nil => intro a; simp
    | cons p tl ih =>
      rcases p with ⟨r1, c1⟩; intro a
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Int.cast_add, hcol2]
      simp only [Int.cast_zero, zero_add]; ring
  unfold exactPairSum
  have h0 := hcol1 colP1 0
  simpa using h0

/-- **Master `G4` Bucket Quadratic-Form Coefficient Theorem (`coeff_quadFormMvPoly_eq_exactMultiPairLane`):**
    Links `(quadFormMvPoly s F basis).coeff (monToFinsupp (mkG4MonKey targetG4Key te0 te1))`
    DIRECTLY to `exactMultiPairLane M canonMask (triIndex (te0 + te1) te1) (g4PairsForTarget g4Buckets targetG4Key)`! -/
theorem coeff_quadFormMvPoly_eq_exactMultiPairLane (s maxDegB : Nat)
    (F : ChunkedTriFactor) (g4Buckets : List (Nat × List G4MonEntry))
    (basis : Nat → SparseIntPoly)
    (hmatch : checkBucketsMatchBasis s g4Buckets basis = true)
    (hbk_valid : checkG4BucketsValid s maxDegB g4Buckets = true)
    (targetG4Key te0 te1 canonMask : Nat)
    (htg4 : isValidG4Key targetG4Key = true) (hte : te0 + te1 ≤ 20)
    (hmask : ((canonMask >>> triIndex (te0 + te1) te1) &&& 1) == 1) :
    (quadFormMvPoly s F basis).coeff (monToFinsupp (mkG4MonKey targetG4Key te0 te1)) =
    (exactMultiPairLane (fun i j => sumFin F.dim (fun k => F.getEntry i k * F.getEntry j k))
      canonMask (triIndex (te0 + te1) te1) (g4PairsForTarget g4Buckets targetG4Key) : ℝ) := by
  let M : Nat → Nat → Int := fun i j => sumFin F.dim (fun k => F.getEntry i k * F.getEntry j k)
  let tlane := triIndex (te0 + te1) te1
  have hsp_bk := Bool.and_eq_true _ _ |>.mp hbk_valid
  have hmax10 : maxDegB ≤ 10 := of_decide_eq_true hsp_bk.1
  have hbk_all := List.all_eq_true.mp hsp_bk.2
  have hQ_eq : quadFormMvPoly s F basis =
      ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s,
        MvPolynomial.C ((M i j : Int) : ℝ) * (bucketBasisMvPoly g4Buckets i * bucketBasisMvPoly g4Buckets j) := by
    unfold quadFormMvPoly
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [toMvPolyR_eq_bucketBasisMvPoly s maxDegB g4Buckets basis hmatch hbk_valid i (Finset.mem_range.mp hi),
        toMvPolyR_eq_bucketBasisMvPoly s maxDegB g4Buckets basis hmatch hbk_valid j (Finset.mem_range.mp hj)]
  rw [hQ_eq]
  set tgt := monToFinsupp (mkG4MonKey targetG4Key te0 te1)
  have hcoeff_ij : ∀ i j,
      (MvPolynomial.C ((M i j : Int) : ℝ) *
        (bucketBasisMvPoly g4Buckets i * bucketBasisMvPoly g4Buckets j)).coeff tgt =
      (g4Buckets.map fun (k1, e1) =>
        (g4Buckets.map fun (k2, e2) =>
          (e1.map fun (a0, a1, colP1) =>
            (e2.map fun (b0, b1, colP2) =>
              if monToFinsupp (mkG4MonKey k1 a0 a1) + monToFinsupp (mkG4MonKey k2 b0 b1) = tgt then
                (colP1.map fun (r1, c1) =>
                  (colP2.map fun (r2, c2) =>
                    if r1 == i && r2 == j then
                      ((M i j : Int) : ℝ) * ((c1 : ℝ) * (c2 : ℝ))
                    else 0).sum).sum
              else 0).sum).sum).sum).sum := by
    intro i j
    rw [MvPolynomial.coeff_C_mul]
    unfold bucketBasisMvPoly
    rw [list_sum_map_mul_right_mv, list_sum_map_coeff, ← list_sum_map_mul_R_left]
    congr 1; refine List.map_congr_left fun bk1 _ => ?_
    rcases bk1 with ⟨k1, e1⟩
    rw [list_sum_map_mul_left_mv, list_sum_map_coeff, ← list_sum_map_mul_R_left]
    congr 1; refine List.map_congr_left fun bk2 _ => ?_
    rcases bk2 with ⟨k2, e2⟩
    rw [list_sum_map_mul_right_mv, list_sum_map_coeff, ← list_sum_map_mul_R_left]
    congr 1; refine List.map_congr_left fun ent1 _ => ?_
    rcases ent1 with ⟨a0, a1, colP1⟩
    rw [list_sum_map_mul_left_mv, list_sum_map_coeff, ← list_sum_map_mul_R_left]
    congr 1; refine List.map_congr_left fun ent2 _ => ?_
    rcases ent2 with ⟨b0, b1, colP2⟩
    unfold bucketEntryMvPoly
    rw [list_sum_map_mul_right_mv, list_sum_map_coeff, ← list_sum_map_mul_R_left]
    by_cases hmon : monToFinsupp (mkG4MonKey k1 a0 a1) + monToFinsupp (mkG4MonKey k2 b0 b1) = tgt
    · simp only [hmon, ite_true]
      congr 1; refine List.map_congr_left fun p1 _ => ?_
      rcases p1 with ⟨r1, c1⟩
      rw [list_sum_map_mul_left_mv, list_sum_map_coeff, ← list_sum_map_mul_R_left]
      congr 1; refine List.map_congr_left fun p2 _ => ?_
      rcases p2 with ⟨r2, c2⟩
      by_cases hr1 : (r1 == i) = true
      · by_cases hr2 : (r2 == j) = true
        · simp only [hr1, hr2, Bool.and_self, ite_true, MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial, hmon]
        · simp [hr1, hr2]
      · simp [hr1]
    · simp only [hmon, ite_false]
      have hz : (colP1.map fun p1 =>
          ((M i j : Int) : ℝ) *
          ((if p1.1 == i then MvPolynomial.monomial (monToFinsupp (mkG4MonKey k1 a0 a1)) (p1.2 : ℝ) else 0) *
            (colP2.map fun p2 =>
              if p2.1 == j then MvPolynomial.monomial (monToFinsupp (mkG4MonKey k2 b0 b1)) (p2.2 : ℝ) else 0).sum).coeff tgt).sum = 0 := by
        have h1 : ∀ p1 ∈ colP1,
            ((M i j : Int) : ℝ) *
            ((if p1.1 == i then MvPolynomial.monomial (monToFinsupp (mkG4MonKey k1 a0 a1)) (p1.2 : ℝ) else 0) *
              (colP2.map fun p2 =>
                if p2.1 == j then MvPolynomial.monomial (monToFinsupp (mkG4MonKey k2 b0 b1)) (p2.2 : ℝ) else 0).sum).coeff tgt = 0 := by
          intro p1 _
          rw [list_sum_map_mul_left_mv, list_sum_map_coeff]
          have h2 : ∀ p2 ∈ colP2,
              ((if p1.1 == i then MvPolynomial.monomial (monToFinsupp (mkG4MonKey k1 a0 a1)) (p1.2 : ℝ) else 0) *
                (if p2.1 == j then MvPolynomial.monomial (monToFinsupp (mkG4MonKey k2 b0 b1)) (p2.2 : ℝ) else 0)).coeff tgt = 0 := by
            intro p2 _
            by_cases hr1 : (p1.1 == i) = true <;> by_cases hr2 : (p2.1 == j) = true <;>
              simp [hr1, hr2, MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial, hmon]
          rw [List.map_congr_left h2]; simp
        rw [List.map_congr_left h1]; simp
      exact hz
  have hcoeff_quad :
      (∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s,
        MvPolynomial.C ((M i j : Int) : ℝ) *
          (bucketBasisMvPoly g4Buckets i * bucketBasisMvPoly g4Buckets j)).coeff tgt =
      (g4Buckets.map fun (k1, e1) =>
        (g4Buckets.map fun (k2, e2) =>
          if k1 + k2 == targetG4Key then
            (exactBucketPairLane M 1 canonMask tlane e1 e2 : ℝ)
          else 0).sum).sum := by
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_sum, hcoeff_ij]
    conv_lhs => arg 2; ext i; rw [list_sum_finset_range_swap]
    rw [list_sum_finset_range_swap]
    congr 1; refine List.map_congr_left fun bk1 hbk1 => ?_
    rcases bk1 with ⟨k1, e1⟩
    have hb1_sp := Bool.and_eq_true _ _ |>.mp (hbk_all (k1, e1) hbk1)
    conv_lhs => arg 2; ext i; rw [list_sum_finset_range_swap]
    rw [list_sum_finset_range_swap]
    congr 1; refine List.map_congr_left fun bk2 hbk2 => ?_
    rcases bk2 with ⟨k2, e2⟩
    have hb2_sp := Bool.and_eq_true _ _ |>.mp (hbk_all (k2, e2) hbk2)
    have hmon_iff : ∀ a0 a1 colP1 b0 b1 colP2,
        (a0, a1, colP1) ∈ e1 → (b0, b1, colP2) ∈ e2 →
        (monToFinsupp (mkG4MonKey k1 a0 a1) + monToFinsupp (mkG4MonKey k2 b0 b1) = tgt ↔
          k1 + k2 = targetG4Key ∧ triIndex (a0 + b0 + a1 + b1) (a1 + b1) = tlane) := by
      intro a0 a1 colP1 b0 b1 colP2 ha hb
      have ha_deg : a0 + a1 + monDeg6 k1 ≤ 10 := by
        have h := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hb1_sp.2 (a0, a1, colP1) ha)).1
        omega
      have hb_deg : b0 + b1 + monDeg6 k2 ≤ 10 := by
        have h := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hb2_sp.2 (b0, b1, colP2) hb)).1
        omega
      rcases isValidG4Key_props k1 hb1_sp.1 with ⟨hv1, _, hz10, hz11, _⟩
      rcases isValidG4Key_props k2 hb2_sp.1 with ⟨hv2, _, hz20, hz21, _⟩
      have hno_k := noByteOverflow_of_deg_le_20 k1 k2 hv1 (by omega) hv2 (by omega)
      have hek := monExp_add_of_noByteOverflow k1 k2 hno_k
      have hv12 := (valid_and_deg_add k1 k2 10 10 hv1 (by omega) hv2 (by omega) (by omega)).1
      have hk12_valid : isValidG4Key (k1 + k2) = true := by
        unfold isValidG4Key
        simp only [hv12, Bool.and_eq_true, decide_eq_true_eq, true_and,
          hek 0 (by decide), hek 1 (by decide), hz10, hz11, hz20, hz21]
      rw [mkG4MonKey_add_eq k1 k2 a0 b0 a1 b1 hb1_sp.1 hb2_sp.1 ha_deg hb_deg]
      rw [mkG4MonKey_inj_decomp (k1 + k2) targetG4Key (a0 + b0) (a1 + b1) te0 te1 hk12_valid htg4
        (by omega) (by omega) (by omega) (by omega)]
      rw [triIndex_inj_le (a0 + b0 + a1 + b1) (a1 + b1) (te0 + te1) te1 (by omega) (by omega)]
      constructor
      · rintro ⟨hk, h0, h1⟩; exact ⟨hk, by omega, h1⟩
      · rintro ⟨hk, hd, h1⟩; exact ⟨hk, by omega, h1⟩
    by_cases hk_eq : k1 + k2 = targetG4Key
    · simp only [beq_iff_eq.mpr hk_eq, ite_true]
      conv_lhs => arg 2; ext i; rw [list_sum_finset_range_swap]
      rw [list_sum_finset_range_swap]
      have hent_eq : ∀ ent1 ∈ e1,
          (∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s,
            (e2.map fun ent2 =>
              if monToFinsupp (mkG4MonKey k1 ent1.1 ent1.2.1) + monToFinsupp (mkG4MonKey k2 ent2.1 ent2.2.1) = tgt then
                (ent1.2.2.map fun (r1, c1) =>
                  (ent2.2.2.map fun (r2, c2) =>
                    if r1 == i && r2 == j then ((M i j : Int) : ℝ) * ((c1 : ℝ) * (c2 : ℝ))
                    else 0).sum).sum
              else 0).sum) =
          (e2.map fun ent2 =>
            if ((canonMask >>> triIndex (ent1.1 + ent2.1 + ent1.2.1 + ent2.2.1) (ent1.2.1 + ent2.2.1)) &&& 1) == 1 &&
               (triIndex (ent1.1 + ent2.1 + ent1.2.1 + ent2.2.1) (ent1.2.1 + ent2.2.1) == tlane) then
              (exactPairSum M ent1.2.2 ent2.2.2 : ℝ)
            else 0).sum := by
        intro ent1 hent1
        rcases ent1 with ⟨a0, a1, colP1⟩
        have hcol1_lt := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hb1_sp.2 _ hent1)).2
        conv_lhs => arg 2; ext i; rw [list_sum_finset_range_swap]
        rw [list_sum_finset_range_swap]
        congr 1; refine List.map_congr_left fun ent2 hent2 => ?_
        rcases ent2 with ⟨b0, b1, colP2⟩
        have hcol2_lt := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hb2_sp.2 _ hent2)).2
        have hiff := hmon_iff a0 a1 colP1 b0 b1 colP2 hent1 hent2
        by_cases hl : triIndex (a0 + b0 + a1 + b1) (a1 + b1) = tlane
        · have hmt : monToFinsupp (mkG4MonKey k1 a0 a1) + monToFinsupp (mkG4MonKey k2 b0 b1) = tgt :=
            hiff.mpr ⟨hk_eq, hl⟩
          have hmask' : ((canonMask >>> tlane) &&& 1 == 1) = true := hmask
          simp only [hmt, hl, hmask', beq_self_eq_true, Bool.and_self, ite_true]
          rw [exactPairSum_eq_sum]
          conv_lhs => arg 2; ext i; rw [list_sum_finset_range_swap]
          rw [list_sum_finset_range_swap]
          congr 1; refine List.map_congr_left fun p1 hp1 => ?_
          rcases p1 with ⟨r1, c1⟩
          have hr1_lt : r1 < s := of_decide_eq_true (hcol1_lt (r1, c1) hp1)
          conv_lhs => arg 2; ext i; rw [list_sum_finset_range_swap]
          rw [list_sum_finset_range_swap]
          congr 1; refine List.map_congr_left fun p2 hp2 => ?_
          rcases p2 with ⟨r2, c2⟩
          have hr2_lt : r2 < s := of_decide_eq_true (hcol2_lt (r2, c2) hp2)
          have hpick : (∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s,
              if (r1 == i && r2 == j) = true then ((M i j : Int) : ℝ) * ((c1 : ℝ) * (c2 : ℝ)) else 0) =
              ((M r1 r2 : Int) : ℝ) * ((c1 : ℝ) * (c2 : ℝ)) := by
            have h1 : ∀ i ∈ Finset.range s,
                (∑ j ∈ Finset.range s,
                  if (r1 == i && r2 == j) = true then ((M i j : Int) : ℝ) * ((c1 : ℝ) * (c2 : ℝ)) else 0) =
                if i = r1 then ((M r1 r2 : Int) : ℝ) * ((c1 : ℝ) * (c2 : ℝ)) else 0 := by
              intro i _; by_cases hir : i = r1
              · subst hir
                have h2 : ∀ j ∈ Finset.range s,
                    (if (i == i && r2 == j) = true then ((M i j : Int) : ℝ) * ((c1 : ℝ) * (c2 : ℝ)) else 0) =
                    if j = r2 then ((M i r2 : Int) : ℝ) * ((c1 : ℝ) * (c2 : ℝ)) else 0 := by
                  intro j _; by_cases hjr : j = r2
                  · subst hjr; simp
                  · simp [beq_false_of_ne (Ne.symm hjr), hjr]
                rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq']; simp [Finset.mem_range.mpr hr2_lt]
              · simp [beq_false_of_ne (Ne.symm hir), hir]
            rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']; simp [Finset.mem_range.mpr hr1_lt]
          rw [hpick]; push_cast; ring
        · have hmt : monToFinsupp (mkG4MonKey k1 a0 a1) + monToFinsupp (mkG4MonKey k2 b0 b1) ≠ tgt :=
            fun h => hl (hiff.mp h).2
          simp [hmt, beq_false_of_ne hl]
      rw [List.map_congr_left hent_eq, list_sum_map_swap]
      have hfold_bkt : ∀ (l2 : List G4MonEntry) (acc : Int),
          ((l2.foldl (fun acc2 (e02, e12, colP2) =>
            e1.foldl (fun acc1 (e01, e11, colP1) =>
              let lane := triIndex (e01 + e02 + e11 + e12) (e11 + e12)
              if ((canonMask >>> lane) &&& 1) == 1 && lane == tlane then
                acc1 + (1 : Int) * exactPairSum M colP1 colP2
              else acc1) acc2) acc : Int) : ℝ) =
          (acc : ℝ) + (l2.map fun ent2 => (e1.map fun ent1 =>
            if ((canonMask >>> triIndex (ent1.1 + ent2.1 + ent1.2.1 + ent2.2.1) (ent1.2.1 + ent2.2.1)) &&& 1) == 1 &&
               (triIndex (ent1.1 + ent2.1 + ent1.2.1 + ent2.2.1) (ent1.2.1 + ent2.2.1) == tlane) then
              (exactPairSum M ent1.2.2 ent2.2.2 : ℝ)
            else 0).sum).sum := by
        have hinner : ∀ (e02 e12 : Nat) (colP2 : List (Nat × Int)) (l1 : List G4MonEntry) (a : Int),
            ((l1.foldl (fun acc1 (e01, e11, colP1) =>
              let lane := triIndex (e01 + e02 + e11 + e12) (e11 + e12)
              if ((canonMask >>> lane) &&& 1) == 1 && lane == tlane then
                acc1 + (1 : Int) * exactPairSum M colP1 colP2
              else acc1) a : Int) : ℝ) =
            (a : ℝ) + (l1.map fun ent1 =>
              if ((canonMask >>> triIndex (ent1.1 + e02 + ent1.2.1 + e12) (ent1.2.1 + e12)) &&& 1) == 1 &&
                 (triIndex (ent1.1 + e02 + ent1.2.1 + e12) (ent1.2.1 + e12) == tlane) then
                (exactPairSum M ent1.2.2 colP2 : ℝ)
              else 0).sum := by
          intro e02 e12 colP2 l1; induction l1 with
          | nil => intro a; simp
          | cons hd tl ih =>
            rcases hd with ⟨e01, e11, colP1⟩; intro a
            simp only [List.foldl_cons, List.map_cons, List.sum_cons]
            by_cases hc : (((canonMask >>> triIndex (e01 + e02 + e11 + e12) (e11 + e12)) &&& 1) == 1 &&
                (triIndex (e01 + e02 + e11 + e12) (e11 + e12) == tlane)) = true
            · rw [ih]; simp only [hc, ite_true, Int.cast_add, Int.one_mul]; ring
            · have hcf := Bool.eq_false_iff.mpr hc
              rw [ih]; simp only [hcf, Bool.false_eq_true, ite_false, zero_add]
        intro l2; induction l2 with
        | nil => intro a; simp
        | cons hd tl ih =>
          rcases hd with ⟨e02, e12, colP2⟩; intro a
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          rw [ih, hinner]; ring
      unfold exactBucketPairLane
      have h0 := hfold_bkt e2 0
      simp only [Int.cast_zero, zero_add] at h0
      exact h0.symm
    · simp only [beq_false_of_ne hk_eq, Bool.false_eq_true, ite_false]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have h1 : ∀ ent1 ∈ e1,
          (e2.map fun ent2 =>
            if monToFinsupp (mkG4MonKey k1 ent1.1 ent1.2.1) + monToFinsupp (mkG4MonKey k2 ent2.1 ent2.2.1) = tgt then
              (ent1.2.2.map fun (r1, c1) =>
                (ent2.2.2.map fun (r2, c2) =>
                  if r1 == i && r2 == j then ((M i j : Int) : ℝ) * ((c1 : ℝ) * (c2 : ℝ)) else (0 : ℝ)).sum).sum
            else (0 : ℝ)).sum = 0 := by
        intro ent1 hent1
        have h2 : ∀ ent2 ∈ e2,
            (if monToFinsupp (mkG4MonKey k1 ent1.1 ent1.2.1) + monToFinsupp (mkG4MonKey k2 ent2.1 ent2.2.1) = tgt then
              (ent1.2.2.map fun (r1, c1) =>
                (ent2.2.2.map fun (r2, c2) =>
                  if r1 == i && r2 == j then ((M i j : Int) : ℝ) * ((c1 : ℝ) * (c2 : ℝ)) else (0 : ℝ)).sum).sum
            else (0 : ℝ)) = 0 := by
          intro ent2 hent2
          have hne : monToFinsupp (mkG4MonKey k1 ent1.1 ent1.2.1) + monToFinsupp (mkG4MonKey k2 ent2.1 ent2.2.1) ≠ tgt :=
            fun h => hk_eq ((hmon_iff ent1.1 ent1.2.1 ent1.2.2 ent2.1 ent2.2.1 ent2.2.2 hent1 hent2).mp h).1
          simp [hne]
        rw [List.map_congr_left h2]; simp
      rw [List.map_congr_left h1]; simp
  rw [hcoeff_quad]
  have hfold_mp : ∀ (ps : List (Nat × List G4MonEntry × List G4MonEntry)) (acc : Int),
      ((ps.foldl (fun a (mult, e1, e2) => a + exactBucketPairLane M mult canonMask tlane e1 e2) acc : Int) : ℝ) =
      (acc : ℝ) + (ps.map fun (mult, e1, e2) => ((exactBucketPairLane M mult canonMask tlane e1 e2 : Int) : ℝ)).sum := by
    intro ps; induction ps with
    | nil => intro a; simp
    | cons hd tl ih =>
      rcases hd with ⟨m, e1, e2⟩; intro a
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Int.cast_add]; ring
  have hsum_flatMap : ∀ (xs : List (Nat × List G4MonEntry)) (f : Nat × List G4MonEntry → List ℝ),
      (xs.flatMap f).sum = (xs.map fun a => (f a).sum).sum := by
    intro xs f; induction xs with
    | nil => simp
    | cons hd tl ih => simp [List.flatMap_cons, ih]
  unfold exactMultiPairLane g4PairsForTarget
  rw [hfold_mp]
  simp only [Int.cast_zero, zero_add, List.map_flatMap]
  rw [hsum_flatMap]
  congr 1; refine List.map_congr_left fun bk1 _ => ?_
  rcases bk1 with ⟨k1, e1⟩
  have hflt : ∀ (bks : List (Nat × List G4MonEntry)),
      ((bks.filterMap fun (k2, e2) => if k1 + k2 == targetG4Key then some (1, e1, e2) else none).map
        (fun x => (exactBucketPairLane M x.1 canonMask tlane x.2.1 x.2.2 : ℝ))).sum =
      (bks.map fun (k2, e2) => if k1 + k2 == targetG4Key then (exactBucketPairLane M 1 canonMask tlane e1 e2 : ℝ) else 0).sum := by
    intro bks; induction bks with
    | nil => simp
    | cons bk2 tl ih =>
      rcases bk2 with ⟨k2, e2⟩
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      by_cases hc : (k1 + k2 == targetG4Key) = true
      · simp only [hc, ite_true, List.map_cons, List.sum_cons, ih]
      · have hcf : (k1 + k2 == targetG4Key) = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ite_false, zero_add, ih]
  exact (hflt g4Buckets).symm

/-! ## 3. Carry-Guarded Radix-21 `SignedBand` Zonal `P`-Factor Multiplication Soundness (`B10` Sealed!) -/

def evalPoly2R (x0 x5 : ℝ) (p : List (Nat × Nat × Int)) : ℝ :=
  match p with
  | [] => 0
  | (e0, e5, c) :: rest => (c : ℝ) * x0 ^ e0 * x5 ^ e5 + evalPoly2R x0 x5 rest

noncomputable def evalRadix21BandR (W : Nat) (b : SignedBand) (x0 x5 : ℝ) : ℝ :=
  ∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
    ((SignedBand.lane W b (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5

private theorem packLanes_shiftLeft (W L sh : Nat) (f : Nat → Nat)
    (hzero : ∀ i, i < L → L - sh ≤ i → f i = 0) (hsh : sh ≤ L) :
    (packLanes W L f) <<< (sh * W) =
    packLanes W L (fun i => if sh ≤ i then f (i - sh) else 0) := by
  have haux : ∀ n, n ≤ L →
      (packLanes W n f) * 2 ^ (sh * W) =
      packLanes W (n + sh) (fun i => if sh ≤ i then f (i - sh) else 0) := by
    intro n; induction n with
    | zero =>
      intro _; simp only [packLanes, Nat.zero_mul, Nat.zero_add]
      have hz : packLanes W sh (fun i => if sh ≤ i then f (i - sh) else 0) = packLanes W sh (fun _ => 0) :=
        packLanes_congr W sh _ _ fun i hi => by simp [Nat.not_le_of_lt hi]
      rw [hz, packLanes_zero]
    | succ m ih =>
      intro hm
      rw [show m + 1 + sh = (m + sh) + 1 by omega]
      unfold packLanes
      rw [Nat.add_mul, ih (by omega)]
      have hge : sh ≤ m + sh := by omega
      simp only [hge, ite_true, Nat.add_sub_cancel]
      congr 1
      rw [Nat.mul_assoc, ← Nat.pow_add]
      congr 2; ring
  have htrunc : ∀ m, L - sh ≤ m → m ≤ L → packLanes W m f = packLanes W (L - sh) f := by
    intro m
    induction m with
    | zero =>
      intro h1 _
      have h0 : L - sh = 0 := by omega
      rw [h0]
    | succ k ih =>
      intro h1 h2
      by_cases hkeq : k < L - sh
      · have h1' : k + 1 = L - sh := by omega
        rw [h1']
      · conv_lhs => unfold packLanes
        rw [hzero k (by omega) (by omega), Nat.zero_mul, Nat.add_zero]
        exact ih (by omega) (by omega)
  rw [Nat.shiftLeft_eq, htrunc L (by omega) (le_refl L), haux (L - sh) (by omega)]
  rw [Nat.sub_add_cancel hsh]

private theorem packLanes_mul2 (W L : Nat) (f : Nat → Nat) :
    2 * packLanes W L f = packLanes W L (fun i => 2 * f i) := by
  have h := packLanes_mul W L 2 f
  simpa [Nat.mul_comm] using h

/-- General 1-step carry-free linear shift lemma for BOTH `+` (`sgn = 1`) and `-` (`sgn = -1`),
    and BOTH `x0` (`sh = 1`, `d0 + 1 ≤ 20`) and `x5` (`sh = 21`, `d5 + 1 ≤ 20`)! -/
private theorem mulLinear2Band_step (W d0 d5 bound : Nat) (fp fn : Nat → Nat)
    (hd0 : d0 ≤ 20) (hd5 : d5 ≤ 20)
    (hbd : ∀ k < 441, fp k ≤ bound ∧ fn k ≤ bound)
    (hz : ∀ e0 < 21, ∀ e5 < 21, (d0 < e0 ∨ d5 < e5) → fp (e0 + 21 * e5) = 0 ∧ fn (e0 + 21 * e5) = 0)
    (h4 : 4 * bound < 2 ^ W) :
    (∀ (_hd0' : d0 + 1 ≤ 20),
      let fp' := fun k => 2 * fp k + (if 1 ≤ k then 2 * fp (k - 1) else 0)
      let fn' := fun k => 2 * fn k + (if 1 ≤ k then 2 * fn (k - 1) else 0)
      mulLinear2BandPos W (packLanes W 441 fp, packLanes W 441 fn) = (packLanes W 441 fp', packLanes W 441 fn') ∧
      (∀ k < 441, fp' k ≤ 4 * bound ∧ fn' k ≤ 4 * bound) ∧
      (∀ e0 < 21, ∀ e5 < 21, (d0 + 1 < e0 ∨ d5 < e5) → fp' (e0 + 21 * e5) = 0 ∧ fn' (e0 + 21 * e5) = 0) ∧
      ∀ x0 x5 : ℝ, evalRadix21BandR W (packLanes W 441 fp', packLanes W 441 fn') x0 x5 =
        (2 + 2 * x0) * evalRadix21BandR W (packLanes W 441 fp, packLanes W 441 fn) x0 x5) ∧
    (∀ (_hd0' : d0 + 1 ≤ 20),
      let fp' := fun k => 2 * fp k + (if 1 ≤ k then 2 * fn (k - 1) else 0)
      let fn' := fun k => 2 * fn k + (if 1 ≤ k then 2 * fp (k - 1) else 0)
      mulLinear2BandNeg W (packLanes W 441 fp, packLanes W 441 fn) = (packLanes W 441 fp', packLanes W 441 fn') ∧
      (∀ k < 441, fp' k ≤ 4 * bound ∧ fn' k ≤ 4 * bound) ∧
      (∀ e0 < 21, ∀ e5 < 21, (d0 + 1 < e0 ∨ d5 < e5) → fp' (e0 + 21 * e5) = 0 ∧ fn' (e0 + 21 * e5) = 0) ∧
      ∀ x0 x5 : ℝ, evalRadix21BandR W (packLanes W 441 fp', packLanes W 441 fn') x0 x5 =
        (2 - 2 * x0) * evalRadix21BandR W (packLanes W 441 fp, packLanes W 441 fn) x0 x5) ∧
    (∀ (_hd5' : d5 + 1 ≤ 20),
      let fp' := fun k => 2 * fp k + (if 21 ≤ k then 2 * fp (k - 21) else 0)
      let fn' := fun k => 2 * fn k + (if 21 ≤ k then 2 * fn (k - 21) else 0)
      mulLinear2BandPos (21 * W) (packLanes W 441 fp, packLanes W 441 fn) = (packLanes W 441 fp', packLanes W 441 fn') ∧
      (∀ k < 441, fp' k ≤ 4 * bound ∧ fn' k ≤ 4 * bound) ∧
      (∀ e0 < 21, ∀ e5 < 21, (d0 < e0 ∨ d5 + 1 < e5) → fp' (e0 + 21 * e5) = 0 ∧ fn' (e0 + 21 * e5) = 0) ∧
      ∀ x0 x5 : ℝ, evalRadix21BandR W (packLanes W 441 fp', packLanes W 441 fn') x0 x5 =
        (2 + 2 * x5) * evalRadix21BandR W (packLanes W 441 fp, packLanes W 441 fn) x0 x5) ∧
    (∀ (_hd5' : d5 + 1 ≤ 20),
      let fp' := fun k => 2 * fp k + (if 21 ≤ k then 2 * fn (k - 21) else 0)
      let fn' := fun k => 2 * fn k + (if 21 ≤ k then 2 * fp (k - 21) else 0)
      mulLinear2BandNeg (21 * W) (packLanes W 441 fp, packLanes W 441 fn) = (packLanes W 441 fp', packLanes W 441 fn') ∧
      (∀ k < 441, fp' k ≤ 4 * bound ∧ fn' k ≤ 4 * bound) ∧
      (∀ e0 < 21, ∀ e5 < 21, (d0 < e0 ∨ d5 + 1 < e5) → fp' (e0 + 21 * e5) = 0 ∧ fn' (e0 + 21 * e5) = 0) ∧
      ∀ x0 x5 : ℝ, evalRadix21BandR W (packLanes W 441 fp', packLanes W 441 fn') x0 x5 =
        (2 - 2 * x5) * evalRadix21BandR W (packLanes W 441 fp, packLanes W 441 fn) x0 x5) := by
  have hlane_orig : ∀ k < 441,
      SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) k = (fp k : Int) - (fn k : Int) := fun k hk => by
    unfold SignedBand.lane
    rw [getLane_packLanes W 441 fp (fun i hi => by have := (hbd i hi).1; omega) k hk,
        getLane_packLanes W 441 fn (fun i hi => by have := (hbd i hi).2; omega) k hk]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Case 1: (2 + 2*x0)
    intro hd0'
    have h440 : fp 440 = 0 ∧ fn 440 = 0 := hz 20 (by omega) 20 (by omega) (Or.inl (by omega))
    have hsh_p := packLanes_shiftLeft W 441 1 (fun i => 2 * fp i) (fun i hi1 hi2 => by have hi : i = 440 := (by omega); subst hi; simp [h440.1]) (by omega)
    have hsh_n := packLanes_shiftLeft W 441 1 (fun i => 2 * fn i) (fun i hi1 hi2 => by have hi : i = 440 := (by omega); subst hi; simp [h440.2]) (by omega)
    simp only [Nat.one_mul] at hsh_p hsh_n
    have heq : mulLinear2BandPos W (packLanes W 441 fp, packLanes W 441 fn) =
        (packLanes W 441 (fun k => 2 * fp k + (if 1 ≤ k then 2 * fp (k - 1) else 0)),
         packLanes W 441 (fun k => 2 * fn k + (if 1 ≤ k then 2 * fn (k - 1) else 0))) := by
      unfold mulLinear2BandPos; dsimp only
      rw [packLanes_mul2, packLanes_mul2, hsh_p, hsh_n, ← packLanes_add, ← packLanes_add]
    have hbd' : ∀ k < 441, (2 * fp k + (if 1 ≤ k then 2 * fp (k - 1) else 0)) ≤ 4 * bound ∧
        (2 * fn k + (if 1 ≤ k then 2 * fn (k - 1) else 0)) ≤ 4 * bound := fun k hk => by
      split
      · have h1 := hbd k hk; have h2 := hbd (k - 1) (by omega); omega
      · have h1 := hbd k hk; omega
    have hz' : ∀ e0 < 21, ∀ e5 < 21, (d0 + 1 < e0 ∨ d5 < e5) →
        (2 * fp (e0 + 21 * e5) + (if 1 ≤ e0 + 21 * e5 then 2 * fp (e0 + 21 * e5 - 1) else 0)) = 0 ∧
        (2 * fn (e0 + 21 * e5) + (if 1 ≤ e0 + 21 * e5 then 2 * fn (e0 + 21 * e5 - 1) else 0)) = 0 := by
      intro e0 he0 e5 he5 hgt
      have hc := hz e0 he0 e5 he5 (by omega)
      rw [hc.1, hc.2]; split
      · by_cases he0_0 : e0 = 0
        · subst he0_0; have : 0 + 21 * e5 - 1 = 20 + 21 * (e5 - 1) := by omega
          rw [this]; have hp := hz 20 (by omega) (e5 - 1) (by omega) (Or.inl (by omega)); rw [hp.1, hp.2]; simp
        · have : e0 + 21 * e5 - 1 = (e0 - 1) + 21 * e5 := by omega
          rw [this]; have hp := hz (e0 - 1) (by omega) e5 he5 (by omega); rw [hp.1, hp.2]; simp
      · simp
    refine ⟨heq, hbd', hz', fun x0 x5 => ?_⟩
    unfold evalRadix21BandR
    have hterm : ∀ e0 ∈ Finset.range 21, ∀ e5 ∈ Finset.range 21,
        ((SignedBand.lane W (packLanes W 441 (fun k => 2 * fp k + (if 1 ≤ k then 2 * fp (k - 1) else 0)),
           packLanes W 441 (fun k => 2 * fn k + (if 1 ≤ k then 2 * fn (k - 1) else 0))) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5 =
        2 * ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5 +
        (if 1 ≤ e0 then 2 * ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) ((e0 - 1) + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5 else 0) := by
      intro e0 he0 e5 he5
      have he0' := Finset.mem_range.mp he0; have he5' := Finset.mem_range.mp he5
      have hk_lt : e0 + 21 * e5 < 441 := by omega
      have hlp : SignedBand.lane W (packLanes W 441 (fun k => 2 * fp k + (if 1 ≤ k then 2 * fp (k - 1) else 0)),
          packLanes W 441 (fun k => 2 * fn k + (if 1 ≤ k then 2 * fn (k - 1) else 0))) (e0 + 21 * e5) =
          ((2 * fp (e0 + 21 * e5) + (if 1 ≤ e0 + 21 * e5 then 2 * fp (e0 + 21 * e5 - 1) else 0) : Nat) : Int) -
          ((2 * fn (e0 + 21 * e5) + (if 1 ≤ e0 + 21 * e5 then 2 * fn (e0 + 21 * e5 - 1) else 0) : Nat) : Int) := by
        unfold SignedBand.lane
        rw [getLane_packLanes W 441 _ (fun i hi => by have := (hbd' i hi).1; omega) _ hk_lt,
            getLane_packLanes W 441 _ (fun i hi => by have := (hbd' i hi).2; omega) _ hk_lt]
      rw [hlp, hlane_orig _ hk_lt]
      by_cases he0_0 : e0 = 0
      · subst he0_0; simp only [show ¬(1 ≤ 0) by omega, ite_false, add_zero]
        by_cases he5_0 : e5 = 0
        · subst he5_0; simp; ring
        · have hge1 : 1 ≤ 0 + 21 * e5 := by omega
          simp only [hge1, ite_true, show 0 + 21 * e5 - 1 = 20 + 21 * (e5 - 1) by omega]
          have hp := hz 20 (by omega) (e5 - 1) (by omega) (Or.inl (by omega))
          rw [hp.1, hp.2]; push_cast; ring
      · have hge1 : 1 ≤ e0 := by omega
        have hk1 : 1 ≤ e0 + 21 * e5 := by omega
        simp only [hge1, hk1, ite_true, show e0 + 21 * e5 - 1 = (e0 - 1) + 21 * e5 by omega]
        rw [hlane_orig ((e0 - 1) + 21 * e5) (by omega)]
        push_cast; ring
    have hsplit :
        (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          ((SignedBand.lane W (packLanes W 441 (fun k => 2 * fp k + (if 1 ≤ k then 2 * fp (k - 1) else 0)),
             packLanes W 441 (fun k => 2 * fn k + (if 1 ≤ k then 2 * fn (k - 1) else 0))) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) =
        (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          2 * ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) +
        (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          if 1 ≤ e0 then 2 * ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) ((e0 - 1) + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e0 he0 => ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun e5 he5 => hterm e0 he0 e5 he5
    rw [hsplit]
    have hshift :
        (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          if 1 ≤ e0 then 2 * ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) ((e0 - 1) + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5 else 0) =
        (2 * x0) * (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) := by
      rw [show (21 : Nat) = 20 + 1 from rfl, Finset.sum_range_succ']
      simp only [show ¬(1 ≤ 0) by omega, ite_false, Finset.sum_const_zero, add_zero,
        Nat.succ_le_succ_iff, Nat.zero_le, ite_true, Nat.add_sub_cancel]
      conv_rhs => arg 2; rw [Finset.sum_range_succ]
      have hlast : ∑ e5 ∈ Finset.range 21, ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (20 + 21 * e5) : Int) : ℝ) * x0 ^ 20 * x5 ^ e5 = 0 := by
        refine Finset.sum_eq_zero fun e5 he5 => ?_
        rw [hlane_orig _ (by have := Finset.mem_range.mp he5; omega)]
        have hp := hz 20 (by omega) e5 (Finset.mem_range.mp he5) (Or.inl (by omega))
        rw [hp.1, hp.2]; simp
      rw [hlast, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e0 _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e5 _ => ?_; rw [pow_succ]; ring
    have h2part :
        (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          2 * ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) =
        2 * (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e0 _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e5 _ => by ring
    rw [h2part, hshift]; ring
  · -- Case 2: (2 - 2*x0)
    intro hd0'
    have h440 : fp 440 = 0 ∧ fn 440 = 0 := hz 20 (by omega) 20 (by omega) (Or.inl (by omega))
    have hsh_p := packLanes_shiftLeft W 441 1 (fun i => 2 * fp i) (fun i hi1 hi2 => by have hi : i = 440 := (by omega); subst hi; simp [h440.1]) (by omega)
    have hsh_n := packLanes_shiftLeft W 441 1 (fun i => 2 * fn i) (fun i hi1 hi2 => by have hi : i = 440 := (by omega); subst hi; simp [h440.2]) (by omega)
    simp only [Nat.one_mul] at hsh_p hsh_n
    have heq : mulLinear2BandNeg W (packLanes W 441 fp, packLanes W 441 fn) =
        (packLanes W 441 (fun k => 2 * fp k + (if 1 ≤ k then 2 * fn (k - 1) else 0)),
         packLanes W 441 (fun k => 2 * fn k + (if 1 ≤ k then 2 * fp (k - 1) else 0))) := by
      unfold mulLinear2BandNeg; dsimp only
      rw [packLanes_mul2, packLanes_mul2, hsh_p, hsh_n, ← packLanes_add, ← packLanes_add]
    have hbd' : ∀ k < 441, (2 * fp k + (if 1 ≤ k then 2 * fn (k - 1) else 0)) ≤ 4 * bound ∧
        (2 * fn k + (if 1 ≤ k then 2 * fp (k - 1) else 0)) ≤ 4 * bound := fun k hk => by
      split
      · have h1 := hbd k hk; have h2 := hbd (k - 1) (by omega); omega
      · have h1 := hbd k hk; omega
    have hz' : ∀ e0 < 21, ∀ e5 < 21, (d0 + 1 < e0 ∨ d5 < e5) →
        (2 * fp (e0 + 21 * e5) + (if 1 ≤ e0 + 21 * e5 then 2 * fn (e0 + 21 * e5 - 1) else 0)) = 0 ∧
        (2 * fn (e0 + 21 * e5) + (if 1 ≤ e0 + 21 * e5 then 2 * fp (e0 + 21 * e5 - 1) else 0)) = 0 := by
      intro e0 he0 e5 he5 hgt
      have hc := hz e0 he0 e5 he5 (by omega)
      rw [hc.1, hc.2]; split
      · by_cases he0_0 : e0 = 0
        · subst he0_0; have : 0 + 21 * e5 - 1 = 20 + 21 * (e5 - 1) := by omega
          rw [this]; have hp := hz 20 (by omega) (e5 - 1) (by omega) (Or.inl (by omega)); rw [hp.1, hp.2]; simp
        · have : e0 + 21 * e5 - 1 = (e0 - 1) + 21 * e5 := by omega
          rw [this]; have hp := hz (e0 - 1) (by omega) e5 he5 (by omega); rw [hp.1, hp.2]; simp
      · simp
    refine ⟨heq, hbd', hz', fun x0 x5 => ?_⟩
    unfold evalRadix21BandR
    have hterm : ∀ e0 ∈ Finset.range 21, ∀ e5 ∈ Finset.range 21,
        ((SignedBand.lane W (packLanes W 441 (fun k => 2 * fp k + (if 1 ≤ k then 2 * fn (k - 1) else 0)),
           packLanes W 441 (fun k => 2 * fn k + (if 1 ≤ k then 2 * fp (k - 1) else 0))) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5 =
        2 * ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5 +
        (if 1 ≤ e0 then -(2 * ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) ((e0 - 1) + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) else 0) := by
      intro e0 he0 e5 he5
      have he0' := Finset.mem_range.mp he0; have he5' := Finset.mem_range.mp he5
      have hk_lt : e0 + 21 * e5 < 441 := by omega
      have hlp : SignedBand.lane W (packLanes W 441 (fun k => 2 * fp k + (if 1 ≤ k then 2 * fn (k - 1) else 0)),
          packLanes W 441 (fun k => 2 * fn k + (if 1 ≤ k then 2 * fp (k - 1) else 0))) (e0 + 21 * e5) =
          ((2 * fp (e0 + 21 * e5) + (if 1 ≤ e0 + 21 * e5 then 2 * fn (e0 + 21 * e5 - 1) else 0) : Nat) : Int) -
          ((2 * fn (e0 + 21 * e5) + (if 1 ≤ e0 + 21 * e5 then 2 * fp (e0 + 21 * e5 - 1) else 0) : Nat) : Int) := by
        unfold SignedBand.lane
        rw [getLane_packLanes W 441 _ (fun i hi => by have := (hbd' i hi).1; omega) _ hk_lt,
            getLane_packLanes W 441 _ (fun i hi => by have := (hbd' i hi).2; omega) _ hk_lt]
      rw [hlp, hlane_orig _ hk_lt]
      by_cases he0_0 : e0 = 0
      · subst he0_0; simp only [show ¬(1 ≤ 0) by omega, ite_false, add_zero]
        by_cases he5_0 : e5 = 0
        · subst he5_0; simp; ring
        · have hge1 : 1 ≤ 0 + 21 * e5 := by omega
          simp only [hge1, ite_true, show 0 + 21 * e5 - 1 = 20 + 21 * (e5 - 1) by omega]
          have hp := hz 20 (by omega) (e5 - 1) (by omega) (Or.inl (by omega))
          rw [hp.1, hp.2]; push_cast; ring
      · have hge1 : 1 ≤ e0 := by omega
        have hk1 : 1 ≤ e0 + 21 * e5 := by omega
        simp only [hge1, hk1, ite_true, show e0 + 21 * e5 - 1 = (e0 - 1) + 21 * e5 by omega]
        rw [hlane_orig ((e0 - 1) + 21 * e5) (by omega)]
        push_cast; ring
    have hsplit :
        (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          ((SignedBand.lane W (packLanes W 441 (fun k => 2 * fp k + (if 1 ≤ k then 2 * fn (k - 1) else 0)),
             packLanes W 441 (fun k => 2 * fn k + (if 1 ≤ k then 2 * fp (k - 1) else 0))) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) =
        (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          2 * ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) +
        (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          if 1 ≤ e0 then -(2 * ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) ((e0 - 1) + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e0 he0 => ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun e5 he5 => hterm e0 he0 e5 he5
    rw [hsplit]
    have hshift :
        (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          if 1 ≤ e0 then -(2 * ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) ((e0 - 1) + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) else 0) =
        -(2 * x0) * (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) := by
      rw [show (21 : Nat) = 20 + 1 from rfl, Finset.sum_range_succ']
      simp only [show ¬(1 ≤ 0) by omega, ite_false, Finset.sum_const_zero, add_zero,
        Nat.succ_le_succ_iff, Nat.zero_le, ite_true, Nat.add_sub_cancel]
      conv_rhs => arg 2; rw [Finset.sum_range_succ]
      have hlast : ∑ e5 ∈ Finset.range 21, ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (20 + 21 * e5) : Int) : ℝ) * x0 ^ 20 * x5 ^ e5 = 0 := by
        refine Finset.sum_eq_zero fun e5 he5 => ?_
        rw [hlane_orig _ (by have := Finset.mem_range.mp he5; omega)]
        have hp := hz 20 (by omega) e5 (Finset.mem_range.mp he5) (Or.inl (by omega))
        rw [hp.1, hp.2]; simp
      rw [hlast, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e0 _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e5 _ => ?_; rw [pow_succ]; ring
    have h2part :
        (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          2 * ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) =
        2 * (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e0 _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e5 _ => by ring
    rw [h2part, hshift]; ring
  · -- Case 3: (2 + 2*x5)
    intro hd5'
    have htop : ∀ i, i < 441 → 420 ≤ i → fp i = 0 ∧ fn i = 0 := fun i hi1 hi2 => by
      have hi_eq : i = (i % 21) + 21 * 20 := by omega
      rw [hi_eq]; exact hz (i % 21) (Nat.mod_lt i (by omega)) 20 (by omega) (Or.inr (by omega))
    have hsh_p := packLanes_shiftLeft W 441 21 (fun i => 2 * fp i) (fun i h1 h2 => by simp [(htop i h1 (by omega)).1]) (by omega)
    have hsh_n := packLanes_shiftLeft W 441 21 (fun i => 2 * fn i) (fun i h1 h2 => by simp [(htop i h1 (by omega)).2]) (by omega)
    have heq : mulLinear2BandPos (21 * W) (packLanes W 441 fp, packLanes W 441 fn) =
        (packLanes W 441 (fun k => 2 * fp k + (if 21 ≤ k then 2 * fp (k - 21) else 0)),
         packLanes W 441 (fun k => 2 * fn k + (if 21 ≤ k then 2 * fn (k - 21) else 0))) := by
      unfold mulLinear2BandPos; dsimp only
      rw [packLanes_mul2, packLanes_mul2, hsh_p, hsh_n, ← packLanes_add, ← packLanes_add]
    have hbd' : ∀ k < 441, (2 * fp k + (if 21 ≤ k then 2 * fp (k - 21) else 0)) ≤ 4 * bound ∧
        (2 * fn k + (if 21 ≤ k then 2 * fn (k - 21) else 0)) ≤ 4 * bound := fun k hk => by
      split
      · have h1 := hbd k hk; have h2 := hbd (k - 21) (by omega); omega
      · have h1 := hbd k hk; omega
    have hz' : ∀ e0 < 21, ∀ e5 < 21, (d0 < e0 ∨ d5 + 1 < e5) →
        (2 * fp (e0 + 21 * e5) + (if 21 ≤ e0 + 21 * e5 then 2 * fp (e0 + 21 * e5 - 21) else 0)) = 0 ∧
        (2 * fn (e0 + 21 * e5) + (if 21 ≤ e0 + 21 * e5 then 2 * fn (e0 + 21 * e5 - 21) else 0)) = 0 := by
      intro e0 he0 e5 he5 hgt
      have hc := hz e0 he0 e5 he5 (by omega)
      rw [hc.1, hc.2]; split
      · have he5_pos : 1 ≤ e5 := by omega
        have : e0 + 21 * e5 - 21 = e0 + 21 * (e5 - 1) := by omega
        rw [this]; have hp := hz e0 he0 (e5 - 1) (by omega) (by omega); rw [hp.1, hp.2]; simp
      · simp
    refine ⟨heq, hbd', hz', fun x0 x5 => ?_⟩
    unfold evalRadix21BandR
    have hterm : ∀ e0 ∈ Finset.range 21, ∀ e5 ∈ Finset.range 21,
        ((SignedBand.lane W (packLanes W 441 (fun k => 2 * fp k + (if 21 ≤ k then 2 * fp (k - 21) else 0)),
           packLanes W 441 (fun k => 2 * fn k + (if 21 ≤ k then 2 * fn (k - 21) else 0))) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5 =
        2 * ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5 +
        (if 1 ≤ e5 then 2 * ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * (e5 - 1)) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5 else 0) := by
      intro e0 he0 e5 he5
      have he0' := Finset.mem_range.mp he0; have he5' := Finset.mem_range.mp he5
      have hk_lt : e0 + 21 * e5 < 441 := by omega
      have hlp : SignedBand.lane W (packLanes W 441 (fun k => 2 * fp k + (if 21 ≤ k then 2 * fp (k - 21) else 0)),
          packLanes W 441 (fun k => 2 * fn k + (if 21 ≤ k then 2 * fn (k - 21) else 0))) (e0 + 21 * e5) =
          ((2 * fp (e0 + 21 * e5) + (if 21 ≤ e0 + 21 * e5 then 2 * fp (e0 + 21 * e5 - 21) else 0) : Nat) : Int) -
          ((2 * fn (e0 + 21 * e5) + (if 21 ≤ e0 + 21 * e5 then 2 * fn (e0 + 21 * e5 - 21) else 0) : Nat) : Int) := by
        unfold SignedBand.lane
        rw [getLane_packLanes W 441 _ (fun i hi => by have := (hbd' i hi).1; omega) _ hk_lt,
            getLane_packLanes W 441 _ (fun i hi => by have := (hbd' i hi).2; omega) _ hk_lt]
      rw [hlp, hlane_orig _ hk_lt]
      by_cases he5_0 : e5 = 0
      · subst he5_0; have hlt21 : ¬ (21 ≤ e0 + 21 * 0) := by omega
        simp only [hlt21, ite_false, add_zero]; push_cast; ring
      · have hge1 : 1 ≤ e5 := by omega
        have hk21 : 21 ≤ e0 + 21 * e5 := by omega
        simp only [hge1, hk21, ite_true, show e0 + 21 * e5 - 21 = e0 + 21 * (e5 - 1) by omega]
        rw [hlane_orig (e0 + 21 * (e5 - 1)) (by omega)]
        push_cast; ring
    have hsplit :
        (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          ((SignedBand.lane W (packLanes W 441 (fun k => 2 * fp k + (if 21 ≤ k then 2 * fp (k - 21) else 0)),
             packLanes W 441 (fun k => 2 * fn k + (if 21 ≤ k then 2 * fn (k - 21) else 0))) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) =
        (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          2 * ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) +
        (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          if 1 ≤ e5 then 2 * ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * (e5 - 1)) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e0 he0 => ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun e5 he5 => hterm e0 he0 e5 he5
    rw [hsplit]
    have hshift :
        (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          if 1 ≤ e5 then 2 * ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * (e5 - 1)) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5 else 0) =
        (2 * x5) * (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e0 he0 => ?_
      rw [show (21 : Nat) = 20 + 1 from rfl, Finset.sum_range_succ']
      simp only [show ¬(1 ≤ 0) by omega, ite_false, add_zero, Nat.succ_le_succ_iff, Nat.zero_le, ite_true, Nat.add_sub_cancel]
      conv_rhs => arg 2; rw [Finset.sum_range_succ]
      have hlast : ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * 20) : Int) : ℝ) * x0 ^ e0 * x5 ^ 20 = 0 := by
        rw [hlane_orig _ (by have := Finset.mem_range.mp he0; omega)]
        have hp := hz e0 (Finset.mem_range.mp he0) 20 (by omega) (Or.inr (by omega))
        rw [hp.1, hp.2]; simp
      rw [hlast, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e5 _ => ?_; rw [pow_succ]; ring
    have h2part :
        (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          2 * ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) =
        2 * (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e0 _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e5 _ => by ring
    rw [h2part, hshift]; ring
  · -- Case 4: (2 - 2*x5)
    intro hd5'
    have htop : ∀ i, i < 441 → 420 ≤ i → fp i = 0 ∧ fn i = 0 := fun i hi1 hi2 => by
      have hi_eq : i = (i % 21) + 21 * 20 := by omega
      rw [hi_eq]; exact hz (i % 21) (Nat.mod_lt i (by omega)) 20 (by omega) (Or.inr (by omega))
    have hsh_p := packLanes_shiftLeft W 441 21 (fun i => 2 * fp i) (fun i h1 h2 => by simp [(htop i h1 (by omega)).1]) (by omega)
    have hsh_n := packLanes_shiftLeft W 441 21 (fun i => 2 * fn i) (fun i h1 h2 => by simp [(htop i h1 (by omega)).2]) (by omega)
    have heq : mulLinear2BandNeg (21 * W) (packLanes W 441 fp, packLanes W 441 fn) =
        (packLanes W 441 (fun k => 2 * fp k + (if 21 ≤ k then 2 * fn (k - 21) else 0)),
         packLanes W 441 (fun k => 2 * fn k + (if 21 ≤ k then 2 * fp (k - 21) else 0))) := by
      unfold mulLinear2BandNeg; dsimp only
      rw [packLanes_mul2, packLanes_mul2, hsh_p, hsh_n, ← packLanes_add, ← packLanes_add]
    have hbd' : ∀ k < 441, (2 * fp k + (if 21 ≤ k then 2 * fn (k - 21) else 0)) ≤ 4 * bound ∧
        (2 * fn k + (if 21 ≤ k then 2 * fp (k - 21) else 0)) ≤ 4 * bound := fun k hk => by
      split
      · have h1 := hbd k hk; have h2 := hbd (k - 21) (by omega); omega
      · have h1 := hbd k hk; omega
    have hz' : ∀ e0 < 21, ∀ e5 < 21, (d0 < e0 ∨ d5 + 1 < e5) →
        (2 * fp (e0 + 21 * e5) + (if 21 ≤ e0 + 21 * e5 then 2 * fn (e0 + 21 * e5 - 21) else 0)) = 0 ∧
        (2 * fn (e0 + 21 * e5) + (if 21 ≤ e0 + 21 * e5 then 2 * fp (e0 + 21 * e5 - 21) else 0)) = 0 := by
      intro e0 he0 e5 he5 hgt
      have hc := hz e0 he0 e5 he5 (by omega)
      rw [hc.1, hc.2]; split
      · have he5_pos : 1 ≤ e5 := by omega
        have : e0 + 21 * e5 - 21 = e0 + 21 * (e5 - 1) := by omega
        rw [this]; have hp := hz e0 he0 (e5 - 1) (by omega) (by omega); rw [hp.1, hp.2]; simp
      · simp
    refine ⟨heq, hbd', hz', fun x0 x5 => ?_⟩
    unfold evalRadix21BandR
    have hterm : ∀ e0 ∈ Finset.range 21, ∀ e5 ∈ Finset.range 21,
        ((SignedBand.lane W (packLanes W 441 (fun k => 2 * fp k + (if 21 ≤ k then 2 * fn (k - 21) else 0)),
           packLanes W 441 (fun k => 2 * fn k + (if 21 ≤ k then 2 * fp (k - 21) else 0))) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5 =
        2 * ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5 +
        (if 1 ≤ e5 then -(2 * ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * (e5 - 1)) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) else 0) := by
      intro e0 he0 e5 he5
      have he0' := Finset.mem_range.mp he0; have he5' := Finset.mem_range.mp he5
      have hk_lt : e0 + 21 * e5 < 441 := by omega
      have hlp : SignedBand.lane W (packLanes W 441 (fun k => 2 * fp k + (if 21 ≤ k then 2 * fn (k - 21) else 0)),
          packLanes W 441 (fun k => 2 * fn k + (if 21 ≤ k then 2 * fp (k - 21) else 0))) (e0 + 21 * e5) =
          ((2 * fp (e0 + 21 * e5) + (if 21 ≤ e0 + 21 * e5 then 2 * fn (e0 + 21 * e5 - 21) else 0) : Nat) : Int) -
          ((2 * fn (e0 + 21 * e5) + (if 21 ≤ e0 + 21 * e5 then 2 * fp (e0 + 21 * e5 - 21) else 0) : Nat) : Int) := by
        unfold SignedBand.lane
        rw [getLane_packLanes W 441 _ (fun i hi => by have := (hbd' i hi).1; omega) _ hk_lt,
            getLane_packLanes W 441 _ (fun i hi => by have := (hbd' i hi).2; omega) _ hk_lt]
      rw [hlp, hlane_orig _ hk_lt]
      by_cases he5_0 : e5 = 0
      · subst he5_0; have hlt21 : ¬ (21 ≤ e0 + 21 * 0) := by omega
        simp only [hlt21, ite_false, add_zero]; push_cast; ring
      · have hge1 : 1 ≤ e5 := by omega
        have hk21 : 21 ≤ e0 + 21 * e5 := by omega
        simp only [hge1, hk21, ite_true, show e0 + 21 * e5 - 21 = e0 + 21 * (e5 - 1) by omega]
        rw [hlane_orig (e0 + 21 * (e5 - 1)) (by omega)]
        push_cast; ring
    have hsplit :
        (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          ((SignedBand.lane W (packLanes W 441 (fun k => 2 * fp k + (if 21 ≤ k then 2 * fn (k - 21) else 0)),
             packLanes W 441 (fun k => 2 * fn k + (if 21 ≤ k then 2 * fp (k - 21) else 0))) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) =
        (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          2 * ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) +
        (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          if 1 ≤ e5 then -(2 * ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * (e5 - 1)) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e0 he0 => ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun e5 he5 => hterm e0 he0 e5 he5
    rw [hsplit]
    have hshift :
        (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          if 1 ≤ e5 then -(2 * ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * (e5 - 1)) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) else 0) =
        -(2 * x5) * (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e0 he0 => ?_
      rw [show (21 : Nat) = 20 + 1 from rfl, Finset.sum_range_succ']
      simp only [show ¬(1 ≤ 0) by omega, ite_false, add_zero, Nat.succ_le_succ_iff, Nat.zero_le, ite_true, Nat.add_sub_cancel]
      conv_rhs => arg 2; rw [Finset.sum_range_succ]
      have hlast : ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * 20) : Int) : ℝ) * x0 ^ e0 * x5 ^ 20 = 0 := by
        rw [hlane_orig _ (by have := Finset.mem_range.mp he0; omega)]
        have hp := hz e0 (Finset.mem_range.mp he0) 20 (by omega) (Or.inr (by omega))
        rw [hp.1, hp.2]; simp
      rw [hlast, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e5 _ => ?_; rw [pow_succ]; ring
    have h2part :
        (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          2 * ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) =
        2 * (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
          ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e0 _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e5 _ => by ring
    rw [h2part, hshift]; ring

/-- **Carry-Guarded Radix-21 Zonal `P`-Factor Multiplication Soundness (`applyZonalPFactorsBand_sound`, B10 Sealed!):**
    If `checkZonalPFactorsBandSafe W f0 f1 f2 f3 p = true`, then `applyZonalPFactorsBand W f0 f1 f2 f3 (packPoly2Radix21 W p)`
    evaluates identically over `ℝ` to `(2+2x0)^f0 * (2-2x0)^f1 * (2+2x5)^f2 * (2-2x5)^f3 * evalPoly2R x0 x5 p`! -/
theorem applyZonalPFactorsBand_sound (W f0 f1 f2 f3 : Nat) (p : List (Nat × Nat × Int))
    (hchk : checkZonalPFactorsBandSafe W f0 f1 f2 f3 p = true) (x0 x5 : ℝ) :
    evalRadix21BandR W (applyZonalPFactorsBand W f0 f1 f2 f3 (packPoly2Radix21 W p)) x0 x5 =
    (2 + 2 * x0) ^ f0 * (2 - 2 * x0) ^ f1 * (2 + 2 * x5) ^ f2 * (2 - 2 * x5) ^ f3 * evalPoly2R x0 x5 p := by
  unfold checkZonalPFactorsBandSafe at hchk
  have hsp := Bool.and_eq_true _ _ |>.mp hchk
  have hdeg_all := List.all_eq_true.mp hsp.1
  have hl1_lt : 4 ^ (f0 + f1 + f2 + f3) * p.foldl (fun acc (_, _, c) => acc + c.natAbs) 0 < 2 ^ W :=
    of_decide_eq_true hsp.2
  set l1 := p.foldl (fun acc (_, _, c) => acc + c.natAbs) 0
  -- Step 1: packPoly2Radix21 W p = (packLanes W 441 fp0, packLanes W 441 fn0) with bounds ≤ l1 & degrees ≤ (20-f0-f1, 20-f2-f3)!
  have hpack : ∃ fp0 fn0 : Nat → Nat,
      packPoly2Radix21 W p = (packLanes W 441 fp0, packLanes W 441 fn0) ∧
      (∀ k < 441, fp0 k ≤ l1 ∧ fn0 k ≤ l1) ∧
      (∀ e0 < 21, ∀ e5 < 21, (20 - f0 - f1 < e0 ∨ 20 - f2 - f3 < e5) →
        fp0 (e0 + 21 * e5) = 0 ∧ fn0 (e0 + 21 * e5) = 0) ∧
      evalRadix21BandR W (packLanes W 441 fp0, packLanes W 441 fn0) x0 x5 = evalPoly2R x0 x5 p := by
    have hfold : ∀ (l : List (Nat × Nat × Int)) (fp fn : Nat → Nat) (b : Nat),
        (∀ t ∈ l, t.1 + f0 + f1 ≤ 20 ∧ t.2.1 + f2 + f3 ≤ 20) →
        (∀ k < 441, fp k ≤ b ∧ fn k ≤ b) →
        (∀ e0 < 21, ∀ e5 < 21, (20 - f0 - f1 < e0 ∨ 20 - f2 - f3 < e5) →
          fp (e0 + 21 * e5) = 0 ∧ fn (e0 + 21 * e5) = 0) →
        l.foldl (fun acc (_, _, c) => acc + c.natAbs) b < 2 ^ W →
        ∃ fp' fn' : Nat → Nat,
          l.foldl (fun acc (e0, e5, c) => SignedBand.addAtLane W acc (e0 + 21 * e5) c)
            (packLanes W 441 fp, packLanes W 441 fn) = (packLanes W 441 fp', packLanes W 441 fn') ∧
          (∀ k < 441, fp' k ≤ l.foldl (fun acc (_, _, c) => acc + c.natAbs) b ∧
                      fn' k ≤ l.foldl (fun acc (_, _, c) => acc + c.natAbs) b) ∧
          (∀ e0 < 21, ∀ e5 < 21, (20 - f0 - f1 < e0 ∨ 20 - f2 - f3 < e5) →
            fp' (e0 + 21 * e5) = 0 ∧ fn' (e0 + 21 * e5) = 0) ∧
          evalRadix21BandR W (packLanes W 441 fp', packLanes W 441 fn') x0 x5 =
            evalRadix21BandR W (packLanes W 441 fp, packLanes W 441 fn) x0 x5 + evalPoly2R x0 x5 l := by
      intro l; induction l with
      | nil => intro fp fn b _ hb hz _; exact ⟨fp, fn, rfl, hb, hz, by simp [evalPoly2R]⟩
      | cons hd tl ih =>
        rcases hd with ⟨a0, a5, c⟩
        intro fp fn b hdl hb hz hlt
        have ha := hdl (a0, a5, c) (List.Mem.head tl)
        dsimp only at ha
        have hlane_lt : a0 + 21 * a5 < 441 := by omega
        have hfold_mono : ∀ (xs : List (Nat × Nat × Int)) (a : Nat),
            a ≤ xs.foldl (fun acc (_, _, c') => acc + c'.natAbs) a := by
          intro xs; induction xs with
          | nil => intro a; exact le_refl a
          | cons _ t iht => intro a; simp only [List.foldl_cons]; exact le_trans (Nat.le_add_right _ _) (iht _)
        have hlt_cur : b + c.natAbs < 2 ^ W := Nat.lt_of_le_of_lt (hfold_mono tl (b + c.natAbs)) hlt
        rcases SignedBand.addAtLane_pack W 441 (a0 + 21 * a5) hlane_lt c fp fn with ⟨fp1, fn1, hadd_eq, hdiff1, hle1⟩
        have hb1 : ∀ k < 441, fp1 k ≤ b + c.natAbs ∧ fn1 k ≤ b + c.natAbs := fun k hk => by
          have hk' := hb k hk; have h1 := hle1 k
          split at h1 <;> omega
        have hz1 : ∀ e0 < 21, ∀ e5 < 21, (20 - f0 - f1 < e0 ∨ 20 - f2 - f3 < e5) →
            fp1 (e0 + 21 * e5) = 0 ∧ fn1 (e0 + 21 * e5) = 0 := by
          intro e0 he0 e5 he5 hgt
          have hne : e0 + 21 * e5 ≠ a0 + 21 * a5 := by omega
          have h0 := hz e0 he0 e5 he5 hgt
          have h1 := hle1 (e0 + 21 * e5)
          simp only [hne, ite_false, add_zero, h0.1, h0.2] at h1
          omega
        have heval1 : evalRadix21BandR W (packLanes W 441 fp1, packLanes W 441 fn1) x0 x5 =
            evalRadix21BandR W (packLanes W 441 fp, packLanes W 441 fn) x0 x5 + (c : ℝ) * x0 ^ a0 * x5 ^ a5 := by
          unfold evalRadix21BandR
          have hterm : ∀ e0 ∈ Finset.range 21, ∀ e5 ∈ Finset.range 21,
              ((SignedBand.lane W (packLanes W 441 fp1, packLanes W 441 fn1) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5 =
              ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5 +
              if e0 = a0 ∧ e5 = a5 then (c : ℝ) * x0 ^ a0 * x5 ^ a5 else 0 := by
            intro e0 he0 e5 he5
            have he0' := Finset.mem_range.mp he0; have he5' := Finset.mem_range.mp he5
            have hk_lt : e0 + 21 * e5 < 441 := by omega
            unfold SignedBand.lane
            rw [getLane_packLanes W 441 fp1 (fun i hi => by have := (hb1 i hi).1; omega) _ hk_lt,
                getLane_packLanes W 441 fn1 (fun i hi => by have := (hb1 i hi).2; omega) _ hk_lt,
                getLane_packLanes W 441 fp (fun i hi => by have := (hb i hi).1; omega) _ hk_lt,
                getLane_packLanes W 441 fn (fun i hi => by have := (hb i hi).2; omega) _ hk_lt]
            have hd := hdiff1 (e0 + 21 * e5)
            by_cases hpair : e0 = a0 ∧ e5 = a5
            · rcases hpair with ⟨rfl, rfl⟩
              simp only [ite_true] at hd
              have hdR : ((fp1 (e0 + 21 * e5) : Int) - (fn1 (e0 + 21 * e5) : Int) : ℝ) =
                  ((fp (e0 + 21 * e5) : Int) - (fn (e0 + 21 * e5) : Int) : ℝ) + (c : ℝ) := by exact_mod_cast hd
              simp only [true_and, ite_true]
              have hdR' : (fp1 (e0 + 21 * e5) : ℝ) - (fn1 (e0 + 21 * e5) : ℝ) =
                  (fp (e0 + 21 * e5) : ℝ) - (fn (e0 + 21 * e5) : ℝ) + (c : ℝ) := by
                simpa [Int.cast_sub, Int.cast_natCast] using hdR
              push_cast; rw [hdR']; ring
            · have hne : e0 + 21 * e5 ≠ a0 + 21 * a5 := by omega
              simp only [hne, ite_false, add_zero] at hd
              simp only [hpair, ite_false, add_zero]
              rw [hd]
          have hsum_add :
              (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
                ((SignedBand.lane W (packLanes W 441 fp1, packLanes W 441 fn1) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) =
              (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
                ((SignedBand.lane W (packLanes W 441 fp, packLanes W 441 fn) (e0 + 21 * e5) : Int) : ℝ) * x0 ^ e0 * x5 ^ e5) +
              (∑ e0 ∈ Finset.range 21, ∑ e5 ∈ Finset.range 21,
                if e0 = a0 ∧ e5 = a5 then (c : ℝ) * x0 ^ a0 * x5 ^ a5 else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun e0 he0 => ?_
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun e5 he5 => hterm e0 he0 e5 he5
          rw [hsum_add]; congr 1
          have hpick : ∀ e0 ∈ Finset.range 21,
              (∑ e5 ∈ Finset.range 21, if e0 = a0 ∧ e5 = a5 then (c : ℝ) * x0 ^ a0 * x5 ^ a5 else 0) =
              if e0 = a0 then (c : ℝ) * x0 ^ a0 * x5 ^ a5 else 0 := by
            intro e0 _; by_cases h0 : e0 = a0
            · subst h0; simp only [true_and, ite_true, Finset.sum_ite_eq', Finset.mem_range.mpr (by omega : a5 < 21)]
            · simp [h0]
          rw [Finset.sum_congr rfl hpick, Finset.sum_ite_eq']
          simp [Finset.mem_range.mpr (by omega : a0 < 21)]
        rcases ih fp1 fn1 (b + c.natAbs) (fun t ht => hdl t (List.Mem.tail _ ht)) hb1 hz1 hlt with ⟨fp', fn', heq', hb', hz', hev'⟩
        refine ⟨fp', fn', ?_, hb', hz', ?_⟩
        · simp only [List.foldl_cons, hadd_eq]; exact heq'
        · rw [hev', heval1]; simp only [evalPoly2R]; ring
    have h0_eq : ((0 : Nat), (0 : Nat)) = (packLanes W 441 (fun _ => 0), packLanes W 441 (fun _ => 0)) := by
      simp [packLanes_zero]
    have hl1_1 : l1 < 2 ^ W := by
      have h4p : 1 ≤ 4 ^ (f0 + f1 + f2 + f3) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hdeg_p : ∀ t ∈ p, t.1 + f0 + f1 ≤ 20 ∧ t.2.1 + f2 + f3 ≤ 20 := fun t ht => by
      have h := Bool.and_eq_true _ _ |>.mp (hdeg_all t ht)
      exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩
    rcases hfold p (fun _ => 0) (fun _ => 0) 0 hdeg_p (fun _ _ => ⟨by omega, by omega⟩) (fun _ _ _ _ _ => ⟨rfl, rfl⟩) hl1_1 with
      ⟨fp0, fn0, heq0, hb0, hz0, hev0⟩
    have hzero_eval : evalRadix21BandR W (packLanes W 441 (fun _ => 0), packLanes W 441 (fun _ => 0)) x0 x5 = 0 := by
      unfold evalRadix21BandR; simp [packLanes_zero, SignedBand.lane, getLane]
    unfold packPoly2Radix21
    rw [h0_eq, heq0]
    exact ⟨fp0, fn0, rfl, hb0, hz0, by rw [hev0, hzero_eval, zero_add]⟩
  rcases hpack with ⟨fp0, fn0, hpack_eq, hb0, hz0, hev0⟩
  -- Step 2: Chain the 4 recursive loops (`repPos W f0`, `repNeg W f1`, `repPos (21*W) f2`, `repNeg (21*W) f3`)!
  have hrep_pos0 : ∀ n d0 d5 bd fp fn, d0 + n ≤ 20 → d5 ≤ 20 → 4 ^ n * bd < 2 ^ W →
      (∀ k < 441, fp k ≤ bd ∧ fn k ≤ bd) →
      (∀ e0 < 21, ∀ e5 < 21, (d0 < e0 ∨ d5 < e5) → fp (e0 + 21 * e5) = 0 ∧ fn (e0 + 21 * e5) = 0) →
      ∃ fp' fn', applyZonalPFactorsBand.repPos W n (packLanes W 441 fp, packLanes W 441 fn) = (packLanes W 441 fp', packLanes W 441 fn') ∧
        (∀ k < 441, fp' k ≤ 4 ^ n * bd ∧ fn' k ≤ 4 ^ n * bd) ∧
        (∀ e0 < 21, ∀ e5 < 21, (d0 + n < e0 ∨ d5 < e5) → fp' (e0 + 21 * e5) = 0 ∧ fn' (e0 + 21 * e5) = 0) ∧
        evalRadix21BandR W (packLanes W 441 fp', packLanes W 441 fn') x0 x5 =
          (2 + 2 * x0) ^ n * evalRadix21BandR W (packLanes W 441 fp, packLanes W 441 fn) x0 x5 := by
    intro n; induction n with
    | zero => intro d0 d5 bd fp fn _ _ _ hb hz; exact ⟨fp, fn, rfl, by simpa using hb, by simpa using hz, by simp⟩
    | succ m ih =>
      intro d0 d5 bd fp fn hd0 hd5 h4m hb hz
      have h4_1 : 4 * bd < 2 ^ W := by
        have : 4 ^ (m + 1) = 4 ^ m * 4 := Nat.pow_succ 4 m
        have : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by omega)
        nlinarith
      have hst := (mulLinear2Band_step W d0 d5 bd fp fn (by omega) hd5 hb hz h4_1).1 (by omega)
      rcases hst with ⟨heq1, hb1, hz1, hev1⟩
      have h4_next : 4 ^ m * (4 * bd) < 2 ^ W := by rw [Nat.pow_succ] at h4m; linarith
      rcases ih (d0 + 1) d5 (4 * bd) _ _ (by omega) hd5 h4_next hb1 hz1 with ⟨fp', fn', heq2, hb2, hz2, hev2⟩
      refine ⟨fp', fn', ?_, ?_, ?_, ?_⟩
      · unfold applyZonalPFactorsBand.repPos; rw [heq1]; exact heq2
      · intro k hk; have h := hb2 k hk; rw [Nat.pow_succ]; constructor <;> linarith
      · intro e0 he0 e5 he5 hgt; exact hz2 e0 he0 e5 he5 (by omega)
      · rw [hev2, hev1 x0 x5, pow_succ]; ring
  have hrep_neg0 : ∀ n d0 d5 bd fp fn, d0 + n ≤ 20 → d5 ≤ 20 → 4 ^ n * bd < 2 ^ W →
      (∀ k < 441, fp k ≤ bd ∧ fn k ≤ bd) →
      (∀ e0 < 21, ∀ e5 < 21, (d0 < e0 ∨ d5 < e5) → fp (e0 + 21 * e5) = 0 ∧ fn (e0 + 21 * e5) = 0) →
      ∃ fp' fn', applyZonalPFactorsBand.repNeg W n (packLanes W 441 fp, packLanes W 441 fn) = (packLanes W 441 fp', packLanes W 441 fn') ∧
        (∀ k < 441, fp' k ≤ 4 ^ n * bd ∧ fn' k ≤ 4 ^ n * bd) ∧
        (∀ e0 < 21, ∀ e5 < 21, (d0 + n < e0 ∨ d5 < e5) → fp' (e0 + 21 * e5) = 0 ∧ fn' (e0 + 21 * e5) = 0) ∧
        evalRadix21BandR W (packLanes W 441 fp', packLanes W 441 fn') x0 x5 =
          (2 - 2 * x0) ^ n * evalRadix21BandR W (packLanes W 441 fp, packLanes W 441 fn) x0 x5 := by
    intro n; induction n with
    | zero => intro d0 d5 bd fp fn _ _ _ hb hz; exact ⟨fp, fn, rfl, by simpa using hb, by simpa using hz, by simp⟩
    | succ m ih =>
      intro d0 d5 bd fp fn hd0 hd5 h4m hb hz
      have h4_1 : 4 * bd < 2 ^ W := by
        have : 4 ^ (m + 1) = 4 ^ m * 4 := Nat.pow_succ 4 m
        have : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by omega)
        nlinarith
      have hst := (mulLinear2Band_step W d0 d5 bd fp fn (by omega) hd5 hb hz h4_1).2.1 (by omega)
      rcases hst with ⟨heq1, hb1, hz1, hev1⟩
      have h4_next : 4 ^ m * (4 * bd) < 2 ^ W := by rw [Nat.pow_succ] at h4m; linarith
      rcases ih (d0 + 1) d5 (4 * bd) _ _ (by omega) hd5 h4_next hb1 hz1 with ⟨fp', fn', heq2, hb2, hz2, hev2⟩
      refine ⟨fp', fn', ?_, ?_, ?_, ?_⟩
      · unfold applyZonalPFactorsBand.repNeg; rw [heq1]; exact heq2
      · intro k hk; have h := hb2 k hk; rw [Nat.pow_succ]; constructor <;> linarith
      · intro e0 he0 e5 he5 hgt; exact hz2 e0 he0 e5 he5 (by omega)
      · rw [hev2, hev1 x0 x5, pow_succ]; ring
  have hrep_pos5 : ∀ n d0 d5 bd fp fn, d0 ≤ 20 → d5 + n ≤ 20 → 4 ^ n * bd < 2 ^ W →
      (∀ k < 441, fp k ≤ bd ∧ fn k ≤ bd) →
      (∀ e0 < 21, ∀ e5 < 21, (d0 < e0 ∨ d5 < e5) → fp (e0 + 21 * e5) = 0 ∧ fn (e0 + 21 * e5) = 0) →
      ∃ fp' fn', applyZonalPFactorsBand.repPos (21 * W) n (packLanes W 441 fp, packLanes W 441 fn) = (packLanes W 441 fp', packLanes W 441 fn') ∧
        (∀ k < 441, fp' k ≤ 4 ^ n * bd ∧ fn' k ≤ 4 ^ n * bd) ∧
        (∀ e0 < 21, ∀ e5 < 21, (d0 < e0 ∨ d5 + n < e5) → fp' (e0 + 21 * e5) = 0 ∧ fn' (e0 + 21 * e5) = 0) ∧
        evalRadix21BandR W (packLanes W 441 fp', packLanes W 441 fn') x0 x5 =
          (2 + 2 * x5) ^ n * evalRadix21BandR W (packLanes W 441 fp, packLanes W 441 fn) x0 x5 := by
    intro n; induction n with
    | zero => intro d0 d5 bd fp fn _ _ _ hb hz; exact ⟨fp, fn, rfl, by simpa using hb, by simpa using hz, by simp⟩
    | succ m ih =>
      intro d0 d5 bd fp fn hd0 hd5 h4m hb hz
      have h4_1 : 4 * bd < 2 ^ W := by
        have : 4 ^ (m + 1) = 4 ^ m * 4 := Nat.pow_succ 4 m
        have : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by omega)
        nlinarith
      have hst := (mulLinear2Band_step W d0 d5 bd fp fn hd0 (by omega) hb hz h4_1).2.2.1 (by omega)
      rcases hst with ⟨heq1, hb1, hz1, hev1⟩
      have h4_next : 4 ^ m * (4 * bd) < 2 ^ W := by rw [Nat.pow_succ] at h4m; linarith
      rcases ih d0 (d5 + 1) (4 * bd) _ _ hd0 (by omega) h4_next hb1 hz1 with ⟨fp', fn', heq2, hb2, hz2, hev2⟩
      refine ⟨fp', fn', ?_, ?_, ?_, ?_⟩
      · unfold applyZonalPFactorsBand.repPos; rw [heq1]; exact heq2
      · intro k hk; have h := hb2 k hk; rw [Nat.pow_succ]; constructor <;> linarith
      · intro e0 he0 e5 he5 hgt; exact hz2 e0 he0 e5 he5 (by omega)
      · rw [hev2, hev1 x0 x5, pow_succ]; ring
  have hrep_neg5 : ∀ n d0 d5 bd fp fn, d0 ≤ 20 → d5 + n ≤ 20 → 4 ^ n * bd < 2 ^ W →
      (∀ k < 441, fp k ≤ bd ∧ fn k ≤ bd) →
      (∀ e0 < 21, ∀ e5 < 21, (d0 < e0 ∨ d5 < e5) → fp (e0 + 21 * e5) = 0 ∧ fn (e0 + 21 * e5) = 0) →
      ∃ fp' fn', applyZonalPFactorsBand.repNeg (21 * W) n (packLanes W 441 fp, packLanes W 441 fn) = (packLanes W 441 fp', packLanes W 441 fn') ∧
        (∀ k < 441, fp' k ≤ 4 ^ n * bd ∧ fn' k ≤ 4 ^ n * bd) ∧
        (∀ e0 < 21, ∀ e5 < 21, (d0 < e0 ∨ d5 + n < e5) → fp' (e0 + 21 * e5) = 0 ∧ fn' (e0 + 21 * e5) = 0) ∧
        evalRadix21BandR W (packLanes W 441 fp', packLanes W 441 fn') x0 x5 =
          (2 - 2 * x5) ^ n * evalRadix21BandR W (packLanes W 441 fp, packLanes W 441 fn) x0 x5 := by
    intro n; induction n with
    | zero => intro d0 d5 bd fp fn _ _ _ hb hz; exact ⟨fp, fn, rfl, by simpa using hb, by simpa using hz, by simp⟩
    | succ m ih =>
      intro d0 d5 bd fp fn hd0 hd5 h4m hb hz
      have h4_1 : 4 * bd < 2 ^ W := by
        have : 4 ^ (m + 1) = 4 ^ m * 4 := Nat.pow_succ 4 m
        have : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by omega)
        nlinarith
      have hst := (mulLinear2Band_step W d0 d5 bd fp fn hd0 (by omega) hb hz h4_1).2.2.2 (by omega)
      rcases hst with ⟨heq1, hb1, hz1, hev1⟩
      have h4_next : 4 ^ m * (4 * bd) < 2 ^ W := by rw [Nat.pow_succ] at h4m; linarith
      rcases ih d0 (d5 + 1) (4 * bd) _ _ hd0 (by omega) h4_next hb1 hz1 with ⟨fp', fn', heq2, hb2, hz2, hev2⟩
      refine ⟨fp', fn', ?_, ?_, ?_, ?_⟩
      · unfold applyZonalPFactorsBand.repNeg; rw [heq1]; exact heq2
      · intro k hk; have h := hb2 k hk; rw [Nat.pow_succ]; constructor <;> linarith
      · intro e0 he0 e5 he5 hgt; exact hz2 e0 he0 e5 he5 (by omega)
      · rw [hev2, hev1 x0 x5, pow_succ]; ring
  -- Chain all 4 passes (handling empty p trivially when f0+f1 > 20 or f2+f3 > 20)!
  by_cases hfp : f0 + f1 ≤ 20 ∧ f2 + f3 ≤ 20
  · have hlt0 : 4 ^ f0 * l1 < 2 ^ W := by
      have hpow : 4 ^ f0 ≤ 4 ^ (f0 + f1 + f2 + f3) := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    rcases hrep_pos0 f0 (20 - f0 - f1) (20 - f2 - f3) l1 fp0 fn0 (by omega) (by omega) hlt0 hb0 hz0 with
      ⟨fp1, fn1, heq1, hb1, hz1, hev1⟩
    have hlt1 : 4 ^ f1 * (4 ^ f0 * l1) < 2 ^ W := by
      have hpow : 4 ^ f1 * 4 ^ f0 ≤ 4 ^ (f0 + f1 + f2 + f3) := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    rcases hrep_neg0 f1 (20 - f0 - f1 + f0) (20 - f2 - f3) (4 ^ f0 * l1) fp1 fn1 (by omega) (by omega) hlt1 hb1 hz1 with
      ⟨fp2, fn2, heq2, hb2, hz2, hev2⟩
    have hlt2 : 4 ^ f2 * (4 ^ f1 * (4 ^ f0 * l1)) < 2 ^ W := by
      have hpow : 4 ^ f2 * (4 ^ f1 * 4 ^ f0) ≤ 4 ^ (f0 + f1 + f2 + f3) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    rcases hrep_pos5 f2 (20 - f0 - f1 + f0 + f1) (20 - f2 - f3) (4 ^ f1 * (4 ^ f0 * l1)) fp2 fn2 (by omega) (by omega) hlt2 hb2 hz2 with
      ⟨fp3, fn3, heq3, hb3, hz3, hev3⟩
    have hlt3 : 4 ^ f3 * (4 ^ f2 * (4 ^ f1 * (4 ^ f0 * l1))) < 2 ^ W := by
      have hpow : 4 ^ f3 * (4 ^ f2 * (4 ^ f1 * 4 ^ f0)) = 4 ^ (f0 + f1 + f2 + f3) := by
        rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      nlinarith
    rcases hrep_neg5 f3 (20 - f0 - f1 + f0 + f1) (20 - f2 - f3 + f2) (4 ^ f2 * (4 ^ f1 * (4 ^ f0 * l1))) fp3 fn3 (by omega) (by omega) hlt3 hb3 hz3 with
      ⟨fp4, fn4, heq4, _, _, hev4⟩
    unfold applyZonalPFactorsBand
    rw [hpack_eq, heq1, heq2, heq3, heq4, hev4, hev3, hev2, hev1, hev0]
    ring
  · -- If f0+f1 > 20 or f2+f3 > 20, then p MUST be empty (`[]`), so both sides are 0!
    cases p with
    | nil =>
      have h0 : packPoly2Radix21 W [] = (0, 0) := rfl
      have hpos0 : ∀ sh n, applyZonalPFactorsBand.repPos sh n (0, 0) = (0, 0) := fun sh n => by
        induction n with | zero => rfl | succ m ih => unfold applyZonalPFactorsBand.repPos mulLinear2BandPos; simp [ih]
      have hneg0 : ∀ sh n, applyZonalPFactorsBand.repNeg sh n (0, 0) = (0, 0) := fun sh n => by
        induction n with | zero => rfl | succ m ih => unfold applyZonalPFactorsBand.repNeg mulLinear2BandNeg; simp [ih]
      unfold applyZonalPFactorsBand
      rw [h0, hpos0, hneg0, hpos0, hneg0]
      simp [evalRadix21BandR, SignedBand.lane, getLane, evalPoly2R]
    | cons hd tl =>
      have h := Bool.and_eq_true _ _ |>.mp (hdeg_all hd (List.Mem.head tl))
      have h1 := of_decide_eq_true h.1
      have h2 := of_decide_eq_true h.2
      omega

/-! ## 4. Exact Real Algebraic Zonal Identities (`C1`, `C2`, `C3` Type A & B, `C4`) -/

theorem evalPoly6R_zonalS_C4 (x : Fin 6 → ℝ) :
    evalPoly6R zonalS0PolyC4 x = x 1 + x 2 + x 3 + x 4 ∧
    evalPoly6R zonalS1PolyC4 x = x 1 + x 2 - x 3 - x 4 ∧
    evalPoly6R zonalS2PolyC4 x = x 1 - x 2 + x 3 - x 4 ∧
    evalPoly6R zonalS3PolyC4 x = x 1 - x 2 - x 3 + x 4 := by
  unfold zonalS0PolyC4 zonalS1PolyC4 zonalS2PolyC4 zonalS3PolyC4
  simp only [evalPoly6R_normalizePoly, evalPoly6R, evalMon6R, monExp]
  refine ⟨by norm_num; ring, by norm_num; ring, by norm_num; ring, by norm_num; ring⟩

theorem evalPoly6R_zonalS_C3B (x : Fin 6 → ℝ) :
    evalPoly6R zonalS0PolyC3B x = 1 + x 0 + x 1 + x 2 ∧
    evalPoly6R zonalS1PolyC3B x = 1 - x 0 + x 1 - x 2 ∧
    evalPoly6R zonalS2PolyC3B x = 1 + x 0 - x 1 - x 2 ∧
    evalPoly6R zonalS3PolyC3B x = 1 - x 0 - x 1 + x 2 := by
  unfold zonalS0PolyC3B zonalS1PolyC3B zonalS2PolyC3B zonalS3PolyC3B
  simp only [evalPoly6R_normalizePoly, evalPoly6R, evalMon6R, monExp]
  refine ⟨by norm_num; ring, by norm_num; ring, by norm_num; ring, by norm_num; ring⟩

theorem evalPoly6R_zonalS_C3A (x : Fin 6 → ℝ) :
    evalPoly6R zonalS0PolyC3A x = 2 * x 0 + 2 * x 1 ∧
    evalPoly6R zonalS2PolyC3A x = 2 * x 0 - 2 * x 1 := by
  unfold zonalS0PolyC3A zonalS2PolyC3A
  simp only [evalPoly6R_normalizePoly, evalPoly6R, evalMon6R, monExp]
  refine ⟨by norm_num, by norm_num; ring⟩

theorem ipsPts_one_two {n : ℕ} (u v w : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    ipsPts [u] [v, w] 0 = 1 ∧
    ipsPts [u] [v, w] 1 = inner ℝ v w ∧
    ipsPts [u] [v, w] 2 = inner ℝ u v ∧
    ipsPts [u] [v, w] 3 = inner ℝ u w ∧
    ipsPts [u] [v, w] 4 = inner ℝ u v ∧
    ipsPts [u] [v, w] 5 = inner ℝ u w := by
  unfold ipsPts eltPt; simp [hu]

theorem ipsPts_two_two_shared {n : ℕ} (u v w : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    ipsPts [u, v] [u, w] 0 = inner ℝ u v ∧
    ipsPts [u, v] [u, w] 1 = inner ℝ u w ∧
    ipsPts [u, v] [u, w] 2 = 1 ∧
    ipsPts [u, v] [u, w] 3 = inner ℝ u w ∧
    ipsPts [u, v] [u, w] 4 = inner ℝ v u ∧
    ipsPts [u, v] [u, w] 5 = inner ℝ v w := by
  unfold ipsPts eltPt; simp [hu]

theorem ipsPts_two_two_disjoint {n : ℕ} (u0 u1 u2 u3 : EuclideanSpace ℝ (Fin n)) :
    ipsPts [u0, u1] [u2, u3] 0 = inner ℝ u0 u1 ∧
    ipsPts [u0, u1] [u2, u3] 1 = inner ℝ u2 u3 ∧
    ipsPts [u0, u1] [u2, u3] 2 = inner ℝ u0 u2 ∧
    ipsPts [u0, u1] [u2, u3] 3 = inner ℝ u0 u3 ∧
    ipsPts [u0, u1] [u2, u3] 4 = inner ℝ u1 u2 ∧
    ipsPts [u0, u1] [u2, u3] 5 = inner ℝ u1 u3 := by
  unfold ipsPts eltPt; simp

/-! ## 5. Master Level-2 Union Partition Theorem (`zonal_level2_fiber_nonneg`) -/

noncomputable def pairList {α : Type*} [DecidableEq α] (e : Finset α) : List α :=
  if h : e.card = 2 then
    let u := Classical.choose (Finset.card_eq_two.mp h)
    let v := Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp h))
    [u, v]
  else []

theorem pairList_spec {α : Type*} [DecidableEq α] (e : Finset α) (he : e.card = 2) :
    ∃ u v, u ≠ v ∧ pairList e = [u, v] ∧ ({u, v} : Finset α) = e := by
  have hex := Finset.card_eq_two.mp he
  have hspec := Classical.choose_spec hex
  have hv := Classical.choose_spec hspec
  refine ⟨Classical.choose hex, Classical.choose hspec, hv.1, ?_, hv.2.symm⟩
  unfold pairList
  simp [he]

theorem pairList_toFinset {α : Type*} [DecidableEq α] (e : Finset α) (he : e.card = 2) :
    (pairList e).toFinset = e := by
  rcases pairList_spec e he with ⟨u, v, _, hpl, hset⟩
  rw [hpl, List.toFinset_cons, List.toFinset_cons, List.toFinset_nil]
  exact hset

theorem pairList_length {α : Type*} [DecidableEq α] (e : Finset α) (he : e.card = 2) :
    (pairList e).length = 2 := by
  rcases pairList_spec e he with ⟨u, v, _, hpl, _⟩
  rw [hpl]; rfl

noncomputable def level2Subsets {n : ℕ} (C : Finset (EuclideanSpace ℝ (Fin n))) :
    List (List (EuclideanSpace ℝ (Fin n))) :=
  [] :: (C.toList.map fun u => [u]) ++ ((C.powersetCard 2).toList.map pairList)

theorem level2Subsets_valid {n : ℕ} {s : ℝ} (C : Finset (EuclideanSpace ℝ (Fin n)))
    (hC : IsSphericalCode n s C) :
    ∀ J ∈ level2Subsets C, J.length ≤ 2 ∧ ∀ v ∈ J, ‖v‖ = 1 := by
  intro J hJ
  unfold level2Subsets at hJ
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hJ
  rcases hJ with rfl | ⟨u, hu, rfl⟩ | ⟨e, he, rfl⟩
  · simp
  · refine ⟨by simp, fun v hv => ?_⟩
    simp only [List.mem_singleton] at hv; subst hv
    exact hC.1 v (Finset.mem_toList.mp hu)
  · rcases Finset.mem_powersetCard.mp (Finset.mem_toList.mp he) with ⟨hsub, hcard⟩
    rcases pairList_spec e hcard with ⟨u, v, _, hpl, hset⟩
    rw [hpl]
    refine ⟨by simp, fun w hw => ?_⟩
    have hw_e : w ∈ e := by
      rw [← hset]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> simp
    exact hC.1 w (hsub hw_e)

def zonalRowIndex (d2 : ℕ) (l : ℕ × ℕ) (orb : ℕ) (t : ℕ × ℕ) : ℕ :=
  let n0 := (admTuples d2 l 0).length
  let n1 := (admTuples d2 l 1).length
  let base := if orb == 0 then 0 else if orb == 1 then n0 else n0 + n1
  let pos := (admTuples d2 l orb).idxOf t
  base + pos

noncomputable def zonalBlockPairVal {n : ℕ} (cfg : ZonalCfg) (l : ℕ × ℕ) (F : ChunkedTriFactor)
    (J1 J2 : List (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ((admTuples cfg.d2 l J1.length).map fun a =>
    ((admTuples cfg.d2 l J2.length).map fun b =>
      ((sumFin F.dim (fun k =>
          F.getEntry (zonalRowIndex cfg.d2 l J1.length a) k *
          F.getEntry (zonalRowIndex cfg.d2 l J2.length b) k) : ℤ) : ℝ) *
        zhat cfg l J1 J2 a b).sum).sum

theorem zonalBlockPairVal_symm {n : ℕ} {cfg : ZonalCfg}
    (hcfg : checkZonalCfgValid cfg = true) (l : ℕ × ℕ) (F : ChunkedTriFactor)
    (J1 J2 : List (EuclideanSpace ℝ (Fin n))) :
    zonalBlockPairVal cfg l F J2 J1 = zonalBlockPairVal cfg l F J1 J2 := by
  unfold zonalBlockPairVal
  rw [list_sum_map_swap]
  congr 1; refine List.map_congr_left fun a _ => ?_
  congr 1; refine List.map_congr_left fun b _ => ?_
  rw [zhat_symm cfg hcfg l J2 J1 b a]
  have hsum : sumFin F.dim (fun k =>
      F.getEntry (zonalRowIndex cfg.d2 l J2.length b) k *
      F.getEntry (zonalRowIndex cfg.d2 l J1.length a) k) =
      sumFin F.dim (fun k =>
      F.getEntry (zonalRowIndex cfg.d2 l J1.length a) k *
      F.getEntry (zonalRowIndex cfg.d2 l J2.length b) k) :=
    sumFin_congr fun k _ => Int.mul_comm _ _
  rw [hsum]

theorem zonalBlockPairVal_reverse_left {n : ℕ} {cfg : ZonalCfg}
    (hcfg : checkZonalCfgValid cfg = true) (l : ℕ × ℕ) (F : ChunkedTriFactor)
    (u v : EuclideanSpace ℝ (Fin n)) (J2 : List (EuclideanSpace ℝ (Fin n))) :
    zonalBlockPairVal cfg l F [v, u] J2 = zonalBlockPairVal cfg l F [u, v] J2 := by
  unfold zonalBlockPairVal
  simp only [List.length_cons, List.length_nil]
  congr 1; refine List.map_congr_left fun a _ => ?_
  congr 1; refine List.map_congr_left fun b _ => ?_
  rw [zhat_reverse_left cfg hcfg l u v J2 a b]

theorem zonalBlockPairVal_reverse_right {n : ℕ} {cfg : ZonalCfg}
    (hcfg : checkZonalCfgValid cfg = true) (l : ℕ × ℕ) (F : ChunkedTriFactor)
    (J1 : List (EuclideanSpace ℝ (Fin n))) (u v : EuclideanSpace ℝ (Fin n)) :
    zonalBlockPairVal cfg l F J1 [v, u] = zonalBlockPairVal cfg l F J1 [u, v] := by
  rw [← zonalBlockPairVal_symm hcfg l F J1 [v, u],
      zonalBlockPairVal_reverse_left hcfg l F u v J1,
      zonalBlockPairVal_symm hcfg l F J1 [u, v]]

theorem zonal_level2_fiber_nonneg {n : ℕ} {s : ℝ} {cfg : ZonalCfg}
    (h_zonal : ZonalPSD n cfg)
    (blocks : List ((ℕ × ℕ) × ChunkedTriFactor))
    (hblocks : ∀ b ∈ blocks, b.1 ∈ irreps cfg.d1)
    (C : Finset (EuclideanSpace ℝ (Fin n))) (hC : IsSphericalCode n s C) :
    let F := level2Subsets C
    let g : List (EuclideanSpace ℝ (Fin n)) → List (EuclideanSpace ℝ (Fin n)) → ℝ :=
      fun J1 J2 => (blocks.map fun (l, B) => zonalBlockPairVal cfg l B J1 J2).sum
    let Fset : Finset (List (EuclideanSpace ℝ (Fin n))) := F.toFinset
    0 ≤ g [] [] +
      (∑ S ∈ C.powersetCard 1, ∑ p ∈ (Fset ×ˢ Fset).filter (fun p => p.1.toFinset ∪ p.2.toFinset = S), g p.1 p.2) +
      (∑ S ∈ C.powersetCard 2, ∑ p ∈ (Fset ×ˢ Fset).filter (fun p => p.1.toFinset ∪ p.2.toFinset = S), g p.1 p.2) +
      (∑ S ∈ C.powersetCard 3, ∑ p ∈ (Fset ×ˢ Fset).filter (fun p => p.1.toFinset ∪ p.2.toFinset = S), g p.1 p.2) +
      (∑ S ∈ C.powersetCard 4, ∑ p ∈ (Fset ×ˢ Fset).filter (fun p => p.1.toFinset ∪ p.2.toFinset = S), g p.1 p.2) := by
  intro F g Fset
  have hF_nodup : F.Nodup := by
    unfold F level2Subsets
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_map, not_or]
      constructor
      · rintro ⟨u, _, h⟩; exact List.cons_ne_nil u [] h
      · rintro ⟨e, he, h⟩
        have hcard := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp he)).2
        have hlen := pairList_length e hcard
        rw [h] at hlen; simp at hlen
    · rw [List.nodup_append]
      refine ⟨C.nodup_toList.map (fun _ _ h => List.cons.inj h |>.1),
              (C.powersetCard 2).nodup_toList.map_on (fun e1 he1 e2 he2 h => by
                have h1 := pairList_toFinset e1 (Finset.mem_powersetCard.mp (Finset.mem_toList.mp he1)).2
                have h2 := pairList_toFinset e2 (Finset.mem_powersetCard.mp (Finset.mem_toList.mp he2)).2
                rw [← h1, ← h2, h]), ?_⟩
      intro x hx y hy hxy
      subst hxy
      rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨e, he, h⟩
      have hlen := pairList_length e (Finset.mem_powersetCard.mp (Finset.mem_toList.mp he)).2
      rw [h] at hlen; simp at hlen
  have htot_nonneg : 0 ≤ ∑ p ∈ Fset ×ˢ Fset, g p.1 p.2 := by
    have hlist_eq : (∑ p ∈ Fset ×ˢ Fset, g p.1 p.2) =
        (blocks.map fun (l, B) =>
          ((List.range F.length).map fun i => ((List.range F.length).map fun j =>
            zonalBlockPairVal cfg l B (F.getD i []) (F.getD j [])).sum).sum).sum := by
      rw [Finset.sum_product]
      have hsum_F : ∀ f : List (EuclideanSpace ℝ (Fin n)) → ℝ,
          ∑ J ∈ Fset, f J = ((List.range F.length).map fun i => f (F.getD i [])).sum := by
        intro f
        rw [List.sum_toFinset _ hF_nodup]
        have hr : ∀ (l : List (List (EuclideanSpace ℝ (Fin n)))),
            ((List.range l.length).map fun i => f (l.getD i [])).sum = (l.map f).sum := by
          intro l; induction l using List.reverseRecOn with
          | nil => simp
          | append_singleton xs x ih =>
            rw [List.length_append, List.length_singleton, List.range_succ, List.map_append,
                List.sum_append, List.map_append, List.sum_append, List.map_singleton,
                List.map_singleton, List.sum_singleton, List.sum_singleton]
            have hp : ((List.range xs.length).map fun i => f ((xs ++ [x]).getD i [])) =
                (List.range xs.length).map fun i => f (xs.getD i []) := by
              refine List.map_congr_left fun i hi => ?_
              have hilt := List.mem_range.mp hi
              simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt]
            rw [hp, ih]
            simp [List.getD_eq_getElem?_getD]
        exact (hr F).symm
      simp_rw [hsum_F]
      have hswap_b : ∀ (bs : List ((ℕ × ℕ) × ChunkedTriFactor)),
          ((List.range F.length).map fun i => ((List.range F.length).map fun j =>
            (bs.map fun (l, B) => zonalBlockPairVal cfg l B (F.getD i []) (F.getD j [])).sum).sum).sum =
          (bs.map fun (l, B) =>
            ((List.range F.length).map fun i => ((List.range F.length).map fun j =>
              zonalBlockPairVal cfg l B (F.getD i []) (F.getD j [])).sum).sum).sum := by
        intro bs; induction bs with
        | nil => simp
        | cons b tl ih =>
          rcases b with ⟨l, B⟩
          simp only [List.map_cons, List.sum_cons, list_sum_map_add_R2, ih]
      exact hswap_b blocks
    rw [hlist_eq]
    have hall_nn : ∀ b ∈ blocks,
        0 ≤ ((List.range F.length).map fun i => ((List.range F.length).map fun j =>
          zonalBlockPairVal cfg b.1 b.2 (F.getD i []) (F.getD j [])).sum).sum := by
      intro b hb
      rcases b with ⟨l, B⟩
      exact zonalBlock_nonneg_of_ZonalPSD h_zonal l (hblocks (l, B) hb) F (level2Subsets_valid C hC)
        B.dim B.getEntry (fun p a => zonalRowIndex cfg.d2 l (F.getD p []).length a)
    exact List.sum_nonneg fun x hx => by
      rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
      exact hall_nn b hb
  have hsub_C : ∀ J ∈ Fset, J.toFinset ⊆ C ∧ J.toFinset.card ≤ 2 := by
    intro J hJ
    have hJm := List.mem_toFinset.mp hJ
    unfold F level2Subsets at hJm
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hJm
    rcases hJm with rfl | ⟨u, hu, rfl⟩ | ⟨e, he, rfl⟩
    · simp
    · simp [Finset.mem_toList.mp hu]
    · rcases Finset.mem_powersetCard.mp (Finset.mem_toList.mp he) with ⟨hsub, hcard⟩
      rw [pairList_toFinset e hcard]; exact ⟨hsub, by omega⟩
  have hmaps : ∀ p ∈ Fset ×ˢ Fset, p.1.toFinset ∪ p.2.toFinset ∈
      (Finset.range 5).biUnion (fun k => C.powersetCard k) := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    have s1 := hsub_C p.1 h1; have s2 := hsub_C p.2 h2
    refine Finset.mem_biUnion.mpr ⟨(p.1.toFinset ∪ p.2.toFinset).card, ?_, ?_⟩
    · exact Finset.mem_range.mpr (by have := Finset.card_union_le p.1.toFinset p.2.toFinset; omega)
    · exact Finset.mem_powersetCard.mpr ⟨Finset.union_subset s1.1 s2.1, rfl⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Fset ×ˢ Fset)
    (t := (Finset.range 5).biUnion (fun k => C.powersetCard k))
    (g := fun p => p.1.toFinset ∪ p.2.toFinset) (f := fun p => g p.1 p.2) hmaps
  have hdisj : ((Finset.range 5 : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun k => C.powersetCard k) := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S ha hb
    exact hab ((Finset.mem_powersetCard.mp ha).2.symm.trans (Finset.mem_powersetCard.mp hb).2)
  rw [Finset.sum_biUnion hdisj] at hfib
  have hrange5 : ∀ f : ℕ → ℝ, ∑ k ∈ Finset.range 5, f k = f 0 + f 1 + f 2 + f 3 + f 4 := fun f => by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [hrange5] at hfib
  have h0_eq : (∑ S ∈ C.powersetCard 0,
      ∑ p ∈ (Fset ×ˢ Fset).filter (fun p => p.1.toFinset ∪ p.2.toFinset = S), g p.1 p.2) = g [] [] := by
    rw [Finset.powersetCard_zero, Finset.sum_singleton]
    have hfilt0 : (Fset ×ˢ Fset).filter (fun p => p.1.toFinset ∪ p.2.toFinset = ∅) = {([], [])} := by
      ext ⟨J1, J2⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, _⟩, hu⟩
        have h1 : J1.toFinset = ∅ := (Finset.union_eq_empty.mp hu).1
        have h2 : J2.toFinset = ∅ := (Finset.union_eq_empty.mp hu).2
        have hnil : ∀ L : List (EuclideanSpace ℝ (Fin n)), L.toFinset = ∅ → L = [] := fun L hL => by
          cases L with
          | nil => rfl
          | cons x xs =>
            have hx : x ∈ (x :: xs).toFinset := List.mem_toFinset.mpr (List.Mem.head xs)
            rw [hL] at hx; simp at hx
        exact ⟨hnil J1 h1, hnil J2 h2⟩
      · rintro ⟨rfl, rfl⟩
        have hnil : ([] : List (EuclideanSpace ℝ (Fin n))) ∈ Fset :=
          List.mem_toFinset.mpr (by unfold F level2Subsets; simp)
        exact ⟨⟨hnil, hnil⟩, by simp⟩
    rw [hfilt0, Finset.sum_singleton]
  rw [h0_eq] at hfib
  linarith

end ProofrunSdpV2
end
