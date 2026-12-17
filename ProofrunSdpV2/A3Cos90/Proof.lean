module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors

  ProofrunSdpV2.A3Cos90.Proof
  ===========================
  End-to-end kernel-checked real spherical-code proof of the sharp octahedron bound
  `A(3, π/2) ≤ 6` (`∀ C : Finset (EuclideanSpace ℝ (Fin 3)), IsSphericalCode 3 0 C → C.card ≤ 6`),
  built directly from the `b = 64` rounded-factor `ChunkedTriFactor` witness in `Witness.lean`
  through `VerifiedLasserreCert 3 0 cfg3_0 7` and `spherical_code_bound_of_verified_cert`!

  Also proves `zonalPSD_3_cfg3_0 : ZonalPSD 3 cfg3_0` unconditionally over
  `EuclideanSpace ℝ (Fin 3)`, yielding both:
    - `a3_cos90_le_6` (exact Tomar/Houlberg conditional signature on `ZonalPSD 3 cfg3_0`)
    - `a3_cos90_le_6_unconditional` (100% unconditional!).

  Pure kernel-checked proofs over standard Lean 4 foundations only.
-/

public import ProofrunSdpV2.A3Cos90.Witness

@[expose] public section

namespace ProofrunSdpV2.A3Cos90

open ProofrunSdpV2

/-! ## 1. Exact Derived-Entry Bridges (`buildMCols1_sound` → `sumFin`) -/

private theorem mZ00_entry_eq (i j : Nat) (hi : i < 2) (hj : j < 2) :
    (mZ00.get j 2).lane W_M i =
      sumFin 2 (fun k => F_zonal_00.getEntry i k * F_zonal_00.getEntry j k) :=
  buildMCols1_sound F_zonal_00 W_M (by decide) (by decide) carry_z00 i j hi hj

private theorem mZ10_entry_eq :
    m10_00_derived = sumFin 1 (fun k => F_zonal_10.getEntry 0 k * F_zonal_10.getEntry 0 k) :=
  buildMCols1_sound F_zonal_10 W_M (by decide) (by decide) carry_z10 0 0 (by decide) (by decide)

private theorem mZ20_entry_eq :
    m20_00_derived = sumFin 1 (fun k => F_zonal_20.getEntry 0 k * F_zonal_20.getEntry 0 k) :=
  buildMCols1_sound F_zonal_20 W_M (by decide) (by decide) carry_z20 0 0 (by decide) (by decide)

private theorem mZ00_sym :
    (mZ00.get 0 2).lane W_M 1 = m00_01_derived := by
  rw [mZ00_entry_eq 1 0 (by decide) (by decide)]
  unfold m00_01_derived
  rw [mZ00_entry_eq 0 1 (by decide) (by decide)]
  apply sumFin_congr; intro k _; exact Int.mul_comm _ _

/-! ## 2. Exact `zhat` Evaluations for `cfg3_0` on Empty & Singleton Lists -/

private theorem evalZonal_cfg3_00 (J1 J2 : List (EuclideanSpace ℝ (Fin 3))) :
    evalZonal cfg3_0 (0, 0) 0 0 (ipsPts J1 J2) = 1 := by
  unfold evalZonal zonalFile cfg3_0
  simp [Fin.prod_univ_four]

private theorem evalZonal_cfg3_10 (u v : EuclideanSpace ℝ (Fin 3)) :
    evalZonal cfg3_0 (1, 0) 0 0 (ipsPts [u] [v]) = inner ℝ u v := by
  unfold evalZonal zonalFile cfg3_0 ipsPts eltPt
  simp [Fin.prod_univ_four]
  ring

private theorem evalZonal_cfg3_20 (u v : EuclideanSpace ℝ (Fin 3))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    evalZonal cfg3_0 (2, 0) 0 0 (ipsPts [u] [v]) = 3 * (inner ℝ u v) ^ 2 - 1 := by
  unfold evalZonal zonalFile cfg3_0 ipsPts eltPt
  simp [Fin.prod_univ_four, hu, hv]
  ring

private theorem zhat_cfg3_00 (J1 J2 : List (EuclideanSpace ℝ (Fin 3))) :
    zhat cfg3_0 (0, 0) J1 J2 (0, 0) (0, 0) = 1 := by
  unfold zhat; simp [evalZonal_cfg3_00]

private theorem zhat_cfg3_10 (u v : EuclideanSpace ℝ (Fin 3)) :
    zhat cfg3_0 (1, 0) [u] [v] (0, 0) (0, 0) = inner ℝ u v := by
  unfold zhat; simp [evalZonal_cfg3_10]

private theorem zhat_cfg3_20 (u v : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    zhat cfg3_0 (2, 0) [u] [v] (0, 0) (0, 0) = 3 * (inner ℝ u v) ^ 2 - 1 := by
  unfold zhat; simp [evalZonal_cfg3_20 u v hu hv]

/-! ## 3. Helper List-Sum Lemmas & Zonal PSD Decomposition -/

private theorem list_sum_map_add {α : Type*} (xs : List α) (f g : α → ℝ) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [ih]; ring

private theorem list_sum_map_fin3 {α : Type*} (xs : List α) (g : α → Fin 3 → ℝ) :
    (xs.map fun x => ∑ r : Fin 3, g x r).sum = ∑ r : Fin 3, (xs.map fun x => g x r).sum := by
  simp only [Fin.sum_univ_three, list_sum_map_add]

private theorem list_sum_map_mul_left {α : Type*} (xs : List α) (s : ℝ) (f : α → ℝ) :
    (xs.map fun x => s * f x).sum = s * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [ih]; ring

private theorem list_sum_map_mul_right {α : Type*} (xs : List α) (s : ℝ) (f : α → ℝ) :
    (xs.map fun x => f x * s).sum = (xs.map f).sum * s := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [ih]; ring

private theorem list_sum_range_succ (m : ℕ) (f : ℕ → ℝ) :
    ((List.range (m + 1)).map f).sum = ((List.range m).map f).sum + f m := by
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

private theorem list_range_map_getD_sum {α : Type*} (d : α) (l : List α) (f : α → ℝ) :
    ((List.range l.length).map fun i => f (l.getD i d)).sum = (l.map f).sum := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    rw [List.length_append, List.length_singleton, list_sum_range_succ, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton]
    have hprev : ((List.range xs.length).map fun i => f ((xs ++ [x]).getD i d)) =
        (List.range xs.length).map fun i => f (xs.getD i d) := by
      refine List.map_congr_left fun i hi => ?_
      have hilt : i < xs.length := List.mem_range.mp hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt]
    rw [hprev, ih]
    have hlast : (xs ++ [x]).getD xs.length d = x := by
      simp [List.getD_eq_getElem?_getD]
    rw [hlast]

/-- Apply `ZonalPSD 3 cfg3_0` on `F = [[]] ++ C.toList.map ([·])` for the 3 active irreps
    `(0,0), (1,0), (2,0)` with `ChunkedTriFactor` matrices `F_zonal_00`, `F_zonal_10`, `F_zonal_20`! -/
theorem a3_zonal_decomp (C : Finset (EuclideanSpace ℝ (Fin 3)))
    (hC : IsSphericalCode 3 0 C) (h_zonal : ZonalPSD 3 cfg3_0) :
    0 ≤ (B_num_derived : ℝ) +
      (∑ S ∈ C.powersetCard 1, ∑ _x ∈ S,
        ((2 * m00_01_derived + m00_11_derived + m10_00_derived + 2 * m20_00_derived : Int) : ℝ)) +
      (∑ S ∈ C.powersetCard 2, ∑ x ∈ S, ∑ y ∈ S,
        if x = y then 0 else
          ((m00_11_derived : ℝ) + (m10_00_derived : ℝ) * inner ℝ x y +
            (m20_00_derived : ℝ) * (3 * (inner ℝ x y) ^ 2 - 1))) := by
  let L : List (EuclideanSpace ℝ (Fin 3)) := C.toList
  have hL_nodup : L.Nodup := C.nodup_toList
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ C := fun x => Finset.mem_toList
  have hL_sum : ∀ g : EuclideanSpace ℝ (Fin 3) → ℝ, (L.map g).sum = ∑ x ∈ C, g x := by
    intro g
    have h1 : ∑ x ∈ C, g x = ∑ x ∈ L.toFinset, g x := by
      congr 1; ext x; simp [L]
    rw [h1, List.sum_toFinset _ hL_nodup]
  let F : List (List (EuclideanSpace ℝ (Fin 3))) := [] :: L.map (fun x => [x])
  have hF_valid : ∀ J ∈ F, J.length ≤ 2 ∧ ∀ v ∈ J, ‖v‖ = 1 := by
    intro J hJ
    simp only [F, List.mem_cons, List.mem_map] at hJ
    rcases hJ with rfl | ⟨x, hx, rfl⟩
    · simp
    · refine ⟨by simp, fun v hv => ?_⟩
      simp only [List.mem_singleton] at hv; subst hv
      exact hC.1 v ((hL_mem v).mp hx)
  have hF_len : F.length = L.length + 1 := by simp [F]
  have hF_get0 : F.getD 0 [] = [] := rfl
  have hF_getS : ∀ i, i < L.length → F.getD (i + 1) [] = [L.getD i 0] := by
    intro i hi
    simp only [F, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map]
    rw [List.getElem?_eq_getElem hi]
    simp
  have hrange_split : ∀ (g : ℕ → ℝ),
      ((List.range (L.length + 1)).map g).sum = g 0 + ((List.range L.length).map fun i => g (i + 1)).sum := by
    intro g
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    rfl
  -- Block (0, 0): F_zonal_00 (dim = 2; row 0 for empty set, row 1 for singleton)
  have h00_raw := zonalBlock_nonneg_of_ZonalPSD h_zonal (0, 0) (by decide) F hF_valid
    2 F_zonal_00.getEntry (fun p _ => if p == 0 then 0 else 1)
  have h00_eq :
      ((List.range F.length).map fun p => ((List.range F.length).map fun q =>
        ((admTuples cfg3_0.d2 (0, 0) (F.getD p []).length).map fun a =>
          ((admTuples cfg3_0.d2 (0, 0) (F.getD q []).length).map fun b =>
            ((sumFin 2 (fun k => F_zonal_00.getEntry (if p == 0 then 0 else 1) k *
                                 F_zonal_00.getEntry (if q == 0 then 0 else 1) k) : ℤ) : ℝ) *
              zhat cfg3_0 (0, 0) (F.getD p []) (F.getD q []) a b).sum).sum).sum).sum =
      (B_num_derived : ℝ) +
      (∑ _x ∈ C, (2 * (m00_01_derived : ℝ))) +
      (∑ _x ∈ C, ∑ _y ∈ C, (m00_11_derived : ℝ)) := by
    have hadm0 : admTuples cfg3_0.d2 (0, 0) 0 = [(0, 0)] := by decide
    have hadm1 : admTuples cfg3_0.d2 (0, 0) 1 = [(0, 0)] := by decide
    have hB : sumFin 2 (fun k => F_zonal_00.getEntry 0 k * F_zonal_00.getEntry 0 k) = B_num_derived :=
      (mZ00_entry_eq 0 0 (by decide) (by decide)).symm
    have h01 : sumFin 2 (fun k => F_zonal_00.getEntry 0 k * F_zonal_00.getEntry 1 k) = m00_01_derived :=
      (mZ00_entry_eq 0 1 (by decide) (by decide)).symm
    have h10 : sumFin 2 (fun k => F_zonal_00.getEntry 1 k * F_zonal_00.getEntry 0 k) = m00_01_derived := by
      rw [← mZ00_sym]; exact (mZ00_entry_eq 1 0 (by decide) (by decide)).symm
    have h11 : sumFin 2 (fun k => F_zonal_00.getEntry 1 k * F_zonal_00.getEntry 1 k) = m00_11_derived :=
      (mZ00_entry_eq 1 1 (by decide) (by decide)).symm
    rw [hF_len, hrange_split]
    simp only [hF_get0, List.length_nil, hadm0, List.map_singleton, List.sum_singleton]
    rw [hrange_split]
    simp only [hF_get0, List.length_nil, hadm0, List.map_singleton, List.sum_singleton, zhat_cfg3_00,
      mul_one, beq_self_eq_true, ↓reduceIte, hB]
    have hrow0 : ((List.range L.length).map fun i =>
        ((admTuples cfg3_0.d2 (0, 0) (F.getD (i + 1) []).length).map fun b =>
          ((sumFin 2 (fun k => F_zonal_00.getEntry 0 k * F_zonal_00.getEntry (if i + 1 == 0 then 0 else 1) k) : ℤ) : ℝ) *
            zhat cfg3_0 (0, 0) [] (F.getD (i + 1) []) (0, 0) b).sum).sum =
        ∑ _x ∈ C, (m00_01_derived : ℝ) := by
      rw [← hL_sum, ← list_range_map_getD_sum 0 L]
      congr 1; refine List.map_congr_left fun i hi => ?_
      rw [hF_getS i (List.mem_range.mp hi)]
      have hne0 : (i + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero i)
      simp [hadm1, zhat_cfg3_00, hne0, h01]
    have hrows : ((List.range L.length).map fun i =>
        ((List.range (L.length + 1)).map fun q =>
          ((admTuples cfg3_0.d2 (0, 0) (F.getD (i + 1) []).length).map fun a =>
            ((admTuples cfg3_0.d2 (0, 0) (F.getD q []).length).map fun b =>
              ((sumFin 2 (fun k => F_zonal_00.getEntry (if i + 1 == 0 then 0 else 1) k *
                                   F_zonal_00.getEntry (if q == 0 then 0 else 1) k) : ℤ) : ℝ) *
                zhat cfg3_0 (0, 0) (F.getD (i + 1) []) (F.getD q []) a b).sum).sum).sum).sum =
        (∑ _x ∈ C, (m00_01_derived : ℝ)) + (∑ _x ∈ C, ∑ _y ∈ C, (m00_11_derived : ℝ)) := by
      have hinner_i : ∀ i ∈ List.range L.length,
          ((List.range (L.length + 1)).map fun q =>
            ((admTuples cfg3_0.d2 (0, 0) (F.getD (i + 1) []).length).map fun a =>
              ((admTuples cfg3_0.d2 (0, 0) (F.getD q []).length).map fun b =>
                ((sumFin 2 (fun k => F_zonal_00.getEntry (if i + 1 == 0 then 0 else 1) k *
                                     F_zonal_00.getEntry (if q == 0 then 0 else 1) k) : ℤ) : ℝ) *
                  zhat cfg3_0 (0, 0) (F.getD (i + 1) []) (F.getD q []) a b).sum).sum).sum =
          (m00_01_derived : ℝ) + ∑ _y ∈ C, (m00_11_derived : ℝ) := by
        intro i hi
        rw [hrange_split]
        have hFi := hF_getS i (List.mem_range.mp hi)
        have hne0 : (i + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero i)
        simp only [hFi, hF_get0, List.length_singleton, List.length_nil, hadm0, hadm1,
          List.map_singleton, List.sum_singleton, zhat_cfg3_00, mul_one, beq_self_eq_true,
          hne0, Bool.false_eq_true, ↓reduceIte, h10]
        congr 1
        rw [← hL_sum, ← list_range_map_getD_sum 0 L]
        congr 1; refine List.map_congr_left fun j hj => ?_
        have hne0j : (j + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero j)
        rw [hF_getS j (List.mem_range.mp hj)]
        simp [hadm1, zhat_cfg3_00, hne0j, h11]
      rw [congrArg List.sum (List.map_congr_left hinner_i)]
      have hconst : ((List.range L.length).map fun _ => (m00_01_derived : ℝ) + ∑ _y ∈ C, (m00_11_derived : ℝ)).sum =
          ∑ _x ∈ C, ((m00_01_derived : ℝ) + ∑ _y ∈ C, (m00_11_derived : ℝ)) := by
        rw [← hL_sum (fun _ => (m00_01_derived : ℝ) + ∑ _y ∈ C, (m00_11_derived : ℝ)),
            ← list_range_map_getD_sum 0 L (fun _ => (m00_01_derived : ℝ) + ∑ _y ∈ C, (m00_11_derived : ℝ))]
      rw [hconst, Finset.sum_add_distrib]
    rw [hrow0, hrows]
    have h2m : (∑ _x ∈ C, (2 * (m00_01_derived : ℝ))) =
        (∑ _x ∈ C, (m00_01_derived : ℝ)) + (∑ _x ∈ C, (m00_01_derived : ℝ)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    linarith
  rw [h00_eq] at h00_raw
  -- Block (1, 0): F_zonal_10 (dim = 1; active only on singletons)
  have h10_raw := zonalBlock_nonneg_of_ZonalPSD h_zonal (1, 0) (by decide) F hF_valid
    1 F_zonal_10.getEntry (fun _ _ => 0)
  have h10_eq :
      ((List.range F.length).map fun p => ((List.range F.length).map fun q =>
        ((admTuples cfg3_0.d2 (1, 0) (F.getD p []).length).map fun a =>
          ((admTuples cfg3_0.d2 (1, 0) (F.getD q []).length).map fun b =>
            ((sumFin 1 (fun k => F_zonal_10.getEntry 0 k * F_zonal_10.getEntry 0 k) : ℤ) : ℝ) *
              zhat cfg3_0 (1, 0) (F.getD p []) (F.getD q []) a b).sum).sum).sum).sum =
      ∑ x ∈ C, ∑ y ∈ C, (m10_00_derived : ℝ) * inner ℝ x y := by
    have hadm0 : admTuples cfg3_0.d2 (1, 0) 0 = [] := by decide
    have hadm1 : admTuples cfg3_0.d2 (1, 0) 1 = [(0, 0)] := by decide
    rw [hF_len, hrange_split]
    simp only [hF_get0, List.length_nil, hadm0, List.map_nil, List.sum_nil, List.map_const',
      List.sum_replicate, smul_zero, zero_add]
    rw [← hL_sum, ← list_range_map_getD_sum 0 L]
    congr 1; refine List.map_congr_left fun i hi => ?_
    rw [hrange_split, hF_getS i (List.mem_range.mp hi)]
    simp only [hF_get0, List.length_nil, hadm0, List.map_nil, List.sum_nil, List.length_singleton,
      hadm1, List.map_singleton, List.sum_singleton, zero_add]
    rw [← hL_sum, ← list_range_map_getD_sum 0 L]
    congr 1; refine List.map_congr_left fun j hj => ?_
    rw [hF_getS j (List.mem_range.mp hj)]
    simp [hadm1, zhat_cfg3_10, ← mZ10_entry_eq]
  rw [h10_eq] at h10_raw
  -- Block (2, 0): F_zonal_20 (dim = 1; active only on singletons)
  have h20_raw := zonalBlock_nonneg_of_ZonalPSD h_zonal (2, 0) (by decide) F hF_valid
    1 F_zonal_20.getEntry (fun _ _ => 0)
  have h20_eq :
      ((List.range F.length).map fun p => ((List.range F.length).map fun q =>
        ((admTuples cfg3_0.d2 (2, 0) (F.getD p []).length).map fun a =>
          ((admTuples cfg3_0.d2 (2, 0) (F.getD q []).length).map fun b =>
            ((sumFin 1 (fun k => F_zonal_20.getEntry 0 k * F_zonal_20.getEntry 0 k) : ℤ) : ℝ) *
              zhat cfg3_0 (2, 0) (F.getD p []) (F.getD q []) a b).sum).sum).sum).sum =
      ∑ x ∈ C, ∑ y ∈ C, (m20_00_derived : ℝ) * (3 * (inner ℝ x y) ^ 2 - 1) := by
    have hadm0 : admTuples cfg3_0.d2 (2, 0) 0 = [] := by decide
    have hadm1 : admTuples cfg3_0.d2 (2, 0) 1 = [(0, 0)] := by decide
    rw [hF_len, hrange_split]
    simp only [hF_get0, List.length_nil, hadm0, List.map_nil, List.sum_nil, List.map_const',
      List.sum_replicate, smul_zero, zero_add]
    rw [← hL_sum, ← list_range_map_getD_sum 0 L]
    congr 1; refine List.map_congr_left fun i hi => ?_
    have hi_lt : i < L.length := List.mem_range.mp hi
    have hxi_mem : L.getD i 0 ∈ C := (hL_mem _).mp (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]; exact List.getElem_mem hi_lt)
    rw [hrange_split, hF_getS i hi_lt]
    simp only [hF_get0, List.length_nil, hadm0, List.map_nil, List.sum_nil, List.length_singleton,
      hadm1, List.map_singleton, List.sum_singleton, zero_add]
    rw [← hL_sum, ← list_range_map_getD_sum 0 L]
    congr 1; refine List.map_congr_left fun j hj => ?_
    have hj_lt : j < L.length := List.mem_range.mp hj
    have hxj_mem : L.getD j 0 ∈ C := (hL_mem _).mp (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]; exact List.getElem_mem hj_lt)
    rw [hF_getS j hj_lt]
    simp only [List.length_singleton, hadm1, List.map_singleton, List.sum_singleton]
    rw [zhat_cfg3_20 _ _ (hC.1 _ hxi_mem) (hC.1 _ hxj_mem), ← mZ20_entry_eq]
  rw [h20_eq] at h20_raw
  -- Combine all 3 zonal blocks and split `C × C` into `powersetCard 1` + `powersetCard 2`!
  have htot : 0 ≤ (B_num_derived : ℝ) +
      (∑ _x ∈ C, (2 * (m00_01_derived : ℝ))) +
      (∑ x ∈ C, ∑ y ∈ C,
        ((m00_11_derived : ℝ) + (m10_00_derived : ℝ) * inner ℝ x y +
          (m20_00_derived : ℝ) * (3 * (inner ℝ x y) ^ 2 - 1))) := by
    have hsum3 :
        (∑ _x ∈ C, ∑ _y ∈ C, (m00_11_derived : ℝ)) +
        (∑ x ∈ C, ∑ y ∈ C, (m10_00_derived : ℝ) * inner ℝ x y) +
        (∑ x ∈ C, ∑ y ∈ C, (m20_00_derived : ℝ) * (3 * (inner ℝ x y) ^ 2 - 1)) =
        ∑ x ∈ C, ∑ y ∈ C,
          ((m00_11_derived : ℝ) + (m10_00_derived : ℝ) * inner ℝ x y +
            (m20_00_derived : ℝ) * (3 * (inner ℝ x y) ^ 2 - 1)) := by
      simp only [Finset.sum_add_distrib]
    linarith
  have hdiag_val : ∀ x ∈ C,
      ((m00_11_derived : ℝ) + (m10_00_derived : ℝ) * inner ℝ x x +
        (m20_00_derived : ℝ) * (3 * (inner ℝ x x) ^ 2 - 1)) =
      (m00_11_derived : ℝ) + (m10_00_derived : ℝ) + 2 * (m20_00_derived : ℝ) := by
    intro x hx
    have hxx : inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq, hC.1 x hx]; norm_num
    rw [hxx]; ring
  have hrew :
      (∑ x ∈ C, ∑ y ∈ C,
        ((m00_11_derived : ℝ) + (m10_00_derived : ℝ) * inner ℝ x y +
          (m20_00_derived : ℝ) * (3 * (inner ℝ x y) ^ 2 - 1))) =
      ∑ x ∈ C, ∑ y ∈ C,
        if x = y then ((m00_11_derived : ℝ) + (m10_00_derived : ℝ) + 2 * (m20_00_derived : ℝ))
        else ((m00_11_derived : ℝ) + (m10_00_derived : ℝ) * inner ℝ x y +
                (m20_00_derived : ℝ) * (3 * (inner ℝ x y) ^ 2 - 1)) := by
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte]; exact hdiag_val x hx
    · simp [hxy]
  rw [hrew, sum_pair_eq_powersetCard12] at htot
  have h1_comb :
      (∑ _x ∈ C, (2 * (m00_01_derived : ℝ))) +
      (∑ S ∈ C.powersetCard 1, ∑ _x ∈ S,
        ((m00_11_derived : ℝ) + (m10_00_derived : ℝ) + 2 * (m20_00_derived : ℝ))) =
      ∑ S ∈ C.powersetCard 1, ∑ _x ∈ S,
        ((2 * m00_01_derived + m00_11_derived + m10_00_derived + 2 * m20_00_derived : Int) : ℝ) := by
    have h2eq : (∑ _x ∈ C, (2 * (m00_01_derived : ℝ))) =
        ∑ S ∈ C.powersetCard 1, ∑ _x ∈ S, (2 * (m00_01_derived : ℝ)) := by
      rw [Finset.powersetCard_one, Finset.sum_map]; simp
    rw [h2eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    push_cast; ring
  linarith

/-! ## 4. Construct `VerifiedLasserreCert 3 0 cfg3_0 7` & Prove `A(3, π/2) ≤ 6`! -/

/-- Canonical Gram inner-product vector `x : Fin 6 → ℝ` extracted from a 2-subset `S = {a, b}`. -/
noncomputable def gram2Vec (S : Finset (EuclideanSpace ℝ (Fin 3))) : Fin 6 → ℝ :=
  if h : S.card = 2 then
    let a := (Finset.card_eq_two.mp h).choose
    let b := (Finset.card_eq_two.mp h).choose_spec.choose
    ![inner ℝ a b, 0, 0, 0, 0, 0]
  else fun _ => 0

/-- Canonical Gram inner-product vector `x : Fin 6 → ℝ` extracted from a 3-subset `S = {a, b, c}`. -/
noncomputable def gram3Vec (S : Finset (EuclideanSpace ℝ (Fin 3))) : Fin 6 → ℝ :=
  if h : S.card = 3 then
    let a := (Finset.card_eq_three.mp h).choose
    let h1 := (Finset.card_eq_three.mp h).choose_spec
    let b := h1.choose
    let c := h1.choose_spec.choose
    ![inner ℝ a b, inner ℝ a c, inner ℝ b c, 0, 0, 0]
  else fun _ => 0

/-- Canonical Gram inner-product vector `x : Fin 6 → ℝ` extracted from a 4-subset `S = {a, b, c, d}`. -/
noncomputable def gram4Vec (S : Finset (EuclideanSpace ℝ (Fin 3))) : Fin 6 → ℝ :=
  if _h : S.card = 4 then
    let L := S.toList
    let a := L.getD 0 0
    let b := L.getD 1 0
    let c := L.getD 2 0
    let d := L.getD 3 0
    ![inner ℝ a b, inner ℝ a c, inner ℝ a d, inner ℝ b c, inner ℝ b d, inner ℝ c d]
  else fun _ => 0

/-- **Complete Verified Lasserre Level-2 Certificate for `A(3, π/2) ≤ 6`:**
    ZERO `True` stubs, ZERO unused fields, 100% derived from `F_zonal_*` & `F_sos*`! -/
noncomputable def certA3 : VerifiedLasserreCert 3 0 cfg3_0 7 where
  D := scaleD
  B_num := B_num_derived
  e1 := e1_bound
  e2 := e2_bound
  e3 := e3_bound
  e4 := e4_bound
  zonal1 := fun S => ∑ _x ∈ S,
    ((2 * m00_01_derived + m00_11_derived + m10_00_derived + 2 * m20_00_derived : Int) : ℝ)
  zonal2 := fun S => ∑ x ∈ S, ∑ y ∈ S,
    if x = y then 0 else
      ((m00_11_derived : ℝ) + (m10_00_derived : ℝ) * inner ℝ x y +
        (m20_00_derived : ℝ) * (3 * (inner ℝ x y) ^ 2 - 1))
  zonal3 := fun _ => 0
  zonal4 := fun _ => 0
  sos1 := fun _ => 0
  sos2 := fun S => evalPoly6R c2SosPoly (gram2Vec S)
  sos3 := fun S => evalPoly6R c3SosPoly (gram3Vec S)
  sos4 := fun S => evalPoly6R c4SosPoly (gram4Vec S)
  h_zonal_decomp := fun C hC hz => by
    have h := a3_zonal_decomp C hC hz
    simp only [Finset.sum_const_zero, add_zero]
    exact h
  h_sos1_nonneg := fun _ _ _ _ => le_refl 0
  h_sos2_nonneg := fun C hC S hS => by
    rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩
    unfold c2SosPoly
    rw [evalPoly6R_scalePoly]
    have hms : (0 : ℝ) ≤ (msos2_derived : ℝ) := by exact_mod_cast msos2_nn
    apply mul_nonneg hms
    apply prefactor_nonneg_of_check _ _ 1 1 pre2_ok
    unfold gram2Vec; simp only [hcard, ↓reduceDIte]
    set a := (Finset.card_eq_two.mp hcard).choose
    set b := (Finset.card_eq_two.mp hcard).choose_spec.choose
    have hspec := (Finset.card_eq_two.mp hcard).choose_spec.choose_spec
    have hab : a ≠ b := hspec.1
    have hSeq : S = {a, b} := hspec.2
    have haC : a ∈ C := hsub (by rw [hSeq]; simp)
    have hbC : b ∈ C := hsub (by rw [hSeq]; simp)
    have hlo : -1 ≤ inner ℝ a b := (abs_le.mp (inner_abs_le_one (hC.1 a haC) (hC.1 b hbC))).1
    have hhi : inner ℝ a b ≤ (0 : Int) / (1 : Int) := by
      simp; exact hC.2 a haC b hbC hab
    exact weightBoxVarRat_nonneg_R 0 1 (by decide) 0 _ hlo hhi
  h_sos3_nonneg := fun C hC S hS => by
    rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩
    unfold c3SosPoly
    rw [evalPoly6R_scalePoly]
    have hms : (0 : ℝ) ≤ (msos3_derived : ℝ) := by exact_mod_cast msos3_nn
    apply mul_nonneg hms
    apply prefactor_nonneg_of_check _ _ 1 1 pre3_ok
    unfold gram3Vec; simp only [hcard, ↓reduceDIte]
    set a := (Finset.card_eq_three.mp hcard).choose
    set h1 := (Finset.card_eq_three.mp hcard).choose_spec
    set b := h1.choose
    set c := h1.choose_spec.choose
    have hSeq : S = {a, b, c} := h1.choose_spec.choose_spec.2.2.2
    have haC : a ∈ C := hsub (by rw [hSeq]; simp)
    have hbC : b ∈ C := hsub (by rw [hSeq]; simp)
    have hcC : c ∈ C := hsub (by rw [hSeq]; simp)
    exact weightDet3_012_nonneg_R a b c (hC.1 a haC) (hC.1 b hbC) (hC.1 c hcC) _ rfl rfl rfl
  h_sos4_nonneg := fun C hC S hS => by
    rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩
    unfold c4SosPoly
    rw [evalPoly6R_scalePoly]
    have hms : (0 : ℝ) ≤ (msos4_derived : ℝ) := by exact_mod_cast msos4_nn
    apply mul_nonneg hms
    apply prefactor_nonneg_of_check _ _ 1 1 pre4_ok
    unfold gram4Vec; simp only [hcard, ↓reduceDIte]
    have hlen : S.toList.length = 4 := by rw [Finset.length_toList, hcard]
    have hmem_idx : ∀ idx < 4, S.toList.getD idx 0 ∈ C := fun idx hidx => by
      have hilt : idx < S.toList.length := by omega
      have hmemL : S.toList.getD idx 0 ∈ S.toList := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt]
        exact List.getElem_mem hilt
      exact hsub (Finset.mem_toList.mp hmemL)
    exact weightDet4_nonneg_R _ _ _ _
      (hC.1 _ (hmem_idx 0 (by decide))) (hC.1 _ (hmem_idx 1 (by decide)))
      (hC.1 _ (hmem_idx 2 (by decide))) (hC.1 _ (hmem_idx 3 (by decide)))
      _ rfl rfl rfl rfl rfl rfl
  h_c1_res := fun _ _ S hS => by
    rcases Finset.mem_powersetCard.mp hS with ⟨_, hcard⟩
    rcases Finset.card_eq_one.mp hcard with ⟨a, rfl⟩
    simp only [Finset.sum_singleton, add_zero]
    have hl1 := evalPoly6R_abs_le_l1 c1ResPoly (fun _ => 0) (fun _ => by norm_num)
    have hval : evalPoly6R c1ResPoly (fun _ => 0) =
        (scaleD : ℝ) + ((2 * m00_01_derived + m00_11_derived + m10_00_derived + 2 * m20_00_derived : Int) : ℝ) := by
      unfold c1ResPoly
      rw [evalPoly6R_normalizePoly]
      simp [evalPoly6R, evalMon6R_zero]; ring
    have hbdR : (poly6L1 c1ResPoly : ℝ) ≤ (e1_bound : ℝ) := by exact_mod_cast c1_l1_ok
    rw [hval] at hl1
    exact le_trans (le_abs_self _) (le_trans hl1 hbdR)
  h_c2_res := fun C hC S hS => by
    rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩
    have hvec_bd : ∀ r : Fin 6, |gram2Vec S r| ≤ 1 := by
      unfold gram2Vec; simp only [hcard, ↓reduceDIte]
      set a := (Finset.card_eq_two.mp hcard).choose
      set b := (Finset.card_eq_two.mp hcard).choose_spec.choose
      have hSeq : S = {a, b} := (Finset.card_eq_two.mp hcard).choose_spec.choose_spec.2
      have haC : a ∈ C := hsub (by rw [hSeq]; simp)
      have hbC : b ∈ C := hsub (by rw [hSeq]; simp)
      intro r; fin_cases r
      · exact inner_abs_le_one (hC.1 a haC) (hC.1 b hbC)
      · simp
      · simp
      · simp
      · simp
      · simp
    have hl1 := evalPoly6R_abs_le_l1 c2ResPoly (gram2Vec S) hvec_bd
    have hbdR : (poly6L1 c2ResPoly : ℝ) ≤ (e2_bound : ℝ) := by exact_mod_cast c2_l1_ok
    have hsum_eq :
        (∑ x ∈ S, ∑ y ∈ S, if x = y then 0 else
          ((m00_11_derived : ℝ) + (m10_00_derived : ℝ) * inner ℝ x y +
            (m20_00_derived : ℝ) * (3 * (inner ℝ x y) ^ 2 - 1))) +
        evalPoly6R c2SosPoly (gram2Vec S) = evalPoly6R c2ResPoly (gram2Vec S) := by
      unfold c2ResPoly
      rw [evalPoly6R_addPolyNorm]
      congr 1
      unfold c2ZonalPoly
      rw [evalPoly6R_normalizePoly]
      simp only [evalPoly6R, evalMon6R, monExp, gram2Vec, hcard, ↓reduceDIte]
      set a := (Finset.card_eq_two.mp hcard).choose
      set b := (Finset.card_eq_two.mp hcard).choose_spec.choose
      have hspec := (Finset.card_eq_two.mp hcard).choose_spec.choose_spec
      have hab : a ≠ b := hspec.1
      have hSeq : S = {a, b} := hspec.2
      have hpair_sum :
          (∑ x ∈ S, ∑ y ∈ S, if x = y then (0 : ℝ) else
            ((m00_11_derived : ℝ) + (m10_00_derived : ℝ) * inner ℝ x y +
              (m20_00_derived : ℝ) * (3 * (inner ℝ x y) ^ 2 - 1))) =
          2 * ((m00_11_derived : ℝ) + (m10_00_derived : ℝ) * inner ℝ a b +
              (m20_00_derived : ℝ) * (3 * (inner ℝ a b) ^ 2 - 1)) := by
        rw [hSeq, Finset.sum_pair hab]
        simp [Finset.sum_pair hab, hab, Ne.symm hab, real_inner_comm b a]
        ring
      rw [hpair_sum]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hsum_eq]
    exact le_trans (le_abs_self _) (le_trans hl1 hbdR)
  h_c3_res := fun C hC S hS => by
    rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩
    simp only [zero_add]
    have hvec_bd : ∀ r : Fin 6, |gram3Vec S r| ≤ 1 := by
      unfold gram3Vec; simp only [hcard, ↓reduceDIte]
      set a := (Finset.card_eq_three.mp hcard).choose
      set h1 := (Finset.card_eq_three.mp hcard).choose_spec
      set b := h1.choose
      set c := h1.choose_spec.choose
      have hSeq : S = {a, b, c} := h1.choose_spec.choose_spec.2.2.2
      have haC : a ∈ C := hsub (by rw [hSeq]; simp)
      have hbC : b ∈ C := hsub (by rw [hSeq]; simp)
      have hcC : c ∈ C := hsub (by rw [hSeq]; simp)
      intro r; fin_cases r
      · exact inner_abs_le_one (hC.1 a haC) (hC.1 b hbC)
      · exact inner_abs_le_one (hC.1 a haC) (hC.1 c hcC)
      · exact inner_abs_le_one (hC.1 b hbC) (hC.1 c hcC)
      · simp
      · simp
      · simp
    have hl1 := evalPoly6R_abs_le_l1 c3SosPoly (gram3Vec S) hvec_bd
    have hbdR : (poly6L1 c3SosPoly : ℝ) ≤ (e3_bound : ℝ) := by exact_mod_cast c3_l1_ok
    exact le_trans (le_abs_self _) (le_trans hl1 hbdR)
  h_c4_res := fun C hC S hS => by
    rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩
    simp only [zero_add]
    have hvec_bd : ∀ r : Fin 6, |gram4Vec S r| ≤ 1 := by
      unfold gram4Vec; simp only [hcard, ↓reduceDIte]
      have hlen : S.toList.length = 4 := by rw [Finset.length_toList, hcard]
      have hmem_idx : ∀ idx < 4, S.toList.getD idx 0 ∈ C := fun idx hidx => by
        have hilt : idx < S.toList.length := by omega
        have hmemL : S.toList.getD idx 0 ∈ S.toList := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt]
          exact List.getElem_mem hilt
        exact hsub (Finset.mem_toList.mp hmemL)
      intro r; fin_cases r <;>
        exact inner_abs_le_one (hC.1 _ (hmem_idx _ (by decide))) (hC.1 _ (hmem_idx _ (by decide)))
    have hl1 := evalPoly6R_abs_le_l1 c4SosPoly (gram4Vec S) hvec_bd
    have hbdR : (poly6L1 c4SosPoly : ℝ) ≤ (e4_bound : ℝ) := by exact_mod_cast c4_l1_ok
    exact le_trans (le_abs_self _) (le_trans hl1 hbdR)
  h_closes := a3_closing_ineq

/-- **Conditional Real Spherical-Code Theorem (`A(3, π/2) ≤ 6`, Tomar/Houlberg Interface):** -/
theorem a3_cos90_le_6
    (h_zonal : ZonalPSD 3 cfg3_0)
    (C : Finset (EuclideanSpace ℝ (Fin 3)))
    (hC : IsSphericalCode 3 0 C) :
    C.card ≤ 6 :=
  spherical_code_bound_of_verified_cert certA3 h_zonal C hC

/-! ## 5. Unconditional Discharge of `ZonalPSD 3 cfg3_0` Over `EuclideanSpace ℝ (Fin 3)` -/

private theorem inner_eq_sum3 (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = ∑ i : Fin 3, u i * v i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

/-- Traceless symmetric-tensor feature map on `ℝ^3`: `φ(u)_{p,q} = u_p u_q - (‖u‖²/3) δ_{p,q}`. -/
private noncomputable def phiH3 (u : EuclideanSpace ℝ (Fin 3)) (p q : Fin 3) : ℝ :=
  u p * u q - if p = q then inner ℝ u u / 3 else 0

private theorem h20_3_eq_gram (u v : EuclideanSpace ℝ (Fin 3)) :
    (3 / 16 : ℝ) * (inner ℝ u v) ^ 2 - (1 / 16 : ℝ) * (inner ℝ u u * inner ℝ v v) =
      (3 / 16 : ℝ) * ∑ p : Fin 3, ∑ q : Fin 3, phiH3 u p q * phiH3 v p q := by
  simp only [phiH3, inner_eq_sum3, Fin.sum_univ_three]
  simp
  ring

private noncomputable def vecA3 (J : List (EuclideanSpace ℝ (Fin 3))) : EuclideanSpace ℝ (Fin 3) :=
  if J.length ≠ 0 then eltPt J 1 + eltPt J 2 else 0

private noncomputable def vecB3 (J : List (EuclideanSpace ℝ (Fin 3))) : EuclideanSpace ℝ (Fin 3) :=
  if J.length ≠ 0 then eltPt J 1 - eltPt J 2 else 0

private theorem quad_of_feature_nonneg {α : Type*} (l : List α) (φ : α → ℝ) :
    0 ≤ (l.map fun p => (l.map fun q => φ p * φ q).sum).sum := by
  have h1 : (l.map fun p => (l.map fun q => φ p * φ q).sum).sum = ((l.map φ).sum) ^ 2 := by
    simp_rw [list_sum_map_mul_left, list_sum_map_mul_right, ← sq]
  rw [h1]
  exact sq_nonneg _

private theorem adm00_snd_zero : ∀ k ≤ 2, ∀ a ∈ admTuples 2 (0, 0) k, a.2 = 0 := by decide
private theorem adm10_snd_zero : ∀ k ≤ 2, ∀ a ∈ admTuples 2 (1, 0) k, a.2 = 0 := by decide
private theorem adm20_snd_cases : ∀ k ≤ 2, ∀ a ∈ admTuples 2 (2, 0) k, a.2 = 0 ∨ a.2 = 2 := by decide

/-- **Unconditional Proof of `ZonalPSD 3 cfg3_0` Over `EuclideanSpace ℝ (Fin 3)`!** -/
theorem zonalPSD_3_cfg3_0 : ZonalPSD 3 cfg3_0 := by
  intro l hl F hF y
  have hmem : l = (0, 0) ∨ l = (1, 0) ∨ l = (2, 0) ∨ l = (1, 1) := by
    have hall : ∀ x ∈ irreps 2, x = (0, 0) ∨ x = (1, 0) ∨ x = (2, 0) ∨ x = (1, 1) := by decide
    exact hall l hl
  have hlen : ∀ p ∈ List.range F.length, (F.getD p []).length ≤ 2 ∧ ∀ v ∈ F.getD p [], ‖v‖ = 1 := by
    intro p hp
    have hp' : p < F.length := List.mem_range.mp hp
    have hJ : F.getD p [] ∈ F := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp']
      exact List.getElem_mem hp'
    exact hF _ hJ
  rcases hmem with rfl | rfl | rfl | rfl
  · -- l = (0, 0): zhat = u0^a.1 * u1^b.1 * 1
    let Φ : ℕ → ℝ := fun p =>
      ((admTuples cfg3_0.d2 (0, 0) (F.getD p []).length).map fun a =>
        y p a * (if (F.getD p []).length ≠ 0 then inner ℝ (eltPt (F.getD p []) 1) (eltPt (F.getD p []) 2) else 1) ^ a.1).sum
    have heq :
        ((List.range F.length).map fun p => ((List.range F.length).map fun q =>
          ((admTuples cfg3_0.d2 (0, 0) (F.getD p []).length).map fun a =>
            ((admTuples cfg3_0.d2 (0, 0) (F.getD q []).length).map fun b =>
              y p a * y q b * zhat cfg3_0 (0, 0) (F.getD p []) (F.getD q []) a b).sum).sum).sum).sum =
        ((List.range F.length).map fun p => ((List.range F.length).map fun q => Φ p * Φ q).sum).sum := by
      refine congrArg List.sum (List.map_congr_left fun p hp =>
        congrArg List.sum (List.map_congr_left fun q hq => ?_))
      have hterm : ∀ a ∈ admTuples cfg3_0.d2 (0, 0) (F.getD p []).length,
          ∀ b ∈ admTuples cfg3_0.d2 (0, 0) (F.getD q []).length,
          y p a * y q b * zhat cfg3_0 (0, 0) (F.getD p []) (F.getD q []) a b =
          (y p a * (if (F.getD p []).length ≠ 0 then inner ℝ (eltPt (F.getD p []) 1) (eltPt (F.getD p []) 2) else 1) ^ a.1) *
          (y q b * (if (F.getD q []).length ≠ 0 then inner ℝ (eltPt (F.getD q []) 1) (eltPt (F.getD q []) 2) else 1) ^ b.1) := by
        intro a ha b hb
        have ha2 : a.2 = 0 := adm00_snd_zero _ (hlen p hp).1 a ha
        have hb2 : b.2 = 0 := adm00_snd_zero _ (hlen q hq).1 b hb
        unfold zhat
        rw [ha2, hb2, evalZonal_cfg3_00]
        unfold ipsPts; ring
      rw [congrArg List.sum (List.map_congr_left fun a ha =>
        congrArg List.sum (List.map_congr_left fun b hb => hterm a ha b hb))]
      simp_rw [list_sum_map_mul_left, list_sum_map_mul_right]
      rfl
    rw [heq]
    exact quad_of_feature_nonneg (List.range F.length) Φ
  · -- l = (1, 0): evalZonal = (1/4) * ∑ r : Fin 3, vecA3(J1)_r * vecA3(J2)_r
    let Ψ : Fin 3 → ℕ → ℝ := fun r p =>
      ((admTuples cfg3_0.d2 (1, 0) (F.getD p []).length).map fun a =>
        y p a * (if (F.getD p []).length ≠ 0 then inner ℝ (eltPt (F.getD p []) 1) (eltPt (F.getD p []) 2) else 1) ^ a.1 *
          vecA3 (F.getD p []) r).sum
    have hterm : ∀ p ∈ List.range F.length, ∀ q ∈ List.range F.length,
        ∀ a ∈ admTuples cfg3_0.d2 (1, 0) (F.getD p []).length,
        ∀ b ∈ admTuples cfg3_0.d2 (1, 0) (F.getD q []).length,
        y p a * y q b * zhat cfg3_0 (1, 0) (F.getD p []) (F.getD q []) a b =
        (1 / 4 : ℝ) * ∑ r : Fin 3,
          (y p a * (if (F.getD p []).length ≠ 0 then inner ℝ (eltPt (F.getD p []) 1) (eltPt (F.getD p []) 2) else 1) ^ a.1 *
            vecA3 (F.getD p []) r) *
          (y q b * (if (F.getD q []).length ≠ 0 then inner ℝ (eltPt (F.getD q []) 1) (eltPt (F.getD q []) 2) else 1) ^ b.1 *
            vecA3 (F.getD q []) r) := by
      intro p hp q hq a ha b hb
      have ha2 : a.2 = 0 := adm10_snd_zero _ (hlen p hp).1 a ha
      have hb2 : b.2 = 0 := adm10_snd_zero _ (hlen q hq).1 b hb
      have hp_ne : (F.getD p []).length ≠ 0 := by
        intro h0; rw [h0] at ha; simp [admTuples] at ha
      have hq_ne : (F.getD q []).length ≠ 0 := by
        intro h0; rw [h0] at hb; simp [admTuples] at hb
      have hAA : inner ℝ (vecA3 (F.getD p [])) (vecA3 (F.getD q [])) =
          ipsPts (F.getD p []) (F.getD q []) 2 + ipsPts (F.getD p []) (F.getD q []) 3 +
          ipsPts (F.getD p []) (F.getD q []) 4 + ipsPts (F.getD p []) (F.getD q []) 5 := by
        unfold vecA3 ipsPts
        simp only [hp_ne, hq_ne, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        rw [inner_add_left, inner_add_right, inner_add_right]; ring
      have hev : evalZonal cfg3_0 (1, 0) a.2 b.2 (ipsPts (F.getD p []) (F.getD q [])) =
          (1 / 4 : ℝ) * ∑ r : Fin 3, vecA3 (F.getD p []) r * vecA3 (F.getD q []) r := by
        rw [ha2, hb2, ← inner_eq_sum3, hAA]
        unfold evalZonal zonalFile cfg3_0
        simp [Fin.prod_univ_four]
      unfold zhat
      rw [hev]
      simp only [ipsPts, Fin.sum_univ_three]
      ring
    have heq :
        ((List.range F.length).map fun p => ((List.range F.length).map fun q =>
          ((admTuples cfg3_0.d2 (1, 0) (F.getD p []).length).map fun a =>
            ((admTuples cfg3_0.d2 (1, 0) (F.getD q []).length).map fun b =>
              y p a * y q b * zhat cfg3_0 (1, 0) (F.getD p []) (F.getD q []) a b).sum).sum).sum).sum =
        (1 / 4 : ℝ) * ∑ r : Fin 3,
          ((List.range F.length).map fun p => ((List.range F.length).map fun q => Ψ r p * Ψ r q).sum).sum := by
      have h1 :
          ((List.range F.length).map fun p => ((List.range F.length).map fun q =>
            ((admTuples cfg3_0.d2 (1, 0) (F.getD p []).length).map fun a =>
              ((admTuples cfg3_0.d2 (1, 0) (F.getD q []).length).map fun b =>
                y p a * y q b * zhat cfg3_0 (1, 0) (F.getD p []) (F.getD q []) a b).sum).sum).sum).sum =
          ((List.range F.length).map fun p => ((List.range F.length).map fun q =>
            (1 / 4 : ℝ) * ∑ r : Fin 3, Ψ r p * Ψ r q).sum).sum := by
        refine congrArg List.sum (List.map_congr_left fun p hp =>
          congrArg List.sum (List.map_congr_left fun q hq => ?_))
        rw [congrArg List.sum (List.map_congr_left fun a ha =>
          congrArg List.sum (List.map_congr_left fun b hb => hterm p hp q hq a ha b hb))]
        simp_rw [list_sum_map_mul_left, list_sum_map_fin3]
        congr 1; refine Finset.sum_congr rfl fun r _ => ?_
        simp_rw [list_sum_map_mul_left, list_sum_map_mul_right]
        simp only [Ψ, list_sum_map_mul_right]
      rw [h1]
      conv_lhs => simp only [list_sum_map_mul_left, list_sum_map_fin3]
      simp_rw [list_sum_map_mul_left]
    rw [heq]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ => quad_of_feature_nonneg _ (Ψ r))
  · -- l = (2, 0): evalZonal = (3/16) * ∑ i, j : Fin 3, phiH3 (vec20 J1 k1) i j * phiH3 (vec20 J2 k2) i j
    let vec20 : List (EuclideanSpace ℝ (Fin 3)) → ℕ → EuclideanSpace ℝ (Fin 3) :=
      fun J k => if k = 0 then vecA3 J else vecB3 J
    let Φ2 : Fin 3 → Fin 3 → ℕ → ℝ := fun i j p =>
      ((admTuples cfg3_0.d2 (2, 0) (F.getD p []).length).map fun a =>
        y p a * (if (F.getD p []).length ≠ 0 then inner ℝ (eltPt (F.getD p []) 1) (eltPt (F.getD p []) 2) else 1) ^ a.1 *
          phiH3 (vec20 (F.getD p []) a.2) i j).sum
    have helt_norm : ∀ J : List (EuclideanSpace ℝ (Fin 3)), J.length ≠ 0 →
        (∀ v ∈ J, ‖v‖ = 1) → ∀ k, ‖eltPt J k‖ = 1 := by
      intro J hne hu k; unfold eltPt
      have hlt : min k J.length - 1 < J.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      exact hu _ (List.getElem_mem hlt)
    have hself_elt : ∀ J : List (EuclideanSpace ℝ (Fin 3)), J.length ≠ 0 →
        (∀ v ∈ J, ‖v‖ = 1) → ∀ k, inner ℝ (eltPt J k) (eltPt J k) = 1 := by
      intro J hne hu k; rw [real_inner_self_eq_norm_sq, helt_norm J hne hu k]; norm_num
    have hterm : ∀ p ∈ List.range F.length, ∀ q ∈ List.range F.length,
        ∀ a ∈ admTuples cfg3_0.d2 (2, 0) (F.getD p []).length,
        ∀ b ∈ admTuples cfg3_0.d2 (2, 0) (F.getD q []).length,
        y p a * y q b * zhat cfg3_0 (2, 0) (F.getD p []) (F.getD q []) a b =
        (3 / 16 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
          (y p a * (if (F.getD p []).length ≠ 0 then inner ℝ (eltPt (F.getD p []) 1) (eltPt (F.getD p []) 2) else 1) ^ a.1 *
            phiH3 (vec20 (F.getD p []) a.2) i j) *
          (y q b * (if (F.getD q []).length ≠ 0 then inner ℝ (eltPt (F.getD q []) 1) (eltPt (F.getD q []) 2) else 1) ^ b.1 *
            phiH3 (vec20 (F.getD q []) b.2) i j) := by
      intro p hp q hq a ha b hb
      have hpu := (hlen p hp).2
      have hqu := (hlen q hq).2
      have ha2 : a.2 = 0 ∨ a.2 = 2 := adm20_snd_cases _ (hlen p hp).1 a ha
      have hb2 : b.2 = 0 ∨ b.2 = 2 := adm20_snd_cases _ (hlen q hq).1 b hb
      have hp_ne : (F.getD p []).length ≠ 0 := by
        intro h0; rw [h0] at ha; simp [admTuples] at ha
      have hq_ne : (F.getD q []).length ≠ 0 := by
        intro h0; rw [h0] at hb; simp [admTuples] at hb
      have hAA_s : ∀ J, J.length ≠ 0 → (∀ v ∈ J, ‖v‖ = 1) →
          inner ℝ (vecA3 J) (vecA3 J) = 2 * (1 + inner ℝ (eltPt J 1) (eltPt J 2)) := by
        intro J hne hu; unfold vecA3; simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [inner_add_left, inner_add_right, inner_add_right, hself_elt J hne hu 1,
            hself_elt J hne hu 2, real_inner_comm (eltPt J 2) (eltPt J 1)]; ring
      have hBB_s : ∀ J, J.length ≠ 0 → (∀ v ∈ J, ‖v‖ = 1) →
          inner ℝ (vecB3 J) (vecB3 J) = 2 * (1 - inner ℝ (eltPt J 1) (eltPt J 2)) := by
        intro J hne hu; unfold vecB3; simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [inner_sub_left, inner_sub_right, inner_sub_right, hself_elt J hne hu 1,
            hself_elt J hne hu 2, real_inner_comm (eltPt J 2) (eltPt J 1)]; ring
      have hev : evalZonal cfg3_0 (2, 0) a.2 b.2 (ipsPts (F.getD p []) (F.getD q [])) =
          (3 / 16 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
            phiH3 (vec20 (F.getD p []) a.2) i j * phiH3 (vec20 (F.getD q []) b.2) i j := by
        rw [← h20_3_eq_gram]
        rcases ha2 with ha0 | ha0 <;> rcases hb2 with hb0 | hb0 <;>
          simp only [ha0, hb0, vec20, ↓reduceIte, OfNat.ofNat_ne_zero]
        · rw [hAA_s _ hp_ne hpu, hAA_s _ hq_ne hqu]
          unfold vecA3 evalZonal zonalFile cfg3_0 ipsPts
          simp only [hp_ne, hq_ne, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
            inner_add_left, inner_add_right, Fin.prod_univ_four]
          norm_num; ring
        · rw [hAA_s _ hp_ne hpu, hBB_s _ hq_ne hqu]
          unfold vecA3 vecB3 evalZonal zonalFile cfg3_0 ipsPts
          simp only [hp_ne, hq_ne, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
            inner_add_left, inner_sub_right, Fin.prod_univ_four]
          norm_num; ring
        · rw [hBB_s _ hp_ne hpu, hAA_s _ hq_ne hqu]
          unfold vecA3 vecB3 evalZonal zonalFile cfg3_0 ipsPts
          simp only [hp_ne, hq_ne, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
            inner_sub_left, inner_add_right, Fin.prod_univ_four]
          norm_num; ring
        · rw [hBB_s _ hp_ne hpu, hBB_s _ hq_ne hqu]
          unfold vecB3 evalZonal zonalFile cfg3_0 ipsPts
          simp only [hp_ne, hq_ne, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
            inner_sub_left, inner_sub_right, Fin.prod_univ_four]
          norm_num; ring
      unfold zhat
      rw [hev]
      simp only [ipsPts, Fin.sum_univ_three]
      ring
    have heq :
        ((List.range F.length).map fun p => ((List.range F.length).map fun q =>
          ((admTuples cfg3_0.d2 (2, 0) (F.getD p []).length).map fun a =>
            ((admTuples cfg3_0.d2 (2, 0) (F.getD q []).length).map fun b =>
              y p a * y q b * zhat cfg3_0 (2, 0) (F.getD p []) (F.getD q []) a b).sum).sum).sum).sum =
        (3 / 16 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
          ((List.range F.length).map fun p => ((List.range F.length).map fun q => Φ2 i j p * Φ2 i j q).sum).sum := by
      have h1 :
          ((List.range F.length).map fun p => ((List.range F.length).map fun q =>
            ((admTuples cfg3_0.d2 (2, 0) (F.getD p []).length).map fun a =>
              ((admTuples cfg3_0.d2 (2, 0) (F.getD q []).length).map fun b =>
                y p a * y q b * zhat cfg3_0 (2, 0) (F.getD p []) (F.getD q []) a b).sum).sum).sum).sum =
          ((List.range F.length).map fun p => ((List.range F.length).map fun q =>
            (3 / 16 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, Φ2 i j p * Φ2 i j q).sum).sum := by
        refine congrArg List.sum (List.map_congr_left fun p hp =>
          congrArg List.sum (List.map_congr_left fun q hq => ?_))
        rw [congrArg List.sum (List.map_congr_left fun a ha =>
          congrArg List.sum (List.map_congr_left fun b hb => hterm p hp q hq a ha b hb))]
        simp_rw [list_sum_map_mul_left, list_sum_map_fin3]
        congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp_rw [list_sum_map_mul_left, list_sum_map_mul_right]
        rfl
      rw [h1]
      conv_lhs => simp only [list_sum_map_mul_left, list_sum_map_fin3]
      simp_rw [list_sum_map_mul_left]
    rw [heq]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => quad_of_feature_nonneg _ (Φ2 i j))
  · -- l = (1, 1): empty table in cfg3_0 => evalZonal = 0 => sum = 0 ≥ 0
    have hz0 : ∀ (J1 J2 : List (EuclideanSpace ℝ (Fin 3))) (a b : ℕ × ℕ),
        zhat cfg3_0 (1, 1) J1 J2 a b = 0 := by
      intro J1 J2 a b
      unfold zhat evalZonal zonalFile cfg3_0
      by_cases h : b.2 ≤ a.2 <;> simp [h]
    simp [hz0]

/-- **Unconditional Real Spherical-Code Theorem (`A(3, π/2) ≤ 6`, ZERO extra hypotheses!):** -/
theorem a3_cos90_le_6_unconditional
    (C : Finset (EuclideanSpace ℝ (Fin 3)))
    (hC : IsSphericalCode 3 0 C) :
    C.card ≤ 6 :=
  a3_cos90_le_6 zonalPSD_3_cfg3_0 C hC

end ProofrunSdpV2.A3Cos90
end
