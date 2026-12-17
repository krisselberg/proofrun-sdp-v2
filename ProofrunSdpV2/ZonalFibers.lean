module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors

  ProofrunSdpV2.ZonalFibers
  =========================
  `C`-independent level-2 zonal fiber decomposition (`zonalFiberSum_decomp_nonneg`)
  and exact `k = 0, 1, 2, 3, 4` fiber evaluation formulas (`zonalBlockFiber_card1..4`).

  Pure kernel-checked proofs over standard Lean 4 foundations only.
-/

public import ProofrunSdpV2.LasserreBridge

@[expose] public section

namespace ProofrunSdpV2

set_option maxHeartbeats 400000

/-- Single zonal block `(l, B)` fiber sum over all ordered pairs `(J1, J2)` from `level2Subsets S`
    whose union of elements equals `S`. Depends ONLY on `S` (not on ambient code `C`)! -/
noncomputable def zonalBlockFiber {n : ℕ} (cfg : ZonalCfg) (l : ℕ × ℕ) (B : ChunkedTriFactor)
    (S : Finset (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∑ p ∈ ((level2Subsets S).toFinset ×ˢ (level2Subsets S).toFinset).filter
      (fun p => p.1.toFinset ∪ p.2.toFinset = S),
    zonalBlockPairVal cfg l B p.1 p.2

/-- Total zonal fiber sum across all zonal blocks `(l, B) ∈ blocks`. -/
noncomputable def zonalFiberSum {n : ℕ} (cfg : ZonalCfg)
    (blocks : List ((ℕ × ℕ) × ChunkedTriFactor))
    (S : Finset (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (blocks.map fun (l, B) => zonalBlockFiber cfg l B S).sum

private theorem mem_level2Subsets_iff {n : ℕ} (C : Finset (EuclideanSpace ℝ (Fin n)))
    (J : List (EuclideanSpace ℝ (Fin n))) :
    J ∈ (level2Subsets C).toFinset ↔
      J = [] ∨ (∃ u ∈ C, J = [u]) ∨ (∃ e ∈ C.powersetCard 2, J = pairList e) := by
  rw [List.mem_toFinset]
  unfold level2Subsets
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList]
  constructor
  · rintro (rfl | ⟨u, hu, rfl⟩ | ⟨e, he, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨u, hu, rfl⟩)
    · exact Or.inr (Or.inr ⟨e, he, rfl⟩)
  · rintro (rfl | ⟨u, hu, rfl⟩ | ⟨e, he, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨u, hu, rfl⟩)
    · exact Or.inr (Or.inr ⟨e, he, rfl⟩)

private theorem filter_level2Subsets_eq {n : ℕ} (C S : Finset (EuclideanSpace ℝ (Fin n)))
    (hS : S ⊆ C) :
    ((level2Subsets C).toFinset ×ˢ (level2Subsets C).toFinset).filter
      (fun p => p.1.toFinset ∪ p.2.toFinset = S) =
    ((level2Subsets S).toFinset ×ˢ (level2Subsets S).toFinset).filter
      (fun p => p.1.toFinset ∪ p.2.toFinset = S) := by
  have hsub_mem : ∀ J, J ∈ (level2Subsets C).toFinset → J.toFinset ⊆ S →
      J ∈ (level2Subsets S).toFinset := by
    intro J hJC hJS
    rw [mem_level2Subsets_iff] at hJC ⊢
    rcases hJC with rfl | ⟨u, _, rfl⟩ | ⟨e, he, rfl⟩
    · exact Or.inl rfl
    · right; left; exact ⟨u, hJS (by simp), rfl⟩
    · right; right
      have hcard := (Finset.mem_powersetCard.mp he).2
      rw [pairList_toFinset e hcard] at hJS
      exact ⟨e, Finset.mem_powersetCard.mpr ⟨hJS, hcard⟩, rfl⟩
  have hsub_mono : ∀ J, J ∈ (level2Subsets S).toFinset → J ∈ (level2Subsets C).toFinset := by
    intro J hJS
    rw [mem_level2Subsets_iff] at hJS ⊢
    rcases hJS with rfl | ⟨u, hu, rfl⟩ | ⟨e, he, rfl⟩
    · exact Or.inl rfl
    · right; left; exact ⟨u, hS hu, rfl⟩
    · right; right
      rcases Finset.mem_powersetCard.mp he with ⟨heS, hcard⟩
      exact ⟨e, Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans heS hS, hcard⟩, rfl⟩
  ext ⟨J1, J2⟩
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨h1, h2⟩, hu⟩
    have h1S : J1.toFinset ⊆ S := by rw [← hu]; exact Finset.subset_union_left
    have h2S : J2.toFinset ⊆ S := by rw [← hu]; exact Finset.subset_union_right
    exact ⟨⟨hsub_mem J1 h1 h1S, hsub_mem J2 h2 h2S⟩, hu⟩
  · rintro ⟨⟨h1, h2⟩, hu⟩
    exact ⟨⟨hsub_mono J1 h1, hsub_mono J2 h2⟩, hu⟩

private theorem sum_filter_list_map_swap {α β : Type*} (s : Finset α) (l : List β) (f : α → β → ℝ) :
    ∑ a ∈ s, (l.map fun b => f a b).sum = (l.map fun b => ∑ a ∈ s, f a b).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp [Finset.sum_add_distrib, ih]

private theorem fib_k_eq {n : ℕ} (cfg : ZonalCfg)
    (blocks : List ((ℕ × ℕ) × ChunkedTriFactor))
    (C : Finset (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    ∑ S ∈ C.powersetCard k,
      ∑ p ∈ ((level2Subsets C).toFinset ×ˢ (level2Subsets C).toFinset).filter
          (fun p => p.1.toFinset ∪ p.2.toFinset = S),
        (blocks.map fun (l, B) => zonalBlockPairVal cfg l B p.1 p.2).sum =
      ∑ S ∈ C.powersetCard k, zonalFiberSum cfg blocks S := by
  refine Finset.sum_congr rfl fun S hS => ?_
  have hf := filter_level2Subsets_eq C S (Finset.mem_powersetCard.mp hS).1
  trans ∑ p ∈ ((level2Subsets S).toFinset ×ˢ (level2Subsets S).toFinset).filter
      (fun p => p.1.toFinset ∪ p.2.toFinset = S),
      (blocks.map fun (l, B) => zonalBlockPairVal cfg l B p.1 p.2).sum
  · exact Finset.sum_congr hf (fun _ _ => rfl)
  · unfold zonalFiberSum zonalBlockFiber
    rw [sum_filter_list_map_swap]

/-- **Master `C`-Independent Zonal Decomposition Theorem (`h_zonal_decomp` directly from `ZonalPSD`!):** -/
theorem zonalFiberSum_decomp_nonneg {n : ℕ} {s : ℝ} {cfg : ZonalCfg}
    (h_zonal : ZonalPSD n cfg)
    (blocks : List ((ℕ × ℕ) × ChunkedTriFactor))
    (hblocks : ∀ b ∈ blocks, b.1 ∈ irreps cfg.d1)
    (C : Finset (EuclideanSpace ℝ (Fin n))) (hC : IsSphericalCode n s C) :
    0 ≤ (blocks.map fun (l, B) => zonalBlockPairVal (n := n) cfg l B [] []).sum +
      (∑ S ∈ C.powersetCard 1, zonalFiberSum cfg blocks S) +
      (∑ S ∈ C.powersetCard 2, zonalFiberSum cfg blocks S) +
      (∑ S ∈ C.powersetCard 3, zonalFiberSum cfg blocks S) +
      (∑ S ∈ C.powersetCard 4, zonalFiberSum cfg blocks S) := by
  have hraw := zonal_level2_fiber_nonneg h_zonal blocks hblocks C hC
  have h1 := fib_k_eq cfg blocks C 1
  have h2 := fib_k_eq cfg blocks C 2
  have h3 := fib_k_eq cfg blocks C 3
  have h4 := fib_k_eq cfg blocks C 4
  change 0 ≤ _ + _ + _ + _ + _ at hraw
  rw [h1, h2, h3, h4] at hraw
  exact hraw

/-- Exact empty-set (`k = 0`) value of `zonalBlockPairVal`. -/
theorem zonalBlockPairVal_empty_eq {n : ℕ} (cfg : ZonalCfg) (l : ℕ × ℕ) (B : ChunkedTriFactor) :
    zonalBlockPairVal (n := n) cfg l B [] [] =
      if l = (0, 0) then
        ((sumFin B.dim (fun k => B.getEntry 0 k * B.getEntry 0 k) : ℤ) : ℝ) *
          zhat (n := n) cfg (0, 0) [] [] (0, 0) (0, 0)
      else 0 := by
  unfold zonalBlockPairVal
  by_cases hl : l = (0, 0)
  · subst hl
    have h0 : admTuples cfg.d2 (0, 0) 0 = [(0, 0)] := rfl
    have hr : zonalRowIndex cfg.d2 (0, 0) 0 (0, 0) = 0 := by
      unfold zonalRowIndex; simp [h0]
    simp only [List.length_nil, h0, List.map_singleton, List.sum_singleton, hr, ite_true]
  · have hne : (l.1 + l.2 == 0) = false := by
      cases l with | mk a b =>
      simp only [beq_eq_false_iff_ne]; intro h; apply hl; ext <;> simp <;> omega
    simp [hl, admTuples, hne]

private theorem pairList_cases {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) (hab : a ≠ b) :
    pairList ({a, b} : Finset _) = [a, b] ∨ pairList ({a, b} : Finset _) = [b, a] := by
  rcases pairList_spec ({a, b} : Finset _) (Finset.card_pair hab) with ⟨x, y, hxy, hpl, hset⟩
  have hx : x ∈ ({a, b} : Finset _) := by rw [← hset]; simp
  have hy : y ∈ ({a, b} : Finset _) := by rw [← hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · exact Or.inl hpl
  · exact Or.inr hpl
  · exact absurd rfl hxy

private theorem zVal_pairList_right {n : ℕ} {cfg : ZonalCfg} (hcfg : checkZonalCfgValid cfg = true)
    (l : ℕ × ℕ) (B : ChunkedTriFactor) (J : List (EuclideanSpace ℝ (Fin n)))
    (a b : EuclideanSpace ℝ (Fin n)) (hab : a ≠ b) :
    zonalBlockPairVal cfg l B J (pairList ({a, b} : Finset _)) = zonalBlockPairVal cfg l B J [a, b] := by
  rcases pairList_cases a b hab with h | h
  · rw [h]
  · rw [h, zonalBlockPairVal_reverse_right hcfg l B J a b]

private theorem zVal_pairList_left {n : ℕ} {cfg : ZonalCfg} (hcfg : checkZonalCfgValid cfg = true)
    (l : ℕ × ℕ) (B : ChunkedTriFactor) (a b : EuclideanSpace ℝ (Fin n)) (hab : a ≠ b)
    (J : List (EuclideanSpace ℝ (Fin n))) :
    zonalBlockPairVal cfg l B (pairList ({a, b} : Finset _)) J = zonalBlockPairVal cfg l B [a, b] J := by
  rcases pairList_cases a b hab with h | h
  · rw [h]
  · rw [h, zonalBlockPairVal_reverse_left hcfg l B a b J]

private theorem pairList_mem_level2 {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n)))
    (a b : EuclideanSpace ℝ (Fin n)) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    pairList ({a, b} : Finset _) ∈ (level2Subsets S).toFinset := by
  rw [mem_level2Subsets_iff]
  right; right
  refine ⟨{a, b}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hab⟩, rfl⟩
  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> assumption

private theorem list_ne_of_toFinset_ne {α : Type*} [DecidableEq α] (a b : List α)
    (h : a.toFinset ≠ b.toFinset) : a ≠ b := fun he => h (by rw [he])

private theorem list_ne_of_length_ne {α : Type*} (a b : List α) (h : a.length ≠ b.length) : a ≠ b :=
  fun he => h (by rw [he])

/-- Exact `k = 1` fiber evaluation for `S = {u}`. -/
theorem zonalBlockFiber_card1 {n : ℕ} {cfg : ZonalCfg} (hcfg : checkZonalCfgValid cfg = true)
    (l : ℕ × ℕ) (B : ChunkedTriFactor) (u : EuclideanSpace ℝ (Fin n)) :
    zonalBlockFiber cfg l B {u} =
      2 * zonalBlockPairVal cfg l B [] [u] + zonalBlockPairVal cfg l B [u] [u] := by
  unfold zonalBlockFiber
  have hmem : ∀ J, J ∈ (level2Subsets ({u} : Finset (EuclideanSpace ℝ (Fin n)))).toFinset ↔
      J = [] ∨ J = [u] := by
    intro J; rw [mem_level2Subsets_iff]
    constructor
    · rintro (rfl | ⟨v, hv, rfl⟩ | ⟨e, he, _⟩)
      · exact Or.inl rfl
      · simp only [Finset.mem_singleton] at hv; exact Or.inr (by rw [hv])
      · have hle := Finset.card_le_card (Finset.mem_powersetCard.mp he).1
        have hc := (Finset.mem_powersetCard.mp he).2
        simp at hle; omega
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨u, Finset.mem_singleton_self u, rfl⟩)
  have hfilt : (((level2Subsets ({u} : Finset (EuclideanSpace ℝ (Fin n)))).toFinset ×ˢ
      (level2Subsets ({u} : Finset (EuclideanSpace ℝ (Fin n)))).toFinset).filter
      (fun p => p.1.toFinset ∪ p.2.toFinset = {u})) =
      {([], [u]), ([u], []), ([u], [u])} := by
    ext ⟨J1, J2⟩
    simp only [Finset.mem_filter, Finset.mem_product, hmem, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1 | h1, h2 | h2⟩, hu⟩ <;> subst h1 <;> subst h2
      · simp at hu
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [hfilt]
  have h1 : (([], [u]) : List (EuclideanSpace ℝ (Fin n)) × List (EuclideanSpace ℝ (Fin n))) ∉
      ({([u], []), ([u], [u])} : Finset _) := by simp
  have h2 : (([u], []) : List (EuclideanSpace ℝ (Fin n)) × List (EuclideanSpace ℝ (Fin n))) ∉
      ({([u], [u])} : Finset _) := by simp
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  rw [zonalBlockPairVal_symm hcfg l B [] [u]]
  ring

/-- Auxiliary: `zVal [v] [u, v] = zVal [u] [u, v]` for unit vectors `u, v`! -/
theorem zonalBlockPairVal_single_pair_symm {n : ℕ} {cfg : ZonalCfg}
    (hcfg : checkZonalCfgValid cfg = true) (l : ℕ × ℕ) (B : ChunkedTriFactor)
    (u v : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    zonalBlockPairVal cfg l B [v] [u, v] = zonalBlockPairVal cfg l B [u] [u, v] := by
  rw [← zonalBlockPairVal_reverse_right hcfg l B [v] u v]
  unfold zonalBlockPairVal
  congr 1; refine List.map_congr_left fun a _ => ?_
  congr 1; refine List.map_congr_left fun b _ => ?_
  congr 1
  unfold zhat
  have hips : ipsPts [v] [v, u] = ipsPts [u] [u, v] := by
    funext r
    have hvu : inner ℝ v u = inner ℝ u v := real_inner_comm u v
    fin_cases r <;> simp [ipsPts, eltPt, hu, hv, hvu]
  rw [hips]

/-- Exact `k = 2` fiber evaluation for `S = {u, v}` (`u ≠ v`). -/
theorem zonalBlockFiber_card2 {n : ℕ} {cfg : ZonalCfg} (hcfg : checkZonalCfgValid cfg = true)
    (l : ℕ × ℕ) (B : ChunkedTriFactor) (u v : EuclideanSpace ℝ (Fin n)) (huv : u ≠ v) :
    zonalBlockFiber cfg l B {u, v} =
      2 * zonalBlockPairVal cfg l B [] [u, v] +
      2 * zonalBlockPairVal cfg l B [u] [v] +
      2 * zonalBlockPairVal cfg l B [u] [u, v] +
      2 * zonalBlockPairVal cfg l B [v] [u, v] +
      zonalBlockPairVal cfg l B [u, v] [u, v] := by
  unfold zonalBlockFiber
  set S : Finset (EuclideanSpace ℝ (Fin n)) := {u, v}
  have hScard : S.card = 2 := Finset.card_pair huv
  set p := pairList S
  have hp_len : p.length = 2 := pairList_length S hScard
  have hp_fin : p.toFinset = S := pairList_toFinset S hScard
  have hmem : ∀ J, J ∈ (level2Subsets S).toFinset ↔ J = [] ∨ J = [u] ∨ J = [v] ∨ J = p := by
    intro J; rw [mem_level2Subsets_iff]
    constructor
    · rintro (rfl | ⟨w, hw, rfl⟩ | ⟨e, he, rfl⟩)
      · exact Or.inl rfl
      · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · rcases Finset.mem_powersetCard.mp he with ⟨heS, hec⟩
        have heq : e = S := Finset.eq_of_subset_of_card_le heS (by omega)
        exact Or.inr (Or.inr (Or.inr (by rw [heq])))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨u, by simp [S], rfl⟩)
      · exact Or.inr (Or.inl ⟨v, by simp [S], rfl⟩)
      · exact Or.inr (Or.inr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.Subset.refl S, hScard⟩, rfl⟩)
  have hfilt : (((level2Subsets S).toFinset ×ˢ (level2Subsets S).toFinset).filter
      (fun q => q.1.toFinset ∪ q.2.toFinset = S)) =
      {([], p), (p, []), ([u], [v]), ([v], [u]), ([u], p), (p, [u]), ([v], p), (p, [v]), (p, p)} := by
    have hnu : ({u} : Finset _) ≠ S := fun h => by
      have hv : v ∈ ({u} : Finset _) := by rw [h]; simp [S]
      simp at hv; exact huv hv.symm
    have hnv : ({v} : Finset _) ≠ S := fun h => by
      have hu : u ∈ ({v} : Finset _) := by rw [h]; simp [S]
      simp at hu; exact huv hu
    have hn0 : (∅ : Finset _) ≠ S := fun h => by
      have hu : u ∈ (∅ : Finset _) := by rw [h]; simp [S]
      simp at hu
    ext ⟨J1, J2⟩
    simp only [Finset.mem_filter, Finset.mem_product, hmem, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1 | h1 | h1 | h1, h2 | h2 | h2 | h2⟩, hu⟩ <;> subst h1 <;> subst h2
      · simp at hu; exact absurd hu hn0
      · simp at hu; exact absurd hu hnu
      · simp at hu; exact absurd hu hnv
      · exact Or.inl ⟨rfl, rfl⟩
      · simp at hu; exact absurd hu hnu
      · simp at hu; exact absurd hu hnu
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      · simp at hu; exact absurd hu hnv
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · simp at hu; exact absurd hu hnv
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨Or.inl rfl, Or.inr (Or.inr (Or.inr rfl))⟩, by simp [hp_fin]⟩
      · exact ⟨⟨Or.inr (Or.inr (Or.inr rfl)), Or.inl rfl⟩, by simp [hp_fin]⟩
      · exact ⟨⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))⟩, by simp [S]⟩
      · exact ⟨⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl)⟩, by simp [S, Finset.pair_comm]⟩
      · exact ⟨⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl))⟩, by simp [hp_fin, S]⟩
      · exact ⟨⟨Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inl rfl)⟩, by simp [hp_fin, S]⟩
      · exact ⟨⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))⟩, by simp [hp_fin, S]⟩
      · exact ⟨⟨Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inr (Or.inl rfl))⟩, by simp [hp_fin, S]⟩
      · exact ⟨⟨Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inr (Or.inr rfl))⟩, by simp [hp_fin]⟩
  rw [hfilt]
  have hp_ne_nil : p ≠ [] := list_ne_of_length_ne p [] (by simp [hp_len])
  have hp_ne_u : p ≠ [u] := list_ne_of_length_ne p [u] (by simp [hp_len])
  have hp_ne_v : p ≠ [v] := list_ne_of_length_ne p [v] (by simp [hp_len])
  have hu_ne_nil : ([u] : List _) ≠ [] := List.cons_ne_nil u []
  have hv_ne_nil : ([v] : List _) ≠ [] := List.cons_ne_nil v []
  have huv_l : ([u] : List _) ≠ [v] := fun h => huv (List.cons.inj h).1
  repeat rw [Finset.sum_insert (by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      hp_ne_nil, hp_ne_nil.symm, hp_ne_u, hp_ne_u.symm, hp_ne_v, hp_ne_v.symm,
      hu_ne_nil.symm, hv_ne_nil.symm, huv_l, huv_l.symm,
      and_false, false_and, or_self, not_false_eq_true])]
  rw [Finset.sum_singleton]
  rw [zonalBlockPairVal_symm hcfg l B [] p,
      zonalBlockPairVal_symm hcfg l B [u] [v],
      zonalBlockPairVal_symm hcfg l B [u] p,
      zonalBlockPairVal_symm hcfg l B [v] p,
      zVal_pairList_right hcfg l B [] u v huv,
      zVal_pairList_right hcfg l B [u] u v huv,
      zVal_pairList_right hcfg l B [v] u v huv,
      zVal_pairList_left hcfg l B u v huv p,
      zVal_pairList_right hcfg l B [u, v] u v huv]
  ring

/-- Fast, clean helper: any 2-subset of `{u, v, w}` equals `{u, v}`, `{u, w}`, or `{v, w}`. -/
private theorem card2_subset_triple {α : Type*} [DecidableEq α] {u v w : α}
    (e : Finset α) (he : e ∈ ({u, v, w} : Finset α).powersetCard 2) :
    e = {u, v} ∨ e = {u, w} ∨ e = {v, w} := by
  rcases Finset.mem_powersetCard.mp he with ⟨hsub, hcard⟩
  rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, rfl⟩
  have ha : a ∈ ({u, v, w} : Finset α) := hsub (by simp)
  have hb : b ∈ ({u, v, w} : Finset α) := hsub (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact absurd rfl hab
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (Finset.pair_comm _ _)
  · exact absurd rfl hab
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (Finset.pair_comm _ _))
  · exact Or.inr (Or.inr (Finset.pair_comm _ _))
  · exact absurd rfl hab

/-- Exact `k = 3` fiber evaluation for `S = {u, v, w}` (pairwise distinct) — compiles in `< 1s`! -/
theorem zonalBlockFiber_card3 {n : ℕ} {cfg : ZonalCfg} (hcfg : checkZonalCfgValid cfg = true)
    (l : ℕ × ℕ) (B : ChunkedTriFactor) (u v w : EuclideanSpace ℝ (Fin n))
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    zonalBlockFiber cfg l B {u, v, w} =
      (2 * zonalBlockPairVal cfg l B [u] [v, w] +
       2 * zonalBlockPairVal cfg l B [v] [u, w] +
       2 * zonalBlockPairVal cfg l B [w] [u, v]) +
      (2 * zonalBlockPairVal cfg l B [u, v] [u, w] +
       2 * zonalBlockPairVal cfg l B [v, u] [v, w] +
       2 * zonalBlockPairVal cfg l B [w, u] [w, v]) := by
  unfold zonalBlockFiber
  set S : Finset (EuclideanSpace ℝ (Fin n)) := {u, v, w}
  set puv := pairList ({u, v} : Finset _)
  set puw := pairList ({u, w} : Finset _)
  set pvw := pairList ({v, w} : Finset _)
  have hpuv_f : puv.toFinset = {u, v} := pairList_toFinset _ (Finset.card_pair huv)
  have hpuw_f : puw.toFinset = {u, w} := pairList_toFinset _ (Finset.card_pair huw)
  have hpvw_f : pvw.toFinset = {v, w} := pairList_toFinset _ (Finset.card_pair hvw)
  have hS3 : S.card = 3 := by rw [Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw]
  have hJ_card_le2 : ∀ J ∈ (level2Subsets S).toFinset, J.toFinset.card ≤ 2 := by
    intro J hJ; rw [mem_level2Subsets_iff] at hJ
    rcases hJ with rfl | ⟨x, _, rfl⟩ | ⟨e, he, rfl⟩
    · simp
    · simp
    · rw [pairList_toFinset e (Finset.mem_powersetCard.mp he).2, (Finset.mem_powersetCard.mp he).2]
  have hfilt : (((level2Subsets S).toFinset ×ˢ (level2Subsets S).toFinset).filter
      (fun q => q.1.toFinset ∪ q.2.toFinset = S)) =
      {([u], pvw), (pvw, [u]), ([v], puw), (puw, [v]), ([w], puv), (puv, [w]),
       (puv, puw), (puw, puv), (puv, pvw), (pvw, puv), (puw, pvw), (pvw, puw)} := by
    ext ⟨J1, J2⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, hu⟩
      have hne_u : ∀ (A B : Finset (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)),
          x ∈ S → x ∉ A → x ∉ B → A ∪ B ≠ S := fun A B x hx ha hb h => by
        have hx' : x ∈ A ∪ B := by rw [h]; exact hx
        rcases Finset.mem_union.mp hx' with hA | hB
        · exact ha hA
        · exact hb hB
      have hcu : 3 ≤ J1.toFinset.card + J2.toFinset.card := by
        have := Finset.card_union_le J1.toFinset J2.toFinset; rw [hu, hS3] at this; exact this
      have hc1 := hJ_card_le2 J1 h1; have hc2 := hJ_card_le2 J2 h2
      rw [mem_level2Subsets_iff] at h1 h2
      rcases h1 with rfl | ⟨a, ha, rfl⟩ | ⟨e1, he1, rfl⟩
      · simp at hcu; omega
      · -- J1 = [a], so J2 must be pairList e2 with e2 = S \ {a}
        rcases h2 with rfl | ⟨b, _, rfl⟩ | ⟨e2, he2, rfl⟩
        · simp at hcu
        · simp at hcu
        · rw [pairList_toFinset e2 (Finset.mem_powersetCard.mp he2).2] at hu
          simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] at hu
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases card2_subset_triple e2 he2 with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl
          · exact absurd hu (hne_u _ _ w (by simp [S]) (by simp [huw.symm]) (by simp [huw.symm, hvw.symm]))
          · exact absurd hu (hne_u _ _ w (by simp [S]) (by simp [hvw.symm]) (by simp [huw.symm, hvw.symm]))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
          · exact absurd hu (hne_u _ _ v (by simp [S]) (by simp [huv.symm]) (by simp [huv.symm, hvw]))
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact absurd hu (hne_u _ _ v (by simp [S]) (by simp [hvw]) (by simp [huv.symm, hvw]))
          · exact Or.inl ⟨rfl, rfl⟩
          · exact absurd hu (hne_u _ _ u (by simp [S]) (by simp [huv]) (by simp [huv, huw]))
          · exact absurd hu (hne_u _ _ u (by simp [S]) (by simp [huw]) (by simp [huv, huw]))
      · -- J1 = pairList e1
        rw [pairList_toFinset e1 (Finset.mem_powersetCard.mp he1).2] at hu
        rcases h2 with rfl | ⟨b, hb, rfl⟩ | ⟨e2, he2, rfl⟩
        · simp at hu; have hcard := (Finset.mem_powersetCard.mp he1).2; rw [hu, hS3] at hcard; omega
        · simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] at hu
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hb
          rcases card2_subset_triple e1 he1 with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact absurd hu (hne_u _ _ w (by simp [S]) (by simp [huw.symm, hvw.symm]) (by simp [huw.symm]))
          · exact absurd hu (hne_u _ _ w (by simp [S]) (by simp [huw.symm, hvw.symm]) (by simp [hvw.symm]))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
          · exact absurd hu (hne_u _ _ v (by simp [S]) (by simp [huv.symm, hvw]) (by simp [huv.symm]))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          · exact absurd hu (hne_u _ _ v (by simp [S]) (by simp [huv.symm, hvw]) (by simp [hvw]))
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact absurd hu (hne_u _ _ u (by simp [S]) (by simp [huv, huw]) (by simp [huv]))
          · exact absurd hu (hne_u _ _ u (by simp [S]) (by simp [huv, huw]) (by simp [huw]))
        · rw [pairList_toFinset e2 (Finset.mem_powersetCard.mp he2).2] at hu
          rcases card2_subset_triple e1 he1 with rfl | rfl | rfl <;>
            rcases card2_subset_triple e2 he2 with rfl | rfl | rfl
          · exact absurd hu (hne_u _ _ w (by simp [S]) (by simp [huw.symm, hvw.symm]) (by simp [huw.symm, hvw.symm]))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
          · exact absurd hu (hne_u _ _ v (by simp [S]) (by simp [huv.symm, hvw]) (by simp [huv.symm, hvw]))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))))))
          · exact absurd hu (hne_u _ _ u (by simp [S]) (by simp [huv, huw]) (by simp [huv, huw]))
    · have hu_m : ([u] : List _) ∈ (level2Subsets S).toFinset := (mem_level2Subsets_iff S _).mpr (Or.inr (Or.inl ⟨u, by simp [S], rfl⟩))
      have hv_m : ([v] : List _) ∈ (level2Subsets S).toFinset := (mem_level2Subsets_iff S _).mpr (Or.inr (Or.inl ⟨v, by simp [S], rfl⟩))
      have hw_m : ([w] : List _) ∈ (level2Subsets S).toFinset := (mem_level2Subsets_iff S _).mpr (Or.inr (Or.inl ⟨w, by simp [S], rfl⟩))
      have hpuv_m : puv ∈ (level2Subsets S).toFinset := pairList_mem_level2 S u v (by simp [S]) (by simp [S]) huv
      have hpuw_m : puw ∈ (level2Subsets S).toFinset := pairList_mem_level2 S u w (by simp [S]) (by simp [S]) huw
      have hpvw_m : pvw ∈ (level2Subsets S).toFinset := pairList_mem_level2 S v w (by simp [S]) (by simp [S]) hvw
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨hu_m, hpvw_m⟩, by rw [hpvw_f]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.toFinset_cons, List.toFinset_nil, S]; tauto⟩
      · exact ⟨⟨hpvw_m, hu_m⟩, by rw [hpvw_f]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.toFinset_cons, List.toFinset_nil, S]; tauto⟩
      · exact ⟨⟨hv_m, hpuw_m⟩, by rw [hpuw_f]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.toFinset_cons, List.toFinset_nil, S]; tauto⟩
      · exact ⟨⟨hpuw_m, hv_m⟩, by rw [hpuw_f]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.toFinset_cons, List.toFinset_nil, S]; tauto⟩
      · exact ⟨⟨hw_m, hpuv_m⟩, by rw [hpuv_f]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.toFinset_cons, List.toFinset_nil, S]; tauto⟩
      · exact ⟨⟨hpuv_m, hw_m⟩, by rw [hpuv_f]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.toFinset_cons, List.toFinset_nil, S]; tauto⟩
      · exact ⟨⟨hpuv_m, hpuw_m⟩, by rw [hpuv_f, hpuw_f]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, S]; tauto⟩
      · exact ⟨⟨hpuw_m, hpuv_m⟩, by rw [hpuv_f, hpuw_f]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, S]; tauto⟩
      · exact ⟨⟨hpuv_m, hpvw_m⟩, by rw [hpuv_f, hpvw_f]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, S]; tauto⟩
      · exact ⟨⟨hpvw_m, hpuv_m⟩, by rw [hpuv_f, hpvw_f]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, S]; tauto⟩
      · exact ⟨⟨hpuw_m, hpvw_m⟩, by rw [hpuw_f, hpvw_f]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, S]; tauto⟩
      · exact ⟨⟨hpvw_m, hpuw_m⟩, by rw [hpuw_f, hpvw_f]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, S]; tauto⟩
  rw [hfilt]
  have hpuv_ne_puw : puv ≠ puw := list_ne_of_toFinset_ne _ _ (by rw [hpuv_f, hpuw_f]; intro h; have hv : v ∈ ({u, w} : Finset _) := (by rw [← h]; simp); simp [huv.symm, hvw] at hv)
  have hpuv_ne_pvw : puv ≠ pvw := list_ne_of_toFinset_ne _ _ (by rw [hpuv_f, hpvw_f]; intro h; have hu : u ∈ ({v, w} : Finset _) := (by rw [← h]; simp); simp [huv, huw] at hu)
  have hpuw_ne_pvw : puw ≠ pvw := list_ne_of_toFinset_ne _ _ (by rw [hpuw_f, hpvw_f]; intro h; have hu : u ∈ ({v, w} : Finset _) := (by rw [← h]; simp); simp [huv, huw] at hu)
  have hpuv_l : puv.length = 2 := pairList_length _ (Finset.card_pair huv)
  have hpuw_l : puw.length = 2 := pairList_length _ (Finset.card_pair huw)
  have hpvw_l : pvw.length = 2 := pairList_length _ (Finset.card_pair hvw)
  have h12 : ∀ a b : EuclideanSpace ℝ (Fin n), a ≠ b → ([a] : List _) ≠ [b] := fun _ _ h he => h (List.cons.inj he).1
  have hne1 := list_ne_of_length_ne [u] puv (by simp [hpuv_l]); have hne2 := list_ne_of_length_ne [u] puw (by simp [hpuw_l]); have hne3 := list_ne_of_length_ne [u] pvw (by simp [hpvw_l])
  have hne4 := list_ne_of_length_ne [v] puv (by simp [hpuv_l]); have hne5 := list_ne_of_length_ne [v] puw (by simp [hpuw_l]); have hne6 := list_ne_of_length_ne [v] pvw (by simp [hpvw_l])
  have hne7 := list_ne_of_length_ne [w] puv (by simp [hpuv_l]); have hne8 := list_ne_of_length_ne [w] puw (by simp [hpuw_l]); have hne9 := list_ne_of_length_ne [w] pvw (by simp [hpvw_l])
  have hsu := h12 u v huv; have hsw := h12 u w huw; have hsv := h12 v w hvw
  repeat rw [Finset.sum_insert (by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      hpuv_ne_puw, hpuv_ne_puw.symm, hpuv_ne_pvw, hpuv_ne_pvw.symm, hpuw_ne_pvw, hpuw_ne_pvw.symm,
      hne1, hne2, hne3, hne3.symm, hne4, hne5, hne5.symm, hne6, hne6.symm,
      hne7, hne7.symm, hne8, hne8.symm, hne9, hne9.symm, hsu, hsw, hsv,
      and_false, false_and, or_self, not_false_eq_true])]
  rw [Finset.sum_singleton]
  rw [zonalBlockPairVal_symm hcfg l B [u] pvw,
      zonalBlockPairVal_symm hcfg l B [v] puw,
      zonalBlockPairVal_symm hcfg l B [w] puv,
      zonalBlockPairVal_symm hcfg l B puv puw,
      zonalBlockPairVal_symm hcfg l B puv pvw,
      zonalBlockPairVal_symm hcfg l B puw pvw,
      zVal_pairList_right hcfg l B [u] v w hvw,
      zVal_pairList_right hcfg l B [v] u w huw,
      zVal_pairList_right hcfg l B [w] u v huv,
      zVal_pairList_left hcfg l B u v huv puw, zVal_pairList_right hcfg l B [u, v] u w huw,
      zVal_pairList_left hcfg l B u v huv pvw, zVal_pairList_right hcfg l B [u, v] v w hvw,
      zVal_pairList_left hcfg l B u w huw pvw, zVal_pairList_right hcfg l B [u, w] v w hvw,
      ← zonalBlockPairVal_reverse_left hcfg l B u v [v, w],
      ← zonalBlockPairVal_reverse_left hcfg l B u w [v, w],
      ← zonalBlockPairVal_reverse_right hcfg l B [w, u] v w]
  ring

/-- Fast, clean helper: any 2-subset of `{u, v, w, z}` equals one of the 6 pairs! -/
private theorem card2_subset_quad {α : Type*} [DecidableEq α] {u v w z : α}
    (e : Finset α) (he : e ∈ ({u, v, w, z} : Finset α).powersetCard 2) :
    e = {u, v} ∨ e = {w, z} ∨ e = {u, w} ∨ e = {v, z} ∨ e = {u, z} ∨ e = {v, w} := by
  rcases Finset.mem_powersetCard.mp he with ⟨hsub, hcard⟩
  rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, rfl⟩
  have ha : a ∈ ({u, v, w, z} : Finset α) := hsub (by simp)
  have hb : b ∈ ({u, v, w, z} : Finset α) := hsub (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
  · exact absurd rfl hab
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inl (Finset.pair_comm _ _)
  · exact absurd rfl hab
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inl (Finset.pair_comm _ _)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.pair_comm _ _)))))
  · exact absurd rfl hab
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.pair_comm _ _)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.pair_comm _ _))))
  · exact Or.inr (Or.inl (Finset.pair_comm _ _))
  · exact absurd rfl hab

private theorem union_pair_pair {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b} : Finset α) ∪ {c, d} = {a, b, c, d} := by
  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;> simp

private theorem quad_perm_uwvz {α : Type*} [DecidableEq α] (u v w z : α) :
    ({u, w, v, z} : Finset α) = {u, v, w, z} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)

private theorem quad_perm_uzvw {α : Type*} [DecidableEq α] (u v w z : α) :
    ({u, z, v, w} : Finset α) = {u, v, w, z} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)

private theorem quad_perm_wzuv {α : Type*} [DecidableEq α] (u v w z : α) :
    ({w, z, u, v} : Finset α) = {u, v, w, z} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)

private theorem quad_perm_vzuw {α : Type*} [DecidableEq α] (u v w z : α) :
    ({v, z, u, w} : Finset α) = {u, v, w, z} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)

private theorem quad_perm_vwuz {α : Type*} [DecidableEq α] (u v w z : α) :
    ({v, w, u, z} : Finset α) = {u, v, w, z} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)

private theorem pair_ne_of_ne {α : Type*} [DecidableEq α] (a b c d : α) (hac : a ≠ c) (had : a ≠ d) :
    ({a, b} : Finset α) ≠ {c, d} := fun h => by
  have ha : a ∈ ({c, d} : Finset α) := by rw [← h]; simp
  simp [hac, had] at ha

/-- Exact `k = 4` fiber evaluation for `S = {u, v, w, z}` (pairwise distinct) — compiles in `< 1s`! -/
theorem zonalBlockFiber_card4 {n : ℕ} {cfg : ZonalCfg} (hcfg : checkZonalCfgValid cfg = true)
    (l : ℕ × ℕ) (B : ChunkedTriFactor) (u v w z : EuclideanSpace ℝ (Fin n))
    (huv : u ≠ v) (huw : u ≠ w) (huz : u ≠ z) (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z) :
    zonalBlockFiber cfg l B {u, v, w, z} =
      2 * zonalBlockPairVal cfg l B [u, v] [w, z] +
      2 * zonalBlockPairVal cfg l B [u, w] [v, z] +
      2 * zonalBlockPairVal cfg l B [u, z] [v, w] := by
  unfold zonalBlockFiber
  set S : Finset (EuclideanSpace ℝ (Fin n)) := {u, v, w, z}
  set puv := pairList ({u, v} : Finset _); set pwz := pairList ({w, z} : Finset _)
  set puw := pairList ({u, w} : Finset _); set pvz := pairList ({v, z} : Finset _)
  set puz := pairList ({u, z} : Finset _); set pvw := pairList ({v, w} : Finset _)
  have hpuv_f : puv.toFinset = {u, v} := pairList_toFinset _ (Finset.card_pair huv)
  have hpwz_f : pwz.toFinset = {w, z} := pairList_toFinset _ (Finset.card_pair hwz)
  have hpuw_f : puw.toFinset = {u, w} := pairList_toFinset _ (Finset.card_pair huw)
  have hpvz_f : pvz.toFinset = {v, z} := pairList_toFinset _ (Finset.card_pair hvz)
  have hpuz_f : puz.toFinset = {u, z} := pairList_toFinset _ (Finset.card_pair huz)
  have hpvw_f : pvw.toFinset = {v, w} := pairList_toFinset _ (Finset.card_pair hvw)
  have hS4 : S.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, huw, huz]),
        Finset.card_insert_of_notMem (by simp [hvw, hvz]), Finset.card_pair hwz]
  have hfilt : (((level2Subsets S).toFinset ×ˢ (level2Subsets S).toFinset).filter
      (fun q => q.1.toFinset ∪ q.2.toFinset = S)) =
      {(puv, pwz), (pwz, puv), (puw, pvz), (pvz, puw), (puz, pvw), (pvw, puz)} := by
    ext ⟨J1, J2⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, hu⟩
      have hlen_le : ∀ J ∈ (level2Subsets S).toFinset, J.toFinset.card ≤ 2 := by
        intro J hJ; rw [mem_level2Subsets_iff] at hJ
        rcases hJ with rfl | ⟨_, _, rfl⟩ | ⟨e, he, rfl⟩
        · simp
        · simp
        · rw [pairList_toFinset e (Finset.mem_powersetCard.mp he).2, (Finset.mem_powersetCard.mp he).2]
      have hcu := Finset.card_union_le J1.toFinset J2.toFinset
      rw [hu, hS4] at hcu
      have hc1 := hlen_le J1 h1; have hc2 := hlen_le J2 h2
      rw [mem_level2Subsets_iff] at h1 h2
      rcases h1 with rfl | ⟨_, _, rfl⟩ | ⟨e1, he1, rfl⟩
      · simp at hcu; omega
      · simp at hcu; omega
      · rcases h2 with rfl | ⟨_, _, rfl⟩ | ⟨e2, he2, rfl⟩
        · simp at hcu; omega
        · simp at hcu; omega
        · rw [pairList_toFinset e1 (Finset.mem_powersetCard.mp he1).2,
              pairList_toFinset e2 (Finset.mem_powersetCard.mp he2).2] at hu
          have hdisj : Disjoint e1 e2 := by
            have h := Finset.card_union_add_card_inter e1 e2
            rw [hu, hS4, (Finset.mem_powersetCard.mp he1).2, (Finset.mem_powersetCard.mp he2).2] at h
            exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
          have he2_eq : e2 = S \ e1 := by
            ext x; simp only [Finset.mem_sdiff]
            constructor
            · intro hx; exact ⟨(Finset.mem_powersetCard.mp he2).1 hx, fun hx1 => Finset.disjoint_left.mp hdisj hx1 hx⟩
            · rintro ⟨hxS, hx1⟩; rw [← hu] at hxS; rcases Finset.mem_union.mp hxS with h | h
              · exact absurd h hx1
              · exact h
          have hsdiff : ∀ a b c d : EuclideanSpace ℝ (Fin n),
              a ≠ c → a ≠ d → b ≠ c → b ≠ d →
              ({a, b, c, d} : Finset _) \ {a, b} = {c, d} := fun a b c d hac had hbc hbd => by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hna, hnb⟩
              · exact absurd rfl hna
              · exact absurd rfl hnb
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hac.symm, hbc.symm⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), had.symm, hbd.symm⟩
          have hS_wz : S = {w, z, u, v} := (quad_perm_wzuv u v w z).symm
          have hS_uw : S = {u, w, v, z} := (quad_perm_uwvz u v w z).symm
          have hS_vz : S = {v, z, u, w} := (quad_perm_vzuw u v w z).symm
          have hS_uz : S = {u, z, v, w} := (quad_perm_uzvw u v w z).symm
          have hS_vw : S = {v, w, u, z} := (quad_perm_vwuz u v w z).symm
          rcases card2_subset_quad e1 he1 with rfl | rfl | rfl | rfl | rfl | rfl
          · have : e2 = {w, z} := by rw [he2_eq]; exact hsdiff u v w z huw huz hvw hvz
            rw [this]; exact Or.inl ⟨rfl, rfl⟩
          · have : e2 = {u, v} := by rw [he2_eq, hS_wz]; exact hsdiff w z u v huw.symm hvw.symm huz.symm hvz.symm
            rw [this]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · have : e2 = {v, z} := by rw [he2_eq, hS_uw]; exact hsdiff u w v z huv huz hvw.symm hwz
            rw [this]; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · have : e2 = {u, w} := by rw [he2_eq, hS_vz]; exact hsdiff v z u w huv.symm hvw huz.symm hwz.symm
            rw [this]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          · have : e2 = {v, w} := by rw [he2_eq, hS_uz]; exact hsdiff u z v w huv huw hvz.symm hwz.symm
            rw [this]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
          · have : e2 = {u, z} := by rw [he2_eq, hS_vw]; exact hsdiff v w u z huv.symm hvz huw.symm hwz
            rw [this]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    · have hpuv_m := pairList_mem_level2 S u v (by simp [S]) (by simp [S]) huv
      have hpwz_m := pairList_mem_level2 S w z (by simp [S]) (by simp [S]) hwz
      have hpuw_m := pairList_mem_level2 S u w (by simp [S]) (by simp [S]) huw
      have hpvz_m := pairList_mem_level2 S v z (by simp [S]) (by simp [S]) hvz
      have hpuz_m := pairList_mem_level2 S u z (by simp [S]) (by simp [S]) huz
      have hpvw_m := pairList_mem_level2 S v w (by simp [S]) (by simp [S]) hvw
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨hpuv_m, hpwz_m⟩, by rw [hpuv_f, hpwz_f, union_pair_pair]⟩
      · exact ⟨⟨hpwz_m, hpuv_m⟩, by rw [hpuv_f, hpwz_f, Finset.union_comm, union_pair_pair]⟩
      · exact ⟨⟨hpuw_m, hpvz_m⟩, by rw [hpuw_f, hpvz_f, union_pair_pair, quad_perm_uwvz]⟩
      · exact ⟨⟨hpvz_m, hpuw_m⟩, by rw [hpuw_f, hpvz_f, Finset.union_comm, union_pair_pair, quad_perm_uwvz]⟩
      · exact ⟨⟨hpuz_m, hpvw_m⟩, by rw [hpuz_f, hpvw_f, union_pair_pair, quad_perm_uzvw]⟩
      · exact ⟨⟨hpvw_m, hpuz_m⟩, by rw [hpuz_f, hpvw_f, Finset.union_comm, union_pair_pair, quad_perm_uzvw]⟩
  rw [hfilt]
  have hn_uv_wz : puv ≠ pwz := list_ne_of_toFinset_ne _ _ (by rw [hpuv_f, hpwz_f]; exact pair_ne_of_ne u v w z huw huz)
  have hn_uv_uw : puv ≠ puw := list_ne_of_toFinset_ne _ _ (by rw [hpuv_f, hpuw_f, Finset.pair_comm u v]; exact pair_ne_of_ne v u u w huv.symm hvw)
  have hn_uv_vz : puv ≠ pvz := list_ne_of_toFinset_ne _ _ (by rw [hpuv_f, hpvz_f]; exact pair_ne_of_ne u v v z huv huz)
  have hn_uv_uz : puv ≠ puz := list_ne_of_toFinset_ne _ _ (by rw [hpuv_f, hpuz_f, Finset.pair_comm u v]; exact pair_ne_of_ne v u u z huv.symm hvz)
  have hn_uv_vw : puv ≠ pvw := list_ne_of_toFinset_ne _ _ (by rw [hpuv_f, hpvw_f]; exact pair_ne_of_ne u v v w huv huw)
  have hn_wz_uw : pwz ≠ puw := list_ne_of_toFinset_ne _ _ (by rw [hpwz_f, hpuw_f, Finset.pair_comm w z]; exact pair_ne_of_ne z w u w huz.symm hwz.symm)
  have hn_wz_vz : pwz ≠ pvz := list_ne_of_toFinset_ne _ _ (by rw [hpwz_f, hpvz_f]; exact pair_ne_of_ne w z v z hvw.symm hwz)
  have hn_wz_uz : pwz ≠ puz := list_ne_of_toFinset_ne _ _ (by rw [hpwz_f, hpuz_f]; exact pair_ne_of_ne w z u z huw.symm hwz)
  have hn_wz_vw : pwz ≠ pvw := list_ne_of_toFinset_ne _ _ (by rw [hpwz_f, hpvw_f, Finset.pair_comm w z]; exact pair_ne_of_ne z w v w hvz.symm hwz.symm)
  have hn_uw_vz : puw ≠ pvz := list_ne_of_toFinset_ne _ _ (by rw [hpuw_f, hpvz_f]; exact pair_ne_of_ne u w v z huv huz)
  have hn_uw_uz : puw ≠ puz := list_ne_of_toFinset_ne _ _ (by rw [hpuw_f, hpuz_f, Finset.pair_comm u w]; exact pair_ne_of_ne w u u z huw.symm hwz)
  have hn_uw_vw : puw ≠ pvw := list_ne_of_toFinset_ne _ _ (by rw [hpuw_f, hpvw_f]; exact pair_ne_of_ne u w v w huv huw)
  have hn_vz_uz : pvz ≠ puz := list_ne_of_toFinset_ne _ _ (by rw [hpvz_f, hpuz_f]; exact pair_ne_of_ne v z u z huv.symm hvz)
  have hn_vz_vw : pvz ≠ pvw := list_ne_of_toFinset_ne _ _ (by rw [hpvz_f, hpvw_f, Finset.pair_comm v z]; exact pair_ne_of_ne z v v w hvz.symm hwz.symm)
  have hn_uz_vw : puz ≠ pvw := list_ne_of_toFinset_ne _ _ (by rw [hpuz_f, hpvw_f]; exact pair_ne_of_ne u z v w huv huw)
  repeat rw [Finset.sum_insert (by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      hn_uv_wz, hn_uv_wz.symm, hn_uv_uw, hn_uv_vz, hn_uv_uz,
      hn_uv_vw, hn_wz_uw, hn_wz_vz, hn_wz_uz,
      hn_wz_vw, hn_uw_vz, hn_uw_vz.symm, hn_uw_uz, hn_uw_vw,
      hn_vz_uz, hn_vz_vw, hn_uz_vw, hn_uz_vw.symm,
      and_false, or_self, not_false_eq_true])]
  rw [Finset.sum_singleton]
  rw [zonalBlockPairVal_symm hcfg l B puv pwz,
      zonalBlockPairVal_symm hcfg l B puw pvz,
      zonalBlockPairVal_symm hcfg l B puz pvw,
      zVal_pairList_left hcfg l B u v huv pwz, zVal_pairList_right hcfg l B [u, v] w z hwz,
      zVal_pairList_left hcfg l B u w huw pvz, zVal_pairList_right hcfg l B [u, w] v z hvz,
      zVal_pairList_left hcfg l B u z huz pvw, zVal_pairList_right hcfg l B [u, z] v w hvw]
  ring

end ProofrunSdpV2
end