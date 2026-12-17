module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors

  ProofrunSdpV2.ZonalSpec
  =======================
  Real spherical code definition (`IsSphericalCode`) on `S^{n-1} ⊂ ℝ^n`
  and the exact Tomar/Houlberg `ZonalPSD` interface (`Cos13.ZonalPSD` compatible),
  plus concrete non-vacuity witnesses (`octahedron3` on `S^2`, `crossPolytope6` on `S^5`).

  Pure kernel-checked proofs over standard Lean 4 foundations only.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace ProofrunSdpV2

/-- A finite spherical code on `S^{n-1} ⊂ ℝ^n` with maximum off-diagonal inner product `s`:
    every vector has unit Euclidean norm and distinct vectors have inner product `≤ s`. -/
def IsSphericalCode (n : ℕ) (s : ℝ) (C : Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ x ∈ C, ‖x‖ = 1) ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → inner ℝ x y ≤ s)

/-! ## Tomar / Houlberg Compatible `ZonalPSD` Interface (`Cos13.ZonalPSD`) -/

/-- One rational monomial term in a zonal polynomial file `pol-n-2-[l1,l2]-k1-k2.txt`:
    `exps = [e0, e1, e2, e3]` are the powers of `S_0, S_1, S_2, S_3`, coefficient `num / den`. -/
structure ZonalTerm where
  e : List ℕ
  num : ℤ
  den : ℕ
  deriving DecidableEq, Repr

/-- Configuration for a degree `(d1, d2)` zonal harmonic family with lookup table. -/
structure ZonalCfg where
  d1 : ℕ
  d2 : ℕ
  table : List ((ℕ × ℕ) × ℕ × ℕ × List ZonalTerm)

/-- All two-row partitions `(l1, l2)` with `l1 + l2 ≤ d1` and `l2 ≤ l1`. -/
def irreps (d1 : ℕ) : List (ℕ × ℕ) :=
  (List.range (d1 + 1)).flatMap fun s =>
    (List.range (s / 2 + 1)).map fun l2 => (s - l2, l2)

/-- Maximum tensor degree `j` in `u_0^j` for partition `l = (l1, l2)` at total degree `d2`. -/
def dTensor (d2 : ℕ) (l : ℕ × ℕ) : ℕ :=
  (d2 - (l.1 + l.2)) / 2

/-- Admissible `k ∈ {0, ..., l1 - l2}` with `l2 + k` even (`countels(l1, l2, 2, k)` even),
    matching `LasserreSphericalCodes` / Tomar `Cos13` / Houlberg exact parity! -/
def weven (l : ℕ × ℕ) : List ℕ :=
  (List.range (l.1 - l.2 + 1)).filter fun k => (l.2 + k) % 2 == 0

/-- Admissible `(j, k)` tuples for partition `l` on a point list of length `i ∈ {0, 1, 2}`
    (matches Tomar `Cos13.admTuples` & Houlberg `Cos13.B3.admTuples_eq_prod_cfg543`!). -/
def admTuples (d2 : ℕ) (l : ℕ × ℕ) (i : ℕ) : List (ℕ × ℕ) :=
  if i == 2 then
    (List.range (dTensor d2 l + 1)).flatMap fun j => (weven l).map fun k => (j, k)
  else if (i == 0 && l.1 + l.2 == 0) || (i == 1 && l.2 == 0) then
    [(0, 0)]
  else []

/-- Look up the rational zonal table entry for `(l, k1, k2)` (symmetric in `k1, k2`). -/
def zonalFile (tbl : List ((ℕ × ℕ) × ℕ × ℕ × List ZonalTerm))
    (l : ℕ × ℕ) (k1 k2 : ℕ) : List ZonalTerm :=
  let (a, b) := if k2 ≤ k1 then (k1, k2) else (k2, k1)
  match tbl.find? (fun entry => entry.1 == l && entry.2.1 == a && entry.2.2.1 == b) with
  | some entry => entry.2.2.2
  | none => []

/-- 1-indexed point accessor matching Tomar `Cos13.eltPt`:
    for `[v1, v2]`: `eltPt J 1 = v1`, `eltPt J 2 = v2`; for `[v1]`: both give `v1`. -/
noncomputable def eltPt {n : ℕ} (J : List (EuclideanSpace ℝ (Fin n))) (a : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  J.getD (min a J.length - 1) 0

/-- 6 inner products `u : Fin 6 → ℝ` between two lists `J1, J2` of length `≤ 2`
    (matching Tomar `Cos13.ipsPts`!):
    - `u 0 = ⟪eltPt J1 1, eltPt J1 2⟫` (or `1` if `J1 = []`)
    - `u 1 = ⟪eltPt J2 1, eltPt J2 2⟫` (or `1` if `J2 = []`)
    - `u 2 = ⟪eltPt J1 1, eltPt J2 1⟫`, `u 3 = ⟪eltPt J1 1, eltPt J2 2⟫`
    - `u 4 = ⟪eltPt J1 2, eltPt J2 1⟫`, `u 5 = ⟪eltPt J1 2, eltPt J2 2⟫`. -/
noncomputable def ipsPts {n : ℕ} (J1 J2 : List (EuclideanSpace ℝ (Fin n))) : Fin 6 → ℝ
  | ⟨0, _⟩ => if J1.length ≠ 0 then inner ℝ (eltPt J1 1) (eltPt J1 2) else 1
  | ⟨1, _⟩ => if J2.length ≠ 0 then inner ℝ (eltPt J2 1) (eltPt J2 2) else 1
  | ⟨2, _⟩ => if J1.length ≠ 0 ∧ J2.length ≠ 0 then inner ℝ (eltPt J1 1) (eltPt J2 1) else 0
  | ⟨3, _⟩ => if J1.length ≠ 0 ∧ J2.length ≠ 0 then inner ℝ (eltPt J1 1) (eltPt J2 2) else 0
  | ⟨4, _⟩ => if J1.length ≠ 0 ∧ J2.length ≠ 0 then inner ℝ (eltPt J1 2) (eltPt J2 1) else 0
  | ⟨5, _⟩ => if J1.length ≠ 0 ∧ J2.length ≠ 0 then inner ℝ (eltPt J1 2) (eltPt J2 2) else 0

/-- Evaluate zonal polynomial `(l, k1, k2)` at inner-product tuple `u : Fin 6 → ℝ`
    (matching `LasserreSphericalCodes` `pol-n-2-[l1,l2]-a-b.txt` / Tomar `Cos13.evalZonal`
    and Houlberg `Cos13.B3` exact `countels` convention!):
    - `S_0 = (u1+u2)·(v1+v2) = u2 + u3 + u4 + u5`
    - `S_1 = (u1-u2)·(v1+v2) = u2 + u3 - u4 - u5`
    - `S_2 = (u1+u2)·(v1-v2) = u2 - u3 + u4 - u5`
    - `S_3 = (u1-u2)·(v1-v2) = u2 - u3 - u4 + u5`
    - `f0 = (l1 - a - e0 - e2) / 2`, `f1 = (l2 + a - e1 - e3) / 2`,
      `f2 = (l1 - b - e0 - e1) / 2`, `f3 = (l2 + b - e2 - e3) / 2`. -/
noncomputable def evalZonal (cfg : ZonalCfg) (l : ℕ × ℕ) (k1 k2 : ℕ) (u : Fin 6 → ℝ) : ℝ :=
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
  let p0 := 2 * (1 + u0)
  let p1 := 2 * (1 - u0)
  let p2 := 2 * (1 + u1)
  let p3 := 2 * (1 - u1)
  let svec : Fin 4 → ℝ := ![s0, s1, s2, s3]
  let ts := zonalFile cfg.table l a b
  (ts.map fun t =>
    let e0 := t.e.getD 0 0
    let e1 := t.e.getD 1 0
    let e2 := t.e.getD 2 0
    let e3 := t.e.getD 3 0
    let f0 := (l.1 - a - (e0 + e2)) / 2
    let f1 := (l.2 + a - (e1 + e3)) / 2
    let f2 := (l.1 - b - (e0 + e1)) / 2
    let f3 := (l.2 + b - (e2 + e3)) / 2
    ((t.num : ℝ) / (t.den : ℝ)) *
      (∏ r : Fin 4, (svec r) ^ (t.e.getD r.val 0)) *
      (p0 ^ f0 * p1 ^ f1 * p2 ^ f2 * p3 ^ f3)).sum

/-- Zonal harmonic kernel entry `zhat cfg l J1 J2 (j1, k1) (j2, k2)` (exact Tomar/Houlberg!). -/
noncomputable def zhat {n : ℕ} (cfg : ZonalCfg) (l : ℕ × ℕ)
    (J1 J2 : List (EuclideanSpace ℝ (Fin n))) (a b : ℕ × ℕ) : ℝ :=
  (ipsPts J1 J2 0) ^ a.1 * (ipsPts J1 J2 1) ^ b.1 * evalZonal cfg l a.2 b.2 (ipsPts J1 J2)

/-- **Tomar / Houlberg `ZonalPSD` Predicate (`Cos13.ZonalPSD`-compatible form):**
    This is the sole harmonic-analysis hypothesis for conditional bounds.
    Houlberg's published theorem (`joangorting/zonal-psd-kissing-numbers`,
    `src/Cos13/B6AllTwoRow.lean:357`) proves the 5D case `Cos13.ZonalPSD 5 cfg543`;
    the 6D case is announced on his roadmap and not yet published, so
    `Solution.a6_cos13_le_33` keeps `ZonalPSD 6 cfg6_cos13` as an explicit hypothesis. -/
def ZonalPSD (n : ℕ) (cfg : ZonalCfg) : Prop :=
  ∀ l ∈ irreps cfg.d1,
  ∀ F : List (List (EuclideanSpace ℝ (Fin n))),
    (∀ J ∈ F, J.length ≤ 2 ∧ ∀ v ∈ J, ‖v‖ = 1) →
    ∀ y : ℕ → ℕ × ℕ → ℝ,
      0 ≤ ((List.range F.length).map fun p => ((List.range F.length).map fun q =>
        ((admTuples cfg.d2 l (F.getD p []).length).map fun a =>
          ((admTuples cfg.d2 l (F.getD q []).length).map fun b =>
            y p a * y q b * zhat cfg l (F.getD p []) (F.getD q []) a b).sum).sum).sum).sum

/-! ## Zonal Table Parity & Symmetry Verification (`zhat_symm`, `zhat_reverse_*`) -/

def swapTermE1E2 (t : ZonalTerm) : ZonalTerm :=
  ⟨[t.e.getD 0 0, t.e.getD 2 0, t.e.getD 1 0, t.e.getD 3 0], t.num, t.den⟩

def checkDiagPaired : List ZonalTerm → Bool
  | [] => true
  | [t] => (t.e.length == 4) && (t == swapTermE1E2 t)
  | t1 :: t2 :: rest =>
    if (t1.e.length == 4) && (t1 == swapTermE1E2 t1) then checkDiagPaired (t2 :: rest)
    else (t1.e.length == 4) && (t2.e.length == 4) && (t2 == swapTermE1E2 t1) && checkDiagPaired rest

def checkZonalTermParity (t : ZonalTerm) : Bool :=
  (t.e.length == 4) && (0 < t.den) &&
  ((t.e.getD 1 0 + t.e.getD 3 0) % 2 == 0) &&
  ((t.e.getD 2 0 + t.e.getD 3 0) % 2 == 0)

def checkZonalCfgValid (cfg : ZonalCfg) : Bool :=
  cfg.table.all fun entry =>
    let (_, a, b, ts) := entry
    ts.all checkZonalTermParity && (if a == b then checkDiagPaired ts else true)

private theorem swapTermE1E2_involutive (t : ZonalTerm) (hlen : t.e.length = 4) :
    swapTermE1E2 (swapTermE1E2 t) = t := by
  rcases t with ⟨e, num, den⟩
  simp only [List.length_eq_four] at hlen
  rcases hlen with ⟨e0, e1, e2, e3, rfl⟩
  rfl

private theorem list_sum_map_swapTermE1E2 (ts : List ZonalTerm) (h : checkDiagPaired ts = true)
    (g : ZonalTerm → ℝ) :
    (ts.map fun t => g (swapTermE1E2 t)).sum = (ts.map g).sum := by
  induction ts using checkDiagPaired.induct with
  | case1 => simp
  | case2 t =>
    unfold checkDiagPaired at h
    have hsp := Bool.and_eq_true _ _ |>.mp h
    have heq : t = swapTermE1E2 t := beq_iff_eq.mp hsp.2
    simp [← heq]
  | case3 t1 t2 rest hself ih =>
    unfold checkDiagPaired at h
    simp only [hself, ↓reduceIte] at h
    have hsp := Bool.and_eq_true _ _ |>.mp hself
    have heq : t1 = swapTermE1E2 t1 := beq_iff_eq.mp hsp.2
    change g (swapTermE1E2 t1) + ((t2 :: rest).map fun t => g (swapTermE1E2 t)).sum =
           g t1 + ((t2 :: rest).map g).sum
    rw [← heq, ih h]
  | case4 t1 t2 rest hnself ih =>
    unfold checkDiagPaired at h
    simp only [hnself, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨hl1, _⟩, ht2⟩, hrest⟩
    have hsw : swapTermE1E2 t2 = t1 := by rw [ht2, swapTermE1E2_involutive t1 hl1]
    simp only [List.map_cons, List.sum_cons, ← ht2, hsw, ih hrest]
    ring

private theorem zonalFile_mem_table (tbl : List ((ℕ × ℕ) × ℕ × ℕ × List ZonalTerm))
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

private theorem neg_one_pow_add_eq_one (a b : ℕ) (h : (a + b) % 2 = 0) :
    (-1 : ℝ) ^ a * (-1 : ℝ) ^ b = 1 := by
  rw [← pow_add]
  have hev : Even (a + b) := Nat.even_iff.mpr h
  exact Even.neg_one_pow hev

/-- Reversing a 2-point list `[x, y] ↦ [y, x]` on the LEFT leaves `zhat` invariant
    whenever `checkZonalCfgValid cfg = true`. -/
theorem zhat_reverse_left {n : ℕ} (cfg : ZonalCfg) (hval : checkZonalCfgValid cfg = true)
    (l : ℕ × ℕ) (x y : EuclideanSpace ℝ (Fin n)) (J2 : List (EuclideanSpace ℝ (Fin n)))
    (a b : ℕ × ℕ) :
    zhat cfg l [y, x] J2 a b = zhat cfg l [x, y] J2 a b := by
  have hips0 : ipsPts [y, x] J2 0 = ipsPts [x, y] J2 0 := by
    unfold ipsPts eltPt; simp [real_inner_comm]
  have hips1 : ipsPts [y, x] J2 1 = ipsPts [x, y] J2 1 := by
    unfold ipsPts eltPt; simp
  have hips2 : ipsPts [y, x] J2 2 = ipsPts [x, y] J2 4 := by
    unfold ipsPts eltPt; simp
  have hips3 : ipsPts [y, x] J2 3 = ipsPts [x, y] J2 5 := by
    unfold ipsPts eltPt; simp
  have hips4 : ipsPts [y, x] J2 4 = ipsPts [x, y] J2 2 := by
    unfold ipsPts eltPt; simp
  have hips5 : ipsPts [y, x] J2 5 = ipsPts [x, y] J2 3 := by
    unfold ipsPts eltPt; simp
  unfold zhat
  rw [hips0, hips1]
  congr 1
  unfold evalZonal
  rcases zonalFile_mem_table cfg.table l a.2 b.2 with hnil | ⟨entry, hmem, _, hae, hbe, hzf⟩
  · by_cases hle : b.2 ≤ a.2
    · simp only [hle, ↓reduceIte]
      have hz : zonalFile cfg.table l a.2 b.2 = [] := hnil
      unfold zonalFile at hz; simp only [hle, ↓reduceIte] at hz
      simp [zonalFile, hle, hz]
    · simp only [hle, ↓reduceIte]
      have hz : zonalFile cfg.table l a.2 b.2 = [] := hnil
      unfold zonalFile at hz; simp only [hle, ↓reduceIte] at hz
      have hle2 : a.2 ≤ b.2 := by omega
      simp [zonalFile, hle2, hz]
  · have hent := (List.all_eq_true.mp hval) entry hmem
    simp only [Bool.and_eq_true] at hent
    have hpar_all := List.all_eq_true.mp hent.1
    by_cases hle : b.2 ≤ a.2
    · simp only [hle, ↓reduceIte]
      have hzf' : zonalFile cfg.table l a.2 b.2 = entry.2.2.2 := hzf
      rw [hzf']
      congr 1; refine List.map_congr_left fun t ht => ?_
      have hpt := hpar_all t ht
      unfold checkZonalTermParity at hpt
      simp only [Bool.and_eq_true, beq_iff_eq] at hpt
      have hev13 : (t.e.getD 1 0 + t.e.getD 3 0) % 2 = 0 := hpt.1.2
      simp only [Fin.prod_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        hips0, hips1, hips2, hips3, hips4, hips5]
      have hs0 : ipsPts [x, y] J2 4 + ipsPts [x, y] J2 5 + ipsPts [x, y] J2 2 + ipsPts [x, y] J2 3 =
          ipsPts [x, y] J2 2 + ipsPts [x, y] J2 3 + ipsPts [x, y] J2 4 + ipsPts [x, y] J2 5 := by ring
      have hs1 : ipsPts [x, y] J2 4 + ipsPts [x, y] J2 5 - ipsPts [x, y] J2 2 - ipsPts [x, y] J2 3 =
          (-1 : ℝ) * (ipsPts [x, y] J2 2 + ipsPts [x, y] J2 3 - ipsPts [x, y] J2 4 - ipsPts [x, y] J2 5) := by ring
      have hs2 : ipsPts [x, y] J2 4 - ipsPts [x, y] J2 5 + ipsPts [x, y] J2 2 - ipsPts [x, y] J2 3 =
          ipsPts [x, y] J2 2 - ipsPts [x, y] J2 3 + ipsPts [x, y] J2 4 - ipsPts [x, y] J2 5 := by ring
      have hs3 : ipsPts [x, y] J2 4 - ipsPts [x, y] J2 5 - ipsPts [x, y] J2 2 + ipsPts [x, y] J2 3 =
          (-1 : ℝ) * (ipsPts [x, y] J2 2 - ipsPts [x, y] J2 3 - ipsPts [x, y] J2 4 + ipsPts [x, y] J2 5) := by ring
      rw [hs0, hs1, hs2, hs3, mul_pow, mul_pow]
      have hsign := neg_one_pow_add_eq_one (t.e.getD 1 0) (t.e.getD 3 0) hev13
      linear_combination (hsign) * (((t.num : ℝ) / (t.den : ℝ)) *
        (ipsPts [x, y] J2 2 + ipsPts [x, y] J2 3 + ipsPts [x, y] J2 4 + ipsPts [x, y] J2 5) ^ t.e.getD 0 0 *
        (ipsPts [x, y] J2 2 + ipsPts [x, y] J2 3 - ipsPts [x, y] J2 4 - ipsPts [x, y] J2 5) ^ t.e.getD 1 0 *
        (ipsPts [x, y] J2 2 - ipsPts [x, y] J2 3 + ipsPts [x, y] J2 4 - ipsPts [x, y] J2 5) ^ t.e.getD 2 0 *
        (ipsPts [x, y] J2 2 - ipsPts [x, y] J2 3 - ipsPts [x, y] J2 4 + ipsPts [x, y] J2 5) ^ t.e.getD 3 0 *
        ((2 * (1 + ipsPts [x, y] J2 0)) ^ ((l.1 - a.2 - (t.e.getD 0 0 + t.e.getD 2 0)) / 2) *
         (2 * (1 - ipsPts [x, y] J2 0)) ^ ((l.2 + a.2 - (t.e.getD 1 0 + t.e.getD 3 0)) / 2) *
         (2 * (1 + ipsPts [x, y] J2 1)) ^ ((l.1 - b.2 - (t.e.getD 0 0 + t.e.getD 1 0)) / 2) *
         (2 * (1 - ipsPts [x, y] J2 1)) ^ ((l.2 + b.2 - (t.e.getD 2 0 + t.e.getD 3 0)) / 2)))
    · simp only [hle, ↓reduceIte]
      have hle2 : a.2 ≤ b.2 := by omega
      have hzf' : zonalFile cfg.table l b.2 a.2 = entry.2.2.2 := by
        unfold zonalFile at hzf ⊢
        simp only [hle, hle2, ↓reduceIte] at hzf ⊢
        exact hzf
      rw [hzf']
      congr 1; refine List.map_congr_left fun t ht => ?_
      have hpt := hpar_all t ht
      unfold checkZonalTermParity at hpt
      simp only [Bool.and_eq_true, beq_iff_eq] at hpt
      have hev23 : (t.e.getD 2 0 + t.e.getD 3 0) % 2 = 0 := hpt.2
      simp only [Fin.prod_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        hips0, hips1, hips2, hips3, hips4, hips5]
      have hs0 : ipsPts [x, y] J2 4 + ipsPts [x, y] J2 5 + ipsPts [x, y] J2 2 + ipsPts [x, y] J2 3 =
          ipsPts [x, y] J2 2 + ipsPts [x, y] J2 3 + ipsPts [x, y] J2 4 + ipsPts [x, y] J2 5 := by ring
      have hs1 : ipsPts [x, y] J2 4 - ipsPts [x, y] J2 5 + ipsPts [x, y] J2 2 - ipsPts [x, y] J2 3 =
          ipsPts [x, y] J2 2 - ipsPts [x, y] J2 3 + ipsPts [x, y] J2 4 - ipsPts [x, y] J2 5 := by ring
      have hs2 : ipsPts [x, y] J2 4 + ipsPts [x, y] J2 5 - ipsPts [x, y] J2 2 - ipsPts [x, y] J2 3 =
          (-1 : ℝ) * (ipsPts [x, y] J2 2 + ipsPts [x, y] J2 3 - ipsPts [x, y] J2 4 - ipsPts [x, y] J2 5) := by ring
      have hs3 : ipsPts [x, y] J2 4 - ipsPts [x, y] J2 5 - ipsPts [x, y] J2 2 + ipsPts [x, y] J2 3 =
          (-1 : ℝ) * (ipsPts [x, y] J2 2 - ipsPts [x, y] J2 3 - ipsPts [x, y] J2 4 + ipsPts [x, y] J2 5) := by ring
      rw [hs0, hs1, hs2, hs3, mul_pow, mul_pow]
      have hsign := neg_one_pow_add_eq_one (t.e.getD 2 0) (t.e.getD 3 0) hev23
      linear_combination (hsign) * (((t.num : ℝ) / (t.den : ℝ)) *
        (ipsPts [x, y] J2 2 + ipsPts [x, y] J2 3 + ipsPts [x, y] J2 4 + ipsPts [x, y] J2 5) ^ t.e.getD 0 0 *
        (ipsPts [x, y] J2 2 - ipsPts [x, y] J2 3 + ipsPts [x, y] J2 4 - ipsPts [x, y] J2 5) ^ t.e.getD 1 0 *
        (ipsPts [x, y] J2 2 + ipsPts [x, y] J2 3 - ipsPts [x, y] J2 4 - ipsPts [x, y] J2 5) ^ t.e.getD 2 0 *
        (ipsPts [x, y] J2 2 - ipsPts [x, y] J2 3 - ipsPts [x, y] J2 4 + ipsPts [x, y] J2 5) ^ t.e.getD 3 0 *
        ((2 * (1 + ipsPts [x, y] J2 1)) ^ ((l.1 - b.2 - (t.e.getD 0 0 + t.e.getD 2 0)) / 2) *
         (2 * (1 - ipsPts [x, y] J2 1)) ^ ((l.2 + b.2 - (t.e.getD 1 0 + t.e.getD 3 0)) / 2) *
         (2 * (1 + ipsPts [x, y] J2 0)) ^ ((l.1 - a.2 - (t.e.getD 0 0 + t.e.getD 1 0)) / 2) *
         (2 * (1 - ipsPts [x, y] J2 0)) ^ ((l.2 + a.2 - (t.e.getD 2 0 + t.e.getD 3 0)) / 2)))

/-- Symmetry of `zhat` under swapping `(J1, a) ↔ (J2, b)` whenever `checkZonalCfgValid cfg = true`. -/
theorem zhat_symm {n : ℕ} (cfg : ZonalCfg) (hval : checkZonalCfgValid cfg = true)
    (l : ℕ × ℕ) (J1 J2 : List (EuclideanSpace ℝ (Fin n))) (a b : ℕ × ℕ) :
    zhat cfg l J2 J1 b a = zhat cfg l J1 J2 a b := by
  have h0 : ipsPts J2 J1 0 = ipsPts J1 J2 1 := rfl
  have h1 : ipsPts J2 J1 1 = ipsPts J1 J2 0 := rfl
  have h2 : ipsPts J2 J1 2 = ipsPts J1 J2 2 := by
    change (if J2.length ≠ 0 ∧ J1.length ≠ 0 then inner ℝ (eltPt J2 1) (eltPt J1 1) else 0) =
           (if J1.length ≠ 0 ∧ J2.length ≠ 0 then inner ℝ (eltPt J1 1) (eltPt J2 1) else 0)
    by_cases h : J1.length ≠ 0 ∧ J2.length ≠ 0
    · simp [h, real_inner_comm]
    · have h' : ¬ (J2.length ≠ 0 ∧ J1.length ≠ 0) := fun x => h ⟨x.2, x.1⟩
      simp only [h, h', ↓reduceIte]
  have h3 : ipsPts J2 J1 3 = ipsPts J1 J2 4 := by
    change (if J2.length ≠ 0 ∧ J1.length ≠ 0 then inner ℝ (eltPt J2 1) (eltPt J1 2) else 0) =
           (if J1.length ≠ 0 ∧ J2.length ≠ 0 then inner ℝ (eltPt J1 2) (eltPt J2 1) else 0)
    by_cases h : J1.length ≠ 0 ∧ J2.length ≠ 0
    · simp [h, real_inner_comm]
    · have h' : ¬ (J2.length ≠ 0 ∧ J1.length ≠ 0) := fun x => h ⟨x.2, x.1⟩
      simp only [h, h', ↓reduceIte]
  have h4 : ipsPts J2 J1 4 = ipsPts J1 J2 3 := by
    change (if J2.length ≠ 0 ∧ J1.length ≠ 0 then inner ℝ (eltPt J2 2) (eltPt J1 1) else 0) =
           (if J1.length ≠ 0 ∧ J2.length ≠ 0 then inner ℝ (eltPt J1 1) (eltPt J2 2) else 0)
    by_cases h : J1.length ≠ 0 ∧ J2.length ≠ 0
    · simp [h, real_inner_comm]
    · have h' : ¬ (J2.length ≠ 0 ∧ J1.length ≠ 0) := fun x => h ⟨x.2, x.1⟩
      simp only [h, h', ↓reduceIte]
  have h5 : ipsPts J2 J1 5 = ipsPts J1 J2 5 := by
    change (if J2.length ≠ 0 ∧ J1.length ≠ 0 then inner ℝ (eltPt J2 2) (eltPt J1 2) else 0) =
           (if J1.length ≠ 0 ∧ J2.length ≠ 0 then inner ℝ (eltPt J1 2) (eltPt J2 2) else 0)
    by_cases h : J1.length ≠ 0 ∧ J2.length ≠ 0
    · simp [h, real_inner_comm]
    · have h' : ¬ (J2.length ≠ 0 ∧ J1.length ≠ 0) := fun x => h ⟨x.2, x.1⟩
      simp only [h, h', ↓reduceIte]
  unfold zhat
  rw [h0, h1, mul_comm ((ipsPts J1 J2 1) ^ b.1)]
  congr 1
  unfold evalZonal
  by_cases hlt : a.2 < b.2
  · have h1le : a.2 ≤ b.2 := Nat.le_of_lt hlt
    have h2nle : ¬ (b.2 ≤ a.2) := by omega
    simp only [h1le, h2nle, ↓reduceIte, h0, h1, h2, h3, h4, h5]
    congr 1; refine List.map_congr_left fun t _ => ?_
    simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  · by_cases hgt : b.2 < a.2
    · have h1nle : ¬ (a.2 ≤ b.2) := by omega
      have h2le : b.2 ≤ a.2 := Nat.le_of_lt hgt
      simp only [h1nle, h2le, ↓reduceIte, h0, h1, h2, h3, h4, h5]
      congr 1; refine List.map_congr_left fun t _ => ?_
      simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      ring
    · have heq : a.2 = b.2 := by omega
      rw [heq]
      simp only [le_refl, ↓reduceIte, h0, h1, h2, h3, h4, h5]
      rcases zonalFile_mem_table cfg.table l b.2 b.2 with hnil | ⟨entry, hmem, _, hae, hbe, hzf⟩
      · rw [hnil]; simp
      · have hent := (List.all_eq_true.mp hval) entry hmem
        simp only [Bool.and_eq_true] at hent
        have hab_eq : entry.2.1 = entry.2.2.1 := by
          simp only [le_refl, ↓reduceIte] at hae hbe; rw [hae, hbe]
        have hdp : checkDiagPaired entry.2.2.2 = true := by
          have h2 := hent.2; simp only [hab_eq, beq_self_eq_true, ↓reduceIte] at h2; exact h2
        rw [hzf]
        have hsum_sw := list_sum_map_swapTermE1E2 entry.2.2.2 hdp (fun t =>
          ((t.num : ℝ) / (t.den : ℝ)) *
          (∏ r : Fin 4, (![ipsPts J1 J2 2 + ipsPts J1 J2 3 + ipsPts J1 J2 4 + ipsPts J1 J2 5,
                           ipsPts J1 J2 2 + ipsPts J1 J2 3 - ipsPts J1 J2 4 - ipsPts J1 J2 5,
                           ipsPts J1 J2 2 - ipsPts J1 J2 3 + ipsPts J1 J2 4 - ipsPts J1 J2 5,
                           ipsPts J1 J2 2 - ipsPts J1 J2 3 - ipsPts J1 J2 4 + ipsPts J1 J2 5] : Fin 4 → ℝ) r ^
            t.e.getD r.val 0) *
          ((2 * (1 + ipsPts J1 J2 0)) ^ ((l.1 - b.2 - (t.e.getD 0 0 + t.e.getD 2 0)) / 2) *
           (2 * (1 - ipsPts J1 J2 0)) ^ ((l.2 + b.2 - (t.e.getD 1 0 + t.e.getD 3 0)) / 2) *
           (2 * (1 + ipsPts J1 J2 1)) ^ ((l.1 - b.2 - (t.e.getD 0 0 + t.e.getD 1 0)) / 2) *
           (2 * (1 - ipsPts J1 J2 1)) ^ ((l.2 + b.2 - (t.e.getD 2 0 + t.e.getD 3 0)) / 2)))
        rw [← hsum_sw]
        congr 1; refine List.map_congr_left fun t _ => ?_
        unfold swapTermE1E2
        simp only [Fin.prod_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 4).val = 3 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          List.getD_cons_zero, List.getD_cons_succ]
        ring

/-- Reversing a 2-point list `[x, y] ↦ [y, x]` on the RIGHT leaves `zhat` invariant. -/
theorem zhat_reverse_right {n : ℕ} (cfg : ZonalCfg) (hval : checkZonalCfgValid cfg = true)
    (l : ℕ × ℕ) (J1 : List (EuclideanSpace ℝ (Fin n))) (x y : EuclideanSpace ℝ (Fin n))
    (a b : ℕ × ℕ) :
    zhat cfg l J1 [y, x] a b = zhat cfg l J1 [x, y] a b := by
  rw [← zhat_symm cfg hval l J1 [y, x] a b, zhat_reverse_left cfg hval l x y J1 b a,
      zhat_symm cfg hval l J1 [x, y] a b]

/-! ## Concrete Non-Vacuity Witnesses: Cross-Polytopes `± e_i` on `S^{n-1}` (Defeats Attack 2!) -/

/-- Signed basis vector `± e_i` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def signedBasis (n : ℕ) (p : Bool × Fin n) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun j =>
    if j = p.2 then (if p.1 then (1 : ℝ) else (-1 : ℝ)) else 0

private theorem signedBasis_apply (n : ℕ) (p : Bool × Fin n) (j : Fin n) :
    signedBasis n p j = if j = p.2 then (if p.1 then (1 : ℝ) else (-1 : ℝ)) else 0 := rfl

theorem signedBasis_norm (n : ℕ) (p : Bool × Fin n) : ‖signedBasis n p‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin n, ‖signedBasis n p j‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single p.2]
    · simp only [signedBasis_apply, ↓reduceIte]
      cases p.1 <;> norm_num
    · intro j _ hj; simp [signedBasis_apply, hj]
    · intro h; exact absurd (Finset.mem_univ p.2) h
  rw [hsum, Real.sqrt_one]

theorem signedBasis_inner (n : ℕ) (p q : Bool × Fin n) :
    inner ℝ (signedBasis n p) (signedBasis n q) =
      if p.2 = q.2 then (if p.1 = q.1 then 1 else -1) else 0 := by
  rw [PiLp.inner_apply]
  by_cases hcoord : p.2 = q.2
  · rw [Finset.sum_eq_single p.2]
    · simp only [signedBasis_apply, hcoord, ↓reduceIte, RCLike.inner_apply, conj_trivial]
      cases p.1 <;> cases q.1 <;> norm_num
    · intro j _ hj; simp [signedBasis_apply, hj]
    · intro h; exact absurd (Finset.mem_univ p.2) h
  · have hzero : ∀ j ∈ Finset.univ, inner ℝ (signedBasis n p j) (signedBasis n q j) = 0 := by
      intro j _
      simp only [signedBasis_apply]
      by_cases hj : j = p.2
      · subst hj; simp [hcoord]
      · simp [hj]
    rw [Finset.sum_eq_zero hzero]
    simp [hcoord]

theorem signedBasis_injective (n : ℕ) : Function.Injective (signedBasis n) := by
  intro p q h
  have hinner : inner ℝ (signedBasis n p) (signedBasis n q) = 1 := by
    rw [h, real_inner_self_eq_norm_sq, signedBasis_norm]; norm_num
  rw [signedBasis_inner] at hinner
  by_cases hc : p.2 = q.2
  · simp only [hc, ↓reduceIte] at hinner
    by_cases hb : p.1 = q.1
    · exact Prod.ext hb hc
    · simp [hb] at hinner; norm_num at hinner
  · simp [hc] at hinner

/-- The `2n`-point cross-polytope `{± e_i | i : Fin n}` on `S^{n-1}`. -/
noncomputable def crossPolytope (n : ℕ) : Finset (EuclideanSpace ℝ (Fin n)) :=
  Finset.univ.image (signedBasis n)

theorem crossPolytope_card (n : ℕ) : (crossPolytope n).card = 2 * n := by
  unfold crossPolytope
  rw [Finset.card_image_of_injective _ (signedBasis_injective n)]
  simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

theorem crossPolytope_isSphericalCode (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    IsSphericalCode n s (crossPolytope n) := by
  constructor
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
    exact signedBasis_norm n p
  · intro x hx y hy hne
    rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨q, _, rfl⟩
    have hpq : p ≠ q := fun h => hne (congrArg (signedBasis n) h)
    rw [signedBasis_inner]
    by_cases hc : p.2 = q.2
    · have hb : p.1 ≠ q.1 := fun hb => hpq (Prod.ext hb hc)
      simp only [hc, ↓reduceIte, hb]
      linarith
    · simp only [hc, ↓reduceIte]
      exact hs

/-- Concrete 6-point octahedron on `S^2` with `cos θ = 0` (`A(3, π/2) ≥ 6`). -/
noncomputable def octahedron3 : Finset (EuclideanSpace ℝ (Fin 3)) := crossPolytope 3

theorem octahedron3_isSphericalCode : IsSphericalCode 3 0 octahedron3 :=
  crossPolytope_isSphericalCode 3 (le_refl 0)

theorem octahedron3_card : octahedron3.card = 6 := crossPolytope_card 3

/-- Concrete 12-point cross-polytope on `S^5` with `cos θ = 1/3` (`A(6, arccos 1/3) ≥ 12`). -/
noncomputable def crossPolytope6 : Finset (EuclideanSpace ℝ (Fin 6)) := crossPolytope 6

theorem crossPolytope6_isSphericalCode : IsSphericalCode 6 (1 / 3) crossPolytope6 :=
  crossPolytope_isSphericalCode 6 (by norm_num)

theorem crossPolytope6_card : crossPolytope6.card = 12 := crossPolytope_card 6

/-- **Attack-2 Impossibility Refutation (Dim 3):** No valid proof can show `A(3, 0) ≤ 5`! -/
theorem not_a3_cos90_le_5 :
    ¬ (∀ C : Finset (EuclideanSpace ℝ (Fin 3)), IsSphericalCode 3 0 C → C.card ≤ 5) := by
  intro h
  have hle := h octahedron3 octahedron3_isSphericalCode
  rw [octahedron3_card] at hle
  omega

/-- **Attack-2 Impossibility Refutation (Dim 6):** No valid proof can show `A(6, 1/3) ≤ 11`! -/
theorem not_a6_cos13_le_11 :
    ¬ (∀ C : Finset (EuclideanSpace ℝ (Fin 6)), IsSphericalCode 6 (1 / 3) C → C.card ≤ 11) := by
  intro h
  have hle := h crossPolytope6 crossPolytope6_isSphericalCode
  rw [crossPolytope6_card] at hle
  omega

end ProofrunSdpV2
end
