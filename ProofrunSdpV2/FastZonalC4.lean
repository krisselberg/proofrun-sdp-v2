module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors

  ProofrunSdpV2.FastZonalC4
  =========================
  O(N log B) binary-trie inverted two-pointer verifier for `ZonalC4Contract_*`.
  Eliminates both `buildZonalS4Entries`/`buildPolyBTree` CBN re-evaluation AND
  O(B) `Array.set` list-copy blowup, proving the exact same
  `zonal4TotalMv.coeff (monToFinsupp m) = polyCoeff outPoly m` theorem.
-/

public import ProofrunSdpV2.AssemblyBridge

@[expose] public section

namespace ProofrunSdpV2

abbrev ZonalQuery := MonKey6 × Nat × Nat × Nat

inductive BinTree (α : Type) where
  | empty
  | leaf (v : α)
  | node (l r : BinTree α)

def BinTree.get {α : Type} (d : Nat) (t : BinTree α) (idx : Nat) (dft : α) : α :=
  match d, t with
  | _, .empty => dft
  | 0, .leaf v => v
  | d' + 1, .node l r =>
    if idx % 2 == 0 then BinTree.get d' l (idx / 2) dft
    else BinTree.get d' r (idx / 2) dft
  | _, _ => dft

def BinTree.modify {α : Type} (d : Nat) (t : BinTree α) (idx : Nat) (dft : α) (f : α → α) : BinTree α :=
  match d, t with
  | 0, .empty => .leaf (f dft)
  | 0, .leaf v => .leaf (f v)
  | d' + 1, .empty =>
    if idx % 2 == 0 then .node (BinTree.modify d' .empty (idx / 2) dft f) .empty
    else .node .empty (BinTree.modify d' .empty (idx / 2) dft f)
  | d' + 1, .node l r =>
    if idx % 2 == 0 then .node (BinTree.modify d' l (idx / 2) dft f) r
    else .node l (BinTree.modify d' r (idx / 2) dft f)
  | _, t => t

def isSortedQueries : List ZonalQuery → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a.1 ≤ b.1) && isSortedQueries (b :: rest)

def bucketQueries (qs : List ZonalQuery) : BinTree (List (MonKey6 × Nat × Nat)) :=
  qs.foldl (fun t (mid, idx, a0, a5) =>
    if idx < 1024 then BinTree.modify 10 t idx [] (fun xs => (mid, a0, a5) :: xs) else t)
    .empty

def isPerm3 (x y z : MonKey6 × Nat × Nat) : List (MonKey6 × Nat × Nat) → Bool
  | [a, b, c] =>
    (a == x && b == y && c == z) || (a == x && b == z && c == y) ||
    (a == y && b == x && c == z) || (a == y && b == z && c == x) ||
    (a == z && b == x && c == y) || (a == z && b == y && c == x)
  | _ => false

def checkQueriesExact (reps : List MonKey6) (qs : List ZonalQuery) : Bool :=
  let tree := bucketQueries qs
  let rec loop : Nat → List MonKey6 → Bool
    | _, [] => true
    | i, m :: rest =>
      let m1 := permMonByVert vertP1324 m
      let m2 := permMonByVert vertP1423 m
      isPerm3 (monMid4 m, monExp m 0, monExp m 5)
              (monMid4 m1, monExp m1 0, monExp m1 5)
              (monMid4 m2, monExp m2 0, monExp m2 5)
              (BinTree.get 10 tree i []) &&
      loop (i + 1) rest
  loop 0 reps

def accumListTwoPtrFuel : Nat → SparseIntPoly → List ZonalQuery →
    List (ℕ × ℕ × ℤ) → List (Nat × Int) → List (Nat × Int)
  | 0, _, _, _, acc => acc
  | _ + 1, [], _, _, acc => acc
  | _ + 1, _, [], _, acc => acc
  | fuel + 1, (k, cs) :: rs, (mid, idx, a0, a5) :: qs, tgt, acc =>
    if k < mid then
      accumListTwoPtrFuel fuel rs ((mid, idx, a0, a5) :: qs) tgt acc
    else if mid < k then
      accumListTwoPtrFuel fuel ((k, cs) :: rs) qs tgt acc
    else
      let c2 := poly2Coeff tgt a0 a5
      let acc' := if c2 == 0 then acc else (idx, c2 * cs) :: acc
      accumListTwoPtrFuel fuel ((k, cs) :: rs) qs tgt acc'

def applyDeltas (t : BinTree Int) (deltas : List (Nat × Int)) : BinTree Int :=
  deltas.foldl (fun a (idx, d) =>
    if idx < 1024 then BinTree.modify 10 a idx 0 (· + d) else a) t

def checkZonalC4ContractFast (bTotal : List ((ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℤ)))
    (sBase : List ((ℕ × ℕ × ℕ × ℕ) × SparseIntPoly))
    (repsChunk : List MonKey6) (qs : List ZonalQuery) (outPoly : SparseIntPoly) : Bool :=
  decide (repsChunk.length ≤ 1024) &&
  isSortedQueries qs &&
  checkQueriesExact repsChunk qs &&
  let acc := sBase.foldl (fun a (ev4, sPoly) =>
    match bTotal.find? (fun b => b.1 == ev4) with
    | none => a
    | some (_, tgt) =>
      let deltas := accumListTwoPtrFuel (sPoly.length + qs.length) sPoly qs tgt []
      applyDeltas a deltas)
    (BinTree.empty : BinTree Int)
  let outTree := buildPolyBTree outPoly
  let outLen := outPoly.length
  let rec chk : Nat → List MonKey6 → Bool
    | _, [] => true
    | i, m :: rest => (BinTree.get 10 acc i 0 == lookupSortedTree outTree outLen m) && chk (i + 1) rest
  chk 0 repsChunk

-- ===================== SOUNDNESS PROOFS =====================

private inductive BinTree.wf {α : Type} : Nat → BinTree α → Prop where
  | empty (d : Nat) : BinTree.wf d .empty
  | leaf (v : α) : BinTree.wf 0 (.leaf v)
  | node {d : Nat} {l r : BinTree α} : BinTree.wf d l → BinTree.wf d r → BinTree.wf (d + 1) (.node l r)

private theorem BinTree.get_empty {α : Type} (d : Nat) (idx : Nat) (dft : α) :
    BinTree.get d .empty idx dft = dft := by
  cases d <;> rfl

private theorem BinTree.modify_wf {α : Type} (d : Nat) (t : BinTree α) (idx : Nat) (dft : α) (f : α → α)
    (hwf : BinTree.wf d t) : BinTree.wf d (BinTree.modify d t idx dft f) := by
  induction d generalizing t idx with
  | zero =>
    cases hwf with
    | empty => exact .leaf _
    | leaf v => exact .leaf _
  | succ d' ih =>
    cases hwf with
    | empty =>
      unfold BinTree.modify
      split
      · exact .node (ih .empty (idx / 2) (.empty d')) (.empty d')
      · exact .node (.empty d') (ih .empty (idx / 2) (.empty d'))
    | node hl hr =>
      unfold BinTree.modify
      split
      · exact .node (ih _ (idx / 2) hl) hr
      · exact .node hl (ih _ (idx / 2) hr)

private theorem BinTree.get_modify {α : Type} (d : Nat) (t : BinTree α) (j idx : Nat) (dft : α) (f : α → α)
    (hwf : BinTree.wf d t) (hj : j < 2 ^ d) (hidx : idx < 2 ^ d) :
    BinTree.get d (BinTree.modify d t j dft f) idx dft =
      if j == idx then f (BinTree.get d t idx dft) else BinTree.get d t idx dft := by
  induction d generalizing t j idx with
  | zero =>
    have hj0 : j = 0 := by simp at hj; omega
    have hi0 : idx = 0 := by simp at hidx; omega
    subst hj0; subst hi0
    cases hwf with
    | empty => rfl
    | leaf v => rfl
  | succ d' ih =>
    have hpow : 2 ^ (d' + 1) = 2 * 2 ^ d' := by ring
    have hj' : j / 2 < 2 ^ d' := by omega
    have hi' : idx / 2 < 2 ^ d' := by omega
    cases hwf with
    | empty =>
      unfold BinTree.modify
      by_cases hpj : j % 2 = 0
      · have hpjb : (j % 2 == 0) = true := beq_iff_eq.mpr hpj
        simp only [hpjb, ↓reduceIte, BinTree.get]
        by_cases hpi : idx % 2 = 0
        · have hpib : (idx % 2 == 0) = true := beq_iff_eq.mpr hpi
          simp only [hpib, ↓reduceIte]
          rw [ih .empty (j / 2) (idx / 2) (.empty d') hj' hi', BinTree.get_empty]
          have hiff : (j / 2 == idx / 2) = (j == idx) := by
            by_cases h : j = idx
            · subst h; simp
            · have hne : j / 2 ≠ idx / 2 := by omega
              simp [beq_false_of_ne h, beq_false_of_ne hne]
          rw [hiff]
        · have hpib : (idx % 2 == 0) = false := beq_false_of_ne hpi
          have hne : (j == idx) = false := beq_false_of_ne (by omega)
          simp only [hpib, hne, Bool.false_eq_true, ↓reduceIte]
      · have hpjb : (j % 2 == 0) = false := beq_false_of_ne hpj
        simp only [hpjb, Bool.false_eq_true, ↓reduceIte, BinTree.get]
        by_cases hpi : idx % 2 = 0
        · have hpib : (idx % 2 == 0) = true := beq_iff_eq.mpr hpi
          have hne : (j == idx) = false := beq_false_of_ne (by omega)
          simp only [hpib, hne, Bool.false_eq_true, ↓reduceIte]
        · have hpib : (idx % 2 == 0) = false := beq_false_of_ne hpi
          simp only [hpib, Bool.false_eq_true, ↓reduceIte]
          rw [ih .empty (j / 2) (idx / 2) (.empty d') hj' hi', BinTree.get_empty]
          have hiff : (j / 2 == idx / 2) = (j == idx) := by
            by_cases h : j = idx
            · subst h; simp
            · have hne : j / 2 ≠ idx / 2 := by omega
              simp [beq_false_of_ne h, beq_false_of_ne hne]
          rw [hiff]
    | node hl hr =>
      unfold BinTree.modify
      by_cases hpj : j % 2 = 0
      · have hpjb : (j % 2 == 0) = true := beq_iff_eq.mpr hpj
        simp only [hpjb, ↓reduceIte, BinTree.get]
        by_cases hpi : idx % 2 = 0
        · have hpib : (idx % 2 == 0) = true := beq_iff_eq.mpr hpi
          simp only [hpib, ↓reduceIte]
          rw [ih _ (j / 2) (idx / 2) hl hj' hi']
          have hiff : (j / 2 == idx / 2) = (j == idx) := by
            by_cases h : j = idx
            · subst h; simp
            · have hne : j / 2 ≠ idx / 2 := by omega
              simp [beq_false_of_ne h, beq_false_of_ne hne]
          rw [hiff]
        · have hpib : (idx % 2 == 0) = false := beq_false_of_ne hpi
          have hne : (j == idx) = false := beq_false_of_ne (by omega)
          simp only [hpib, hne, Bool.false_eq_true, ↓reduceIte]
      · have hpjb : (j % 2 == 0) = false := beq_false_of_ne hpj
        simp only [hpjb, Bool.false_eq_true, ↓reduceIte, BinTree.get]
        by_cases hpi : idx % 2 = 0
        · have hpib : (idx % 2 == 0) = true := beq_iff_eq.mpr hpi
          have hne : (j == idx) = false := beq_false_of_ne (by omega)
          simp only [hpib, hne, Bool.false_eq_true, ↓reduceIte]
        · have hpib : (idx % 2 == 0) = false := beq_false_of_ne hpi
          simp only [hpib, Bool.false_eq_true, ↓reduceIte]
          rw [ih _ (j / 2) (idx / 2) hr hj' hi']
          have hiff : (j / 2 == idx / 2) = (j == idx) := by
            by_cases h : j = idx
            · subst h; simp
            · have hne : j / 2 ≠ idx / 2 := by omega
              simp [beq_false_of_ne h, beq_false_of_ne hne]
          rw [hiff]

private def sumIdx (idx : Nat) (ds : List (Nat × Int)) : Int :=
  ds.foldl (fun acc (j, d) => if j == idx then acc + d else acc) 0

private theorem sumIdx_shift (idx : Nat) (ds : List (Nat × Int)) (z : Int) :
    ds.foldl (fun acc (j, d) => if j == idx then acc + d else acc) z = z + sumIdx idx ds := by
  unfold sumIdx
  induction ds generalizing z with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨j, d⟩
    simp only [List.foldl_cons]
    by_cases h : j = idx
    · subst h; simp only [beq_self_eq_true, ↓reduceIte, Int.zero_add]; rw [ih (z + d), ih d]; omega
    · have hbf : (j == idx) = false := beq_false_of_ne h
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]; exact ih z

private theorem sumIdx_cons (idx j : Nat) (d : Int) (ds : List (Nat × Int)) :
    sumIdx idx ((j, d) :: ds) = (if j == idx then d else 0) + sumIdx idx ds := by
  unfold sumIdx; simp only [List.foldl_cons]
  by_cases h : j = idx
  · subst h; simp only [beq_self_eq_true, ↓reduceIte, Int.zero_add]; exact sumIdx_shift j ds d
  · have hbf : (j == idx) = false := beq_false_of_ne h
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.zero_add]

private theorem applyDeltas_wf_and_get (t : BinTree Int) (deltas : List (Nat × Int))
    (idx : Nat) (hwf : BinTree.wf 10 t) (hidx : idx < 1024) :
    BinTree.wf 10 (applyDeltas t deltas) ∧
    BinTree.get 10 (applyDeltas t deltas) idx 0 = BinTree.get 10 t idx 0 + sumIdx idx deltas := by
  unfold applyDeltas
  induction deltas generalizing t with
  | nil => exact ⟨hwf, by simp [sumIdx]⟩
  | cons hd tl ih =>
    rcases hd with ⟨j, d⟩
    simp only [List.foldl_cons, sumIdx_cons]
    by_cases hj : j < 1024
    · simp only [hj, ↓reduceIte]
      have hwf' : BinTree.wf 10 (BinTree.modify 10 t j 0 (· + d)) := BinTree.modify_wf 10 t j 0 (· + d) hwf
      have hstep := ih _ hwf'
      refine ⟨hstep.1, ?_⟩
      rw [hstep.2, BinTree.get_modify 10 t j idx 0 (· + d) hwf hj hidx]
      by_cases heq : j = idx
      · subst heq; simp only [beq_self_eq_true, ↓reduceIte]; omega
      · have hbf : (j == idx) = false := beq_false_of_ne heq
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [hj, ↓reduceIte]
      have hstep := ih t hwf
      refine ⟨hstep.1, ?_⟩
      rw [hstep.2]
      have hne : j ≠ idx := fun h => hj (by omega)
      have hbf : (j == idx) = false := beq_false_of_ne hne
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]; omega

private theorem bucketQueries_get (idx : Nat) (qs : List ZonalQuery) (hidx : idx < 1024) :
    BinTree.get 10 (bucketQueries qs) idx [] =
      (qs.filter (fun q => q.2.1 == idx)).reverse.map (fun q => (q.1, q.2.2.1, q.2.2.2)) := by
  have hgen : ∀ (l : List ZonalQuery) (t : BinTree (List (MonKey6 × Nat × Nat))),
      BinTree.wf 10 t →
      BinTree.get 10 (l.foldl (fun a (mid, j, a0, a5) =>
        if j < 1024 then BinTree.modify 10 a j [] (fun xs => (mid, a0, a5) :: xs) else a) t) idx [] =
        (l.filter (fun q => q.2.1 == idx)).reverse.map (fun q => (q.1, q.2.2.1, q.2.2.2)) ++ BinTree.get 10 t idx [] := by
    intro l
    induction l with
    | nil => intro t _; simp
    | cons hd tl ih =>
      intro t hwf; rcases hd with ⟨mid, j, a0, a5⟩
      simp only [List.foldl_cons, List.filter_cons]
      by_cases hj : j < 1024
      · simp only [hj, ↓reduceIte]
        have hwf' := BinTree.modify_wf 10 t j [] (fun xs => (mid, a0, a5) :: xs) hwf
        rw [ih _ hwf', BinTree.get_modify 10 t j idx [] (fun xs => (mid, a0, a5) :: xs) hwf hj hidx]
        by_cases heq : j = idx
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte, List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
        · have hbf : (j == idx) = false := beq_false_of_ne heq
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      · simp only [hj, ↓reduceIte]
        rw [ih t hwf]
        have hne : j ≠ idx := fun h => hj (by omega)
        have hbf : (j == idx) = false := beq_false_of_ne hne
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
  unfold bucketQueries
  have h0 := hgen qs .empty (.empty 10)
  rw [BinTree.get_empty, List.append_nil] at h0
  exact h0

private theorem isPerm3_sum {x y z : MonKey6 × Nat × Nat} {l : List (MonKey6 × Nat × Nat)}
    (hp : isPerm3 x y z l = true) (f : MonKey6 × Nat × Nat → Int) :
    (l.map f).sum = f x + f y + f z := by
  cases l with
  | nil => simp [isPerm3] at hp
  | cons a l1 => cases l1 with
    | nil => simp [isPerm3] at hp
    | cons b l2 => cases l2 with
      | nil => simp [isPerm3] at hp
      | cons c l3 => cases l3 with
        | cons _ _ => simp [isPerm3] at hp
        | nil =>
          simp only [isPerm3, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rcases hp with (((((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) <;> omega

private theorem isSortedNoDup_head_lt {k : MonKey6} {c : Int} {rs : SparseIntPoly}
    (hs : isSortedNoDup ((k, c) :: rs) = true) :
    isSortedNoDup rs = true ∧ ∀ t ∈ rs, k < t.1 := by
  induction rs generalizing k c with
  | nil => exact ⟨rfl, fun _ h => by cases h⟩
  | cons hd tl ih =>
    rcases hd with ⟨k2, c2⟩
    unfold isSortedNoDup at hs
    have hsp := Bool.and_eq_true _ _ |>.mp hs
    have hlt : k < k2 := of_decide_eq_true hsp.1
    have ⟨_, hall⟩ := @ih k2 c2 hsp.2
    refine ⟨hsp.2, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | hmem
    · exact hlt
    · exact Nat.lt_trans hlt (hall t hmem)

private theorem isSortedQueries_head_le {q : ZonalQuery} {qs : List ZonalQuery}
    (hs : isSortedQueries (q :: qs) = true) :
    isSortedQueries qs = true ∧ ∀ q' ∈ qs, q.1 ≤ q'.1 := by
  induction qs generalizing q with
  | nil => exact ⟨rfl, fun _ h => by cases h⟩
  | cons hd tl ih =>
    unfold isSortedQueries at hs
    have hsp := Bool.and_eq_true _ _ |>.mp hs
    have hle : q.1 ≤ hd.1 := of_decide_eq_true hsp.1
    have ⟨_, hall⟩ := ih hsp.2
    refine ⟨hsp.2, fun q' hq' => ?_⟩
    rcases List.mem_cons.mp hq' with rfl | hmem
    · exact hle
    · exact Nat.le_trans hle (hall q' hmem)

private theorem polyCoeff_eq_zero_of_lt {sPoly : SparseIntPoly} {k : MonKey6}
    (hlt : ∀ t ∈ sPoly, k < t.1) : polyCoeff sPoly k = 0 := by
  induction sPoly with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k1, c1⟩
    have hk1 : k < k1 := hlt (k1, c1) (List.Mem.head tl)
    have hne : (k1 == k) = false := beq_false_of_ne (Nat.ne_of_gt hk1)
    rw [polyCoeff_cons]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
    exact ih (fun t ht => hlt t (List.Mem.tail _ ht))

private theorem accumListTwoPtrFuel_sum (fuel : Nat) (sPoly : SparseIntPoly) (qs : List ZonalQuery)
    (tgt : List (ℕ × ℕ × ℤ)) (acc : List (Nat × Int)) (idx : Nat)
    (hfuel : sPoly.length + qs.length ≤ fuel)
    (hs : isSortedNoDup sPoly = true) (hq : isSortedQueries qs = true) :
    sumIdx idx (accumListTwoPtrFuel fuel sPoly qs tgt acc) =
      sumIdx idx acc +
      ((qs.filter (fun q => q.2.1 == idx)).map fun q => poly2Coeff tgt q.2.2.1 q.2.2.2 * polyCoeff sPoly q.1).sum := by
  induction fuel generalizing sPoly qs acc with
  | zero =>
    have hs0 : sPoly = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hq0 : qs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hs0; subst hq0; simp [accumListTwoPtrFuel]
  | succ f ih =>
    cases sPoly with
    | nil =>
      simp only [accumListTwoPtrFuel]
      have hz : ∀ (l : List ZonalQuery),
          (l.map fun q => poly2Coeff tgt q.2.2.1 q.2.2.2 * polyCoeff [] q.1).sum = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons hd tl _ => simp [polyCoeff]
      rw [hz]; omega
    | cons p1 rs =>
      cases qs with
      | nil => simp [accumListTwoPtrFuel]
      | cons q1 qt =>
        rcases p1 with ⟨k, cs⟩
        rcases q1 with ⟨mid, j, a0, a5⟩
        have ⟨hrs, hlt_rs⟩ := isSortedNoDup_head_lt hs
        have ⟨hqt, hle_qt⟩ := isSortedQueries_head_le hq
        unfold accumListTwoPtrFuel
        by_cases h1 : k < mid
        · simp only [h1, ↓reduceIte]
          rw [ih rs ((mid, j, a0, a5) :: qt) acc (by simp at hfuel ⊢; omega) hrs hq]
          congr 1; congr 1
          apply List.map_congr_left
          intro q hqmem
          have hmem_orig := (List.mem_filter.mp hqmem).1
          have hkle : k < q.1 := by
            rcases List.mem_cons.mp hmem_orig with rfl | ht
            · exact h1
            · exact Nat.lt_of_lt_of_le h1 (hle_qt q ht)
          have hne : (k == q.1) = false := beq_false_of_ne (Nat.ne_of_lt hkle)
          rw [polyCoeff_cons]; simp only [hne, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
        · simp only [h1, ↓reduceIte]
          by_cases h2 : mid < k
          · simp only [h2, ↓reduceIte]
            rw [ih ((k, cs) :: rs) qt acc (by simp at hfuel ⊢; omega) hs hqt]
            have hpc0 : polyCoeff ((k, cs) :: rs) mid = 0 :=
              polyCoeff_eq_zero_of_lt fun t ht => by
                rcases List.mem_cons.mp ht with rfl | hm
                · exact h2
                · exact Nat.lt_trans h2 (hlt_rs t hm)
            simp only [List.filter_cons]
            by_cases hj : j = idx
            · subst hj; simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, hpc0, mul_zero, zero_add]
            · have hbf : (j == idx) = false := beq_false_of_ne hj
              simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          · simp only [h2, ↓reduceIte]
            have hkeq : k = mid := Nat.le_antisymm (Nat.not_lt.mp h2) (Nat.not_lt.mp h1)
            subst hkeq
            have hpc : polyCoeff ((k, cs) :: rs) k = cs := by
              rw [polyCoeff_cons]; simp only [beq_self_eq_true, ↓reduceIte, polyCoeff_eq_zero_of_lt hlt_rs, Int.add_zero]
            have hstep := ih ((k, cs) :: rs) qt
              (if (poly2Coeff tgt a0 a5 == 0) = true then acc else (j, poly2Coeff tgt a0 a5 * cs) :: acc)
              (by simp at hfuel ⊢; omega) hs hqt
            rw [hstep]
            simp only [List.filter_cons]
            by_cases hc0 : poly2Coeff tgt a0 a5 = 0
            · have hbt : (poly2Coeff tgt a0 a5 == 0) = true := beq_iff_eq.mpr hc0
              simp only [hbt, ↓reduceIte]
              by_cases hj : j = idx
              · subst hj; simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, hc0, Int.zero_mul, Int.zero_add]
              · have hbf : (j == idx) = false := beq_false_of_ne hj
                simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            · have hbf : (poly2Coeff tgt a0 a5 == 0) = false := beq_false_of_ne hc0
              simp only [hbf, Bool.false_eq_true, ↓reduceIte, sumIdx_cons]
              by_cases hj : j = idx
              · subst hj; simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, hpc]; omega
              · have hbf2 : (j == idx) = false := beq_false_of_ne hj
                simp only [hbf2, Bool.false_eq_true, ↓reduceIte, Int.zero_add]

private theorem sum_sBase_eq_sum_bTotal
    {β γ : Type*}
    (bTotal : List ((ℕ × ℕ × ℕ × ℕ) × β)) (sBase : List ((ℕ × ℕ × ℕ × ℕ) × γ))
    (hb_nd : (bTotal.map Prod.fst).Nodup)
    (hs_nd : (sBase.map Prod.fst).Nodup)
    (f : β → γ → Int) :
    (sBase.map fun e => match bTotal.find? (fun b => b.1 == e.1) with | none => 0 | some b => f b.2 e.2).sum =
    (bTotal.map fun b => match sBase.find? (fun e => e.1 == b.1) with | none => 0 | some e => f b.2 e.2).sum := by
  induction bTotal with
  | nil =>
    clear hb_nd hs_nd
    induction sBase with
    | nil => rfl
    | cons hd tl ih => simp only [List.map_cons, List.sum_cons, List.find?_nil, zero_add]; exact ih
  | cons hd tl ih =>
    rcases hd with ⟨k0, b0⟩
    simp only [List.map_cons, List.nodup_cons] at hb_nd
    have hnotmem : k0 ∉ tl.map Prod.fst := hb_nd.1
    have htl_nd : (tl.map Prod.fst).Nodup := hb_nd.2
    simp only [List.map_cons, List.sum_cons]
    rw [← ih htl_nd]
    have hsplit : ∀ (l : List ((ℕ × ℕ × ℕ × ℕ) × γ)), (l.map Prod.fst).Nodup →
        (l.map fun e => match ((k0, b0) :: tl).find? (fun b => b.1 == e.1) with | none => 0 | some b => f b.2 e.2).sum =
        (match l.find? (fun e => e.1 == k0) with | none => 0 | some e => f b0 e.2) +
        (l.map fun e => match tl.find? (fun b => b.1 == e.1) with | none => 0 | some b => f b.2 e.2).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons x xs ih2 =>
        intro hnd; rcases x with ⟨kx, gx⟩
        simp only [List.map_cons, List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons]
        have h2 := ih2 hnd.2
        rw [h2]
        by_cases hkx : k0 = kx
        · subst hkx
          have hfind_tl : tl.find? (fun b => b.1 == k0) = none := by
            cases hf : tl.find? (fun b => b.1 == k0) with
            | none => rfl
            | some b =>
              have hmb := List.mem_of_find?_eq_some hf
              have hbk : b.1 = k0 := beq_iff_eq.mp (by simpa using List.find?_some hf)
              exact absurd (hbk ▸ List.mem_map_of_mem (f := Prod.fst) hmb) hnotmem
          have hfind_xs : xs.find? (fun e => e.1 == k0) = none := by
            cases hf : xs.find? (fun e => e.1 == k0) with
            | none => rfl
            | some e =>
              have hme := List.mem_of_find?_eq_some hf
              have hek : e.1 = k0 := beq_iff_eq.mp (by simpa using List.find?_some hf)
              exact absurd (hek ▸ List.mem_map_of_mem (f := Prod.fst) hme) hnd.1
          have hhd1 : ((k0, b0) :: tl).find? (fun b => b.1 == k0) = some (k0, b0) := by simp
          have hhd2 : ((k0, gx) :: xs).find? (fun e => e.1 == k0) = some (k0, gx) := by simp
          rw [hhd1, hhd2, hfind_tl, hfind_xs]
        · have hhd1 : ((k0, b0) :: tl).find? (fun b => b.1 == kx) = tl.find? (fun b => b.1 == kx) := by
            simp [beq_false_of_ne hkx]
          have hhd2 : ((kx, gx) :: xs).find? (fun e => e.1 == k0) = xs.find? (fun e => e.1 == k0) := by
            simp [beq_false_of_ne (Ne.symm hkx)]
          rw [hhd1, hhd2]; omega
    exact hsplit sBase hs_nd

private theorem checkQueriesExact_get {reps : List MonKey6} {qs : List ZonalQuery}
    (h : checkQueriesExact reps qs = true) :
    ∀ (i : Nat) (hi : i < reps.length),
      let m := reps[i]
      let m1 := permMonByVert vertP1324 m
      let m2 := permMonByVert vertP1423 m
      isPerm3 (monMid4 m, monExp m 0, monExp m 5)
              (monMid4 m1, monExp m1 0, monExp m1 5)
              (monMid4 m2, monExp m2 0, monExp m2 5)
              (BinTree.get 10 (bucketQueries qs) i []) = true := by
  unfold checkQueriesExact at h
  have haux : ∀ (base : Nat) (l : List MonKey6),
      checkQueriesExact.loop (bucketQueries qs) base l = true →
      ∀ (j : Nat) (hj : j < l.length),
        let m := l[j]
        let m1 := permMonByVert vertP1324 m
        let m2 := permMonByVert vertP1423 m
        isPerm3 (monMid4 m, monExp m 0, monExp m 5)
                (monMid4 m1, monExp m1 0, monExp m1 5)
                (monMid4 m2, monExp m2 0, monExp m2 5)
                (BinTree.get 10 (bucketQueries qs) (base + j) []) = true := by
    intro base l
    induction l generalizing base with
    | nil => intro _ j hj; simp at hj
    | cons m rest ih =>
      intro hl j hj
      unfold checkQueriesExact.loop at hl
      have hsp := Bool.and_eq_true _ _ |>.mp hl
      cases j with
      | zero => simpa using hsp.1
      | succ k =>
        have hk : k < rest.length := by simp at hj; omega
        have hstep := ih (base + 1) hsp.2 k hk
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hstep
  intro i hi
  simpa using haux 0 reps h i hi

private theorem chk_loop_get (acc : BinTree Int) (outTree : BTree (MonKey6 × Int)) (outLen : Nat)
    (reps : List MonKey6) (h : checkZonalC4ContractFast.chk acc outTree outLen 0 reps = true) :
    ∀ (i : Nat) (hi : i < reps.length),
      BinTree.get 10 acc i 0 = lookupSortedTree outTree outLen reps[i] := by
  have haux : ∀ (base : Nat) (l : List MonKey6),
      checkZonalC4ContractFast.chk acc outTree outLen base l = true →
      ∀ (j : Nat) (hj : j < l.length),
        BinTree.get 10 acc (base + j) 0 = lookupSortedTree outTree outLen l[j] := by
    intro base l
    induction l generalizing base with
    | nil => intro _ j hj; simp at hj
    | cons m rest ih =>
      intro hl j hj
      unfold checkZonalC4ContractFast.chk at hl
      have hsp := Bool.and_eq_true _ _ |>.mp hl
      cases j with
      | zero => simpa using beq_iff_eq.mp hsp.1
      | succ k =>
        have hk : k < rest.length := by simp at hj; omega
        have hstep := ih (base + 1) hsp.2 k hk
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hstep
  intro i hi
  simpa using haux 0 reps h i hi

private theorem base_coeff_eq_sum_bTotal
    (bTotal : List ((ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℤ)))
    (sBase : List ((ℕ × ℕ × ℕ × ℕ) × SparseIntPoly))
    (hs_mid : ∀ e ∈ sBase, ∀ t ∈ e.2, isValidMonKey6 t.1 = true ∧ monExp t.1 0 = 0 ∧ monExp t.1 5 = 0)
    (hs_pow : ∀ e ∈ sBase, toMvPolyR e.2 = zonalS4PowMv e.1)
    (hb_cov : ∀ b ∈ bTotal, (sBase.find? fun e => e.1 == b.1).isSome = true)
    (m : MonKey6) (hm : isValidMonKey6 m = true) :
    ((bTotal.map fun (ev4, tgt) => poly2ToMv 0 5 tgt * zonalS4PowMv ev4).sum).coeff (monToFinsupp m) =
      (((bTotal.map fun b =>
        match sBase.find? (fun e => e.1 == b.1) with
        | none => (0 : Int)
        | some e => poly2Coeff b.2 (monExp m 0) (monExp m 5) * polyCoeff e.2 (monMid4 m)).sum : Int) : ℝ) := by
  induction bTotal with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨ev4, tgt⟩
    have hcov0 := hb_cov (ev4, tgt) (List.Mem.head tl)
    have hcov_tl : ∀ b ∈ tl, (sBase.find? fun e => e.1 == b.1).isSome = true := fun b hb => hb_cov b (List.Mem.tail _ hb)
    simp only [List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add]
    rw [ih hcov_tl]
    cases hfd : sBase.find? (fun e => e.1 == ev4) with
    | none => rw [hfd] at hcov0; simp at hcov0
    | some e =>
      have hmem_e := List.mem_of_find?_eq_some hfd
      have heq_e : e.1 = ev4 := beq_iff_eq.mp (by simpa using List.find?_some hfd)
      have hpow_e := hs_pow e hmem_e; rw [heq_e] at hpow_e
      rw [← hpow_e, coeff_poly2ToMv_mul_mid4 tgt e.2 (hs_mid e hmem_e) m hm]

theorem checkZonalC4ContractFast_sound
    (bTotal : List ((ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℤ)))
    (sBase : List ((ℕ × ℕ × ℕ × ℕ) × SparseIntPoly))
    (hs_sort : ∀ e ∈ sBase, isSortedNoDup e.2 = true ∧ e.2.length < 65536)
    (hs_mid : ∀ e ∈ sBase, ∀ t ∈ e.2, isValidMonKey6 t.1 = true ∧ monExp t.1 0 = 0 ∧ monExp t.1 5 = 0)
    (hs_pow : ∀ e ∈ sBase, toMvPolyR e.2 = zonalS4PowMv e.1)
    (hb_cov : ∀ b ∈ bTotal, (sBase.find? fun e => e.1 == b.1).isSome = true)
    (hb_nd : (bTotal.map Prod.fst).Nodup)
    (hs_nd : (sBase.map Prod.fst).Nodup)
    (repsChunk : List MonKey6) (qs : List ZonalQuery) (outPoly : SparseIntPoly)
    (hout_sort : isSortedNoDup outPoly = true)
    (hout_len : outPoly.length < 65536)
    (hchk : checkZonalC4ContractFast bTotal sBase repsChunk qs outPoly = true) :
    ∀ m ∈ repsChunk, isValidMonKey6 m = true →
      ((bTotal.map fun (ev4, tgt) => poly2ToMv 0 5 tgt * zonalS4PowMv ev4).sum +
        MvPolynomial.rename (edgePermOfVert vertP1324) (bTotal.map fun (ev4, tgt) => poly2ToMv 0 5 tgt * zonalS4PowMv ev4).sum +
        MvPolynomial.rename (edgePermOfVert vertP1423) (bTotal.map fun (ev4, tgt) => poly2ToMv 0 5 tgt * zonalS4PowMv ev4).sum).coeff (monToFinsupp m) =
        (polyCoeff outPoly m : ℝ) := by
  unfold checkZonalC4ContractFast at hchk
  have hchk1 := Bool.and_eq_true _ _ |>.mp hchk
  have hchk2 := Bool.and_eq_true _ _ |>.mp hchk1.1
  have hchk0 := Bool.and_eq_true _ _ |>.mp hchk2.1
  have hlen_le : repsChunk.length ≤ 1024 := of_decide_eq_true hchk0.1
  have hqs_sort : isSortedQueries qs = true := hchk0.2
  have hqs_ex : checkQueriesExact repsChunk qs = true := hchk2.2
  have hchk_loop := hchk1.2
  set acc := sBase.foldl (fun a (ev4, sPoly) =>
    match bTotal.find? (fun b => b.1 == ev4) with
    | none => a
    | some (_, tgt) =>
      let deltas := accumListTwoPtrFuel (sPoly.length + qs.length) sPoly qs tgt []
      applyDeltas a deltas) (BinTree.empty : BinTree Int)
  intro m hm_mem hvm
  rcases List.getElem_of_mem hm_mem with ⟨i, hi, rfl⟩
  have hi1024 : i < 1024 := Nat.lt_of_lt_of_le hi hlen_le
  have hacc_eq : BinTree.get 10 acc i 0 = lookupSortedTree (buildPolyBTree outPoly) outPoly.length repsChunk[i] :=
    chk_loop_get acc (buildPolyBTree outPoly) outPoly.length repsChunk hchk_loop i hi
  have htree_eq : lookupSortedTree (buildPolyBTree outPoly) outPoly.length repsChunk[i] = polyCoeff outPoly repsChunk[i] :=
    lookupSortedTree_sound outPoly repsChunk[i] hout_sort hout_len
  have hfold : ∀ (l : List ((ℕ × ℕ × ℕ × ℕ) × SparseIntPoly)) (a0 : BinTree Int),
      BinTree.wf 10 a0 →
      (∀ e ∈ l, isSortedNoDup e.2 = true) →
      BinTree.wf 10 (l.foldl (fun a (ev4, sPoly) =>
        match bTotal.find? (fun b => b.1 == ev4) with
        | none => a
        | some (_, tgt) =>
          let deltas := accumListTwoPtrFuel (sPoly.length + qs.length) sPoly qs tgt []
          applyDeltas a deltas) a0) ∧
      BinTree.get 10 (l.foldl (fun a (ev4, sPoly) =>
        match bTotal.find? (fun b => b.1 == ev4) with
        | none => a
        | some (_, tgt) =>
          let deltas := accumListTwoPtrFuel (sPoly.length + qs.length) sPoly qs tgt []
          applyDeltas a deltas) a0) i 0 =
        BinTree.get 10 a0 i 0 +
        (l.map fun e =>
          match bTotal.find? (fun b => b.1 == e.1) with
          | none => (0 : Int)
          | some b =>
            ((qs.filter (fun q => q.2.1 == i)).map fun q => poly2Coeff b.2 q.2.2.1 q.2.2.2 * polyCoeff e.2 q.1).sum).sum := by
    intro l
    induction l with
    | nil => intro a0 ha0 _; exact ⟨ha0, by simp⟩
    | cons hd tl ih =>
      intro a0 ha0 hls
      rcases hd with ⟨ev4, sPoly⟩
      have hsp_sort := hls (ev4, sPoly) (List.Mem.head tl)
      have htl_sort : ∀ e ∈ tl, isSortedNoDup e.2 = true := fun e he => hls e (List.Mem.tail _ he)
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      cases hfb : bTotal.find? (fun b => b.1 == ev4) with
      | none =>
        have hstep := ih a0 ha0 htl_sort
        exact ⟨hstep.1, by rw [hstep.2]; simp⟩
      | some b =>
        rcases b with ⟨_, tgt⟩
        have had := applyDeltas_wf_and_get a0 (accumListTwoPtrFuel (sPoly.length + qs.length) sPoly qs tgt []) i ha0 hi1024
        have hstep := ih _ had.1 htl_sort
        refine ⟨hstep.1, ?_⟩
        rw [hstep.2, had.2, accumListTwoPtrFuel_sum _ sPoly qs tgt [] i (le_refl _) hsp_sort hqs_sort]
        simp only [sumIdx, List.foldl_nil, Int.zero_add]; omega
  have hacc_val : BinTree.get 10 acc i 0 =
      (sBase.map fun e =>
        match bTotal.find? (fun b => b.1 == e.1) with
        | none => (0 : Int)
        | some b =>
          ((qs.filter (fun q => q.2.1 == i)).map fun q => poly2Coeff b.2 q.2.2.1 q.2.2.2 * polyCoeff e.2 q.1).sum).sum := by
    have h0 := (hfold sBase .empty (.empty 10) (fun e he => (hs_sort e he).1)).2
    rw [BinTree.get_empty, Int.zero_add] at h0
    exact h0
  set m0 := repsChunk[i]
  set m1 := permMonByVert vertP1324 m0
  set m2 := permMonByVert vertP1423 m0
  have hperm3 := checkQueriesExact_get hqs_ex i hi
  have hbuck := bucketQueries_get i qs hi1024
  have hqsum : ∀ (tgt : List (ℕ × ℕ × ℤ)) (sPoly : SparseIntPoly),
      ((qs.filter (fun q => q.2.1 == i)).map fun q => poly2Coeff tgt q.2.2.1 q.2.2.2 * polyCoeff sPoly q.1).sum =
        poly2Coeff tgt (monExp m0 0) (monExp m0 5) * polyCoeff sPoly (monMid4 m0) +
        poly2Coeff tgt (monExp m1 0) (monExp m1 5) * polyCoeff sPoly (monMid4 m1) +
        poly2Coeff tgt (monExp m2 0) (monExp m2 5) * polyCoeff sPoly (monMid4 m2) := by
    intro tgt sPoly
    have hp := isPerm3_sum hperm3 (fun (mid, a0, a5) => poly2Coeff tgt a0 a5 * polyCoeff sPoly mid)
    rw [hbuck, List.map_map, List.map_reverse, List.sum_reverse] at hp
    exact hp
  have hbij := sum_sBase_eq_sum_bTotal bTotal sBase hb_nd hs_nd (fun tgt sPoly =>
      poly2Coeff tgt (monExp m0 0) (monExp m0 5) * polyCoeff sPoly (monMid4 m0) +
      poly2Coeff tgt (monExp m1 0) (monExp m1 5) * polyCoeff sPoly (monMid4 m1) +
      poly2Coeff tgt (monExp m2 0) (monExp m2 5) * polyCoeff sPoly (monMid4 m2))
  have hacc_bTotal : BinTree.get 10 acc i 0 =
      (bTotal.map fun b => match sBase.find? (fun e => e.1 == b.1) with | none => (0 : Int) | some e => poly2Coeff b.2 (monExp m0 0) (monExp m0 5) * polyCoeff e.2 (monMid4 m0)).sum +
      (bTotal.map fun b => match sBase.find? (fun e => e.1 == b.1) with | none => (0 : Int) | some e => poly2Coeff b.2 (monExp m1 0) (monExp m1 5) * polyCoeff e.2 (monMid4 m1)).sum +
      (bTotal.map fun b => match sBase.find? (fun e => e.1 == b.1) with | none => (0 : Int) | some e => poly2Coeff b.2 (monExp m2 0) (monExp m2 5) * polyCoeff e.2 (monMid4 m2)).sum := by
    have hcongr : (sBase.map fun e =>
        match bTotal.find? (fun b => b.1 == e.1) with
        | none => (0 : Int)
        | some b =>
          ((qs.filter (fun q => q.2.1 == i)).map fun q => poly2Coeff b.2 q.2.2.1 q.2.2.2 * polyCoeff e.2 q.1).sum) =
        (sBase.map fun e =>
          match bTotal.find? (fun b => b.1 == e.1) with
          | none => (0 : Int)
          | some b =>
            poly2Coeff b.2 (monExp m0 0) (monExp m0 5) * polyCoeff e.2 (monMid4 m0) +
            poly2Coeff b.2 (monExp m1 0) (monExp m1 5) * polyCoeff e.2 (monMid4 m1) +
            poly2Coeff b.2 (monExp m2 0) (monExp m2 5) * polyCoeff e.2 (monMid4 m2)) := by
      apply List.map_congr_left; intro e _; rcases e with ⟨ev4, sPoly⟩
      cases bTotal.find? (fun b => b.1 == ev4) with
      | none => rfl
      | some b => exact hqsum b.2 sPoly
    rw [hacc_val, hcongr]
    trans (bTotal.map fun b =>
          match sBase.find? (fun e => e.1 == b.1) with
          | none => (0 : Int)
          | some e =>
            poly2Coeff b.2 (monExp m0 0) (monExp m0 5) * polyCoeff e.2 (monMid4 m0) +
            poly2Coeff b.2 (monExp m1 0) (monExp m1 5) * polyCoeff e.2 (monMid4 m1) +
            poly2Coeff b.2 (monExp m2 0) (monExp m2 5) * polyCoeff e.2 (monMid4 m2)).sum
    · convert hbij using 2
      · apply List.map_congr_left; intro x _
        cases h : bTotal.find? (fun b => b.1 == x.1) <;> rfl
      · apply List.map_congr_left; intro x _
        cases h : sBase.find? (fun e => e.1 == x.1) <;> rfl
    have hsplit3 : ∀ (l : List ((ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℤ))),
        (l.map fun b =>
          match sBase.find? (fun e => e.1 == b.1) with
          | none => (0 : Int)
          | some e =>
            poly2Coeff b.2 (monExp m0 0) (monExp m0 5) * polyCoeff e.2 (monMid4 m0) +
            poly2Coeff b.2 (monExp m1 0) (monExp m1 5) * polyCoeff e.2 (monMid4 m1) +
            poly2Coeff b.2 (monExp m2 0) (monExp m2 5) * polyCoeff e.2 (monMid4 m2)).sum =
        (l.map fun b => match sBase.find? (fun e => e.1 == b.1) with | none => (0 : Int) | some e => poly2Coeff b.2 (monExp m0 0) (monExp m0 5) * polyCoeff e.2 (monMid4 m0)).sum +
        (l.map fun b => match sBase.find? (fun e => e.1 == b.1) with | none => (0 : Int) | some e => poly2Coeff b.2 (monExp m1 0) (monExp m1 5) * polyCoeff e.2 (monMid4 m1)).sum +
        (l.map fun b => match sBase.find? (fun e => e.1 == b.1) with | none => (0 : Int) | some e => poly2Coeff b.2 (monExp m2 0) (monExp m2 5) * polyCoeff e.2 (monMid4 m2)).sum := by
      intro l; induction l with
      | nil => simp
      | cons hd tl ih2 =>
        rcases hd with ⟨ev4, tgt⟩
        simp only [List.map_cons, List.sum_cons, ih2]
        cases sBase.find? (fun e => e.1 == ev4) <;> dsimp only <;> ring
    exact hsplit3 bTotal
  have hvm1 : isValidMonKey6 m1 = true := isValidMonKey6_permMonByVert vertP1324 m0
  have hvm2 : isValidMonKey6 m2 = true := isValidMonKey6_permMonByVert vertP1423 m0
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rw [coeff_rename_involution vertP1324 edgePerm_vertP1324_inv,
      coeff_rename_involution vertP1423 edgePerm_vertP1423_inv,
      base_coeff_eq_sum_bTotal bTotal sBase hs_mid hs_pow hb_cov m0 hvm,
      base_coeff_eq_sum_bTotal bTotal sBase hs_mid hs_pow hb_cov m1 hvm1,
      base_coeff_eq_sum_bTotal bTotal sBase hs_mid hs_pow hb_cov m2 hvm2]
  rw [← htree_eq, ← hacc_eq, hacc_bTotal]
  push_cast; ring

end ProofrunSdpV2
end
