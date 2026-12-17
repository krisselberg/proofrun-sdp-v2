module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors

  ProofrunSdpV2.FastQCoverage
  ===========================
  Zero-BTree, O(|bkts| + |chks| + |reps| log 16384) verifier for `hQ_match` in `PrefMul_*`.
  Eliminates both CBN `buildG4CheckTree`/`buildPolyBTree` re-evaluation AND O(|bkts|^2)
  `g4PairsForTarget` scans via two-pointer `hasPairSumFuel` + `g4Key`-grouped walk +
  depth-14 `QBinTree` accumulator, proving the exact same `Q_mv.coeff = polyCoeff qExpected` theorem.
-/

public import ProofrunSdpV2.AssemblyBridge

@[expose] public section

namespace ProofrunSdpV2

abbrev G4GrpItem := MonKey6 × Nat × Nat
abbrev G4Group := Nat × List G4GrpItem

inductive QBinTree (α : Type) where
  | empty
  | leaf (v : α)
  | node (l r : QBinTree α)

def QBinTree.get {α : Type} (d : Nat) (t : QBinTree α) (idx : Nat) (dft : α) : α :=
  match d, t with
  | _, .empty => dft
  | 0, .leaf v => v
  | d' + 1, .node l r =>
    if idx % 2 == 0 then QBinTree.get d' l (idx / 2) dft
    else QBinTree.get d' r (idx / 2) dft
  | _, _ => dft

def QBinTree.modify {α : Type} (d : Nat) (t : QBinTree α) (idx : Nat) (dft : α) (f : α → α) : QBinTree α :=
  match d, t with
  | 0, .empty => .leaf (f dft)
  | 0, .leaf v => .leaf (f v)
  | d' + 1, .empty =>
    if idx % 2 == 0 then .node (QBinTree.modify d' .empty (idx / 2) dft f) .empty
    else .node .empty (QBinTree.modify d' .empty (idx / 2) dft f)
  | d' + 1, .node l r =>
    if idx % 2 == 0 then .node (QBinTree.modify d' l (idx / 2) dft f) r
    else .node l (QBinTree.modify d' r (idx / 2) dft f)
  | _, t => t

def isSortedAscNat : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: r => decide (a < b) && isSortedAscNat (b :: r)

def isSortedDescNat : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: r => decide (b < a) && isSortedDescNat (b :: r)

def hasPairSumFuel : Nat → List Nat → List Nat → Nat → Bool
  | 0, _, _, _ => true
  | _ + 1, [], _, _ => false
  | _ + 1, _, [], _ => false
  | f + 1, a :: as, b :: bs, target =>
    if a + b < target then hasPairSumFuel f as (b :: bs) target
    else if target < a + b then hasPairSumFuel f (a :: as) bs target
    else true

def bucketG4Groups (groups : List G4Group) : QBinTree (List (Nat × MonKey6 × Nat)) :=
  groups.foldl (fun t (g4, items) =>
    items.foldl (fun t2 (k, ln, idx) =>
      if idx < 16384 then QBinTree.modify 14 t2 idx [] (fun xs => (g4, k, ln) :: xs) else t2) t)
    .empty

def checkG4GroupsExact (reps : List MonKey6) (groups : List G4Group) : Bool :=
  decide (reps.length ≤ 16384) &&
  isSortedAscNat reps &&
  isSortedAscNat (groups.map Prod.fst) &&
  let tree := bucketG4Groups groups
  let rec loop : Nat → List MonKey6 → Bool
    | _, [] => true
    | i, k :: rest =>
      let exp := (g4KeyOfMon k, k, triIndex (monExp k 0 + monExp k 1) (monExp k 1))
      (QBinTree.get 14 tree i [] == [exp]) && loop (i + 1) rest
  loop 0 reps

def applyGrpHit (qm : Int) (maxDegQ : Nat) (mask : Nat) (tgts : List (Nat × Int))
    (items : List G4GrpItem) (acc : QBinTree Int) : Option (QBinTree Int) :=
  items.foldlM (fun a (k, ln, idx) =>
    if monDeg6 k ≤ maxDegQ then
      if ((mask >>> ln) &&& 1) == 1 then
        match tgts.find? (fun p => p.1 == ln) with
        | some (_, v) =>
          if idx < 16384 then some (QBinTree.modify 14 a idx 0 (· + qm * v)) else none
        | none => none
      else none
    else some a) acc

def walkPartFuel : Nat → Int → Nat → List Nat → List Nat → Nat →
    List G4Group → List G4CheckEntry → QBinTree Int → Option (QBinTree Int)
  | 0, _, _, _, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, _, [], _, acc => some acc
  | f + 1, qm, maxDegQ, ks, revKs, ksFuel, (g4, items) :: gs, [], acc =>
    if items.any (fun t => decide (monDeg6 t.1 ≤ maxDegQ)) then
      if hasPairSumFuel ksFuel ks revKs g4 then none
      else walkPartFuel f qm maxDegQ ks revKs ksFuel gs [] acc
    else walkPartFuel f qm maxDegQ ks revKs ksFuel gs [] acc
  | f + 1, qm, maxDegQ, ks, revKs, ksFuel, (g4, items) :: gs, e :: es, acc =>
    if e.1 < g4 then
      walkPartFuel f qm maxDegQ ks revKs ksFuel ((g4, items) :: gs) es acc
    else if g4 < e.1 then
      if items.any (fun t => decide (monDeg6 t.1 ≤ maxDegQ)) then
        if hasPairSumFuel ksFuel ks revKs g4 then none
        else walkPartFuel f qm maxDegQ ks revKs ksFuel gs (e :: es) acc
      else walkPartFuel f qm maxDegQ ks revKs ksFuel gs (e :: es) acc
    else
      match applyGrpHit qm maxDegQ e.2.1 e.2.2 items acc with
      | none => none
      | some acc' => walkPartFuel f qm maxDegQ ks revKs ksFuel gs es acc'

def checkTreeMatchesPolyFuel : Nat → Nat → QBinTree Int → Nat → List MonKey6 → SparseIntPoly → Bool
  | 0, _, _, _, _, _ => false
  | _ + 1, _, _, _, [], _ => true
  | f + 1, maxDegQ, acc, idx, k :: rs, [] =>
    (if monDeg6 k ≤ maxDegQ then QBinTree.get 14 acc idx 0 == 0 else true) &&
    checkTreeMatchesPolyFuel f maxDegQ acc (idx + 1) rs []
  | f + 1, maxDegQ, acc, idx, k :: rs, (qk, qv) :: qs =>
    if qk < k then
      checkTreeMatchesPolyFuel f maxDegQ acc idx (k :: rs) qs
    else if k < qk then
      (if monDeg6 k ≤ maxDegQ then QBinTree.get 14 acc idx 0 == 0 else true) &&
      checkTreeMatchesPolyFuel f maxDegQ acc (idx + 1) rs ((qk, qv) :: qs)
    else
      (if monDeg6 k ≤ maxDegQ then QBinTree.get 14 acc idx 0 == qv else true) &&
      checkTreeMatchesPolyFuel f maxDegQ acc (idx + 1) rs qs

def checkS4QCoverageFast (maxDegQ : Nat) (reps : List MonKey6) (groups : List G4Group)
    (parts : List (Int × List (Nat × List G4MonEntry) × List G4CheckEntry))
    (qExpected : SparseIntPoly) : Bool :=
  decide (maxDegQ ≤ 20) &&
  isSortedNoDup qExpected &&
  parts.all (fun (_, bkts, chks) => isSortedAscNat (bkts.map Prod.fst) && isSortedAscNat (chks.map Prod.fst)) &&
  let res := parts.foldlM (fun acc (qm, bkts, chks) =>
    let ks := bkts.map Prod.fst
    let revKs := ks.reverse
    walkPartFuel (groups.length + chks.length + 1) qm maxDegQ ks revKs (ks.length + revKs.length) groups chks acc)
    (QBinTree.empty : QBinTree Int)
  match res with
  | none => false
  | some acc => checkTreeMatchesPolyFuel (reps.length + qExpected.length + 1) maxDegQ acc 0 reps qExpected

-- ===================== SOUNDNESS PROOFS =====================

private inductive QBinTree.wf {α : Type} : Nat → QBinTree α → Prop where
  | empty (d : Nat) : QBinTree.wf d .empty
  | leaf (v : α) : QBinTree.wf 0 (.leaf v)
  | node {d : Nat} {l r : QBinTree α} : QBinTree.wf d l → QBinTree.wf d r → QBinTree.wf (d + 1) (.node l r)

private theorem QBinTree.get_empty {α : Type} (d : Nat) (idx : Nat) (dft : α) :
    QBinTree.get d .empty idx dft = dft := by
  cases d <;> rfl

private theorem QBinTree.modify_wf {α : Type} (d : Nat) (t : QBinTree α) (idx : Nat) (dft : α) (f : α → α)
    (hwf : QBinTree.wf d t) : QBinTree.wf d (QBinTree.modify d t idx dft f) := by
  induction d generalizing t idx with
  | zero =>
    cases hwf with
    | empty => exact .leaf _
    | leaf v => exact .leaf _
  | succ d' ih =>
    cases hwf with
    | empty =>
      unfold QBinTree.modify
      split
      · exact .node (ih .empty (idx / 2) (.empty d')) (.empty d')
      · exact .node (.empty d') (ih .empty (idx / 2) (.empty d'))
    | node hl hr =>
      unfold QBinTree.modify
      split
      · exact .node (ih _ (idx / 2) hl) hr
      · exact .node hl (ih _ (idx / 2) hr)

private theorem QBinTree.get_modify {α : Type} (d : Nat) (t : QBinTree α) (j idx : Nat) (dft : α) (f : α → α)
    (hwf : QBinTree.wf d t) (hj : j < 2 ^ d) (hidx : idx < 2 ^ d) :
    QBinTree.get d (QBinTree.modify d t j dft f) idx dft =
      if j == idx then f (QBinTree.get d t idx dft) else QBinTree.get d t idx dft := by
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
      unfold QBinTree.modify
      by_cases hpj : j % 2 = 0
      · have hpjb : (j % 2 == 0) = true := beq_iff_eq.mpr hpj
        simp only [hpjb, ↓reduceIte, QBinTree.get]
        by_cases hpi : idx % 2 = 0
        · have hpib : (idx % 2 == 0) = true := beq_iff_eq.mpr hpi
          simp only [hpib, ↓reduceIte]
          rw [ih .empty (j / 2) (idx / 2) (.empty d') hj' hi', QBinTree.get_empty]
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
        simp only [hpjb, Bool.false_eq_true, ↓reduceIte, QBinTree.get]
        by_cases hpi : idx % 2 = 0
        · have hpib : (idx % 2 == 0) = true := beq_iff_eq.mpr hpi
          have hne : (j == idx) = false := beq_false_of_ne (by omega)
          simp only [hpib, hne, Bool.false_eq_true, ↓reduceIte]
        · have hpib : (idx % 2 == 0) = false := beq_false_of_ne hpi
          simp only [hpib, Bool.false_eq_true, ↓reduceIte]
          rw [ih .empty (j / 2) (idx / 2) (.empty d') hj' hi', QBinTree.get_empty]
          have hiff : (j / 2 == idx / 2) = (j == idx) := by
            by_cases h : j = idx
            · subst h; simp
            · have hne : j / 2 ≠ idx / 2 := by omega
              simp [beq_false_of_ne h, beq_false_of_ne hne]
          rw [hiff]
    | node hl hr =>
      unfold QBinTree.modify
      by_cases hpj : j % 2 = 0
      · have hpjb : (j % 2 == 0) = true := beq_iff_eq.mpr hpj
        simp only [hpjb, ↓reduceIte, QBinTree.get]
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
        simp only [hpjb, Bool.false_eq_true, ↓reduceIte, QBinTree.get]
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

private theorem isSortedAscNat_head_lt {a : Nat} {as : List Nat}
    (h : isSortedAscNat (a :: as) = true) :
    isSortedAscNat as = true ∧ ∀ x ∈ as, a < x := by
  induction as generalizing a with
  | nil => exact ⟨rfl, fun _ hm => by cases hm⟩
  | cons b bs ih =>
    unfold isSortedAscNat at h
    have hsp := Bool.and_eq_true _ _ |>.mp h
    have hlt : a < b := of_decide_eq_true hsp.1
    have ⟨_, hall⟩ := ih hsp.2
    refine ⟨hsp.2, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hm
    · exact hlt
    · exact Nat.lt_trans hlt (hall x hm)

private theorem isSortedDescNat_head_gt {a : Nat} {as : List Nat}
    (h : isSortedDescNat (a :: as) = true) :
    isSortedDescNat as = true ∧ ∀ x ∈ as, x < a := by
  induction as generalizing a with
  | nil => exact ⟨rfl, fun _ hm => by cases hm⟩
  | cons b bs ih =>
    unfold isSortedDescNat at h
    have hsp := Bool.and_eq_true _ _ |>.mp h
    have hlt : b < a := of_decide_eq_true hsp.1
    have ⟨_, hall⟩ := ih hsp.2
    refine ⟨hsp.2, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hm
    · exact hlt
    · exact Nat.lt_trans (hall x hm) hlt

private theorem isSortedDescNat_append_singleton {l : List Nat} {x : Nat}
    (hl : isSortedDescNat l = true) (hgt : ∀ y ∈ l, x < y) :
    isSortedDescNat (l ++ [x]) = true := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.cons_append, List.nil_append, isSortedDescNat, Bool.and_true, decide_eq_true_eq]
      exact hgt a (List.Mem.head [])
    | cons b bs =>
      have ⟨hbs, _⟩ := isSortedDescNat_head_gt hl
      unfold isSortedDescNat at hl
      have hsp := Bool.and_eq_true _ _ |>.mp hl
      simp only [List.cons_append, isSortedDescNat, Bool.and_eq_true]
      exact ⟨hsp.1, ih hbs (fun y hy => hgt y (List.Mem.tail _ hy))⟩

private theorem isSortedDescNat_reverse {l : List Nat} (h : isSortedAscNat l = true) :
    isSortedDescNat l.reverse = true := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ⟨has, hlt⟩ := isSortedAscNat_head_lt h
    rw [List.reverse_cons]
    exact isSortedDescNat_append_singleton (ih has) (fun y hy => hlt y (List.mem_reverse.mp hy))

private theorem hasPairSumFuel_false (f : Nat) (l1 l2 : List Nat) (target : Nat)
    (h1 : isSortedAscNat l1 = true) (h2 : isSortedDescNat l2 = true)
    (hf : l1.length + l2.length ≤ f)
    (hres : hasPairSumFuel f l1 l2 target = false) :
    ∀ x ∈ l1, ∀ y ∈ l2, x + y ≠ target := by
  induction f generalizing l1 l2 with
  | zero => simp [hasPairSumFuel] at hres
  | succ f' ih =>
    cases l1 with
    | nil => intro _ hx; cases hx
    | cons a as =>
      cases l2 with
      | nil => intro _ _ _ hy; cases hy
      | cons b bs =>
        have ⟨has, hlt_a⟩ := isSortedAscNat_head_lt h1
        have ⟨hbs, hgt_b⟩ := isSortedDescNat_head_gt h2
        unfold hasPairSumFuel at hres
        by_cases hlt : a + b < target
        · simp only [hlt, ↓reduceIte] at hres
          have hih := ih as (b :: bs) has h2 (by simp at hf ⊢; omega) hres
          intro x hx y hy
          rcases List.mem_cons.mp hx with rfl | hxa
          · rcases List.mem_cons.mp hy with rfl | hyb
            · omega
            · have := hgt_b y hyb; omega
          · exact hih x hxa y hy
        · simp only [hlt, ↓reduceIte] at hres
          by_cases hgt : target < a + b
          · simp only [hgt, ↓reduceIte] at hres
            have hih := ih (a :: as) bs h1 hbs (by simp at hf ⊢; omega) hres
            intro x hx y hy
            rcases List.mem_cons.mp hy with rfl | hyb
            · rcases List.mem_cons.mp hx with rfl | hxa
              · omega
              · have := hlt_a x hxa; omega
            · exact hih x hx y hyb
          · simp [hgt] at hres

private theorem g4PairsForTarget_nil_of_no_pair (bkts : List (Nat × List G4MonEntry)) (target : Nat)
    (hno : ∀ x ∈ bkts.map Prod.fst, ∀ y ∈ bkts.map Prod.fst, x + y ≠ target) :
    g4PairsForTarget bkts target = [] := by
  unfold g4PairsForTarget
  rw [List.flatMap_eq_nil_iff]
  intro ⟨k1, e1⟩ h1
  rw [List.filterMap_eq_nil_iff]
  intro ⟨k2, e2⟩ h2
  have hne : k1 + k2 ≠ target :=
    hno k1 (List.mem_map_of_mem (f := Prod.fst) h1) k2 (List.mem_map_of_mem (f := Prod.fst) h2)
  simp [beq_false_of_ne hne]

private theorem coeff_quadForm_of_chkEntry (s maxDegB : Nat) (F : ChunkedTriFactor)
    (bkts : List (Nat × List G4MonEntry)) (basis : Nat → SparseIntPoly)
    (hmatch : checkBucketsMatchBasis s bkts basis = true)
    (hbk_valid : checkG4BucketsValid s maxDegB bkts = true)
    (e : G4CheckEntry)
    (he_sound : ∀ t ∈ e.2.2, t.1 < 231 →
      t.2 = exactMultiPairLane (fun i j => sumFin F.dim (fun r => F.getEntry i r * F.getEntry j r))
        e.2.1 t.1 (g4PairsForTarget bkts e.1))
    (k : MonKey6) (hv : isValidMonKey6 k = true) (hd : monDeg6 k ≤ 20)
    (hg4 : g4KeyOfMon k = e.1)
    (hmask : (((e.2.1 >>> triIndex (monExp k 0 + monExp k 1) (monExp k 1)) &&& 1) == 1) = true)
    (ln' : Nat) (v : Int)
    (hfd : e.2.2.find? (fun p => p.1 == triIndex (monExp k 0 + monExp k 1) (monExp k 1)) = some (ln', v)) :
    (quadFormMvPoly s F basis).coeff (monToFinsupp k) = (v : ℝ) := by
  rcases mkG4MonKey_g4KeyOfMon k hv with ⟨hmk, hvg4⟩
  have hte : monExp k 0 + monExp k 1 ≤ 20 := by unfold monDeg6 at hd; omega
  have hln_lt : triIndex (monExp k 0 + monExp k 1) (monExp k 1) < 231 :=
    triIndex_lt_231 (monExp k 0) (monExp k 1) hte
  have hmem_t := List.mem_of_find?_eq_some hfd
  have hln_eq : ln' = triIndex (monExp k 0 + monExp k 1) (monExp k 1) :=
    beq_iff_eq.mp (by simpa using List.find?_some hfd)
  have hval := he_sound (ln', v) hmem_t (hln_eq ▸ hln_lt)
  rw [hln_eq] at hval
  have hc := coeff_quadFormMvPoly_eq_exactMultiPairLane s maxDegB F bkts basis hmatch hbk_valid
    (g4KeyOfMon k) (monExp k 0) (monExp k 1) e.2.1 hvg4 hte hmask
  rw [hmk, hg4, ← hval] at hc
  exact hc

private theorem coeff_quadForm_of_no_pair (s maxDegB : Nat) (F : ChunkedTriFactor)
    (bkts : List (Nat × List G4MonEntry)) (basis : Nat → SparseIntPoly)
    (hmatch : checkBucketsMatchBasis s bkts basis = true)
    (hbk_valid : checkG4BucketsValid s maxDegB bkts = true)
    (k : MonKey6) (hv : isValidMonKey6 k = true) (hd : monDeg6 k ≤ 20)
    (hnil : g4PairsForTarget bkts (g4KeyOfMon k) = []) :
    (quadFormMvPoly s F basis).coeff (monToFinsupp k) = 0 := by
  rcases mkG4MonKey_g4KeyOfMon k hv with ⟨hmk, hvg4⟩
  have hte : monExp k 0 + monExp k 1 ≤ 20 := by unfold monDeg6 at hd; omega
  have hmask1 : (((1 <<< triIndex (monExp k 0 + monExp k 1) (monExp k 1)) >>>
      triIndex (monExp k 0 + monExp k 1) (monExp k 1)) &&& 1) == 1 := by
    simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hc := coeff_quadFormMvPoly_eq_exactMultiPairLane s maxDegB F bkts basis hmatch hbk_valid
    (g4KeyOfMon k) (monExp k 0) (monExp k 1)
    (1 <<< triIndex (monExp k 0 + monExp k 1) (monExp k 1)) hvg4 hte hmask1
  rw [hmk, hnil] at hc
  simpa [exactMultiPairLane] using hc

private def flatIdxItems (groups : List G4Group) (idx : Nat) : List (Nat × MonKey6 × Nat) :=
  (groups.flatMap fun (g4, items) =>
    (items.filter fun t => t.2.2 == idx).map fun t => (g4, t.1, t.2.1)).reverse

private theorem bucketG4Groups_get (groups : List G4Group) (idx : Nat) (hidx : idx < 16384) :
    QBinTree.get 14 (bucketG4Groups groups) idx [] = flatIdxItems groups idx := by
  have hinner : ∀ (g4 : Nat) (items : List G4GrpItem) (t : QBinTree (List (Nat × MonKey6 × Nat))),
      QBinTree.wf 14 t →
      QBinTree.wf 14 (items.foldl (fun t2 (k, ln, j) =>
        if j < 16384 then QBinTree.modify 14 t2 j [] (fun xs => (g4, k, ln) :: xs) else t2) t) ∧
      QBinTree.get 14 (items.foldl (fun t2 (k, ln, j) =>
        if j < 16384 then QBinTree.modify 14 t2 j [] (fun xs => (g4, k, ln) :: xs) else t2) t) idx [] =
        ((items.filter fun t => t.2.2 == idx).map fun t => (g4, t.1, t.2.1)).reverse ++ QBinTree.get 14 t idx [] := by
    intro g4 items
    induction items with
    | nil => intro t hwf; exact ⟨hwf, by simp⟩
    | cons hd tl ih =>
      intro t hwf; rcases hd with ⟨k, ln, j⟩
      simp only [List.foldl_cons, List.filter_cons]
      by_cases hj : j < 16384
      · simp only [hj, ↓reduceIte]
        have hwf' := QBinTree.modify_wf 14 t j [] (fun xs => (g4, k, ln) :: xs) hwf
        have hstep := ih _ hwf'
        refine ⟨hstep.1, ?_⟩
        rw [hstep.2, QBinTree.get_modify 14 t j idx [] (fun xs => (g4, k, ln) :: xs) hwf hj hidx]
        by_cases heq : j = idx
        · subst heq; simp [List.reverse_cons]
        · have hbf : (j == idx) = false := beq_false_of_ne heq
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      · simp only [hj, ↓reduceIte]
        have hstep := ih t hwf
        refine ⟨hstep.1, ?_⟩
        rw [hstep.2]
        have hne : j ≠ idx := fun h => hj (by omega)
        have hbf : (j == idx) = false := beq_false_of_ne hne
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
  have houter : ∀ (gs : List G4Group) (t : QBinTree (List (Nat × MonKey6 × Nat))),
      QBinTree.wf 14 t →
      QBinTree.get 14 (gs.foldl (fun t1 (g4, items) =>
        items.foldl (fun t2 (k, ln, j) =>
          if j < 16384 then QBinTree.modify 14 t2 j [] (fun xs => (g4, k, ln) :: xs) else t2) t1) t) idx [] =
        flatIdxItems gs idx ++ QBinTree.get 14 t idx [] := by
    intro gs
    induction gs with
    | nil => intro t _; simp [flatIdxItems]
    | cons hd tl ih =>
      intro t hwf; rcases hd with ⟨g4, items⟩
      simp only [List.foldl_cons]
      have hin := hinner g4 items t hwf
      rw [ih _ hin.1, hin.2]
      simp [flatIdxItems, List.flatMap_cons, List.reverse_append, List.append_assoc]
  unfold bucketG4Groups
  have h0 := houter groups .empty (.empty 14)
  rw [QBinTree.get_empty, List.append_nil] at h0
  exact h0

private theorem checkG4GroupsExact_spec (reps : List MonKey6) (groups : List G4Group)
    (h : checkG4GroupsExact reps groups = true) :
    reps.length ≤ 16384 ∧
    isSortedAscNat reps = true ∧
    isSortedAscNat (groups.map Prod.fst) = true ∧
    ∀ (i : Nat) (hi : i < reps.length),
      flatIdxItems groups i = [(g4KeyOfMon reps[i], reps[i], triIndex (monExp reps[i] 0 + monExp reps[i] 1) (monExp reps[i] 1))] := by
  unfold checkG4GroupsExact at h
  have h1 := Bool.and_eq_true _ _ |>.mp h
  have h2 := Bool.and_eq_true _ _ |>.mp h1.1
  have h3 := Bool.and_eq_true _ _ |>.mp h2.1
  have hlen : reps.length ≤ 16384 := of_decide_eq_true h3.1
  refine ⟨hlen, h3.2, h2.2, ?_⟩
  have haux : ∀ (base : Nat) (l : List MonKey6),
      checkG4GroupsExact.loop (bucketG4Groups groups) base l = true →
      ∀ (j : Nat) (hj : j < l.length),
        QBinTree.get 14 (bucketG4Groups groups) (base + j) [] =
          [(g4KeyOfMon l[j], l[j], triIndex (monExp l[j] 0 + monExp l[j] 1) (monExp l[j] 1))] := by
    intro base l
    induction l generalizing base with
    | nil => intro _ j hj; simp at hj
    | cons k rest ih =>
      intro hl j hj
      unfold checkG4GroupsExact.loop at hl
      have hsp := Bool.and_eq_true _ _ |>.mp hl
      cases j with
      | zero => simpa using beq_iff_eq.mp hsp.1
      | succ m =>
        have hm : m < rest.length := by simp at hj; omega
        have hstep := ih (base + 1) hsp.2 m hm
        simpa [Nat.add_assoc, Nat.add_comm 1 m] using hstep
  intro i hi
  have hget := haux 0 reps h1.2 i hi
  simp only [Nat.zero_add] at hget
  rw [← bucketG4Groups_get groups i (Nat.lt_of_lt_of_le hi hlen)]
  exact hget

private theorem applyGrpHit_spec (s maxDegB maxDegQ : Nat) (F : ChunkedTriFactor)
    (bkts : List (Nat × List G4MonEntry)) (basis : Nat → SparseIntPoly)
    (hmatch : checkBucketsMatchBasis s bkts basis = true)
    (hbk_valid : checkG4BucketsValid s maxDegB bkts = true)
    (hmd : maxDegQ ≤ 20)
    (e : G4CheckEntry)
    (he_sound : ∀ t ∈ e.2.2, t.1 < 231 →
      t.2 = exactMultiPairLane (fun i j => sumFin F.dim (fun r => F.getEntry i r * F.getEntry j r))
        e.2.1 t.1 (g4PairsForTarget bkts e.1))
    (qm : Int) (items : List G4GrpItem) (acc acc' : QBinTree Int)
    (hwf : QBinTree.wf 14 acc)
    (hrun : applyGrpHit qm maxDegQ e.2.1 e.2.2 items acc = some acc') :
    QBinTree.wf 14 acc' ∧
    (∀ (i : Nat), i < 16384 → (items.filter fun t => t.2.2 == i) = [] →
      QBinTree.get 14 acc' i 0 = QBinTree.get 14 acc i 0) ∧
    (∀ (i : Nat) (k : MonKey6), i < 16384 → isValidMonKey6 k = true → monDeg6 k ≤ maxDegQ →
      g4KeyOfMon k = e.1 →
      (items.filter fun t => t.2.2 == i) = [(k, triIndex (monExp k 0 + monExp k 1) (monExp k 1), i)] →
      ((QBinTree.get 14 acc' i 0 : Int) : ℝ) =
        ((QBinTree.get 14 acc i 0 : Int) : ℝ) + (qm : ℝ) * (quadFormMvPoly s F basis).coeff (monToFinsupp k)) := by
  unfold applyGrpHit at hrun
  induction items generalizing acc with
  | nil =>
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hrun
    subst hrun
    refine ⟨hwf, fun _ _ _ => rfl, fun _ _ _ _ _ _ hf => by simp at hf⟩
  | cons hd tl ih =>
    rcases hd with ⟨k0, ln0, j0⟩
    simp only [List.foldlM_cons] at hrun
    cases hstep : (if monDeg6 k0 ≤ maxDegQ then
        if ((e.2.1 >>> ln0) &&& 1) == 1 then
          match e.2.2.find? (fun p => p.1 == ln0) with
          | some (_, v) =>
            if j0 < 16384 then some (QBinTree.modify 14 acc j0 0 (· + qm * v)) else none
          | none => none
        else none
      else some acc) with
    | none => rw [hstep] at hrun; simp at hrun
    | some acc1 =>
      rw [hstep] at hrun
      simp only [bind, Option.bind] at hrun
      by_cases hdk0 : monDeg6 k0 ≤ maxDegQ
      · simp only [hdk0, ↓reduceIte] at hstep
        by_cases hm0 : (((e.2.1 >>> ln0) &&& 1) == 1) = true
        · simp only [hm0, ↓reduceIte] at hstep
          cases hfd0 : e.2.2.find? (fun p => p.1 == ln0) with
          | none => rw [hfd0] at hstep; simp at hstep
          | some pt =>
            rcases pt with ⟨ln', v⟩
            rw [hfd0] at hstep
            by_cases hj0 : j0 < 16384
            · simp only [hj0, ↓reduceIte, Option.some.injEq] at hstep
              subst hstep
              have hwf1 := QBinTree.modify_wf 14 acc j0 0 (· + qm * v) hwf
              have hrec := ih _ hwf1 hrun
              refine ⟨hrec.1, ?_, ?_⟩
              · intro i hi hfilt
                simp only [List.filter_cons] at hfilt
                by_cases heq : j0 = i
                · subst heq; simp at hfilt
                · have hbf : (j0 == i) = false := beq_false_of_ne heq
                  simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hfilt
                  rw [hrec.2.1 i hi hfilt, QBinTree.get_modify 14 acc j0 i 0 (· + qm * v) hwf hj0 hi]
                  simp [hbf]
              · intro i k hi hvk hdk hg4 hfilt
                simp only [List.filter_cons] at hfilt
                by_cases heq : j0 = i
                · subst heq
                  simp only [beq_self_eq_true, ↓reduceIte, List.cons.injEq, Prod.mk.injEq] at hfilt
                  rcases hfilt with ⟨⟨rfl, rfl, _⟩, htl_nil⟩
                  rw [hrec.2.1 j0 hi htl_nil, QBinTree.get_modify 14 acc j0 j0 0 (· + qm * v) hwf hj0 hi]
                  simp only [beq_self_eq_true, ↓reduceIte]
                  have hcf := coeff_quadForm_of_chkEntry s maxDegB F bkts basis hmatch hbk_valid e he_sound k0 hvk (by omega) hg4 hm0 ln' v hfd0
                  rw [hcf]; push_cast; ring
                · have hbf : (j0 == i) = false := beq_false_of_ne heq
                  simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hfilt
                  rw [hrec.2.2 i k hi hvk hdk hg4 hfilt, QBinTree.get_modify 14 acc j0 i 0 (· + qm * v) hwf hj0 hi]
                  simp [hbf]
            · simp only [hj0, ↓reduceIte] at hstep; cases hstep
        · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
      · simp only [hdk0, ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        have hrec := ih acc hwf hrun
        refine ⟨hrec.1, ?_, ?_⟩
        · intro i hi hfilt
          simp only [List.filter_cons] at hfilt
          by_cases heq : j0 = i
          · subst heq; simp at hfilt
          · have hbf : (j0 == i) = false := beq_false_of_ne heq
            simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hfilt
            exact hrec.2.1 i hi hfilt
        · intro i k hi hvk hdk hg4 hfilt
          simp only [List.filter_cons] at hfilt
          by_cases heq : j0 = i
          · subst heq
            simp only [beq_self_eq_true, ↓reduceIte, List.cons.injEq, Prod.mk.injEq] at hfilt
            rcases hfilt with ⟨⟨rfl, _, _⟩, _⟩
            exact absurd hdk hdk0
          · have hbf : (j0 == i) = false := beq_false_of_ne heq
            simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hfilt
            exact hrec.2.2 i k hi hvk hdk hg4 hfilt

private theorem flatIdxItems_cons_split (g4 : Nat) (items : List G4GrpItem) (gs : List G4Group) (i : Nat) :
    flatIdxItems ((g4, items) :: gs) i =
      flatIdxItems gs i ++ ((items.filter fun t => t.2.2 == i).map fun t => (g4, t.1, t.2.1)).reverse := by
  simp [flatIdxItems, List.flatMap_cons, List.reverse_append]

private theorem walkPartFuel_spec (s maxDegB maxDegQ : Nat) (F : ChunkedTriFactor)
    (bkts : List (Nat × List G4MonEntry)) (basis : Nat → SparseIntPoly)
    (hmatch : checkBucketsMatchBasis s bkts basis = true)
    (hbk_valid : checkG4BucketsValid s maxDegB bkts = true)
    (hbk_sort : isSortedAscNat (bkts.map Prod.fst) = true)
    (hmd : maxDegQ ≤ 20)
    (qm : Int)
    (f : Nat) (groups : List G4Group) (chks : List G4CheckEntry) (acc acc' : QBinTree Int)
    (hwf : QBinTree.wf 14 acc)
    (hchks_sound : ∀ e ∈ chks, ∀ t ∈ e.2.2, t.1 < 231 →
      t.2 = exactMultiPairLane (fun i j => sumFin F.dim (fun r => F.getEntry i r * F.getEntry j r))
        e.2.1 t.1 (g4PairsForTarget bkts e.1))
    (hrun : walkPartFuel f qm maxDegQ (bkts.map Prod.fst) (bkts.map Prod.fst).reverse
      ((bkts.map Prod.fst).length + (bkts.map Prod.fst).reverse.length) groups chks acc = some acc') :
    QBinTree.wf 14 acc' ∧
    (∀ (i : Nat), i < 16384 → flatIdxItems groups i = [] →
      QBinTree.get 14 acc' i 0 = QBinTree.get 14 acc i 0) ∧
    (∀ (i : Nat) (k : MonKey6), i < 16384 → isValidMonKey6 k = true → monDeg6 k ≤ maxDegQ →
      flatIdxItems groups i = [(g4KeyOfMon k, k, triIndex (monExp k 0 + monExp k 1) (monExp k 1))] →
      ((QBinTree.get 14 acc' i 0 : Int) : ℝ) =
        ((QBinTree.get 14 acc i 0 : Int) : ℝ) + (qm : ℝ) * (quadFormMvPoly s F basis).coeff (monToFinsupp k)) := by
  have hrev_sort : isSortedDescNat (bkts.map Prod.fst).reverse = true := isSortedDescNat_reverse hbk_sort
  induction f generalizing groups chks acc with
  | zero => simp [walkPartFuel] at hrun
  | succ f' ih =>
    cases groups with
    | nil =>
      simp only [walkPartFuel, Option.some.injEq] at hrun; subst hrun
      exact ⟨hwf, fun _ _ _ => rfl, fun _ _ _ _ _ hf => by simp [flatIdxItems] at hf⟩
    | cons grp gs =>
      rcases grp with ⟨g4, items⟩
      cases chks with
      | nil =>
        unfold walkPartFuel at hrun
        by_cases hany : items.any (fun t => decide (monDeg6 t.1 ≤ maxDegQ)) = true
        · simp only [hany, ↓reduceIte] at hrun
          cases hps : hasPairSumFuel ((bkts.map Prod.fst).length + (bkts.map Prod.fst).reverse.length)
              (bkts.map Prod.fst) (bkts.map Prod.fst).reverse g4 with
          | true => rw [hps] at hrun; simp at hrun
          | false =>
            rw [hps] at hrun; simp only [Bool.false_eq_true, ↓reduceIte] at hrun
            have hrec := ih gs [] acc hwf (fun _ hm => by cases hm) hrun
            have hno_pair : g4PairsForTarget bkts g4 = [] := by
              have hno := hasPairSumFuel_false _ _ _ g4 hbk_sort hrev_sort (le_refl _) hps
              exact g4PairsForTarget_nil_of_no_pair bkts g4 (fun x hx y hy => hno x hx y (List.mem_reverse.mpr hy))
            refine ⟨hrec.1, ?_, ?_⟩
            · intro i hi hflat
              rw [flatIdxItems_cons_split] at hflat
              exact hrec.2.1 i hi (List.append_eq_nil_iff.mp hflat).1
            · intro i k hi hvk hdk hflat
              rw [flatIdxItems_cons_split] at hflat
              cases hgs : flatIdxItems gs i with
              | nil =>
                rw [hgs, List.nil_append] at hflat
                have hlen1 : (items.filter fun t => t.2.2 == i).length = 1 := by
                  have := congrArg List.length hflat; simp at this; exact this
                cases hfi : items.filter (fun t => t.2.2 == i) with
                | nil => rw [hfi] at hlen1; simp at hlen1
                | cons it rest =>
                  rw [hfi] at hlen1 hflat
                  cases rest with
                  | cons _ _ => simp at hlen1
                  | nil =>
                    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons.injEq, Prod.mk.injEq] at hflat
                    rcases hflat with ⟨⟨hg4k, hit1, _⟩, _⟩
                    rw [hg4k] at hno_pair
                    have hcf0 := coeff_quadForm_of_no_pair s maxDegB F bkts basis hmatch hbk_valid k hvk (by omega) hno_pair
                    rw [hrec.2.1 i hi hgs, hcf0]; ring
              | cons hd_g tl_g =>
                rw [hgs] at hflat
                have hnil_it : ((items.filter fun t => t.2.2 == i).map fun t => (g4, t.1, t.2.1)).reverse = [] := by
                  have hlen := congrArg List.length hflat
                  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
                  exact List.eq_nil_of_length_eq_zero (by omega)
                rw [hnil_it, List.append_nil] at hflat
                rw [← hgs] at hflat
                exact hrec.2.2 i k hi hvk hdk hflat
        · simp only [hany, Bool.false_eq_true, ↓reduceIte] at hrun
          have hrec := ih gs [] acc hwf (fun _ hm => by cases hm) hrun
          refine ⟨hrec.1, ?_, ?_⟩
          · intro i hi hflat
            rw [flatIdxItems_cons_split] at hflat
            exact hrec.2.1 i hi (List.append_eq_nil_iff.mp hflat).1
          · intro i k hi hvk hdk hflat
            rw [flatIdxItems_cons_split] at hflat
            cases hgs : flatIdxItems gs i with
            | nil =>
              rw [hgs, List.nil_append] at hflat
              cases hfi : items.filter (fun t => t.2.2 == i) with
              | nil => rw [hfi] at hflat; simp at hflat
              | cons it rest =>
                rw [hfi] at hflat
                cases rest with
                | cons _ _ =>
                  have := congrArg List.length hflat; simp at this
                | nil =>
                  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons.injEq, Prod.mk.injEq] at hflat
                  rcases hflat with ⟨⟨_, hit1, _⟩, _⟩
                  have hmem_it : it ∈ items := (List.mem_filter.mp (hfi ▸ List.Mem.head [])).1
                  have : items.any (fun t => decide (monDeg6 t.1 ≤ maxDegQ)) = true :=
                    List.any_eq_true.mpr ⟨it, hmem_it, decide_eq_true (hit1 ▸ hdk)⟩
                  exact absurd this hany
            | cons hd_g tl_g =>
              rw [hgs] at hflat
              have hnil_it : ((items.filter fun t => t.2.2 == i).map fun t => (g4, t.1, t.2.1)).reverse = [] := by
                have hlen := congrArg List.length hflat
                simp only [List.length_append, List.length_cons, List.length_nil] at hlen
                exact List.eq_nil_of_length_eq_zero (by omega)
              rw [hnil_it, List.append_nil] at hflat
              rw [← hgs] at hflat
              exact hrec.2.2 i k hi hvk hdk hflat
      | cons e es =>
        have he_sound := hchks_sound e (List.Mem.head es)
        have hes_sound : ∀ e' ∈ es, ∀ t ∈ e'.2.2, t.1 < 231 →
            t.2 = exactMultiPairLane (fun i j => sumFin F.dim (fun r => F.getEntry i r * F.getEntry j r))
              e'.2.1 t.1 (g4PairsForTarget bkts e'.1) :=
          fun e' he' => hchks_sound e' (List.Mem.tail _ he')
        unfold walkPartFuel at hrun
        by_cases hlt1 : e.1 < g4
        · simp only [hlt1, ↓reduceIte] at hrun
          exact ih ((g4, items) :: gs) es acc hwf hes_sound hrun
        · simp only [hlt1, ↓reduceIte] at hrun
          by_cases hlt2 : g4 < e.1
          · simp only [hlt2, ↓reduceIte] at hrun
            by_cases hany : items.any (fun t => decide (monDeg6 t.1 ≤ maxDegQ)) = true
            · simp only [hany, ↓reduceIte] at hrun
              cases hps : hasPairSumFuel ((bkts.map Prod.fst).length + (bkts.map Prod.fst).reverse.length)
                  (bkts.map Prod.fst) (bkts.map Prod.fst).reverse g4 with
              | true => rw [hps] at hrun; simp at hrun
              | false =>
                rw [hps] at hrun; simp only [Bool.false_eq_true, ↓reduceIte] at hrun
                have hrec := ih gs (e :: es) acc hwf hchks_sound hrun
                have hno_pair : g4PairsForTarget bkts g4 = [] := by
                  have hno := hasPairSumFuel_false _ _ _ g4 hbk_sort hrev_sort (le_refl _) hps
                  exact g4PairsForTarget_nil_of_no_pair bkts g4 (fun x hx y hy => hno x hx y (List.mem_reverse.mpr hy))
                refine ⟨hrec.1, ?_, ?_⟩
                · intro i hi hflat
                  rw [flatIdxItems_cons_split] at hflat
                  exact hrec.2.1 i hi (List.append_eq_nil_iff.mp hflat).1
                · intro i k hi hvk hdk hflat
                  rw [flatIdxItems_cons_split] at hflat
                  cases hgs : flatIdxItems gs i with
                  | nil =>
                    rw [hgs, List.nil_append] at hflat
                    cases hfi : items.filter (fun t => t.2.2 == i) with
                    | nil => rw [hfi] at hflat; simp at hflat
                    | cons it rest =>
                      rw [hfi] at hflat
                      cases rest with
                      | cons _ _ => have := congrArg List.length hflat; simp at this
                      | nil =>
                        simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons.injEq, Prod.mk.injEq] at hflat
                        rcases hflat with ⟨⟨hg4k, hit1, _⟩, _⟩
                        rw [hg4k] at hno_pair
                        have hcf0 := coeff_quadForm_of_no_pair s maxDegB F bkts basis hmatch hbk_valid k hvk (by omega) hno_pair
                        rw [hrec.2.1 i hi hgs, hcf0]; ring
                  | cons hd_g tl_g =>
                    rw [hgs] at hflat
                    have hnil_it : ((items.filter fun t => t.2.2 == i).map fun t => (g4, t.1, t.2.1)).reverse = [] := by
                      have hlen := congrArg List.length hflat
                      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
                      exact List.eq_nil_of_length_eq_zero (by omega)
                    rw [hnil_it, List.append_nil] at hflat
                    rw [← hgs] at hflat
                    exact hrec.2.2 i k hi hvk hdk hflat
            · simp only [hany, Bool.false_eq_true, ↓reduceIte] at hrun
              have hrec := ih gs (e :: es) acc hwf hchks_sound hrun
              refine ⟨hrec.1, ?_, ?_⟩
              · intro i hi hflat
                rw [flatIdxItems_cons_split] at hflat
                exact hrec.2.1 i hi (List.append_eq_nil_iff.mp hflat).1
              · intro i k hi hvk hdk hflat
                rw [flatIdxItems_cons_split] at hflat
                cases hgs : flatIdxItems gs i with
                | nil =>
                  rw [hgs, List.nil_append] at hflat
                  cases hfi : items.filter (fun t => t.2.2 == i) with
                  | nil => rw [hfi] at hflat; simp at hflat
                  | cons it rest =>
                    rw [hfi] at hflat
                    cases rest with
                    | cons _ _ => have := congrArg List.length hflat; simp at this
                    | nil =>
                      simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons.injEq, Prod.mk.injEq] at hflat
                      rcases hflat with ⟨⟨_, hit1, _⟩, _⟩
                      have hmem_it : it ∈ items := (List.mem_filter.mp (hfi ▸ List.Mem.head [])).1
                      have : items.any (fun t => decide (monDeg6 t.1 ≤ maxDegQ)) = true :=
                        List.any_eq_true.mpr ⟨it, hmem_it, decide_eq_true (hit1 ▸ hdk)⟩
                      exact absurd this hany
                | cons hd_g tl_g =>
                  rw [hgs] at hflat
                  have hnil_it : ((items.filter fun t => t.2.2 == i).map fun t => (g4, t.1, t.2.1)).reverse = [] := by
                    have hlen := congrArg List.length hflat
                    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
                    exact List.eq_nil_of_length_eq_zero (by omega)
                  rw [hnil_it, List.append_nil] at hflat
                  rw [← hgs] at hflat
                  exact hrec.2.2 i k hi hvk hdk hflat
          · simp only [hlt2, ↓reduceIte] at hrun
            have hg4_eq : g4 = e.1 := Nat.le_antisymm (Nat.not_lt.mp hlt1) (Nat.not_lt.mp hlt2)
            cases happ : applyGrpHit qm maxDegQ e.2.1 e.2.2 items acc with
            | none => rw [happ] at hrun; simp at hrun
            | some acc1 =>
              rw [happ] at hrun
              have hhit := applyGrpHit_spec s maxDegB maxDegQ F bkts basis hmatch hbk_valid hmd e he_sound qm items acc acc1 hwf happ
              have hrec := ih gs es acc1 hhit.1 hes_sound hrun
              refine ⟨hrec.1, ?_, ?_⟩
              · intro i hi hflat
                rw [flatIdxItems_cons_split] at hflat
                have hsp := List.append_eq_nil_iff.mp hflat
                have hfi_nil : items.filter (fun t => t.2.2 == i) = [] := by
                  have hrev := List.reverse_eq_nil_iff.mp hsp.2
                  exact List.map_eq_nil_iff.mp hrev
                rw [hrec.2.1 i hi hsp.1, hhit.2.1 i hi hfi_nil]
              · intro i k hi hvk hdk hflat
                rw [flatIdxItems_cons_split] at hflat
                cases hgs : flatIdxItems gs i with
                | nil =>
                  rw [hgs, List.nil_append] at hflat
                  cases hfi : items.filter (fun t => t.2.2 == i) with
                  | nil => rw [hfi] at hflat; simp at hflat
                  | cons it rest =>
                    rw [hfi] at hflat
                    cases rest with
                    | cons _ _ => have := congrArg List.length hflat; simp at this
                    | nil =>
                      rcases it with ⟨k1, ln1, j1⟩
                      have hmem_f : (k1, ln1, j1) ∈ items.filter (fun t => t.2.2 == i) := hfi ▸ List.Mem.head []
                      have hj1 : j1 = i := beq_iff_eq.mp (List.mem_filter.mp hmem_f).2
                      subst hj1
                      simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons.injEq, Prod.mk.injEq] at hflat
                      rcases hflat with ⟨⟨hg4k, rfl, rfl⟩, _⟩
                      have hke : g4KeyOfMon k1 = e.1 := hg4k.symm.trans hg4_eq
                      rw [hrec.2.1 j1 hi hgs]
                      exact hhit.2.2 j1 k1 hi hvk hdk hke hfi
                | cons hd_g tl_g =>
                  rw [hgs] at hflat
                  have hnil_it : ((items.filter fun t => t.2.2 == i).map fun t => (g4, t.1, t.2.1)).reverse = [] := by
                    have hlen := congrArg List.length hflat
                    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
                    exact List.eq_nil_of_length_eq_zero (by omega)
                  have hfi_nil : items.filter (fun t => t.2.2 == i) = [] :=
                    List.map_eq_nil_iff.mp (List.reverse_eq_nil_iff.mp hnil_it)
                  rw [hnil_it, List.append_nil] at hflat
                  rw [← hgs] at hflat
                  rw [hrec.2.2 i k hi hvk hdk hflat, hhit.2.1 i hi hfi_nil]

private theorem polyCoeff_zero_of_lt {q : SparseIntPoly} {k : MonKey6}
    (hlt : ∀ t ∈ q, k < t.1) : polyCoeff q k = 0 := by
  induction q with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨qk, qv⟩
    have h1 : k < qk := hlt (qk, qv) (List.Mem.head tl)
    have hne : (qk == k) = false := beq_false_of_ne (Nat.ne_of_gt h1)
    rw [polyCoeff_cons]; simp only [hne, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
    exact ih (fun t ht => hlt t (List.Mem.tail _ ht))

private theorem isSortedNoDup_head_lt' {k : MonKey6} {v : Int} {qs : SparseIntPoly}
    (hs : isSortedNoDup ((k, v) :: qs) = true) :
    isSortedNoDup qs = true ∧ ∀ t ∈ qs, k < t.1 := by
  induction qs generalizing k v with
  | nil => exact ⟨rfl, fun _ hm => by cases hm⟩
  | cons hd tl ih =>
    rcases hd with ⟨k2, v2⟩
    unfold isSortedNoDup at hs
    have hsp := Bool.and_eq_true _ _ |>.mp hs
    have hlt : k < k2 := of_decide_eq_true hsp.1
    have ⟨_, hall⟩ := @ih k2 v2 hsp.2
    refine ⟨hsp.2, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | hm
    · exact hlt
    · exact Nat.lt_trans hlt (hall t hm)

private theorem checkTreeMatchesPolyFuel_spec (f maxDegQ : Nat) (acc : QBinTree Int)
    (base : Nat) (reps : List MonKey6) (q : SparseIntPoly)
    (hr : isSortedAscNat reps = true) (hq : isSortedNoDup q = true)
    (hchk : checkTreeMatchesPolyFuel f maxDegQ acc base reps q = true) :
    ∀ (j : Nat) (hj : j < reps.length), monDeg6 reps[j] ≤ maxDegQ →
      QBinTree.get 14 acc (base + j) 0 = polyCoeff q reps[j] := by
  induction f generalizing base reps q with
  | zero => simp [checkTreeMatchesPolyFuel] at hchk
  | succ f' ih =>
    cases reps with
    | nil => intro j hj; simp at hj
    | cons k rs =>
      have ⟨hrs, hlt_rs⟩ := isSortedAscNat_head_lt hr
      cases q with
      | nil =>
        unfold checkTreeMatchesPolyFuel at hchk
        have hsp := Bool.and_eq_true _ _ |>.mp hchk
        intro j hj hdj
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero, Nat.add_zero] at hdj ⊢
          simp only [hdj, ↓reduceIte, beq_iff_eq] at hsp
          exact hsp.1
        | succ m =>
          have hm : m < rs.length := by simp at hj; omega
          have hstep := ih (base + 1) rs [] hrs rfl hsp.2 m hm hdj
          simpa [Nat.add_assoc, Nat.add_comm 1 m] using hstep
      | cons hd qs =>
        rcases hd with ⟨qk, qv⟩
        have ⟨hqs, hlt_qs⟩ := isSortedNoDup_head_lt' hq
        unfold checkTreeMatchesPolyFuel at hchk
        by_cases h1 : qk < k
        · simp only [h1, ↓reduceIte] at hchk
          intro j hj hdj
          have hstep := ih base (k :: rs) qs hr hqs hchk j hj hdj
          have hltj : qk < (k :: rs)[j] := by
            cases j with
            | zero => exact h1
            | succ m => exact Nat.lt_trans h1 (hlt_rs (rs[m]'(by simp at hj; omega)) (List.getElem_mem _))
          have hne : (qk == (k :: rs)[j]) = false := beq_false_of_ne (Nat.ne_of_lt hltj)
          rw [polyCoeff_cons]; simp only [hne, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
          exact hstep
        · simp only [h1, ↓reduceIte] at hchk
          by_cases h2 : k < qk
          · simp only [h2, ↓reduceIte] at hchk
            have hsp := Bool.and_eq_true _ _ |>.mp hchk
            intro j hj hdj
            cases j with
            | zero =>
              simp only [List.getElem_cons_zero, Nat.add_zero] at hdj ⊢
              simp only [hdj, ↓reduceIte, beq_iff_eq] at hsp
              have hz : polyCoeff ((qk, qv) :: qs) k = 0 := polyCoeff_zero_of_lt fun t ht => by
                rcases List.mem_cons.mp ht with rfl | hm
                · exact h2
                · exact Nat.lt_trans h2 (hlt_qs t hm)
              rw [hz]; exact hsp.1
            | succ m =>
              have hm : m < rs.length := by simp at hj; omega
              have hstep := ih (base + 1) rs ((qk, qv) :: qs) hrs hq hsp.2 m hm hdj
              simpa [Nat.add_assoc, Nat.add_comm 1 m] using hstep
          · simp only [h2, ↓reduceIte] at hchk
            have heq : k = qk := Nat.le_antisymm (Nat.not_lt.mp h1) (Nat.not_lt.mp h2)
            subst heq
            have hsp := Bool.and_eq_true _ _ |>.mp hchk
            intro j hj hdj
            cases j with
            | zero =>
              simp only [List.getElem_cons_zero, Nat.add_zero] at hdj ⊢
              simp only [hdj, ↓reduceIte, beq_iff_eq] at hsp
              rw [polyCoeff_cons]; simp only [beq_self_eq_true, ↓reduceIte, polyCoeff_zero_of_lt hlt_qs, Int.add_zero]
              exact hsp.1
            | succ m =>
              have hm : m < rs.length := by simp at hj; omega
              have hstep := ih (base + 1) rs qs hrs hqs hsp.2 m hm hdj
              have hltm : k < rs[m] := hlt_rs rs[m] (List.getElem_mem _)
              have hne : (k == rs[m]) = false := beq_false_of_ne (Nat.ne_of_lt hltm)
              simp only [List.getElem_cons_succ]
              rw [polyCoeff_cons]; simp only [hne, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
              simpa [Nat.add_assoc, Nat.add_comm 1 m] using hstep

theorem checkS4QCoverageFast_sound (s maxDegB maxDegQ : Nat) (F : ChunkedTriFactor)
    (reps : List MonKey6) (groups : List G4Group)
    (hreps_cov : ∀ k : MonKey6, isValidMonKey6 k = true → monDeg6 k ≤ 20 → k = s4CanonRep k → k ∈ reps)
    (hgrp : checkG4GroupsExact reps groups = true)
    (parts : List S4PartSpec)
    (hparts : ∀ p ∈ parts,
      checkBucketsMatchBasis s p.2.2.1 p.2.1 = true ∧
      checkG4BucketsValid s maxDegB p.2.2.1 = true ∧
      (∀ e ∈ p.2.2.2, ∀ t ∈ e.2.2, t.1 < 231 →
        t.2 = exactMultiPairLane (fun i j => sumFin F.dim (fun r => F.getEntry i r * F.getEntry j r))
          e.2.1 t.1 (g4PairsForTarget p.2.2.1 e.1)))
    (qExpected : SparseIntPoly)
    (hchk : checkS4QCoverageFast maxDegQ reps groups (parts.map fun p => (p.1, p.2.2.1, p.2.2.2)) qExpected = true) :
    ∀ k : MonKey6, isValidMonKey6 k = true → monDeg6 k ≤ maxDegQ → k = s4CanonRep k →
      (parts.map fun (p : S4PartSpec) => MvPolynomial.C (p.1 : ℝ) * quadFormMvPoly s F p.2.1).sum.coeff (monToFinsupp k) =
        (polyCoeff qExpected k : ℝ) := by
  have ⟨hlen, hr_sort, _, hflat_spec⟩ := checkG4GroupsExact_spec reps groups hgrp
  unfold checkS4QCoverageFast at hchk
  have h1 := Bool.and_eq_true _ _ |>.mp hchk
  have h2 := Bool.and_eq_true _ _ |>.mp h1.1
  have h3 := Bool.and_eq_true _ _ |>.mp h2.1
  have hmd : maxDegQ ≤ 20 := of_decide_eq_true h3.1
  have hq_sort : isSortedNoDup qExpected = true := h3.2
  have hps_sort : ∀ p ∈ parts, isSortedAscNat (p.2.2.1.map Prod.fst) = true := by
    have hall := List.all_eq_true.mp h2.2
    intro p hp
    have hpm := hall (p.1, p.2.2.1, p.2.2.2) (List.mem_map_of_mem hp)
    exact (Bool.and_eq_true _ _ |>.mp hpm).1
  cases hres : (parts.map fun p => (p.1, p.2.2.1, p.2.2.2)).foldlM (fun acc (qm, bkts, chks) =>
      let ks := bkts.map Prod.fst
      let revKs := ks.reverse
      walkPartFuel (groups.length + chks.length + 1) qm maxDegQ ks revKs (ks.length + revKs.length) groups chks acc)
      (QBinTree.empty : QBinTree Int) with
  | none =>
    have hm := h1.2; dsimp only at hm; rw [hres] at hm; simp at hm
  | some acc =>
    have hmatch_tree : checkTreeMatchesPolyFuel (reps.length + qExpected.length + 1) maxDegQ acc 0 reps qExpected = true := by
      have hm := h1.2; dsimp only at hm; rw [hres] at hm; exact hm
    intro k hvk hdk hrep
    have hk_mem := hreps_cov k hvk (by omega) hrep
    rcases List.getElem_of_mem hk_mem with ⟨i, hi, rfl⟩
    have hi16 : i < 16384 := Nat.lt_of_lt_of_le hi hlen
    have hflat_i := hflat_spec i hi
    have hfold : ∀ (ps : List S4PartSpec) (a0 a1 : QBinTree Int),
        QBinTree.wf 14 a0 →
        (∀ p ∈ ps, isSortedAscNat (p.2.2.1.map Prod.fst) = true) →
        (∀ p ∈ ps,
          checkBucketsMatchBasis s p.2.2.1 p.2.1 = true ∧
          checkG4BucketsValid s maxDegB p.2.2.1 = true ∧
          (∀ e ∈ p.2.2.2, ∀ t ∈ e.2.2, t.1 < 231 →
            t.2 = exactMultiPairLane (fun i j => sumFin F.dim (fun r => F.getEntry i r * F.getEntry j r))
              e.2.1 t.1 (g4PairsForTarget p.2.2.1 e.1))) →
        (ps.map fun p => (p.1, p.2.2.1, p.2.2.2)).foldlM (fun acc (qm, bkts, chks) =>
          let ks := bkts.map Prod.fst
          let revKs := ks.reverse
          walkPartFuel (groups.length + chks.length + 1) qm maxDegQ ks revKs (ks.length + revKs.length) groups chks acc)
          a0 = some a1 →
        ((QBinTree.get 14 a1 i 0 : Int) : ℝ) = ((QBinTree.get 14 a0 i 0 : Int) : ℝ) +
          (ps.map fun (p : S4PartSpec) => MvPolynomial.C (p.1 : ℝ) * quadFormMvPoly s F p.2.1).sum.coeff (monToFinsupp reps[i]) := by
      intro ps
      induction ps with
      | nil =>
        intro a0 a1 _ _ _ hf
        simp only [List.map_nil, List.foldlM_nil, Option.pure_def, Option.some.injEq] at hf
        subst hf; simp
      | cons p tl ih =>
        intro a0 a1 hwf0 hps_s hps_ok hf
        have hp_s := hps_s p (List.Mem.head tl)
        have htl_s : ∀ q ∈ tl, isSortedAscNat (q.2.2.1.map Prod.fst) = true := fun q hq => hps_s q (List.Mem.tail _ hq)
        have hp_ok := hps_ok p (List.Mem.head tl)
        have htl_ok := fun q hq => hps_ok q (List.Mem.tail _ hq)
        simp only [List.map_cons, List.foldlM_cons] at hf
        cases hw1 : walkPartFuel (groups.length + p.2.2.2.length + 1) p.1 maxDegQ
            (p.2.2.1.map Prod.fst) (p.2.2.1.map Prod.fst).reverse
            ((p.2.2.1.map Prod.fst).length + (p.2.2.1.map Prod.fst).reverse.length)
            groups p.2.2.2 a0 with
        | none => rw [hw1] at hf; simp at hf
        | some a_mid =>
          rw [hw1] at hf; simp only [bind, Option.bind] at hf
          have hw_spec := walkPartFuel_spec s maxDegB maxDegQ F p.2.2.1 p.2.1 hp_ok.1 hp_ok.2.1 hp_s hmd p.1
            _ groups p.2.2.2 a0 a_mid hwf0 hp_ok.2.2 hw1
          have hrec := ih a_mid a1 hw_spec.1 htl_s htl_ok hf
          have hstep := hw_spec.2.2 i reps[i] hi16 hvk hdk hflat_i
          simp only [List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul]
          rw [hrec, hstep]; ring
    have hall_eq := hfold parts .empty acc (.empty 14) hps_sort hparts hres
    rw [QBinTree.get_empty, Int.cast_zero, zero_add] at hall_eq
    have htree_eq := checkTreeMatchesPolyFuel_spec _ maxDegQ acc 0 reps qExpected hr_sort hq_sort hmatch_tree i hi hdk
    simp only [Nat.zero_add] at htree_eq
    rw [← hall_eq, htree_eq]

end ProofrunSdpV2
end
