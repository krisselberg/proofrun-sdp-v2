module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors

  ProofrunSdpV2.FastBTree
  =======================
  O(N) structural-equality verifier proving a literal `BTree (MonKey6 × Int)` equals
  `buildPolyBTree qExpected`, eliminating CBN re-reduction of `BTree.ofFn` / `List.getElem`
  inside `checkS4PrefConvOverReps` (>300x speedup and >50x RAM reduction per shard).
-/

public import ProofrunSdpV2.S4Invariance

@[expose] public section

namespace ProofrunSdpV2

def checkBTreeSlice : Nat → BTree (MonKey6 × Int) → Nat → SparseIntPoly → Option SparseIntPoly
  | 0, .leaf v, 1, x :: xs => if v == x then some xs else none
  | _ + 1, .leaf v, 1, x :: xs => if v == x then some xs else none
  | fuel + 1, .node l r, sz, rest =>
    if sz ≤ 1 then none
    else
      let half := sz / 2
      match checkBTreeSlice fuel l half rest with
      | none => none
      | some rest2 => checkBTreeSlice fuel r (sz - half) rest2
  | _, _, _, _ => none

private theorem checkBTreeSlice_sound (l : SparseIntPoly) :
    ∀ (fuel : Nat) (t : BTree (MonKey6 × Int)) (base sz : Nat) (rem : SparseIntPoly),
      0 < sz →
      sz ≤ 2 ^ fuel →
      base + sz ≤ l.length →
      checkBTreeSlice fuel t sz (l.drop base) = some rem →
      rem = l.drop (base + sz) ∧
      t = BTree.ofFnAux (fun i => l.toArray.getD i (0, 0)) fuel base sz
  | 0, t, base, sz, rem, hpos, hsz, hbd, hchk => by
    have hs1 : sz = 1 := by simp at hsz; omega
    subst hs1
    cases t with
    | node _ _ => simp [checkBTreeSlice] at hchk
    | leaf v =>
      have hlt : base < l.length := by omega
      have hdrop : l.drop base = l[base] :: l.drop (base + 1) := List.drop_eq_getElem_cons hlt
      rw [hdrop] at hchk
      unfold checkBTreeSlice at hchk
      by_cases hv : v = l[base]
      · subst hv
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hchk
        refine ⟨hchk.symm, ?_⟩
        unfold BTree.ofFnAux
        simp [Array.getD, hlt]
      · have hbf : (v == l[base]) = false := beq_false_of_ne hv
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hchk; cases hchk
  | fuel + 1, t, base, sz, rem, hpos, hsz, hbd, hchk => by
    have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
    cases t with
    | leaf v =>
      by_cases hs1 : sz = 1
      · subst hs1
        have hlt : base < l.length := by omega
        have hdrop : l.drop base = l[base] :: l.drop (base + 1) := List.drop_eq_getElem_cons hlt
        rw [hdrop] at hchk
        unfold checkBTreeSlice at hchk
        by_cases hv : v = l[base]
        · subst hv
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hchk
          refine ⟨hchk.symm, ?_⟩
          unfold BTree.ofFnAux
          simp [Array.getD, hlt]
        · have hbf : (v == l[base]) = false := beq_false_of_ne hv
          simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hchk; cases hchk
      · have hgt : sz ≠ 1 := hs1
        cases sz with
        | zero => omega
        | succ n =>
          cases n with
          | zero => exact absurd rfl hgt
          | succ m => simp [checkBTreeSlice] at hchk
    | node tl tr =>
      unfold checkBTreeSlice at hchk
      by_cases hle1 : sz ≤ 1
      · simp only [hle1, ↓reduceIte] at hchk; cases hchk
      · simp only [hle1, ↓reduceIte] at hchk
        have hhalf_pos : 0 < sz / 2 := by omega
        have hhalf_le : sz / 2 ≤ 2 ^ fuel := by omega
        have hrem_pos : 0 < sz - sz / 2 := by omega
        have hrem_le : sz - sz / 2 ≤ 2 ^ fuel := by omega
        cases hleft : checkBTreeSlice fuel tl (sz / 2) (l.drop base) with
        | none => rw [hleft] at hchk; simp at hchk
        | some rest2 =>
          rw [hleft] at hchk
          have ⟨hrest2, htl_eq⟩ := checkBTreeSlice_sound l fuel tl base (sz / 2) rest2 hhalf_pos hhalf_le (by omega) hleft
          rw [hrest2] at hchk
          have ⟨hrem_eq, htr_eq⟩ := checkBTreeSlice_sound l fuel tr (base + sz / 2) (sz - sz / 2) rem hrem_pos hrem_le (by omega) hchk
          have hsum : base + sz / 2 + (sz - sz / 2) = base + sz := by omega
          rw [hsum] at hrem_eq
          refine ⟨hrem_eq, ?_⟩
          unfold BTree.ofFnAux
          simp only [hle1, ↓reduceIte]
          rw [htl_eq, htr_eq]

def checkBTreeEqList (t : BTree (MonKey6 × Int)) (l : SparseIntPoly) : Bool :=
  match l with
  | [] => match t with | .leaf v => v == (0, 0) | .node _ _ => false
  | _ :: _ =>
    decide (l.length ≤ 65536) &&
    match checkBTreeSlice 16 t l.length l with
    | some [] => true
    | _ => false

theorem btree_eq_buildPolyBTree (t : BTree (MonKey6 × Int)) (l : SparseIntPoly)
    (h : checkBTreeEqList t l = true) : t = buildPolyBTree l := by
  unfold checkBTreeEqList at h
  cases l with
  | nil =>
    cases t with
    | node _ _ => simp at h
    | leaf v =>
      have hv : v = (0, 0) := beq_iff_eq.mp h
      subst hv; rfl
  | cons hd tl =>
    have hsp := Bool.and_eq_true _ _ |>.mp h
    have hle : (hd :: tl).length ≤ 65536 := of_decide_eq_true hsp.1
    cases hcs : checkBTreeSlice 16 t (hd :: tl).length (hd :: tl) with
    | none => rw [hcs] at hsp; simp at hsp
    | some rem =>
      cases rem with
      | cons _ _ => rw [hcs] at hsp; simp at hsp
      | nil =>
        have hpos : 0 < (hd :: tl).length := by simp
        have hpow : (hd :: tl).length ≤ 2 ^ 16 := by omega
        have hdrop0 : (hd :: tl).drop 0 = hd :: tl := rfl
        have hres := (checkBTreeSlice_sound (hd :: tl) 16 t 0 (hd :: tl).length [] hpos hpow (by simp) hcs).2
        exact hres

end ProofrunSdpV2
end
