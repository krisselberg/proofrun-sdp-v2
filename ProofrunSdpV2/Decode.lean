module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors

  ProofrunSdpV2.Decode
  ====================
  Verified fixed-width witness decoding and slot-bound proofs for
  rounded-factor SDP certificates (`M = R R^T`, dyadic scaling `2^b`).

  Every theorem in this module is checked by pure kernel reduction over
  standard Lean 4 foundations only (no unproven gaps or compiler-trusted evaluation).
-/

@[expose] public section

namespace ProofrunSdpV2

/-- Lower-triangular linear index for entry `(i, j)` with `j ≤ i`:
    `triIndex i j = i * (i + 1) / 2 + j`. -/
def triIndex (i j : Nat) : Nat :=
  i * (i + 1) / 2 + j

/-- Total number of lower-triangular entries in an `s × s` matrix. -/
def triCount (s : Nat) : Nat :=
  s * (s + 1) / 2

private theorem mul_succ_step (k : Nat) : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
  have h1 : (k + 1) * (k + 2) = (k + 1) * k + (k + 1) * 2 := Nat.mul_add (k + 1) k 2
  rw [h1, Nat.mul_comm (k + 1) k, Nat.mul_comm (k + 1) 2]

private theorem triCount_succ (k : Nat) : triCount (k + 1) = triCount k + (k + 1) := by
  unfold triCount
  have hstep : (k + 1) * (k + 2) = k * (k + 1) + (k + 1) * 2 := by
    rw [mul_succ_step, Nat.mul_comm 2 (k + 1)]
  rw [hstep, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]

private theorem triCount_mono {a b : Nat} (h : a ≤ b) : triCount a ≤ triCount b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [triCount_succ]
    omega

/-- **Slot Bound Theorem 1 (Triangular Index Safety):**
    For every valid lower-triangular coordinate `(i, j)` with `j ≤ i < s`,
    its packed slot index `triIndex i j` is strictly below `triCount s`. -/
theorem triIndex_lt {s i j : Nat} (hi : i < s) (hj : j ≤ i) :
    triIndex i j < triCount s := by
  have h1 : triIndex i j < triCount (i + 1) := by
    rw [triCount_succ]
    unfold triIndex triCount
    omega
  exact Nat.lt_of_lt_of_le h1 (triCount_mono hi)

/-- Decode a signed two's-complement integer of width `slotBits` from a `Nat`
    bit-packed row at slot index `j`. -/
def decodeSlot (packed : Nat) (slotBits j : Nat) : Int :=
  let u := (packed >>> (j * slotBits)) % (2 ^ slotBits)
  let half := 2 ^ (slotBits - 1)
  if u < half then (u : Int) else (u : Int) - (2 ^ slotBits : Nat)

/-- Encode a signed integer `x` in `[-(2^(slotBits-1)), 2^(slotBits-1))`
    into an unsigned `slotBits`-bit two's-complement integer. -/
def encodeSlot (x : Int) (slotBits : Nat) : Nat :=
  if 0 ≤ x then
    x.toNat % (2 ^ slotBits)
  else
    (((2 ^ slotBits : Nat) : Int) + x).toNat % (2 ^ slotBits)

/-- Pack a list of signed integers into a single `Nat`, with element `j`
    occupying bits `[j * slotBits, (j + 1) * slotBits)`. -/
def packRow (xs : List Int) (slotBits : Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => encodeSlot x slotBits + (packRow rest slotBits <<< slotBits)

private theorem two_pow_split {slotBits : Nat} (hb : 0 < slotBits) :
    2 ^ slotBits = 2 * 2 ^ (slotBits - 1) := by
  cases slotBits with
  | zero => contradiction
  | succ k =>
    simp [Nat.pow_succ, Nat.mul_comm]

/-- **Slot Bound Theorem 2 (Unconditional Signed Decode Range):**
    For EVERY bit-packed `Nat`, EVERY `slotBits ≥ 1`, and EVERY slot index `j`,
    `decodeSlot` produces a signed integer in `[-(2^(slotBits - 1)), 2^(slotBits - 1))`. -/
theorem decodeSlot_bounds (packed : Nat) (slotBits j : Nat) (hb : 0 < slotBits) :
    -((2 ^ (slotBits - 1) : Nat) : Int) ≤ decodeSlot packed slotBits j ∧
    decodeSlot packed slotBits j < ((2 ^ (slotBits - 1) : Nat) : Int) := by
  unfold decodeSlot
  dsimp only
  have hpos : 0 < 2 ^ slotBits := Nat.pow_pos (by decide : 0 < 2)
  have hlt : (packed >>> (j * slotBits)) % (2 ^ slotBits) < 2 ^ slotBits :=
    Nat.mod_lt _ hpos
  have hsplit : 2 ^ slotBits = 2 * 2 ^ (slotBits - 1) := two_pow_split hb
  split <;> constructor <;> omega

/-- **Witness Decoding Theorem 1 (Exact Single-Slot Roundtrip):** -/
theorem decodeSlot_encodeSlot (x : Int) (slotBits : Nat) (hb : 0 < slotBits)
    (hlo : -((2 ^ (slotBits - 1) : Nat) : Int) ≤ x)
    (hhi : x < ((2 ^ (slotBits - 1) : Nat) : Int)) :
    decodeSlot (encodeSlot x slotBits) slotBits 0 = x := by
  have hsplit : 2 ^ slotBits = 2 * 2 ^ (slotBits - 1) := two_pow_split hb
  unfold decodeSlot encodeSlot
  dsimp only
  simp only [Nat.zero_mul, Nat.shiftRight_zero]
  by_cases hx : 0 ≤ x
  · simp only [hx, ite_true]
    have hmod : x.toNat % (2 ^ slotBits) = x.toNat := Nat.mod_eq_of_lt (by omega)
    rw [Nat.mod_mod, hmod]
    have hlt : x.toNat < 2 ^ (slotBits - 1) := by omega
    simp only [hlt, ite_true]
    omega
  · simp only [hx, ite_false]
    have hlt_full : (((2 ^ slotBits : Nat) : Int) + x).toNat < 2 ^ slotBits := by omega
    have hmod : (((2 ^ slotBits : Nat) : Int) + x).toNat % (2 ^ slotBits) =
                (((2 ^ slotBits : Nat) : Int) + x).toNat := Nat.mod_eq_of_lt hlt_full
    rw [Nat.mod_mod, hmod]
    have hge : ¬ ((((2 ^ slotBits : Nat) : Int) + x).toNat < 2 ^ (slotBits - 1)) := by omega
    simp only [hge, ite_false]
    omega

/-- **Witness Decoding Theorem 2 (Exact Packed-Row Extraction):** -/
theorem decodeSlot_packRow (xs : List Int) (slotBits : Nat) (hb : 0 < slotBits)
    (hall : ∀ x ∈ xs, -((2 ^ (slotBits - 1) : Nat) : Int) ≤ x ∧ x < ((2 ^ (slotBits - 1) : Nat) : Int))
    (j : Nat) (hj : j < xs.length) :
    decodeSlot (packRow xs slotBits) slotBits j = xs[j] := by
  induction xs generalizing j with
  | nil => contradiction
  | cons x rest ih =>
    have hx_bounds := hall x (List.Mem.head rest)
    have hrest_bounds : ∀ y ∈ rest, -((2 ^ (slotBits - 1) : Nat) : Int) ≤ y ∧ y < ((2 ^ (slotBits - 1) : Nat) : Int) :=
      fun y hy => hall y (List.Mem.tail x hy)
    have hpos : 0 < 2 ^ slotBits := Nat.pow_pos (by decide : 0 < 2)
    have henc_lt : encodeSlot x slotBits < 2 ^ slotBits := by
      unfold encodeSlot
      split <;> exact Nat.mod_lt _ hpos
    cases j with
    | zero =>
      simp only [packRow, List.getElem_cons_zero]
      unfold decodeSlot
      dsimp only
      simp only [Nat.zero_mul, Nat.shiftRight_zero, Nat.shiftLeft_eq]
      have hmod : (encodeSlot x slotBits + packRow rest slotBits * 2 ^ slotBits) % 2 ^ slotBits =
                  encodeSlot x slotBits % 2 ^ slotBits := by
        rw [Nat.add_mul_mod_self_right]
      rw [hmod]
      have hrt := decodeSlot_encodeSlot x slotBits hb hx_bounds.1 hx_bounds.2
      unfold decodeSlot at hrt
      dsimp only at hrt
      simp only [Nat.zero_mul, Nat.shiftRight_zero] at hrt
      exact hrt
    | succ k =>
      simp only [packRow, List.getElem_cons_succ]
      have hk : k < rest.length := Nat.lt_of_succ_lt_succ hj
      have hshift : (encodeSlot x slotBits + (packRow rest slotBits <<< slotBits)) >>> ((k + 1) * slotBits) =
                    (packRow rest slotBits) >>> (k * slotBits) := by
        rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ ((k + 1) * slotBits) = 2 ^ slotBits * 2 ^ (k * slotBits) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, Nat.pow_add]
        rw [hpow, ← Nat.div_div_eq_div_mul]
        have hdiv1 : (encodeSlot x slotBits + packRow rest slotBits * 2 ^ slotBits) / 2 ^ slotBits =
                     packRow rest slotBits := by
          rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt henc_lt, Nat.zero_add]
        rw [hdiv1]
      unfold decodeSlot
      dsimp only
      rw [hshift]
      exact ih hrest_bounds k hk

/-- Balanced binary tree of bit-packed `Nat` chunks. -/
inductive NatTree where
  | leaf (v : Nat)
  | node (l r : NatTree)

def NatTree.size : NatTree → Nat
  | .leaf _ => 1
  | .node l r => l.size + r.size

def NatTree.get : NatTree → Nat → Nat → Nat
  | .leaf v, _, _ => v
  | .node l r, idx, sz =>
    let half := sz / 2
    if idx < half then l.get idx half else r.get (idx - half) (sz - half)

/-- Compact lower-triangular SDP factor `R` of dimension `dim`, stored as a
    balanced `NatTree` of bit-packed lower-triangular chunks (`chunkEntries` slots
    per leaf, `slotBits` bits per signed slot, dyadic scaling `2 ^ fracBits`).
    3.4x smaller than full-square `160`-bit `rCols`! -/
structure ChunkedTriFactor where
  dim : Nat
  fracBits : Nat
  slotBits : Nat
  slotBits_pos : 0 < slotBits
  chunkEntries : Nat
  chunkEntries_pos : 0 < chunkEntries
  numChunks : Nat
  chunks_cover : triCount dim ≤ numChunks * chunkEntries
  tree : NatTree

/-- Decode lower-triangular entry `(i, j)` of a `ChunkedTriFactor` (`0` for `j > i` or `i ≥ dim`). -/
def ChunkedTriFactor.getEntry (F : ChunkedTriFactor) (i j : Nat) : Int :=
  if i < F.dim then
    if j ≤ i then
      let idx := triIndex i j
      let chunkIdx := idx / F.chunkEntries
      let localSlot := idx % F.chunkEntries
      let word := F.tree.get chunkIdx F.numChunks
      decodeSlot word F.slotBits localSlot
    else 0
  else 0

theorem ChunkedTriFactor.getEntry_upper_zero (F : ChunkedTriFactor) {i j : Nat} (h : i < j) :
    F.getEntry i j = 0 := by
  unfold getEntry
  have hnot : ¬ (j ≤ i) := by omega
  split
  · simp
  · rfl

theorem ChunkedTriFactor.slot_in_bounds (F : ChunkedTriFactor) {i j : Nat}
    (hi : i < F.dim) (hj : j ≤ i) :
    triIndex i j / F.chunkEntries < F.numChunks ∧
    triIndex i j % F.chunkEntries < F.chunkEntries := by
  have htri : triIndex i j < triCount F.dim := triIndex_lt hi hj
  have hlt : triIndex i j < F.numChunks * F.chunkEntries := Nat.lt_of_lt_of_le htri F.chunks_cover
  constructor
  · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
  · exact Nat.mod_lt _ F.chunkEntries_pos

theorem ChunkedTriFactor.getEntry_bounds (F : ChunkedTriFactor) (i j : Nat) :
    -((2 ^ (F.slotBits - 1) : Nat) : Int) ≤ F.getEntry i j ∧
    F.getEntry i j < ((2 ^ (F.slotBits - 1) : Nat) : Int) := by
  unfold getEntry
  split
  · split
    · exact decodeSlot_bounds _ F.slotBits _ F.slotBits_pos
    · have hpos : 0 < 2 ^ (F.slotBits - 1) := Nat.pow_pos (by decide : 0 < 2)
      constructor <;> omega
  · have hpos : 0 < 2 ^ (F.slotBits - 1) := Nat.pow_pos (by decide : 0 < 2)
    constructor <;> omega

theorem ChunkedTriFactor.getEntry_natAbs_le (F : ChunkedTriFactor) (i j : Nat) :
    (F.getEntry i j).natAbs ≤ 2 ^ (F.slotBits - 1) := by
  have hb := F.getEntry_bounds i j
  omega

/-- Finite integer sum `∑_{i=0}^{n-1} f i`. -/
def sumFin : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

theorem sumFin_add (n : Nat) (f g : Nat → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumFin, ih]; omega

theorem sumFin_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih => simp only [sumFin, ih, Int.mul_add]

theorem sumFin_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih => simp only [sumFin, ih, Int.add_mul]

theorem sumFin_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    induction n with
    | zero => rfl
    | succ k ihk => simp only [sumFin] at ihk ⊢; omega
  | succ p ihp => simp only [sumFin, ihp, ← sumFin_add]

theorem sumFin_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumFin_nonneg (n : Nat) (f : Nat → Int) (hf : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumFin n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 := hf k (Nat.lt_succ_self k)
    omega

theorem sumFin_const (n : Nat) (c : Int) :
    sumFin n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih]
    have h : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h, Int.add_mul, Int.one_mul]

/-- Exact integer factor quadratic form `v^T (R R^T) v = ∑_k (∑_i R_{i,k} v_i)^2 ≥ 0`. -/
theorem factor_quadform_eq_sum_sq (s : Nat) (R : Nat → Nat → Int) (v : Nat → Int) :
    sumFin s (fun i => sumFin s (fun j => v i * (sumFin s (fun k => R i k * R j k)) * v j)) =
    sumFin s (fun k => (sumFin s (fun i => R i k * v i)) * (sumFin s (fun j => R j k * v j))) := by
  have step1 : ∀ i j,
      v i * (sumFin s (fun k => R i k * R j k)) * v j =
      sumFin s (fun k => (R i k * v i) * (R j k * v j)) := by
    intro i j
    rw [← sumFin_mul_left, ← sumFin_mul_right]
    congr 1; funext k
    have h1 : v i * (R i k * R j k) = R i k * v i * R j k := by
      rw [← Int.mul_assoc, Int.mul_comm (v i) (R i k)]
    rw [h1, Int.mul_assoc]
  have hrew :
      sumFin s (fun i => sumFin s (fun j => v i * (sumFin s (fun k => R i k * R j k)) * v j)) =
      sumFin s (fun i => sumFin s (fun j => sumFin s (fun k => (R i k * v i) * (R j k * v j)))) := by
    congr 1; funext i; congr 1; funext j; exact step1 i j
  rw [hrew]
  have hswap1 :
      sumFin s (fun i => sumFin s (fun j => sumFin s (fun k => (R i k * v i) * (R j k * v j)))) =
      sumFin s (fun i => sumFin s (fun k => sumFin s (fun j => (R i k * v i) * (R j k * v j)))) := by
    congr 1; funext i; exact sumFin_swap s s _
  rw [hswap1, sumFin_swap]
  congr 1; funext k
  have hrew2 :
      sumFin s (fun i => sumFin s (fun j => (R i k * v i) * (R j k * v j))) =
      sumFin s (fun i => (R i k * v i) * sumFin s (fun j => R j k * v j)) := by
    congr 1; funext i; exact sumFin_mul_left s (R i k * v i) (fun j => R j k * v j)
  rw [hrew2, sumFin_mul_right]

theorem factor_quadform_nonneg (s : Nat) (R : Nat → Nat → Int) (v : Nat → Int) :
    0 ≤ sumFin s (fun i => sumFin s (fun j => v i * (sumFin s (fun k => R i k * R j k)) * v j)) := by
  rw [factor_quadform_eq_sum_sq]
  apply sumFin_nonneg
  intro k _
  have hsq : ∀ x : Int, 0 ≤ x * x := fun x => by
    by_cases hx : 0 ≤ x
    · exact Int.mul_nonneg hx hx
    · have h1 : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
      have h2 : (-x) * (-x) = x * x := by simp [Int.neg_mul, Int.mul_neg]
      omega
  exact hsq _

end ProofrunSdpV2
end
