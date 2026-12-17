module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors

  ProofrunSdpV2.PackedBand
  ========================
  Verified 256-lane Packed-`Nat` SIMD linear algebra with kernel-proved
  carry-freedom and `sameValChecked_sound` (sealing Attack 3A!).

  Pure kernel-checked proofs over standard Lean 4 foundations only.
-/

public import ProofrunSdpV2.Decode

@[expose] public section

namespace ProofrunSdpV2

/-- Extract unsigned lane `i` of bit-width `W` from a packed `Nat` word `x`. -/
def getLane (W : Nat) (x i : Nat) : Nat :=
  (x >>> (i * W)) % (2 ^ W)

/-- Reference base-`2^W` lane packing of `f 0, ..., f (L - 1)` into a single `Nat`. -/
def packLanes (W : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | L + 1, f => packLanes W L f + f L * 2 ^ (L * W)

/-- A signed lane-packed vector represented as `(pos, neg) : Nat × Nat`. -/
abbrev SignedBand := Nat × Nat

/-- Signed integer value stored in lane `i` of a `SignedBand`. -/
def SignedBand.lane (W : Nat) (b : SignedBand) (i : Nat) : Int :=
  (getLane W b.1 i : Int) - (getLane W b.2 i : Int)

def SignedBand.add (a b : SignedBand) : SignedBand :=
  (a.1 + b.1, a.2 + b.2)

def SignedBand.scale (c : Int) (b : SignedBand) : SignedBand :=
  if c == 0 then (0, 0)
  else if 0 ≤ c then (c.natAbs * b.1, c.natAbs * b.2)
  else (c.natAbs * b.2, c.natAbs * b.1)

def SignedBand.addScaled (acc : SignedBand) (c : Int) (b : SignedBand) : SignedBand :=
  if c == 0 then acc
  else if 0 ≤ c then (acc.1 + c.natAbs * b.1, acc.2 + c.natAbs * b.2)
  else (acc.1 + c.natAbs * b.2, acc.2 + c.natAbs * b.1)

def SignedBand.addAtLane (W : Nat) (acc : SignedBand) (lane : Nat) (c : Int) : SignedBand :=
  if c == 0 then acc
  else if 0 ≤ c then (acc.1 + (c.natAbs <<< (lane * W)), acc.2)
  else (acc.1, acc.2 + (c.natAbs <<< (lane * W)))

def posPart (x : Int) : Nat := if 0 ≤ x then x.natAbs else 0
def negPart (x : Int) : Nat := if 0 ≤ x then 0 else x.natAbs

theorem posPart_sub_negPart (x : Int) : (posPart x : Int) - (negPart x : Int) = x := by
  unfold posPart negPart; by_cases h : 0 ≤ x <;> simp [h] <;> omega

theorem posPart_add_negPart (x : Int) : posPart x + negPart x = x.natAbs := by
  unfold posPart negPart; by_cases h : 0 ≤ x <;> simp [h]

theorem packLanes_add (W L : Nat) (f g : Nat → Nat) :
    packLanes W L f + packLanes W L g = packLanes W L (fun i => f i + g i) := by
  induction L with
  | zero => simp [packLanes]
  | succ k ih => simp only [packLanes, Nat.add_mul]; rw [← ih]; omega

theorem packLanes_mul (W L c : Nat) (f : Nat → Nat) :
    c * packLanes W L f = packLanes W L (fun i => c * f i) := by
  induction L with
  | zero => simp [packLanes]
  | succ k ih => simp only [packLanes, Nat.mul_add, ih, Nat.mul_assoc]

theorem packLanes_zero (W L : Nat) : packLanes W L (fun _ => 0) = 0 := by
  induction L with
  | zero => rfl
  | succ k ih => simp [packLanes, ih]

theorem packLanes_congr (W L : Nat) (f g : Nat → Nat) (h : ∀ i, i < L → f i = g i) :
    packLanes W L f = packLanes W L g := by
  induction L with
  | zero => rfl
  | succ k ih =>
    simp only [packLanes, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem packLanes_single (W L lane val : Nat) (hl : lane < L) :
    val <<< (lane * W) = packLanes W L (fun i => if i = lane then val else 0) := by
  induction L with
  | zero => omega
  | succ k ih =>
    simp only [packLanes]
    by_cases heq : k = lane
    · subst heq
      have h0 : packLanes W k (fun i => if i = k then val else 0) = 0 := by
        rw [packLanes_congr W k _ (fun _ => 0) (fun i hi => by simp [show i ≠ k by omega]),
            packLanes_zero]
      rw [h0, Nat.zero_add, Nat.shiftLeft_eq]; simp
    · have hlt : lane < k := by omega
      rw [ite_eq_right (fun hc => absurd hc heq), Nat.zero_mul, Nat.add_zero, ih hlt]

theorem packLanes_lt (W L : Nat) (f : Nat → Nat) (hb : ∀ i, i < L → f i < 2 ^ W) :
    packLanes W L f < 2 ^ (L * W) := by
  induction L with
  | zero => simp [packLanes]
  | succ k ih =>
    simp only [packLanes]
    have hprev := ih (fun i hi => hb i (Nat.lt_succ_of_lt hi))
    have hfk := hb k (Nat.lt_succ_self k)
    have hmul : (f k + 1) * 2 ^ (k * W) ≤ 2 ^ W * 2 ^ (k * W) := Nat.mul_le_mul_right _ hfk
    have hpow : 2 ^ ((k + 1) * W) = 2 ^ W * 2 ^ (k * W) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, Nat.pow_add]
    have hdist : (f k + 1) * 2 ^ (k * W) = f k * 2 ^ (k * W) + 2 ^ (k * W) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem packLanes_split (W L : Nat) (f : Nat → Nat) (i : Nat) (hi : i < L) :
    ∃ hiWord : Nat,
      packLanes W L f = packLanes W i f + f i * 2 ^ (i * W) + hiWord * 2 ^ ((i + 1) * W) := by
  induction L with
  | zero => contradiction
  | succ k ih =>
    by_cases heq : i = k
    · subst heq; exact ⟨0, by simp [packLanes]⟩
    · have hik : i < k := by omega
      rcases ih hik with ⟨hw, hsplit⟩
      have hpow_diff : 2 ^ (k * W) = 2 ^ ((k - (i + 1)) * W) * 2 ^ ((i + 1) * W) := by
        rw [← Nat.pow_add, ← Nat.add_mul]; congr 1
        have : k - (i + 1) + (i + 1) = k := by omega
        rw [this]
      refine ⟨hw + f k * 2 ^ ((k - (i + 1)) * W), ?_⟩
      simp only [packLanes]; rw [hsplit, hpow_diff]
      have h1 : f k * (2 ^ ((k - (i + 1)) * W) * 2 ^ ((i + 1) * W)) =
                (f k * 2 ^ ((k - (i + 1)) * W)) * 2 ^ ((i + 1) * W) := by rw [Nat.mul_assoc]
      rw [h1, Nat.add_mul hw]; omega

theorem getLane_packLanes (W L : Nat) (f : Nat → Nat)
    (hb : ∀ j, j < L → f j < 2 ^ W) (i : Nat) (hi : i < L) :
    getLane W (packLanes W L f) i = f i := by
  rcases packLanes_split W L f i hi with ⟨hw, hsplit⟩
  unfold getLane
  rw [hsplit, Nat.shiftRight_eq_div_pow]
  have hpos_i : 0 < 2 ^ (i * W) := Nat.pow_pos (by decide : 0 < 2)
  have hlo := packLanes_lt W i f (fun j hj => hb j (Nat.lt_trans hj hi))
  have hpow_succ : 2 ^ ((i + 1) * W) = 2 ^ W * 2 ^ (i * W) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, Nat.pow_add]
  have hrew : packLanes W i f + f i * 2 ^ (i * W) + hw * 2 ^ ((i + 1) * W) =
              packLanes W i f + (f i + hw * 2 ^ W) * 2 ^ (i * W) := by
    rw [hpow_succ, Nat.add_mul, Nat.mul_assoc]; omega
  rw [hrew, Nat.add_mul_div_right _ _ hpos_i, Nat.div_eq_of_lt hlo, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hb i hi)]

/-- **Exact Decomposition of Any Bounded `Nat` into `packLanes`:**
    If `x >>> (L * W) = 0`, then `x` equals `packLanes W L (getLane W x)`! -/
theorem eq_packLanes_of_shiftRight_zero (W L x : Nat) (h : x >>> (L * W) = 0) :
    x = packLanes W L (getLane W x) := by
  induction L generalizing x with
  | zero =>
    simp only [Nat.zero_mul, Nat.shiftRight_zero] at h
    simp [h, packLanes]
  | succ k ih =>
    have hpos_k : 0 < 2 ^ (k * W) := Nat.pow_pos (by decide : 0 < 2)
    have hpos_w : 0 < 2 ^ W := Nat.pow_pos (by decide : 0 < 2)
    have hpow : 2 ^ ((k + 1) * W) = 2 ^ (k * W) * 2 ^ W := by
      rw [Nat.add_mul, Nat.one_mul, Nat.pow_add]
    rw [Nat.shiftRight_eq_div_pow] at h
    have hx_lt : x < 2 ^ ((k + 1) * W) := by
      have hdiv : x / 2 ^ ((k + 1) * W) = 0 := h
      exact Nat.lt_of_not_ge fun hge => by
        have : 1 ≤ x / 2 ^ ((k + 1) * W) :=
          Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2)) |>.mpr (by simpa using hge)
        omega
    let lo := x % 2 ^ (k * W)
    let hi := x / 2 ^ (k * W)
    have hhi_lt : hi < 2 ^ W := by
      have : hi * 2 ^ (k * W) ≤ x := Nat.div_mul_le_self x _
      rw [hpow] at hx_lt
      exact Nat.lt_of_not_ge fun hge => by
        have hmul : 2 ^ W * 2 ^ (k * W) ≤ hi * 2 ^ (k * W) := Nat.mul_le_mul_right _ hge
        rw [Nat.mul_comm] at hmul
        omega
    have hlo_lt : lo < 2 ^ (k * W) := Nat.mod_lt _ hpos_k
    have hlo_sr : lo >>> (k * W) = 0 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hlo_lt
    have hlo_eq : lo = packLanes W k (getLane W lo) := ih lo hlo_sr
    have hlo_lanes : ∀ i, i < k → getLane W lo i = getLane W x i := by
      intro i hi_k
      unfold getLane
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hsplit : 2 ^ (k * W) = 2 ^ (i * W) * 2 ^ ((k - i) * W) := by
        rw [← Nat.pow_add, ← Nat.add_mul]
        have : i + (k - i) = k := by omega
        rw [this]
      have hdiv_x : x = lo + hi * 2 ^ (k * W) := by
        have hmd := Nat.mod_add_div x (2 ^ (k * W))
        rw [Nat.mul_comm (2 ^ (k * W)) (x / 2 ^ (k * W))] at hmd
        exact hmd.symm
      have hpow_w_dvd : 2 ^ W ∣ 2 ^ ((k - i) * W) := by
        let d := k - i - 1
        have hk1 : k - i = 1 + d := by omega
        have hmul1 : (k - i) * W = W + d * W := by
          calc (k - i) * W = (1 + d) * W := by rw [hk1]
            _ = 1 * W + d * W := Nat.add_mul 1 d W
            _ = W + d * W := by rw [Nat.one_mul]
        rw [hmul1, Nat.pow_add]; exact Nat.dvd_mul_right _ _
      rcases hpow_w_dvd with ⟨m, hm⟩
      have hdiv_eq : x / 2 ^ (i * W) = lo / 2 ^ (i * W) + (hi * m) * 2 ^ W := by
        have hpos_i : 0 < 2 ^ (i * W) := Nat.pow_pos (by decide : 0 < 2)
        have hrew : x = lo + (hi * (2 ^ ((k - i) * W))) * 2 ^ (i * W) := by
          calc x = lo + hi * 2 ^ (k * W) := hdiv_x
            _ = lo + hi * (2 ^ (i * W) * 2 ^ ((k - i) * W)) := by rw [hsplit]
            _ = lo + (hi * 2 ^ ((k - i) * W)) * 2 ^ (i * W) := by
              congr 1; rw [Nat.mul_comm (2 ^ (i * W)), ← Nat.mul_assoc]
        rw [hrew, Nat.add_mul_div_right _ _ hpos_i, hm]
        congr 1; rw [Nat.mul_assoc, Nat.mul_comm (2 ^ W) m, ← Nat.mul_assoc]
      rw [hdiv_eq, Nat.add_mul_mod_self_right]
    have hhi_lane : getLane W x k = hi := by
      unfold getLane; rw [Nat.shiftRight_eq_div_pow]; exact Nat.mod_eq_of_lt hhi_lt
    simp only [packLanes]
    rw [← packLanes_congr W k (getLane W lo) (getLane W x) hlo_lanes, ← hlo_eq, hhi_lane]
    have hmd := Nat.mod_add_div x (2 ^ (k * W))
    rw [Nat.mul_comm (2 ^ (k * W)) (x / 2 ^ (k * W))] at hmd
    exact hmd.symm

/-- Verify every lane `0 .. n-1` of a `SignedBand` has `pos + neg ≤ maxVal`. -/
def checkBandLanesBound (W maxVal : Nat) (b : SignedBand) : Nat → Bool
  | 0 => true
  | i + 1 => (getLane W b.1 i + getLane W b.2 i ≤ maxVal) && checkBandLanesBound W maxVal b i

theorem checkBandLanesBound_sound (W maxVal : Nat) (b : SignedBand) (n : Nat)
    (h : checkBandLanesBound W maxVal b n = true) :
    ∀ i, i < n → getLane W b.1 i + getLane W b.2 i ≤ maxVal := by
  induction n with
  | zero => intro _ hi; omega
  | succ k ih =>
    unfold checkBandLanesBound at h
    have hsp := Bool.and_eq_true _ _ |>.mp h
    intro i hi
    by_cases heq : i = k
    · subst heq; exact of_decide_eq_true hsp.1
    · exact ih hsp.2 i (by omega)

/-- Verify `b` has zero bits above `n * W` AND every lane `i < n` has `pos_i + neg_i ≤ maxVal`. -/
def checkBandExactPacked (W n maxVal : Nat) (b : SignedBand) : Bool :=
  ((b.1 >>> (n * W)) == 0) && ((b.2 >>> (n * W)) == 0) && checkBandLanesBound W maxVal b n

/-- **Soundness of `checkBandExactPacked`:**
    Proves exact `packLanes` representation AND lane-sum upper bound `maxVal`. -/
theorem checkBandExactPacked_sound (W n maxVal : Nat) (b : SignedBand)
    (h : checkBandExactPacked W n maxVal b = true) :
    b = (packLanes W n (getLane W b.1), packLanes W n (getLane W b.2)) ∧
    (∀ i, i < n → getLane W b.1 i + getLane W b.2 i ≤ maxVal) := by
  unfold checkBandExactPacked at h
  have h1 := Bool.and_eq_true _ _ |>.mp h
  have h2 := Bool.and_eq_true _ _ |>.mp h1.1
  have hsr1 : b.1 >>> (n * W) = 0 := beq_iff_eq.mp h2.1
  have hsr2 : b.2 >>> (n * W) = 0 := beq_iff_eq.mp h2.2
  refine ⟨Prod.ext (eq_packLanes_of_shiftRight_zero W n b.1 hsr1)
                   (eq_packLanes_of_shiftRight_zero W n b.2 hsr2),
          checkBandLanesBound_sound W maxVal b n h1.2⟩

/-- Raw single-op `SignedBand` equivalence (requires external carry-freedom proof!). -/
def SignedBand.sameVal (a b : SignedBand) : Bool :=
  a.1 + b.2 == b.1 + a.2

theorem SignedBand.sameVal_sound (W L : Nat) (ap an bp bn : Nat → Nat)
    (h1 : ∀ i, i < L → ap i + bn i < 2 ^ W)
    (h2 : ∀ i, i < L → bp i + an i < 2 ^ W)
    (heq : SignedBand.sameVal (packLanes W L ap, packLanes W L an)
                              (packLanes W L bp, packLanes W L bn) = true) :
    ∀ i, i < L →
      SignedBand.lane W (packLanes W L ap, packLanes W L an) i =
      SignedBand.lane W (packLanes W L bp, packLanes W L bn) i := by
  unfold SignedBand.sameVal at heq
  have hnat : packLanes W L ap + packLanes W L bn = packLanes W L bp + packLanes W L an :=
    beq_iff_eq.mp heq
  rw [packLanes_add W L ap bn, packLanes_add W L bp an] at hnat
  intro i hi
  have hlhs := getLane_packLanes W L (fun j => ap j + bn j) h1 i hi
  have hrhs := getLane_packLanes W L (fun j => bp j + an j) h2 i hi
  have hlane : ap i + bn i = bp i + an i := by rw [← hlhs, hnat, hrhs]
  have hap : ∀ j, j < L → ap j < 2 ^ W := fun j hj => by have := h1 j hj; omega
  have han : ∀ j, j < L → an j < 2 ^ W := fun j hj => by have := h2 j hj; omega
  have hbp : ∀ j, j < L → bp j < 2 ^ W := fun j hj => by have := h2 j hj; omega
  have hbn : ∀ j, j < L → bn j < 2 ^ W := fun j hj => by have := h1 j hj; omega
  unfold SignedBand.lane; dsimp only
  rw [getLane_packLanes W L ap hap i hi, getLane_packLanes W L an han i hi,
      getLane_packLanes W L bp hbp i hi, getLane_packLanes W L bn hbn i hi]
  omega

/-- **Attack-3A-Proof Carry-Guarded `SignedBand.sameValChecked`:**
    Checks BOTH bands are exact `L`-lane packed with lane bounds `maxA`, `maxB`
    satisfying `maxA + maxB < 2 ^ W` before testing `a.sameVal b`. -/
def SignedBand.sameValChecked (W L maxA maxB : Nat) (a b : SignedBand) : Bool :=
  checkBandExactPacked W L maxA a &&
  checkBandExactPacked W L maxB b &&
  decide (maxA + maxB < 2 ^ W) &&
  a.sameVal b

theorem SignedBand.sameValChecked_sound (W L maxA maxB : Nat) (a b : SignedBand)
    (h : SignedBand.sameValChecked W L maxA maxB a b = true) :
    ∀ i, i < L → a.lane W i = b.lane W i := by
  unfold SignedBand.sameValChecked at h
  have h1 := Bool.and_eq_true _ _ |>.mp h
  have h2 := Bool.and_eq_true _ _ |>.mp h1.1
  have h3 := Bool.and_eq_true _ _ |>.mp h2.1
  have hA := checkBandExactPacked_sound W L maxA a h3.1
  have hB := checkBandExactPacked_sound W L maxB b h3.2
  have hsum : maxA + maxB < 2 ^ W := of_decide_eq_true h2.2
  have hsame := h1.2
  rw [hA.1, hB.1] at hsame ⊢
  exact SignedBand.sameVal_sound W L (getLane W a.1) (getLane W a.2) (getLane W b.1) (getLane W b.2)
    (fun i hi => by have := hA.2 i hi; have := hB.2 i hi; omega)
    (fun i hi => by have := hA.2 i hi; have := hB.2 i hi; omega)
    hsame

theorem SignedBand.addScaled_pack (W L : Nat) (c : Int) (fp fn gp gn : Nat → Nat) :
    ∃ hp hn : Nat → Nat,
      SignedBand.addScaled (packLanes W L fp, packLanes W L fn) c (packLanes W L gp, packLanes W L gn) =
        (packLanes W L hp, packLanes W L hn) ∧
      (∀ i, (hp i : Int) - (hn i : Int) = ((fp i : Int) - (fn i : Int)) + c * ((gp i : Int) - (gn i : Int))) ∧
      (∀ i, hp i ≤ fp i + c.natAbs * (gp i + gn i) ∧ hn i ≤ fn i + c.natAbs * (gp i + gn i)) := by
  unfold SignedBand.addScaled
  by_cases hc0 : c == 0
  · simp only [hc0, ite_true]
    have hcz : c = 0 := beq_iff_eq.mp hc0
    refine ⟨fp, fn, rfl, fun i => by subst hcz; simp, fun i => by constructor <;> omega⟩
  · simp only [hc0, Bool.false_eq_true, ite_false]
    by_cases hpos : 0 ≤ c
    · simp only [hpos, ite_true]
      refine ⟨fun i => fp i + c.natAbs * gp i, fun i => fn i + c.natAbs * gn i, ?_, ?_, ?_⟩
      · simp only [packLanes_mul, packLanes_add]
      · intro i
        have hc : (c.natAbs : Int) = c := by omega
        have h1 : ((fp i + c.natAbs * gp i : Nat) : Int) = (fp i : Int) + c * (gp i : Int) := by
          push_cast; rw [hc]
        have h2 : ((fn i + c.natAbs * gn i : Nat) : Int) = (fn i : Int) + c * (gn i : Int) := by
          push_cast; rw [hc]
        rw [h1, h2, Int.mul_sub]; omega
      · intro i; dsimp only; rw [Nat.mul_add]; constructor <;> omega
    · simp only [hpos, ite_false]
      refine ⟨fun i => fp i + c.natAbs * gn i, fun i => fn i + c.natAbs * gp i, ?_, ?_, ?_⟩
      · simp only [packLanes_mul, packLanes_add]
      · intro i
        have hc : (c.natAbs : Int) = -c := by omega
        have h1 : ((fp i + c.natAbs * gn i : Nat) : Int) = (fp i : Int) + (-c) * (gn i : Int) := by
          push_cast; rw [hc]
        have h2 : ((fn i + c.natAbs * gp i : Nat) : Int) = (fn i : Int) + (-c) * (gp i : Int) := by
          push_cast; rw [hc]
        rw [h1, h2, Int.neg_mul, Int.neg_mul, Int.mul_sub]; omega
      · intro i; dsimp only; rw [Nat.mul_add]; constructor <;> omega

theorem SignedBand.addAtLane_pack (W L lane : Nat) (hl : lane < L) (c : Int) (fp fn : Nat → Nat) :
    ∃ hp hn : Nat → Nat,
      SignedBand.addAtLane W (packLanes W L fp, packLanes W L fn) lane c =
        (packLanes W L hp, packLanes W L hn) ∧
      (∀ i, (hp i : Int) - (hn i : Int) =
        ((fp i : Int) - (fn i : Int)) + (if i = lane then c else 0)) ∧
      (∀ i, hp i ≤ fp i + (if i = lane then c.natAbs else 0) ∧
            hn i ≤ fn i + (if i = lane then c.natAbs else 0)) := by
  unfold SignedBand.addAtLane
  by_cases hc0 : c == 0
  · simp only [hc0, ite_true]
    have hcz : c = 0 := beq_iff_eq.mp hc0
    refine ⟨fp, fn, rfl, fun i => by subst hcz; split <;> omega, fun i => by constructor <;> omega⟩
  · simp only [hc0, Bool.false_eq_true, ite_false]
    by_cases hpos : 0 ≤ c
    · simp only [hpos, ite_true]
      refine ⟨fun i => fp i + (if i = lane then c.natAbs else 0), fn, ?_, ?_, ?_⟩
      · rw [packLanes_single W L lane c.natAbs hl, packLanes_add]
      · intro i; dsimp only; split <;> omega
      · intro i; dsimp only; constructor <;> omega
    · simp only [hpos, ite_false]
      refine ⟨fp, fun i => fn i + (if i = lane then c.natAbs else 0), ?_, ?_, ?_⟩
      · rw [packLanes_single W L lane c.natAbs hl, packLanes_add]
      · intro i; dsimp only; split <;> omega
      · intro i; dsimp only; constructor <;> omega

def packSignedBand (W : Nat) (f : Nat → Int) (base : Nat) : Nat → SignedBand
  | 0 => (0, 0)
  | n + 1 =>
    let rest := packSignedBand W f base n
    let v := f (base + n)
    (rest.1 + (posPart v <<< (n * W)), rest.2 + (negPart v <<< (n * W)))

theorem packSignedBand_eq_packLanes (W : Nat) (f : Nat → Int) (base len : Nat) :
    packSignedBand W f base len =
      (packLanes W len (fun i => posPart (f (base + i))),
       packLanes W len (fun i => negPart (f (base + i)))) := by
  induction len with
  | zero => rfl
  | succ k ih => simp only [packSignedBand, ih, packLanes, Nat.shiftLeft_eq]

def sumScaledBand (coeff : Nat → Int) (vec : Nat → SignedBand) : Nat → SignedBand
  | 0 => (0, 0)
  | n + 1 => (sumScaledBand coeff vec n).addScaled (coeff n) (vec n)

theorem sumScaledBand_sound (W L n Bc Bv : Nat)
    (coeff : Nat → Int) (v : Nat → Nat → Int) (vec : Nat → SignedBand)
    (hvec : ∀ k, k < n →
      vec k = (packLanes W L (fun i => posPart (v k i)),
               packLanes W L (fun i => negPart (v k i))))
    (hBc : ∀ k, k < n → (coeff k).natAbs ≤ Bc)
    (hBv : ∀ k i, k < n → i < L → (v k i).natAbs ≤ Bv)
    (hcarry : n * Bc * Bv < 2 ^ W) :
    ∀ i, i < L →
      (sumScaledBand coeff vec n).lane W i = sumFin n (fun k => coeff k * v k i) := by
  have hinv : ∀ m, m ≤ n →
      ∃ hp hn : Nat → Nat,
        sumScaledBand coeff vec m = (packLanes W L hp, packLanes W L hn) ∧
        (∀ i, i < L → (hp i : Int) - (hn i : Int) = sumFin m (fun k => coeff k * v k i)) ∧
        (∀ i, i < L → hp i ≤ m * Bc * Bv ∧ hn i ≤ m * Bc * Bv) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨fun _ => 0, fun _ => 0, by simp [sumScaledBand, packLanes_zero],
              fun _ _ => by simp [sumFin], fun _ _ => by simp⟩
    | succ k ih =>
      have hk_lt : k < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hm
      rcases ih (Nat.le_of_lt hk_lt) with ⟨fp, fn, heq, hval, hbd⟩
      simp only [sumScaledBand]
      rw [heq, hvec k hk_lt]
      rcases SignedBand.addScaled_pack W L (coeff k) fp fn
        (fun i => posPart (v k i)) (fun i => negPart (v k i)) with
        ⟨hp, hn, hpack, hstep, hstep_bd⟩
      refine ⟨hp, hn, hpack, ?_, ?_⟩
      · intro i hi; rw [hstep i, hval i hi, posPart_sub_negPart, sumFin]
      · intro i hi
        have hsum_pn : posPart (v k i) + negPart (v k i) ≤ Bv := by
          rw [posPart_add_negPart]; exact hBv k i hk_lt hi
        have hmul_b : (coeff k).natAbs * (posPart (v k i) + negPart (v k i)) ≤ Bc * Bv :=
          Nat.mul_le_mul (hBc k hk_lt) hsum_pn
        have hstep_i := hstep_bd i
        have hbd_i := hbd i hi
        have hsucc : (k + 1) * Bc * Bv = k * Bc * Bv + Bc * Bv := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
        constructor <;> omega
  rcases hinv n (Nat.le_refl n) with ⟨hp, hn, heq, hval, hbd⟩
  intro i hi
  unfold SignedBand.lane; rw [heq]; dsimp only
  have hhp : ∀ j, j < L → hp j < 2 ^ W := fun j hj => Nat.lt_of_le_of_lt (hbd j hj).1 hcarry
  have hhn : ∀ j, j < L → hn j < 2 ^ W := fun j hj => Nat.lt_of_le_of_lt (hbd j hj).2 hcarry
  rw [getLane_packLanes W L hp hhp i hi, getLane_packLanes W L hn hhn i hi]
  exact hval i hi

theorem sumFin_tri_truncate (F : ChunkedTriFactor) (j : Nat) (hj : j < F.dim) (f : Nat → Int) :
    sumFin F.dim (fun k => f k * F.getEntry j k) =
    sumFin (j + 1) (fun k => f k * F.getEntry j k) := by
  have hstep : ∀ m, j + 1 ≤ m →
      sumFin m (fun k => f k * F.getEntry j k) = sumFin (j + 1) (fun k => f k * F.getEntry j k) := by
    intro m hm
    induction m with
    | zero => omega
    | succ p ih =>
      by_cases heq : p + 1 = j + 1
      · rw [heq]
      · have hp : j + 1 ≤ p := by omega
        have hz : F.getEntry j p = 0 := F.getEntry_upper_zero (by omega)
        simp only [sumFin, hz, Int.mul_zero, Int.add_zero]
        exact ih hp
  exact hstep F.dim hj

theorem bandComputeM_tri_sound (F : ChunkedTriFactor) (W base len j : Nat)
    (hj : j < F.dim)
    (hcarry : (j + 1) * (2 ^ (F.slotBits - 1)) * (2 ^ (F.slotBits - 1)) < 2 ^ W) :
    ∀ i, i < len →
      (sumScaledBand (fun k => F.getEntry j k)
        (fun k => packSignedBand W (fun r => F.getEntry r k) base len) (j + 1)).lane W i =
      sumFin F.dim (fun k => F.getEntry (base + i) k * F.getEntry j k) := by
  have hmain := sumScaledBand_sound W len (j + 1) (2 ^ (F.slotBits - 1)) (2 ^ (F.slotBits - 1))
    (fun k => F.getEntry j k)
    (fun k i => F.getEntry (base + i) k)
    (fun k => packSignedBand W (fun r => F.getEntry r k) base len)
    (fun k _ => packSignedBand_eq_packLanes W (fun r => F.getEntry r k) base len)
    (fun k _ => F.getEntry_natAbs_le j k)
    (fun k i _ _ => F.getEntry_natAbs_le (base + i) k)
    hcarry
  intro i hi
  rw [hmain i hi, sumFin_tri_truncate F j hj (fun k => F.getEntry (base + i) k)]
  congr 1; funext k; exact Int.mul_comm _ _

end ProofrunSdpV2
end
