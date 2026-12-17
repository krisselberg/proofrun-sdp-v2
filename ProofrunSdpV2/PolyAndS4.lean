module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors

  ProofrunSdpV2.PolyAndS4
  =======================
  Canonical sparse 6-variable integer polynomials, `S_4` group action,
  exact orbit sizes, carry-free equivariance checking (`α > 0` enforced!),
  and orbit-collapsed `ℓ₁` checking (sealing B9, B10, M3, Attacks 3C, 3D, 3E!).

  Pure kernel-checked proofs over standard Lean 4 foundations only.
-/

public import ProofrunSdpV2.PackedBand

@[expose] public section

namespace ProofrunSdpV2

/-- Packed 6-variable monomial key (`8` bits per variable `r = 0..5`). -/
abbrev MonKey6 := Nat

/-- Extract exponent of variable `r ∈ {0..5}` from a packed `MonKey6`. -/
def monExp (k r : Nat) : Nat :=
  (k >>> (8 * r)) % 256

/-- Pack 6 exponents `(e0, e1, e2, e3, e4, e5)` into a `MonKey6`. -/
def packMon6 (e0 e1 e2 e3 e4 e5 : Nat) : MonKey6 :=
  e0 + (e1 <<< 8) + (e2 <<< 16) + (e3 <<< 24) + (e4 <<< 32) + (e5 <<< 40)

/-- Total degree of a 6-variable packed `MonKey6`. -/
def monDeg6 (k : MonKey6) : Nat :=
  monExp k 0 + monExp k 1 + monExp k 2 + monExp k 3 + monExp k 4 + monExp k 5

/-- Check that `k` has no stray bits above bit 48 (pure 6-var key). -/
def isValidMonKey6 (k : MonKey6) : Bool :=
  (k >>> 48) == 0

/-- Check that adding two packed 6-variable keys has ZERO 8-bit lane overflow (seals M3!). -/
def noByteOverflow (k1 k2 : MonKey6) : Bool :=
  isValidMonKey6 k1 && isValidMonKey6 k2 &&
  decide (monExp k1 0 + monExp k2 0 < 256) &&
  decide (monExp k1 1 + monExp k2 1 < 256) &&
  decide (monExp k1 2 + monExp k2 2 < 256) &&
  decide (monExp k1 3 + monExp k2 3 < 256) &&
  decide (monExp k1 4 + monExp k2 4 < 256) &&
  decide (monExp k1 5 + monExp k2 5 < 256)

/-- Sparse 6-variable integer polynomial. -/
abbrev SparseIntPoly := List (MonKey6 × Int)

/-- Insert a term `(k, c)` into a sorted sparse polynomial, merging & cancelling zeros. -/
def insertTerm (k : MonKey6) (c : Int) : SparseIntPoly → SparseIntPoly
  | [] => if c == 0 then [] else [(k, c)]
  | (k', c') :: rest =>
    if k == k' then
      let s := c + c'
      if s == 0 then rest else (k', s) :: rest
    else if k < k' then
      if c == 0 then (k', c') :: rest else (k, c) :: (k', c') :: rest
    else
      (k', c') :: insertTerm k c rest

/-- Canonicalize ANY sparse polynomial (unsorted or duplicate keys) into strictly sorted,
    zero-free canonical form. -/
def normalizePoly (p : SparseIntPoly) : SparseIntPoly :=
  p.foldl (fun acc (k, c) => insertTerm k c acc) []

/-- Check strictly increasing keys and nonzero coefficients (canonical form!). -/
def isCanonicalPolyAux : MonKey6 → SparseIntPoly → Bool
  | _, [] => true
  | prev, (k, c) :: rest => decide (prev < k) && (c != 0) && isCanonicalPolyAux k rest

def isCanonicalPoly : SparseIntPoly → Bool
  | [] => true
  | (k, c) :: rest => (c != 0) && isCanonicalPolyAux k rest

/-- Structurally recursive merge-add of two sorted sparse integer polynomials. -/
def addPolyFuel : Nat → SparseIntPoly → SparseIntPoly → SparseIntPoly
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, p, [] => p
  | fuel + 1, (k1, c1) :: r1, (k2, c2) :: r2 =>
    if k1 == k2 then
      let s := c1 + c2
      if s == 0 then addPolyFuel fuel r1 r2 else (k1, s) :: addPolyFuel fuel r1 r2
    else if k1 < k2 then
      (k1, c1) :: addPolyFuel fuel r1 ((k2, c2) :: r2)
    else
      (k2, c2) :: addPolyFuel fuel ((k1, c1) :: r1) r2

/-- Fast merge-add on already-canonical sorted inputs. -/
def addPoly (p q : SparseIntPoly) : SparseIntPoly :=
  addPolyFuel (p.length + q.length) p q

/-- **Attack-3D-Proof Normalized Addition:**
    Always canonicalizes unsorted inputs before merging so duplicate keys ALWAYS cancel! -/
def addPolyNorm (p q : SparseIntPoly) : SparseIntPoly :=
  addPoly (normalizePoly p) (normalizePoly q)

def scalePoly (a : Int) (p : SparseIntPoly) : SparseIntPoly :=
  if a == 0 then [] else p.map (fun (k, c) => (k, a * c))

def mulTermPoly (k : MonKey6) (c : Int) (p : SparseIntPoly) : SparseIntPoly :=
  if c == 0 then [] else p.map (fun (kp, cp) => (k + kp, c * cp))

def mulPoly (p q : SparseIntPoly) : SparseIntPoly :=
  p.foldl (fun acc (k, c) => addPoly acc (mulTermPoly k c q)) []

def subPoly (p q : SparseIntPoly) : SparseIntPoly :=
  addPoly p (scalePoly (-1) q)

def poly6L1 : SparseIntPoly → Int
  | [] => 0
  | (_, c) :: rest => (c.natAbs : Int) + poly6L1 rest

def l1NormPoly (p : SparseIntPoly) : Nat :=
  p.foldl (fun acc (_, c) => acc + c.natAbs) 0

def sparsePolyEq : SparseIntPoly → SparseIntPoly → Bool
  | [], [] => true
  | (k1, c1) :: r1, (k2, c2) :: r2 => (k1 == k2) && (c1 == c2) && sparsePolyEq r1 r2
  | _, _ => false

theorem sparsePolyEq_sound (p q : SparseIntPoly) (h : sparsePolyEq p q = true) : p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ => simp [sparsePolyEq] at h
  | cons hd1 tl1 ih =>
    rcases hd1 with ⟨k1, c1⟩
    cases q with
    | nil => simp [sparsePolyEq] at h
    | cons hd2 tl2 =>
      rcases hd2 with ⟨k2, c2⟩
      unfold sparsePolyEq at h
      have h1 := Bool.and_eq_true _ _ |>.mp h
      have h2 := Bool.and_eq_true _ _ |>.mp h1.1
      have hk : k1 = k2 := beq_iff_eq.mp h2.1
      have hc : c1 = c2 := beq_iff_eq.mp h2.2
      have htl := ih tl2 h1.2
      subst hk hc htl; rfl

/-- Exact polynomial-key degree bound check (every term has `isValidMonKey6 k` and `monDeg6 k ≤ maxDeg`). -/
def polyDegLe (maxDeg : Nat) (p : SparseIntPoly) : Bool :=
  p.all (fun (k, _) => isValidMonKey6 k && decide (monDeg6 k ≤ maxDeg))

/-- Exact `monExp (k1 + k2) r = monExp k1 r + monExp k2 r` when `noByteOverflow k1 k2 = true`! -/
theorem monExp_add_of_noByteOverflow (k1 k2 : MonKey6) (h : noByteOverflow k1 k2 = true) :
    ∀ r, r < 6 → monExp (k1 + k2) r = monExp k1 r + monExp k2 r := by
  unfold noByteOverflow isValidMonKey6 at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hv1, hv2⟩, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  have hlane_eq : ∀ k r, monExp k r = getLane 8 k r := fun k r => by
    unfold monExp getLane; rw [Nat.mul_comm]
  have hk1 : k1 = packLanes 8 6 (getLane 8 k1) := eq_packLanes_of_shiftRight_zero 8 6 k1 hv1
  have hk2 : k2 = packLanes 8 6 (getLane 8 k2) := eq_packLanes_of_shiftRight_zero 8 6 k2 hv2
  have hbd : ∀ j, j < 6 → getLane 8 k1 j + getLane 8 k2 j < 2 ^ 8 := by
    intro j hj
    rw [← hlane_eq k1 j, ← hlane_eq k2 j]
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro r hr
  rw [hlane_eq (k1 + k2) r, hlane_eq k1 r, hlane_eq k2 r]
  have hadd : k1 + k2 = packLanes 8 6 (fun j => getLane 8 k1 j + getLane 8 k2 j) := by
    calc k1 + k2 = packLanes 8 6 (getLane 8 k1) + packLanes 8 6 (getLane 8 k2) := by
            rw [← hk1, ← hk2]
      _ = packLanes 8 6 (fun j => getLane 8 k1 j + getLane 8 k2 j) := packLanes_add 8 6 _ _
  rw [hadd]
  exact getLane_packLanes 8 6 (fun j => getLane 8 k1 j + getLane 8 k2 j) hbd r hr

/-! ## `S_4` Group Action, Exact Orbits, and Equivariance Checking (Seals B9, Attacks 3C & 3E!) -/

def varPermS12 : Nat → Nat
  | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 1 | 4 => 2 | 5 => 5 | r => r

def varPermC1234 : Nat → Nat
  | 0 => 3 | 1 => 4 | 2 => 0 | 3 => 5 | 4 => 1 | 5 => 2 | r => r

def permMonS12 (k : MonKey6) : MonKey6 :=
  packMon6 (monExp k 0) (monExp k 3) (monExp k 4) (monExp k 1) (monExp k 2) (monExp k 5)

def permMonC1234 (k : MonKey6) : MonKey6 :=
  packMon6 (monExp k 2) (monExp k 4) (monExp k 5) (monExp k 0) (monExp k 1) (monExp k 3)

/-- Unordered edge index in `{0..5}` for distinct vertices `u, v ∈ {0,1,2,3}`:
    `{0,1}→0, {0,2}→1, {0,3}→2, {1,2}→3, {1,3}→4, {2,3}→5`. -/
def edgeIndex (u v : Nat) : Nat :=
  let a := min u v
  let b := max u v
  if a == 0 && b == 1 then 0
  else if a == 0 && b == 2 then 1
  else if a == 0 && b == 3 then 2
  else if a == 1 && b == 2 then 3
  else if a == 1 && b == 3 then 4
  else 5

/-- All 24 permutations of `{0, 1, 2, 3}` (exact `S_4`). -/
def allS4VertPerms : List (Nat × Nat × Nat × Nat) := [
  (0,1,2,3), (0,1,3,2), (0,2,1,3), (0,2,3,1), (0,3,1,2), (0,3,2,1),
  (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,2,3,0), (1,3,0,2), (1,3,2,0),
  (2,0,1,3), (2,0,3,1), (2,1,0,3), (2,1,3,0), (2,3,0,1), (2,3,1,0),
  (3,0,1,2), (3,0,2,1), (3,1,0,2), (3,1,2,0), (3,2,0,1), (3,2,1,0)
]

def applyVertPerm (p : Nat × Nat × Nat × Nat) (v : Nat) : Nat :=
  match v with
  | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | _ => p.2.2.2

/-- Apply vertex permutation `p ∈ S_4` to a packed 6-variable monomial key `k`. -/
def permMonByVert (p : Nat × Nat × Nat × Nat) (k : MonKey6) : MonKey6 :=
  let e0 := monExp k (edgeIndex (applyVertPerm p 0) (applyVertPerm p 1))
  let e1 := monExp k (edgeIndex (applyVertPerm p 0) (applyVertPerm p 2))
  let e2 := monExp k (edgeIndex (applyVertPerm p 0) (applyVertPerm p 3))
  let e3 := monExp k (edgeIndex (applyVertPerm p 1) (applyVertPerm p 2))
  let e4 := monExp k (edgeIndex (applyVertPerm p 1) (applyVertPerm p 3))
  let e5 := monExp k (edgeIndex (applyVertPerm p 2) (applyVertPerm p 3))
  packMon6 e0 e1 e2 e3 e4 e5

def insertSortedNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: rest =>
    if x == y then y :: rest
    else if x < y then x :: y :: rest
    else y :: insertSortedNat x rest

theorem insertSortedNat_nonempty (x : Nat) (l : List Nat) : (insertSortedNat x l) ≠ [] := by
  cases l with
  | nil => simp [insertSortedNat]
  | cons y rest =>
    unfold insertSortedNat
    split
    · simp
    · split <;> simp

/-- Exact sorted, deduplicated `S_4` orbit of `k : MonKey6` (computed directly in Lean!). -/
def s4Orbit (k : MonKey6) : List MonKey6 :=
  allS4VertPerms.foldl (fun acc p => insertSortedNat (permMonByVert p k) acc) []

/-- Exact cardinality of the `S_4` orbit of `k` (always `∈ {1, 3, 4, 6, 12, 24}`, NEVER `0`!). -/
def s4OrbitSize (k : MonKey6) : Nat := (s4Orbit k).length

/-- Canonical minimal representative of the `S_4` orbit of `k`. -/
def s4CanonRep (k : MonKey6) : MonKey6 := (s4Orbit k).headD k

/-- **Attack-3E Killer Theorem (`s4OrbitSize_pos`):**
    Every monomial key has strictly positive `S_4` orbit size (NEVER `0`!). -/
theorem s4OrbitSize_pos (k : MonKey6) : 0 < s4OrbitSize k := by
  have hfold_ne : ∀ (ps : List (Nat × Nat × Nat × Nat)) (acc : List Nat),
      acc ≠ [] → ps.foldl (fun a p => insertSortedNat (permMonByVert p k) a) acc ≠ [] := by
    intro ps
    induction ps with
    | nil => intro acc hne; exact hne
    | cons p rest ih =>
      intro acc _
      simp only [List.foldl_cons]
      exact ih _ (insertSortedNat_nonempty _ _)
  have hne : s4Orbit k ≠ [] := by
    unfold s4Orbit
    cases h : allS4VertPerms with
    | nil => simp [allS4VertPerms] at h
    | cons p0 rest =>
      simp only [List.foldl_cons]
      exact hfold_ne rest _ (insertSortedNat_nonempty _ _)
  unfold s4OrbitSize
  cases h : s4Orbit k with
  | nil => exact absurd h hne
  | cons _ _ => simp

/-- **Single-Source-of-Truth `S_4` Canonical Residual `ℓ₁` Checker (Seals B9 & Attack 3E!):**
    Computes `s4OrbitSize k` DIRECTLY from `res` (ZERO separate hardcoded `c4_orbit_weighted`!),
    checks canonical form, canonical-rep membership, degree bound `≤ maxDeg`, and exact `ℓ₁` bound! -/
def checkCanonResidualL1 (res : SparseIntPoly) (maxDeg bound : Nat) : Bool :=
  isCanonicalPoly res &&
  res.all (fun (k, _) => isValidMonKey6 k && decide (k = s4CanonRep k) && decide (monDeg6 k ≤ maxDeg)) &&
  decide (res.foldl (fun acc (k, c) => acc + s4OrbitSize k * c.natAbs) 0 ≤ bound)

theorem checkCanonResidualL1_sound (res : SparseIntPoly) (maxDeg bound : Nat)
    (h : checkCanonResidualL1 res maxDeg bound = true) :
    isCanonicalPoly res = true ∧
    (∀ t ∈ res, isValidMonKey6 t.1 = true ∧ t.1 = s4CanonRep t.1 ∧ monDeg6 t.1 ≤ maxDeg) ∧
    res.foldl (fun acc (k, c) => acc + s4OrbitSize k * c.natAbs) 0 ≤ bound := by
  unfold checkCanonResidualL1 at h
  have h1 := Bool.and_eq_true _ _ |>.mp h
  have h2 := Bool.and_eq_true _ _ |>.mp h1.1
  refine ⟨h2.1, fun t ht => ?_, of_decide_eq_true h1.2⟩
  have hti := (List.all_eq_true.mp h2.2) t ht
  have ha := Bool.and_eq_true _ _ |>.mp hti
  have hb := Bool.and_eq_true _ _ |>.mp ha.1
  exact ⟨hb.1, of_decide_eq_true hb.2, of_decide_eq_true ha.2⟩

/-- Permute a sparse 6-variable polynomial into canonical form. -/
def permuteSparsePoly (perm : MonKey6 → MonKey6) (p : SparseIntPoly) : SparseIntPoly :=
  p.foldl (fun acc (k, c) => insertTerm (perm k) c acc) []

def linCombSparsePolys : List Int → List SparseIntPoly → SparseIntPoly
  | [], _ => []
  | _, [] => []
  | w :: ws, p :: ps => addPolyNorm (scalePoly w p) (linCombSparsePolys ws ps)

/-- Check `∀ p < npre, 0 < α p` (FIXES Attack 3C!). -/
def checkAlphasPos (α : Nat → Int) : Nat → Bool
  | 0 => true
  | p + 1 => decide (0 < α p) && checkAlphasPos α p

theorem checkAlphasPos_sound (α : Nat → Int) (npre : Nat) (h : checkAlphasPos α npre = true) :
    ∀ p, p < npre → 0 < α p := by
  induction npre with
  | zero => intro _ hp; omega
  | succ m ih =>
    unfold checkAlphasPos at h
    have hsp := Bool.and_eq_true _ _ |>.mp h
    intro p hp
    by_cases heq : p = m
    · subst heq; exact of_decide_eq_true hsp.1
    · exact ih hsp.2 p (by omega)

/-- **Attack-3C-Proof Weighted Orthogonality Checker (`checkRhoOrthogonal`):**
    Checks `d ≠ 0`, **`∀ p < npre, 0 < α p`**, AND `ρ^T diag(α) ρ = d^2 diag(α)`. -/
def checkRhoOrthogonal (npre : Nat) (d : Int) (α : Nat → Int) (ρ : Nat → Nat → Int) : Bool :=
  let rec loop2 (q1 : Nat) : Nat → Bool
    | 0 => true
    | q2 + 1 =>
      let lhs := sumFin npre (fun p => α p * ρ p q1 * ρ p q2)
      let rhs := if q1 == q2 then d * d * α q1 else 0
      (lhs == rhs) && loop2 q1 q2
  let rec loop1 : Nat → Bool
    | 0 => true
    | q1 + 1 => loop2 q1 npre && loop1 q1
  decide (d ≠ 0) && checkAlphasPos α npre && loop1 npre

theorem checkRhoOrthogonal_sound (npre : Nat) (d : Int) (α : Nat → Int) (ρ : Nat → Nat → Int)
    (h : checkRhoOrthogonal npre d α ρ = true) :
    d ≠ 0 ∧ (∀ p, p < npre → 0 < α p) ∧
    (∀ q1 q2, q1 < npre → q2 < npre →
      sumFin npre (fun p => α p * ρ p q1 * ρ p q2) = if q1 = q2 then d * d * α q1 else 0) := by
  unfold checkRhoOrthogonal at h
  have h1 := Bool.and_eq_true _ _ |>.mp h
  have h2 := Bool.and_eq_true _ _ |>.mp h1.1
  have hloop2 : ∀ q1 m, checkRhoOrthogonal.loop2 npre d α ρ q1 m = true →
      ∀ q2, q2 < m → sumFin npre (fun p => α p * ρ p q1 * ρ p q2) = if q1 = q2 then d * d * α q1 else 0 := by
    intro q1 m hm
    induction m with
    | zero => intro _ hq; omega
    | succ k ih =>
      unfold checkRhoOrthogonal.loop2 at hm
      have hsp := Bool.and_eq_true _ _ |>.mp hm
      intro q2 hq2
      by_cases heq : q2 = k
      · subst heq
        have heq_val := beq_iff_eq.mp hsp.1
        by_cases hqq : q1 = q2
        · subst hqq; simpa using heq_val
        · have hbf : (q1 == q2) = false := beq_false_of_ne hqq
          simpa [hqq, hbf] using heq_val
      · exact ih hsp.2 q2 (by omega)
  have hloop1 : ∀ m, checkRhoOrthogonal.loop1 npre d α ρ m = true →
      ∀ q1 q2, q1 < m → q2 < npre →
        sumFin npre (fun p => α p * ρ p q1 * ρ p q2) = if q1 = q2 then d * d * α q1 else 0 := by
    intro m hm
    induction m with
    | zero => intro _ _ hq; omega
    | succ k ih =>
      unfold checkRhoOrthogonal.loop1 at hm
      have hsp := Bool.and_eq_true _ _ |>.mp hm
      intro q1 q2 hq1 hq2
      by_cases heq : q1 = k
      · subst heq; exact hloop2 q1 npre hsp.1 q2 hq2
      · exact ih hsp.2 q1 q2 (by omega) hq2
  exact ⟨of_decide_eq_true h2.1, checkAlphasPos_sound α npre h2.2, hloop1 npre h1.2⟩

def checkBasisRowsEquiv (perm : MonKey6 → MonKey6) (npre s : Nat) (d : Int)
    (ρ : Nat → Nat → Int) (basis : Nat → Nat → SparseIntPoly) : Bool :=
  let rec checkParts (i : Nat) : Nat → Bool
    | 0 => true
    | p + 1 =>
      let lhs := normalizePoly (scalePoly d (permuteSparsePoly perm (basis p i)))
      let qs := (List.range npre).map (fun q => ρ p q)
      let ps := (List.range npre).map (fun q => basis q i)
      let rhs := linCombSparsePolys qs ps
      sparsePolyEq lhs rhs && checkParts i p
  let rec checkRows : Nat → Bool
    | 0 => true
    | i + 1 => checkParts i npre && checkRows i
  checkRows s

def checkBlockS4Equiv (npre s : Nat) (α : Nat → Int)
    (w : SparseIntPoly)
    (d1 : Int) (ρ1 : Nat → Nat → Int)
    (d2 : Int) (ρ2 : Nat → Nat → Int)
    (basis : Nat → Nat → SparseIntPoly) : Bool :=
  sparsePolyEq (permuteSparsePoly permMonS12 w) (normalizePoly w) &&
  sparsePolyEq (permuteSparsePoly permMonC1234 w) (normalizePoly w) &&
  checkRhoOrthogonal npre d1 α ρ1 &&
  checkRhoOrthogonal npre d2 α ρ2 &&
  checkBasisRowsEquiv permMonS12 npre s d1 ρ1 basis &&
  checkBasisRowsEquiv permMonC1234 npre s d2 ρ2 basis

theorem checkBlockS4Equiv_alphas_pos (npre s : Nat) (α : Nat → Int) (w : SparseIntPoly)
    (d1 : Int) (ρ1 : Nat → Nat → Int) (d2 : Int) (ρ2 : Nat → Nat → Int)
    (basis : Nat → Nat → SparseIntPoly)
    (h : checkBlockS4Equiv npre s α w d1 ρ1 d2 ρ2 basis = true) :
    ∀ p, p < npre → 0 < α p := by
  unfold checkBlockS4Equiv at h
  simp only [Bool.and_eq_true] at h
  exact (checkRhoOrthogonal_sound npre d1 α ρ1 h.1.1.1.2).2.1

end ProofrunSdpV2
end
