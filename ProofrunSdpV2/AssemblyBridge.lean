module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors

  ProofrunSdpV2.AssemblyBridge
  ============================
  Compact kernel-proved assembly helpers connecting sharded `Witness`, `C1`, `C2`,
  `Zonal22`, `C3`, `S4Equiv`, `Sos4`, `PrefMul`, `ZonalC4`, and `AssembleC4`
  modules directly into `VerifiedLasserreCert` with ZERO duplicate tables and
  ZERO `True` placeholders.
-/

public import ProofrunSdpV2.ZonalContract

@[expose] public section

namespace ProofrunSdpV2

/-! ## 1. `buildMCols1` Functional Equality (`dim ≤ 256`, Zero Disk `M_*.lean`) -/

theorem buildMCols1_fun_eq (F : ChunkedTriFactor) (W : Nat)
    (hpos : 0 < F.dim) (hmax : F.dim ≤ 256)
    (hcarry : F.dim * (2 ^ (F.slotBits - 1)) * (2 ^ (F.slotBits - 1)) < 2 ^ W) :
    (fun i j => if i < F.dim ∧ j < F.dim then ((buildMCols1 F W).get j F.dim).lane W i else 0) =
    (fun i j => sumFin F.dim (fun k => F.getEntry i k * F.getEntry j k)) := by
  funext i j
  by_cases h : i < F.dim ∧ j < F.dim
  · simp only [h]
    exact buildMCols1_sound F W hpos hmax hcarry i j h.1 h.2
  · simp only [h, ite_false]
    have hor : ¬(i < F.dim) ∨ ¬(j < F.dim) := by tauto
    symm
    have hzero : ∀ m, (∀ k < m, F.getEntry i k * F.getEntry j k = 0) →
        sumFin m (fun k => F.getEntry i k * F.getEntry j k) = 0 := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ n ih =>
        intro hz
        simp only [sumFin, ih (fun k hk => hz k (by omega)), hz n (by omega), add_zero]
    apply hzero F.dim; intro k _
    rcases hor with hi | hj
    · have : F.getEntry i k = 0 := by
        unfold ChunkedTriFactor.getEntry
        have hlt : ¬(i < F.dim) := hi
        simp [hlt]
      rw [this, zero_mul]
    · have : F.getEntry j k = 0 := by
        unfold ChunkedTriFactor.getEntry
        have hlt : ¬(j < F.dim) := hj
        simp [hlt]
      rw [this, mul_zero]

/-! ## 2. `MonKey6` <-> `(g4Key, e0, e1)` Decomposition -/

def g4KeyOfMon (k : MonKey6) : Nat :=
  (k >>> 16) <<< 16

private theorem g4_split_nat (n : Nat) (hn : n < 281474976710656) :
    n % 256 + n / 256 % 256 * 256 + n / 65536 * 65536 = n ∧
    n / 65536 * 65536 / 281474976710656 = 0 ∧
    n / 65536 * 65536 % 256 = 0 ∧
    n / 65536 * 65536 / 256 % 256 = 0 := by omega

theorem mkG4MonKey_g4KeyOfMon (k : MonKey6) (hv : isValidMonKey6 k = true) :
    mkG4MonKey (g4KeyOfMon k) (monExp k 0) (monExp k 1) = k ∧
    isValidG4Key (g4KeyOfMon k) = true := by
  have hk_lt : (k : Nat) < 281474976710656 := by
    unfold isValidMonKey6 at hv
    simp only [beq_iff_eq] at hv
    rw [Nat.shiftRight_eq_div_pow] at hv
    exact (Nat.div_eq_zero_iff.mp hv).resolve_left (by decide)
  rcases g4_split_nat k hk_lt with ⟨hs1, hs2, hs3, hs4⟩
  have h1 : mkG4MonKey (g4KeyOfMon k) (monExp k 0) (monExp k 1) = k := by
    simp [mkG4MonKey, g4KeyOfMon, monExp, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    exact hs1
  have h2 : isValidG4Key (g4KeyOfMon k) = true := by
    simp [isValidG4Key, isValidMonKey6, g4KeyOfMon, monExp, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      hs2, hs3, hs4]
  exact ⟨h1, h2⟩

theorem triIndex_lt_231 (e0 e1 : Nat) (h : e0 + e1 ≤ 20) :
    triIndex (e0 + e1) e1 < 231 := by
  unfold triIndex
  have h1 : (e0 + e1) * (e0 + e1 + 1) ≤ 20 * 21 := Nat.mul_le_mul h (by omega)
  omega

/-! ## 3. Fast `O(N log N)` Canonical-`Q` Coverage Checker for `PrefMul_*` -/

abbrev G4CheckEntry := Nat × Nat × List (Nat × Int)

/-- Sorted binary search over a `BTree G4CheckEntry` ordered by `g4Key`. -/
def buildG4CheckTree (l : List G4CheckEntry) : BTree G4CheckEntry :=
  BTree.ofFn (fun i => l.getD i (0, 0, [])) l.length

def lookupG4CheckTree (t : BTree G4CheckEntry) (n key : Nat) : Option (Nat × List (Nat × Int)) :=
  let rec go : Nat → Nat → Nat → Option (Nat × List (Nat × Int))
    | 0, _, _ => none
    | fuel + 1, lo, hi =>
      if hi ≤ lo then none
      else
        let mid := (lo + hi) / 2
        let (k, mask, tgts) := t.get mid n
        if k == key then some (mask, tgts)
        else if k < key then go fuel (mid + 1) hi
        else go fuel lo mid
  go 16 0 n

theorem lookupG4CheckTree_mem (l : List G4CheckEntry) (hlen : l.length ≤ 65536)
    (key mask : Nat) (tgts : List (Nat × Int))
    (h : lookupG4CheckTree (buildG4CheckTree l) l.length key = some (mask, tgts)) :
    (key, mask, tgts) ∈ l := by
  have hgo : ∀ fuel lo hi,
      lookupG4CheckTree.go (buildG4CheckTree l) l.length key fuel lo hi = some (mask, tgts) →
      hi ≤ l.length → (key, mask, tgts) ∈ l := by
    intro fuel; induction fuel with
    | zero => intro _ _ hf _; simp [lookupG4CheckTree.go] at hf
    | succ f ih =>
      intro lo hi hf hhi
      unfold lookupG4CheckTree.go at hf
      by_cases hle : hi ≤ lo
      · simp [hle] at hf
      · simp only [hle, ite_false] at hf
        set mid := (lo + hi) / 2
        have hmid_lt : mid < l.length := by omega
        have hpos : 0 < l.length := by omega
        have hget : (buildG4CheckTree l).get mid l.length = l.getD mid (0, 0, []) :=
          BTree.get_ofFn _ l.length mid hpos hlen hmid_lt
        rw [hget] at hf
        cases he : l.getD mid (0, 0, []) with
        | mk k rest =>
          rcases rest with ⟨m', ts'⟩
          rw [he] at hf; dsimp only at hf
          by_cases hk : (k == key) = true
          · simp only [hk, ite_true, Option.some.injEq, Prod.mk.injEq] at hf
            have hkeq : k = key := beq_iff_eq.mp hk
            rcases hf with ⟨rfl, rfl⟩; subst hkeq
            have hmem : l[mid]'hmid_lt ∈ l := List.getElem_mem hmid_lt
            have hgd : l.getD mid (0, 0, []) = l[mid]'hmid_lt := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmid_lt]; rfl
            rw [← hgd, he] at hmem; exact hmem
          · have hkfb : (k == key) = false := Bool.eq_false_iff.mpr hk
            simp only [hkfb, Bool.false_eq_true, ite_false] at hf
            by_cases hlt : k < key
            · simp only [hlt, ite_true] at hf; exact ih (mid + 1) hi hf hhi
            · simp only [hlt, ite_false] at hf; exact ih lo mid hf (by omega)
  exact hgo 16 0 l.length h (Nat.le_refl _)

/-- Evaluate one part's verified value at canonical monomial `k`:
    looks up `(g4Key, mask, tgts)` in `chkTree`; if absent, checks `g4PairsForTarget` is empty (`0`)! -/
def evalPartCheckAtMon (g4Buckets : List (Nat × List G4MonEntry))
    (chkTree : BTree G4CheckEntry) (chkLen : Nat) (k : MonKey6) : Option Int :=
  let g4 := g4KeyOfMon k
  let e0 := monExp k 0
  let e1 := monExp k 1
  let ln := triIndex (e0 + e1) e1
  match lookupG4CheckTree chkTree chkLen g4 with
  | some (mask, tgts) =>
    if ((mask >>> ln) &&& 1) == 1 then
      match tgts.find? (fun p => p.1 == ln) with
      | some (_, v) => some v
      | none => none
    else none
  | none =>
    if (g4PairsForTarget g4Buckets g4).isEmpty then some 0 else none

def s4FoldStep (k : MonKey6) (acc : Option Int)
    (x : Int × List (Nat × List G4MonEntry) × BTree G4CheckEntry × Nat) : Option Int :=
  match acc, evalPartCheckAtMon x.2.1 x.2.2.1 x.2.2.2 k with
  | some s, some v => some (s + x.1 * v)
  | _, _ => none

/-- Check that `qExpected` matches `∑_p qMult_p * Q_p` at EVERY canonical `k ∈ reps` with `monDeg6 k ≤ maxDegQ`! -/
def checkS4QCoverage (maxDegQ : Nat) (reps : List MonKey6)
    (parts : List (Int × List (Nat × List G4MonEntry) × List G4CheckEntry))
    (qExpected : SparseIntPoly) : Bool :=
  let qTree := buildPolyBTree qExpected
  let qLen := qExpected.length
  let partTrees := parts.map fun (qm, bkts, chks) => (qm, bkts, buildG4CheckTree chks, chks.length)
  decide (maxDegQ ≤ 20) &&
  isSortedNoDup qExpected &&
  decide (qLen < 65536) &&
  parts.all (fun (_, _, chks) => decide (chks.length ≤ 65536)) &&
  reps.all fun k =>
    if monDeg6 k ≤ maxDegQ then
      match partTrees.foldl (s4FoldStep k) (some (0 : Int)) with
      | some tot => tot == lookupSortedTree qTree qLen k
      | none => false
    else true

theorem evalPartCheckAtMon_sound (s maxDegB : Nat) (F : ChunkedTriFactor)
    (g4Buckets : List (Nat × List G4MonEntry)) (basis : Nat → SparseIntPoly)
    (checks : List G4CheckEntry) (hchk_len : checks.length ≤ 65536)
    (hmatch : checkBucketsMatchBasis s g4Buckets basis = true)
    (hbk_valid : checkG4BucketsValid s maxDegB g4Buckets = true)
    (hchks : ∀ e ∈ checks, ∀ t ∈ e.2.2, t.1 < 231 →
      t.2 = exactMultiPairLane (fun i j => sumFin F.dim (fun r => F.getEntry i r * F.getEntry j r))
        e.2.1 t.1 (g4PairsForTarget g4Buckets e.1))
    (k : MonKey6) (hv : isValidMonKey6 k = true) (hd : monDeg6 k ≤ 20)
    (v : Int) (heval : evalPartCheckAtMon g4Buckets (buildG4CheckTree checks) checks.length k = some v) :
    (quadFormMvPoly s F basis).coeff (monToFinsupp k) = (v : ℝ) := by
  rcases mkG4MonKey_g4KeyOfMon k hv with ⟨hmk, hvg4⟩
  have hte : monExp k 0 + monExp k 1 ≤ 20 := by
    unfold monDeg6 at hd; omega
  have hln_lt : triIndex (monExp k 0 + monExp k 1) (monExp k 1) < 231 :=
    triIndex_lt_231 (monExp k 0) (monExp k 1) hte
  dsimp only [evalPartCheckAtMon] at heval
  cases hlu : lookupG4CheckTree (buildG4CheckTree checks) checks.length (g4KeyOfMon k) with
  | none =>
    rw [hlu] at heval; dsimp only at heval
    cases hemp : (g4PairsForTarget g4Buckets (g4KeyOfMon k)).isEmpty with
    | false => rw [hemp] at heval; simp at heval
    | true =>
      rw [hemp] at heval; simp only [ite_true, Option.some.injEq] at heval; subst heval
      have hnil : g4PairsForTarget g4Buckets (g4KeyOfMon k) = [] := List.isEmpty_iff.mp hemp
      have hmask1 : (((1 <<< triIndex (monExp k 0 + monExp k 1) (monExp k 1)) >>>
          triIndex (monExp k 0 + monExp k 1) (monExp k 1)) &&& 1) == 1 := by
        simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      have hc := coeff_quadFormMvPoly_eq_exactMultiPairLane s maxDegB F g4Buckets basis hmatch hbk_valid
        (g4KeyOfMon k) (monExp k 0) (monExp k 1) (1 <<< triIndex (monExp k 0 + monExp k 1) (monExp k 1))
        hvg4 hte hmask1
      rw [hmk, hnil] at hc
      simpa [exactMultiPairLane] using hc
  | some pair =>
    rcases pair with ⟨mask, tgts⟩
    rw [hlu] at heval; dsimp only at heval
    by_cases hm1 : (((mask >>> triIndex (monExp k 0 + monExp k 1) (monExp k 1)) &&& 1) == 1) = true
    · simp only [hm1, ite_true] at heval
      cases hfd : tgts.find? (fun p => p.1 == triIndex (monExp k 0 + monExp k 1) (monExp k 1)) with
      | none => rw [hfd] at heval; simp at heval
      | some pt =>
        rw [hfd] at heval; dsimp only at heval
        rcases pt with ⟨ln', v'⟩
        simp only [Option.some.injEq] at heval; subst heval
        have hmem_chk := lookupG4CheckTree_mem checks hchk_len (g4KeyOfMon k) mask tgts hlu
        have hmem_t := List.mem_of_find?_eq_some hfd
        have hln_eq : ln' = triIndex (monExp k 0 + monExp k 1) (monExp k 1) := by
          have hb := List.find?_some hfd; exact beq_iff_eq.mp hb
        have hv_eq := hchks (g4KeyOfMon k, mask, tgts) hmem_chk (ln', v') hmem_t (by omega)
        rw [hln_eq] at hv_eq
        have hc := coeff_quadFormMvPoly_eq_exactMultiPairLane s maxDegB F g4Buckets basis hmatch hbk_valid
          (g4KeyOfMon k) (monExp k 0) (monExp k 1) mask hvg4 hte hm1
        rw [hmk, ← hv_eq] at hc; exact hc
    · have hmfb : (((mask >>> triIndex (monExp k 0 + monExp k 1) (monExp k 1)) &&& 1) == 1) = false :=
        Bool.eq_false_iff.mpr hm1
      simp only [hmfb, Bool.false_eq_true, ite_false] at heval; cases heval

abbrev S4PartSpec := Int × (Nat → SparseIntPoly) × List (Nat × List G4MonEntry) × List G4CheckEntry

theorem checkS4QCoverage_sound (s maxDegB maxDegQ : Nat) (F : ChunkedTriFactor)
    (reps : List MonKey6)
    (hreps_cov : ∀ k : MonKey6, isValidMonKey6 k = true → monDeg6 k ≤ 20 → k = s4CanonRep k → k ∈ reps)
    (parts : List S4PartSpec)
    (hparts : ∀ p ∈ parts,
      checkBucketsMatchBasis s p.2.2.1 p.2.1 = true ∧
      checkG4BucketsValid s maxDegB p.2.2.1 = true ∧
      (∀ e ∈ p.2.2.2, ∀ t ∈ e.2.2, t.1 < 231 →
        t.2 = exactMultiPairLane (fun i j => sumFin F.dim (fun r => F.getEntry i r * F.getEntry j r))
          e.2.1 t.1 (g4PairsForTarget p.2.2.1 e.1)))
    (qExpected : SparseIntPoly)
    (hchk : checkS4QCoverage maxDegQ reps (parts.map fun p => (p.1, p.2.2.1, p.2.2.2)) qExpected = true) :
    ∀ k : MonKey6, isValidMonKey6 k = true → monDeg6 k ≤ maxDegQ → k = s4CanonRep k →
      (parts.map fun (p : S4PartSpec) => MvPolynomial.C (p.1 : ℝ) * quadFormMvPoly s F p.2.1).sum.coeff (monToFinsupp k) =
        (polyCoeff qExpected k : ℝ) := by
  unfold checkS4QCoverage at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map] at hchk
  rcases hchk with ⟨⟨⟨⟨hmd, hsort⟩, hlen⟩, hplen⟩, hall⟩
  intro k hv hdk hrep
  have hk_mem := hreps_cov k hv (by omega) hrep
  have hk_chk := hall k hk_mem
  simp only [hdk, ite_true] at hk_chk
  have hfold : ∀ (ps : List S4PartSpec) (acc tot : Int),
      (∀ p ∈ ps,
        p.2.2.2.length ≤ 65536 ∧
        checkBucketsMatchBasis s p.2.2.1 p.2.1 = true ∧
        checkG4BucketsValid s maxDegB p.2.2.1 = true ∧
        (∀ e ∈ p.2.2.2, ∀ t ∈ e.2.2, t.1 < 231 →
          t.2 = exactMultiPairLane (fun i j => sumFin F.dim (fun r => F.getEntry i r * F.getEntry j r))
            e.2.1 t.1 (g4PairsForTarget p.2.2.1 e.1))) →
      (ps.map fun p => (p.1, p.2.2.1, buildG4CheckTree p.2.2.2, p.2.2.2.length)).foldl
        (s4FoldStep k) (some acc) = some tot →
      (tot : ℝ) = (acc : ℝ) +
        (ps.map fun (p : S4PartSpec) => MvPolynomial.C (p.1 : ℝ) * quadFormMvPoly s F p.2.1).sum.coeff (monToFinsupp k) := by
    intro ps; induction ps with
    | nil =>
      intro acc tot _ hf; simp only [List.map_nil, List.foldl_nil, Option.some.injEq] at hf; subst hf; simp
    | cons p tl ih =>
      intro acc tot hps hf
      rcases p with ⟨qm, bas, bkts, chks⟩
      simp only [List.map_cons, List.foldl_cons, s4FoldStep] at hf
      cases hev : evalPartCheckAtMon bkts (buildG4CheckTree chks) chks.length k with
      | none =>
        rw [hev] at hf
        have hnn : ∀ xs : List (Int × List (Nat × List G4MonEntry) × BTree G4CheckEntry × Nat),
            xs.foldl (s4FoldStep k) none = none := fun xs => by
          induction xs with | nil => rfl | cons _ _ ihx => exact ihx
        rw [hnn] at hf; cases hf
      | some v =>
        rw [hev] at hf
        have hp := hps (qm, bas, bkts, chks) (List.Mem.head tl)
        have hqv := evalPartCheckAtMon_sound s maxDegB F bkts bas chks hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 k hv (by omega) v hev
        have htl := ih (acc + qm * v) tot (fun q hq => hps q (List.Mem.tail _ hq)) hf
        simp only [List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          MvPolynomial.coeff_C_mul]
        rw [hqv, htl]; push_cast; ring
  have hmap_eq : (List.map (fun x => (x.1, x.2.1, buildG4CheckTree x.2.2, x.2.2.length))
      (List.map (fun p => (p.1, p.2.2.1, p.2.2.2)) parts)) =
      (parts.map (fun p => (p.1, p.2.2.1, buildG4CheckTree p.2.2.2, p.2.2.2.length))) := by
    rw [List.map_map]; rfl
  rw [hmap_eq] at hk_chk
  cases hres : (parts.map (fun p => (p.1, p.2.2.1, buildG4CheckTree p.2.2.2, p.2.2.2.length))).foldl
      (s4FoldStep k) (some (0 : Int)) with
  | none => rw [hres] at hk_chk; cases hk_chk
  | some tot =>
    rw [hres] at hk_chk
    have hteq : tot = lookupSortedTree (buildPolyBTree qExpected) qExpected.length k := beq_iff_eq.mp hk_chk
    have hlu := lookupSortedTree_sound qExpected k hsort hlen
    have hparts' : ∀ p ∈ parts,
        p.2.2.2.length ≤ 65536 ∧
        checkBucketsMatchBasis s p.2.2.1 p.2.1 = true ∧
        checkG4BucketsValid s maxDegB p.2.2.1 = true ∧
        (∀ e ∈ p.2.2.2, ∀ t ∈ e.2.2, t.1 < 231 →
          t.2 = exactMultiPairLane (fun i j => sumFin F.dim (fun r => F.getEntry i r * F.getEntry j r))
            e.2.1 t.1 (g4PairsForTarget p.2.2.1 e.1)) := fun p hp =>
      ⟨hplen (p.1, p.2.2.1, p.2.2.2) ⟨p, hp, rfl⟩, hparts p hp⟩
    have hf := hfold parts 0 tot hparts' hres
    rw [Int.cast_zero, zero_add] at hf
    rw [← hf, hteq, hlu]

/-! ## 4. Exact Polynomial Coverage for `C2` (`sos2_1/2`) & `C3` (`C3Sos_*`) -/

/-- Verify that `qExpected` matches `quadFormMvPoly s F basis` on ALL monomials with `e3=e4=e5=0` and deg `≤ maxDegQ`! -/
def checkC3QCoverage (maxDegQ : Nat)
    (g4Buckets : List (Nat × List G4MonEntry)) (checks : List G4CheckEntry)
    (qExpected : SparseIntPoly) : Bool :=
  let qTree := buildPolyBTree qExpected
  let qLen := qExpected.length
  let chkTree := buildG4CheckTree checks
  let chkLen := checks.length
  decide (maxDegQ ≤ 20) &&
  isSortedNoDup qExpected &&
  decide (qLen < 65536) &&
  decide (chkLen ≤ 65536) &&
  qExpected.all (fun (k, _) => isValidMonKey6 k && decide (monDeg6 k ≤ maxDegQ) &&
    decide (monExp k 3 = 0) && decide (monExp k 4 = 0) && decide (monExp k 5 = 0)) &&
  (List.range (maxDegQ + 1)).all fun e2 =>
    (List.range (maxDegQ - e2 + 1)).all fun e0 =>
      (List.range (maxDegQ - e2 - e0 + 1)).all fun e1 =>
        let k := e0 + (e1 <<< 8) + (e2 <<< 16)
        match evalPartCheckAtMon g4Buckets chkTree chkLen k with
        | some v => v == lookupSortedTree qTree qLen k
        | none => false

theorem checkC3QCoverage_sound (s maxDegB maxDegQ : Nat) (F : ChunkedTriFactor)
    (g4Buckets : List (Nat × List G4MonEntry)) (basis : Nat → SparseIntPoly)
    (checks : List G4CheckEntry) (qExpected : SparseIntPoly)
    (hdeg_rel : maxDegB + maxDegB ≤ maxDegQ)
    (hmatch : checkBucketsMatchBasis s g4Buckets basis = true)
    (hbk_valid : checkG4BucketsValid s maxDegB g4Buckets = true)
    (hb_deg : ∀ i < s, ∀ t ∈ basis i, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ maxDegB ∧
      monExp t.1 3 = 0 ∧ monExp t.1 4 = 0 ∧ monExp t.1 5 = 0)
    (hchks : ∀ e ∈ checks, ∀ t ∈ e.2.2, t.1 < 231 →
      t.2 = exactMultiPairLane (fun i j => sumFin F.dim (fun r => F.getEntry i r * F.getEntry j r))
        e.2.1 t.1 (g4PairsForTarget g4Buckets e.1))
    (hchk : checkC3QCoverage maxDegQ g4Buckets checks qExpected = true) :
    quadFormMvPoly s F basis = toMvPolyR qExpected := by
  unfold checkC3QCoverage at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hmd, hsort⟩, hlen⟩, hclen⟩, hq_ok⟩, hall⟩
  -- Support of `quadFormMvPoly` has deg ≤ maxDegQ and m 3 = m 4 = m 5 = 0
  have hq_supp_deg : ∀ m ∈ (quadFormMvPoly s F basis).support, ∑ r : Fin 6, m r ≤ maxDegQ := fun m hm =>
    le_trans (support_quadFormMvPoly_deg_le s F basis maxDegB
      (fun i hi t ht => ⟨(hb_deg i hi t ht).1, (hb_deg i hi t ht).2.1⟩) m hm) hdeg_rel
  have hq_supp_345 : ∀ m ∈ (quadFormMvPoly s F basis).support, m 3 = 0 ∧ m 4 = 0 ∧ m 5 = 0 := by
    have hbas345 : ∀ i < s, ∀ m ∈ (toMvPolyR (basis i)).support, m 3 = 0 ∧ m 4 = 0 ∧ m 5 = 0 := by
      intro i hi
      have hgen : ∀ (l : SparseIntPoly),
          (∀ t ∈ l, monExp t.1 3 = 0 ∧ monExp t.1 4 = 0 ∧ monExp t.1 5 = 0) →
          ∀ m ∈ (toMvPolyR l).support, m 3 = 0 ∧ m 4 = 0 ∧ m 5 = 0 := by
        intro l; induction l with
        | nil => intro _ m hm; simp [toMvPolyR] at hm
        | cons hd tl ih =>
          intro hl m hm; rcases hd with ⟨k', c'⟩
          have hhd := hl (k', c') (List.Mem.head tl)
          simp only [toMvPolyR] at hm
          rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
          · have hk := MvPolynomial.support_monomial_subset h1
            rw [Finset.mem_singleton] at hk; subst hk
            exact ⟨hhd.1, hhd.2.1, hhd.2.2⟩
          · exact ih (fun t ht => hl t (List.Mem.tail _ ht)) m h2
      exact hgen (basis i) (fun t ht => (hb_deg i hi t ht).2.2)
    have hmul345 : ∀ (p q : MvPolynomial (Fin 6) ℝ),
        (∀ m ∈ p.support, m 3 = 0 ∧ m 4 = 0 ∧ m 5 = 0) →
        (∀ m ∈ q.support, m 3 = 0 ∧ m 4 = 0 ∧ m 5 = 0) →
        ∀ m ∈ (p * q).support, m 3 = 0 ∧ m 4 = 0 ∧ m 5 = 0 := by
      intro p q hp hq m hm
      rcases Finset.mem_add.mp (MvPolynomial.support_mul p q hm) with ⟨a, ha, b, hb, rfl⟩
      have ha' := hp a ha; have hb' := hq b hb
      exact ⟨by simp [ha'.1, hb'.1], by simp [ha'.2.1, hb'.2.1], by simp [ha'.2.2, hb'.2.2]⟩
    have hsum345 : ∀ (S : Finset ℕ) (f : ℕ → MvPolynomial (Fin 6) ℝ),
        (∀ a ∈ S, ∀ m ∈ (f a).support, m 3 = 0 ∧ m 4 = 0 ∧ m 5 = 0) →
        ∀ m ∈ (∑ a ∈ S, f a).support, m 3 = 0 ∧ m 4 = 0 ∧ m 5 = 0 := by
      intro S f hS m hm
      rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨a, ha, hma⟩
      exact hS a ha m hma
    unfold quadFormMvPoly
    refine hsum345 (Finset.range s) _ fun i hi => hsum345 (Finset.range s) _ fun j hj => ?_
    have hC0 : ∀ m ∈ (MvPolynomial.C ((sumFin F.dim (fun k => F.getEntry i k * F.getEntry j k) : ℤ) : ℝ) :
        MvPolynomial (Fin 6) ℝ).support, m 3 = 0 ∧ m 4 = 0 ∧ m 5 = 0 := fun m hm => by
      rw [MvPolynomial.C_apply] at hm
      have := MvPolynomial.support_monomial_subset hm; rw [Finset.mem_singleton] at this; subst this; simp
    exact hmul345 _ _ hC0 (hmul345 _ _ (hbas345 i (Finset.mem_range.mp hi)) (hbas345 j (Finset.mem_range.mp hj)))
  have hqe_supp : ∀ m ∈ (toMvPolyR qExpected).support,
      ∑ r : Fin 6, m r ≤ maxDegQ ∧ m 3 = 0 ∧ m 4 = 0 ∧ m 5 = 0 := by
    have hgen : ∀ (l : SparseIntPoly),
        (∀ t ∈ l, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ maxDegQ ∧
          monExp t.1 3 = 0 ∧ monExp t.1 4 = 0 ∧ monExp t.1 5 = 0) →
        ∀ m ∈ (toMvPolyR l).support, ∑ r : Fin 6, m r ≤ maxDegQ ∧ m 3 = 0 ∧ m 4 = 0 ∧ m 5 = 0 := by
      intro l; induction l with
      | nil => intro _ m hm; simp [toMvPolyR] at hm
      | cons hd tl ih =>
        intro hl m hm; rcases hd with ⟨k', c'⟩
        have hhd := hl (k', c') (List.Mem.head tl)
        simp only [toMvPolyR] at hm
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
        · have hk := MvPolynomial.support_monomial_subset h1
          rw [Finset.mem_singleton] at hk; subst hk
          refine ⟨?_, hhd.2.2.1, hhd.2.2.2.1, hhd.2.2.2.2⟩
          simp only [Fin.sum_univ_six, monToFinsupp_apply]
          unfold monDeg6 at hhd; exact hhd.2.1
        · exact ih (fun t ht => hl t (List.Mem.tail _ ht)) m h2
    exact hgen qExpected (fun t ht => by
      have h := hq_ok t ht
      exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩)
  ext m
  by_cases hgood : ∑ r : Fin 6, m r ≤ maxDegQ ∧ m 3 = 0 ∧ m 4 = 0 ∧ m 5 = 0
  · rcases hgood with ⟨hmdeg, hm3, hm4, hm5⟩
    have hm_sum : m 0 + m 1 + m 2 ≤ maxDegQ := by
      simp only [Fin.sum_univ_six, hm3, hm4, hm5, add_zero] at hmdeg; exact hmdeg
    set k : MonKey6 := m 0 + (m 1 <<< 8) + (m 2 <<< 16)
    have hm_eq : m = monToFinsupp k := by
      ext r
      have h0 : monExp k 0 = m 0 := by
        unfold monExp k; simp [Nat.shiftLeft_eq]; omega
      have h1 : monExp k 1 = m 1 := by
        unfold monExp k; simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
      have h2 : monExp k 2 = m 2 := by
        unfold monExp k; simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
      have h3 : monExp k 3 = 0 := by
        unfold monExp k; simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
      have h4 : monExp k 4 = 0 := by
        unfold monExp k; simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
      have h5 : monExp k 5 = 0 := by
        unfold monExp k; simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
      fin_cases r <;> simp [monToFinsupp_apply, h0, h1, h2, h3, h4, h5, hm3, hm4, hm5]
    have hkv : isValidMonKey6 k = true := by
      unfold isValidMonKey6 k; simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
    have hkd : monDeg6 k ≤ 20 := by
      have : monDeg6 k = ∑ r : Fin 6, m r := by
        rw [hm_eq]; simp only [Fin.sum_univ_six, monToFinsupp_apply]; rfl
      omega
    have hk_chk := hall (m 2) (by omega) (m 0) (by omega) (m 1) (by omega)
    cases hev : evalPartCheckAtMon g4Buckets (buildG4CheckTree checks) checks.length k with
    | none => rw [hev] at hk_chk; cases hk_chk
    | some v =>
      rw [hev] at hk_chk
      have hveq : v = lookupSortedTree (buildPolyBTree qExpected) qExpected.length k := beq_iff_eq.mp hk_chk
      have hlu := lookupSortedTree_sound qExpected k hsort hlen
      have hqv := evalPartCheckAtMon_sound s maxDegB F g4Buckets basis checks hclen hmatch hbk_valid hchks k hkv hkd v hev
      have hcoeff_r := coeff_toMvPolyR qExpected (fun t ht => (hq_ok t ht).1.1.1.1) k hkv
      rw [hm_eq, hqv, hcoeff_r, hveq, hlu]
  · have h1 : (quadFormMvPoly s F basis).coeff m = 0 := by
      by_contra hne
      have hm := MvPolynomial.mem_support_iff.mpr hne
      exact hgood ⟨hq_supp_deg m hm, hq_supp_345 m hm⟩
    have h2 : (toMvPolyR qExpected).coeff m = 0 := by
      by_contra hne
      exact hgood (hqe_supp m (MvPolynomial.mem_support_iff.mpr hne))
    rw [h1, h2]

/-! ## 5. One-Line Shard Checkers (`checkG4Shard1` / `checkG4Shard5`) -/

theorem exactMultiPairLane_congr_of_inBounds (dim : Nat) (M1 M2 : Nat → Nat → Int)
    (hMeq : ∀ i j, i < dim → j < dim → M1 i j = M2 i j)
    (canonMask ln : Nat) (pairs : List (Nat × List G4MonEntry × List G4MonEntry))
    (hin : ∀ p ∈ pairs,
      (∀ e ∈ p.2.1, ∀ rc ∈ e.2.2, rc.1 < dim) ∧
      (∀ e ∈ p.2.2, ∀ rc ∈ e.2.2, rc.1 < dim)) :
    exactMultiPairLane M1 canonMask ln pairs = exactMultiPairLane M2 canonMask ln pairs := by
  have hpair : ∀ (mult : Nat) (b1 b2 : List G4MonEntry),
      (∀ e ∈ b1, ∀ rc ∈ e.2.2, rc.1 < dim) →
      (∀ e ∈ b2, ∀ rc ∈ e.2.2, rc.1 < dim) →
      exactBucketPairLane M1 mult canonMask ln b1 b2 = exactBucketPairLane M2 mult canonMask ln b1 b2 := by
    intro mult b1 b2 hb1 hb2
    have hfold_eq : ∀ {α β : Type} (f1 f2 : β → α → β) (l : List α) (acc : β),
        (∀ x ∈ l, ∀ a, f1 a x = f2 a x) → l.foldl f1 acc = l.foldl f2 acc := by
      intro α β f1 f2 l; induction l with
      | nil => intro acc _; rfl
      | cons x xs ih =>
        intro acc h; simp only [List.foldl_cons, h x (List.Mem.head xs) acc]
        exact ih _ (fun y hy => h y (List.Mem.tail _ hy))
    have hps : ∀ (cp1 cp2 : List (Nat × Int)),
        (∀ rc ∈ cp1, rc.1 < dim) → (∀ rc ∈ cp2, rc.1 < dim) →
        exactPairSum M1 cp1 cp2 = exactPairSum M2 cp1 cp2 := fun cp1 cp2 h1 h2 => by
      unfold exactPairSum
      refine hfold_eq _ _ cp1 0 fun rc1 hrc1 a1 => ?_
      rcases rc1 with ⟨a, c1⟩; dsimp only; congr 1
      refine hfold_eq _ _ cp2 0 fun rc2 hrc2 a2 => ?_
      rcases rc2 with ⟨b, c2⟩; dsimp only
      rw [hMeq a b (h1 _ hrc1) (h2 _ hrc2)]
    unfold exactBucketPairLane
    refine hfold_eq _ _ b2 0 fun e2 he2 a2 => ?_
    rcases e2 with ⟨e02, e12, colP2⟩
    refine hfold_eq _ _ b1 a2 fun e1 he1 a1 => ?_
    rcases e1 with ⟨e01, e11, colP1⟩
    dsimp only
    rw [hps colP1 colP2 (hb1 _ he1) (hb2 _ he2)]
  have hgen : ∀ (ps : List (Nat × List G4MonEntry × List G4MonEntry)) (acc : Int),
      (∀ p ∈ ps, (∀ e ∈ p.2.1, ∀ rc ∈ e.2.2, rc.1 < dim) ∧ (∀ e ∈ p.2.2, ∀ rc ∈ e.2.2, rc.1 < dim)) →
      ps.foldl (fun a (m, b1, b2) => a + exactBucketPairLane M1 m canonMask ln b1 b2) acc =
      ps.foldl (fun a (m, b1, b2) => a + exactBucketPairLane M2 m canonMask ln b1 b2) acc := by
    intro ps; induction ps with
    | nil => intro acc _; rfl
    | cons p tl ih =>
      intro acc hps; rcases p with ⟨m, b1, b2⟩
      have hp := hps (m, b1, b2) (List.Mem.head tl)
      simp only [List.foldl_cons, hpair m b1 b2 hp.1 hp.2]
      exact ih _ (fun q hq => hps q (List.Mem.tail _ hq))
  exact hgen pairs 0 hin

theorem g4PairsForTarget_inBounds (dim maxDegB : Nat) (g4Buckets : List (Nat × List G4MonEntry))
    (hbk : checkG4BucketsValid dim maxDegB g4Buckets = true) (targetG4Key : Nat) :
    ∀ p ∈ g4PairsForTarget g4Buckets targetG4Key,
      (∀ e ∈ p.2.1, ∀ rc ∈ e.2.2, rc.1 < dim) ∧
      (∀ e ∈ p.2.2, ∀ rc ∈ e.2.2, rc.1 < dim) := by
  unfold checkG4BucketsValid at hbk
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hbk
  have hbk' := hbk.2
  intro p hp
  unfold g4PairsForTarget at hp
  rcases List.mem_flatMap.mp hp with ⟨b1, hb1, hp1⟩
  rcases List.mem_filterMap.mp hp1 with ⟨b2, hb2, hp2⟩
  rcases b1 with ⟨k1, e1⟩; rcases b2 with ⟨k2, e2⟩
  dsimp only at hp2
  by_cases hsum : (k1 + k2 == targetG4Key) = true
  · simp only [hsum, ite_true, Option.some.injEq] at hp2; subst hp2
    exact ⟨fun e he rc hrc => (hbk' (k1, e1) hb1).2 e he |>.2 rc hrc,
           fun e he rc hrc => (hbk' (k2, e2) hb2).2 e he |>.2 rc hrc⟩
  · simp only [hsum, ite_false, reduceCtorEq] at hp2

/-- Check strictly ascending `g4Key` order on `g4Buckets` (checked ONCE per shard in `O(B)`). -/
def isStrictG4Buckets : List (Nat × List G4MonEntry) → Bool
  | [] => true
  | (k, _) :: rest => go k rest
where
  go : Nat → List (Nat × List G4MonEntry) → Bool
    | _, [] => true
    | prev, (k, _) :: rest => decide (prev < k) && go k rest

private theorem isStrictG4Buckets_pairwise (bs : List (Nat × List G4MonEntry))
    (h : isStrictG4Buckets bs = true) :
    bs.Pairwise (fun a b => a.1 < b.1) := by
  have hgo : ∀ (prev : Nat) (l : List (Nat × List G4MonEntry)),
      isStrictG4Buckets.go prev l = true →
      (∀ x ∈ l, prev < x.1) ∧ l.Pairwise (fun a b => a.1 < b.1) := by
    intro prev l; induction l generalizing prev with
    | nil => intro _; exact ⟨by simp, List.Pairwise.nil⟩
    | cons hd tl ih =>
      intro h'; rcases hd with ⟨k, e⟩
      unfold isStrictG4Buckets.go at h'
      have hsp := Bool.and_eq_true _ _ |>.mp h'
      have hlt : prev < k := of_decide_eq_true hsp.1
      have hrec := ih k hsp.2
      refine ⟨fun x hx => ?_, List.pairwise_cons.mpr ⟨hrec.1, hrec.2⟩⟩
      rcases List.mem_cons.mp hx with rfl | htl
      · exact hlt
      · exact Nat.lt_trans hlt (hrec.1 x htl)
  cases bs with
  | nil => exact List.Pairwise.nil
  | cons hd tl =>
    rcases hd with ⟨k, e⟩
    unfold isStrictG4Buckets at h
    have hrec := hgo k tl h
    exact List.pairwise_cons.mpr ⟨hrec.1, hrec.2⟩

/-- `O(B)` two-pointer pair finder on ascending `l1` and descending `l2`
    (replaces `O(B^2)` `g4PairsForTarget` with an exact `~700×` faster linear scan!). -/
def g4PairsTwoPtrAux (tgt : Nat) :
    List (Nat × List G4MonEntry) → List (Nat × List G4MonEntry) →
    List (Nat × List G4MonEntry × List G4MonEntry)
  | [], _ => []
  | _, [] => []
  | (k1, e1) :: r1, (k2, e2) :: r2 =>
    if k1 + k2 == tgt then (1, e1, e2) :: g4PairsTwoPtrAux tgt r1 r2
    else if k1 + k2 < tgt then g4PairsTwoPtrAux tgt r1 ((k2, e2) :: r2)
    else g4PairsTwoPtrAux tgt ((k1, e1) :: r1) r2

private theorem filterMap_eq_nil_of_ne (tgt k1 : Nat) (e1 : List G4MonEntry)
    (l : List (Nat × List G4MonEntry))
    (hne : ∀ y ∈ l, k1 + y.1 ≠ tgt) :
    (l.filterMap fun (k2, e2) => if k1 + k2 == tgt then some (1, e1, e2) else none) = [] := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k2, e2⟩
    have h1 : k1 + k2 ≠ tgt := hne (k2, e2) (List.Mem.head tl)
    have hbf : (k1 + k2 == tgt) = false := beq_false_of_ne h1
    simp only [List.filterMap_cons, hbf, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun y hy => hne y (List.Mem.tail _ hy))

private theorem g4PairsTwoPtrAux_eq (tgt : Nat)
    (l1 l2 : List (Nat × List G4MonEntry))
    (h1 : l1.Pairwise (fun a b => a.1 < b.1))
    (h2 : l2.Pairwise (fun a b => b.1 < a.1)) :
    g4PairsTwoPtrAux tgt l1 l2 =
      l1.flatMap fun (k1, e1) =>
        l2.reverse.filterMap fun (k2, e2) =>
          if k1 + k2 == tgt then some (1, e1, e2) else none := by
  induction l1, l2 using g4PairsTwoPtrAux.induct tgt with
  | case1 l2 => simp [g4PairsTwoPtrAux]
  | case2 a r1 => simp [g4PairsTwoPtrAux]
  | case3 k1 e1 r1 k2 e2 r2 heq ih =>
    have h1' := List.pairwise_cons.mp h1
    have h2' := List.pairwise_cons.mp h2
    have hsum : k1 + k2 = tgt := beq_iff_eq.mp heq
    unfold g4PairsTwoPtrAux; simp only [heq, ↓reduceIte]
    rw [ih h1'.2 h2'.2, List.flatMap_cons, List.reverse_cons, List.filterMap_append]
    have hr2_nil : (r2.reverse.filterMap fun (k', e') => if k1 + k' == tgt then some (1, e1, e') else none) = [] :=
      filterMap_eq_nil_of_ne tgt k1 e1 r2.reverse fun y hy => by
        have := h2'.1 y (List.mem_reverse.mp hy); omega
    rw [hr2_nil, List.nil_append]
    simp only [List.filterMap_cons, heq, ↓reduceIte, List.filterMap_nil, List.singleton_append]
    congr 1
    refine List.flatMap_congr fun x hx => ?_
    rcases x with ⟨kx, ex⟩
    have hkx : k1 < kx := h1'.1 (kx, ex) hx
    have hbf : (kx + k2 == tgt) = false := beq_false_of_ne (by omega)
    simp only [List.filterMap_append, List.filterMap_cons, hbf, Bool.false_eq_true, ↓reduceIte, List.filterMap_nil, List.append_nil]
  | case4 k1 e1 r1 k2 e2 r2 hne hlt ih =>
    have h1' := List.pairwise_cons.mp h1
    have h2' := List.pairwise_cons.mp h2
    unfold g4PairsTwoPtrAux; simp only [hne, hlt, Bool.false_eq_true, ↓reduceIte]
    rw [ih h1'.2 h2, List.flatMap_cons]
    have hnil : (((k2, e2) :: r2).reverse.filterMap fun (k', e') => if k1 + k' == tgt then some (1, e1, e') else none) = [] :=
      filterMap_eq_nil_of_ne tgt k1 e1 ((k2, e2) :: r2).reverse fun y hy => by
        rcases List.mem_cons.mp (List.mem_reverse.mp hy) with rfl | hyr
        · omega
        · have := h2'.1 y hyr; omega
    rw [hnil, List.nil_append]
  | case5 k1 e1 r1 k2 e2 r2 hne hnotlt ih =>
    have h1' := List.pairwise_cons.mp h1
    have h2' := List.pairwise_cons.mp h2
    have hgt : tgt < k1 + k2 := by
      have hne' : k1 + k2 ≠ tgt := fun h => hne (beq_iff_eq.mpr h)
      omega
    unfold g4PairsTwoPtrAux; simp only [hne, hnotlt, Bool.false_eq_true, ↓reduceIte]
    rw [ih h1 h2'.2]
    refine List.flatMap_congr fun x hx => ?_
    rcases x with ⟨kx, ex⟩
    have hkx : k1 ≤ kx := by
      rcases List.mem_cons.mp hx with h | h
      · cases h; exact Nat.le_refl _
      · exact Nat.le_of_lt (h1'.1 (kx, ex) h)
    have hbf : (kx + k2 == tgt) = false := beq_false_of_ne (by omega)
    simp only [List.reverse_cons, List.filterMap_append, List.filterMap_cons, hbf, Bool.false_eq_true, ↓reduceIte, List.filterMap_nil, List.append_nil]

private theorem g4PairsTwoPtr_eq (bs : List (Nat × List G4MonEntry))
    (hstrict : isStrictG4Buckets bs = true) (tgt : Nat) :
    g4PairsTwoPtrAux tgt bs bs.reverse = g4PairsForTarget bs tgt := by
  have h1 := isStrictG4Buckets_pairwise bs hstrict
  have h2 : bs.reverse.Pairwise (fun a b => b.1 < a.1) := List.pairwise_reverse.mpr h1
  have h := g4PairsTwoPtrAux_eq tgt bs bs.reverse h1 h2
  simpa [g4PairsForTarget, List.reverse_reverse] using h

def checkG4Shard1 (W_M W_out dim maxM maxDeg : Nat) (mCols : BTree SignedBand)
    (g4Buckets : List (Nat × List G4MonEntry)) (entries : List G4CheckEntry) : Bool :=
  let rev := g4Buckets.reverse
  isStrictG4Buckets g4Buckets &&
  entries.all fun (g4Key, mask, tgts) =>
    checkG4MultiPair1Safe W_M W_out dim maxM maxDeg mask mCols (g4PairsTwoPtrAux g4Key g4Buckets rev) tgts

theorem checkG4Shard1_sound (W_M W_out maxDegB maxM maxDeg : Nat) (F : ChunkedTriFactor)
    (mCols : BTree SignedBand) (g4Buckets : List (Nat × List G4MonEntry)) (entries : List G4CheckEntry)
    (hbk : checkG4BucketsValid F.dim maxDegB g4Buckets = true)
    (hmB : ∀ b, b < F.dim → checkBandExactPacked W_M F.dim maxM (mCols.get b F.dim) = true)
    (hMeq : ∀ i j, i < F.dim → j < F.dim →
      (mCols.get j F.dim).lane W_M i = sumFin F.dim (fun r => F.getEntry i r * F.getEntry j r))
    (hchk : checkG4Shard1 W_M W_out F.dim maxM maxDeg mCols g4Buckets entries = true) :
    ∀ e ∈ entries, ∀ t ∈ e.2.2, t.1 < 231 →
      t.2 = exactMultiPairLane (fun i j => sumFin F.dim (fun r => F.getEntry i r * F.getEntry j r))
        e.2.1 t.1 (g4PairsForTarget g4Buckets e.1) := by
  unfold checkG4Shard1 at hchk
  have hsp := Bool.and_eq_true _ _ |>.mp hchk
  have hstrict := hsp.1
  have hall := List.all_eq_true.mp hsp.2
  intro e he t ht hlt
  rcases e with ⟨g4Key, mask, tgts⟩
  have hpeq := g4PairsTwoPtr_eq g4Buckets hstrict g4Key
  have hechk := hall (g4Key, mask, tgts) he
  dsimp only at hechk ⊢
  rw [hpeq] at hechk
  have h1 := checkG4MultiPair1Safe_sound W_M W_out F.dim maxM maxDeg mask mCols
    (g4PairsForTarget g4Buckets g4Key) tgts hmB hechk t ht hlt
  rw [h1]
  exact exactMultiPairLane_congr_of_inBounds F.dim _ _ hMeq mask t.1 _
    (g4PairsForTarget_inBounds F.dim maxDegB g4Buckets hbk g4Key)

def checkG4Shard5 (W_M W_out dim maxM maxDeg : Nat) (mCols : BTree BandVec5)
    (g4Buckets : List (Nat × List G4MonEntry)) (entries : List G4CheckEntry) : Bool :=
  let rev := g4Buckets.reverse
  isStrictG4Buckets g4Buckets &&
  entries.all fun (g4Key, mask, tgts) =>
    checkG4MultiPair5Safe W_M W_out dim maxM maxDeg mask mCols (g4PairsTwoPtrAux g4Key g4Buckets rev) tgts

theorem checkG4Shard5_sound (W_M W_out maxDegB maxM maxDeg : Nat) (F : ChunkedTriFactor)
    (mCols : BTree BandVec5) (g4Buckets : List (Nat × List G4MonEntry)) (entries : List G4CheckEntry)
    (hdim : F.dim ≤ 1280)
    (hbk : checkG4BucketsValid F.dim maxDegB g4Buckets = true)
    (hmB : ∀ b, b < F.dim → checkBandVec5ExactPacked W_M maxM (mCols.get b F.dim) = true)
    (hMeq : ∀ i j, i < F.dim → j < F.dim →
      (mCols.get j F.dim).getRow W_M i = sumFin F.dim (fun r => F.getEntry i r * F.getEntry j r))
    (hchk : checkG4Shard5 W_M W_out F.dim maxM maxDeg mCols g4Buckets entries = true) :
    ∀ e ∈ entries, ∀ t ∈ e.2.2, t.1 < 231 →
      t.2 = exactMultiPairLane (fun i j => sumFin F.dim (fun r => F.getEntry i r * F.getEntry j r))
        e.2.1 t.1 (g4PairsForTarget g4Buckets e.1) := by
  unfold checkG4Shard5 at hchk
  have hsp := Bool.and_eq_true _ _ |>.mp hchk
  have hstrict := hsp.1
  have hall := List.all_eq_true.mp hsp.2
  intro e he t ht hlt
  rcases e with ⟨g4Key, mask, tgts⟩
  have hpeq := g4PairsTwoPtr_eq g4Buckets hstrict g4Key
  have hechk := hall (g4Key, mask, tgts) he
  dsimp only at hechk ⊢
  rw [hpeq] at hechk
  have h1 := checkG4MultiPair5Safe_sound W_M W_out F.dim maxM maxDeg mask mCols
    (g4PairsForTarget g4Buckets g4Key) tgts hdim hmB hechk t ht hlt
  rw [h1]
  exact exactMultiPairLane_congr_of_inBounds F.dim _ _ hMeq mask t.1 _
    (g4PairsForTarget_inBounds F.dim maxDegB g4Buckets hbk g4Key)

/-! ## 6. Exact `C3` Zonal Contraction (`contractC3A` / `contractC3B`) -/

def contractC3A (aTotal : List (Ev4 × List (ℕ × ℤ))) (sA : List (Ev4 × SparseIntPoly)) : SparseIntPoly :=
  aTotal.foldl (fun acc (ev4, tgt) =>
    match sA.find? (fun e => e.1 == ev4) with
    | some (_, sp) => addPoly acc (mulPoly (embedPoly1To6 2 tgt) sp)
    | none => acc) []

def contractC3B (bTotal : List (Ev4 × List (ℕ × ℕ × ℤ))) (sB : List (Ev4 × SparseIntPoly)) : SparseIntPoly :=
  bTotal.foldl (fun acc (ev4, tgt) =>
    match sB.find? (fun e => e.1 == ev4) with
    | some (_, sp) => addPoly acc (mulPoly (embedPoly2To6 0 1 tgt) sp)
    | none => acc) []

theorem evalPoly6R_embedPoly1To6_2 (p : List (ℕ × ℤ)) (x : Fin 6 → ℝ)
    (h256 : ∀ t ∈ p, t.1 < 256) :
    evalPoly6R (embedPoly1To6 2 p) x = evalPoly1R p (x 2) := by
  induction p with
  | nil => simp [embedPoly1To6, evalPoly6R, evalPoly1R]
  | cons hd tl ih =>
    rcases hd with ⟨e, c⟩
    have he : e < 256 := h256 (e, c) (List.Mem.head tl)
    have htl := ih (fun t ht => h256 t (List.Mem.tail _ ht))
    simp only [embedPoly1To6, List.map_cons, evalPoly6R, evalPoly1R]
    unfold embedPoly1To6 at htl; rw [htl]; congr 1; congr 1
    unfold evalMon6R
    have h0 : monExp (e <<< 16) 0 = 0 := by unfold monExp; simp [Nat.shiftLeft_eq]; omega
    have h1 : monExp (e <<< 16) 1 = 0 := by unfold monExp; simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
    have h2 : monExp (e <<< 16) 2 = e := by unfold monExp; simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
    have h3 : monExp (e <<< 16) 3 = 0 := by unfold monExp; simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
    have h4 : monExp (e <<< 16) 4 = 0 := by unfold monExp; simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
    have h5 : monExp (e <<< 16) 5 = 0 := by unfold monExp; simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
    simp [show 8 * 2 = 16 from rfl, h0, h1, h2, h3, h4, h5]

theorem evalPoly6R_contractC3A (aTotal : List (Ev4 × List (ℕ × ℤ))) (sA : List (Ev4 × SparseIntPoly))
    (x : Fin 6 → ℝ) (f : Ev4 → ℝ)
    (hs : ∀ e ∈ sA, evalPoly6R e.2 x = f e.1 ∧ ∀ u ∈ e.2, isValidMonKey6 u.1 = true ∧ monDeg6 u.1 ≤ 20)
    (ha : ∀ a ∈ aTotal, (∀ t ∈ a.2, t.1 ≤ 20) ∧ (sA.find? fun e => e.1 == a.1).isSome = true) :
    evalPoly6R (contractC3A aTotal sA) x =
      (aTotal.map fun (ev4, tgt) => evalPoly1R tgt (x 2) * f ev4).sum := by
  have hgen : ∀ (l : List (Ev4 × List (ℕ × ℤ))) (acc : SparseIntPoly),
      (∀ a ∈ l, (∀ t ∈ a.2, t.1 ≤ 20) ∧ (sA.find? fun e => e.1 == a.1).isSome = true) →
      evalPoly6R (l.foldl (fun a (ev4, tgt) =>
        match sA.find? (fun e => e.1 == ev4) with
        | some (_, sp) => addPoly a (mulPoly (embedPoly1To6 2 tgt) sp)
        | none => a) acc) x =
      evalPoly6R acc x + (l.map fun (ev4, tgt) => evalPoly1R tgt (x 2) * f ev4).sum := by
    intro l; induction l with
    | nil => intro acc _; simp
    | cons hd tl ih =>
      intro acc hl; rcases hd with ⟨ev4, tgt⟩
      have hhd := hl (ev4, tgt) (List.Mem.head tl)
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      cases hfd : sA.find? (fun e => e.1 == ev4) with
      | none => rw [hfd] at hhd; simp at hhd
      | some ent =>
        rcases ent with ⟨ek, sp⟩
        have hmem := List.mem_of_find?_eq_some hfd
        have hek : ek = ev4 := beq_iff_eq.mp (by simpa using List.find?_some hfd)
        have hsp := hs (ek, sp) hmem
        have hno : ∀ t ∈ embedPoly1To6 2 tgt, ∀ u ∈ sp, noByteOverflow t.1 u.1 = true := by
          intro t ht u hu
          rcases List.mem_map.mp ht with ⟨⟨e, c⟩, hec, rfl⟩
          have he20 : e ≤ 20 := hhd.1 (e, c) hec
          have huv := (hsp.2 u hu).1
          have hu20 := (hsp.2 u hu).2
          have hv1 : isValidMonKey6 (e <<< 16) = true := by
            unfold isValidMonKey6; simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
          have hm0 : monExp (e <<< 16) 0 = 0 := by unfold monExp; simp [Nat.shiftLeft_eq]; omega
          have hm1 : monExp (e <<< 16) 1 = 0 := by unfold monExp; simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
          have hm2 : monExp (e <<< 16) 2 = e := by unfold monExp; simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
          have hm3 : monExp (e <<< 16) 3 = 0 := by unfold monExp; simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
          have hm4 : monExp (e <<< 16) 4 = 0 := by unfold monExp; simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
          have hm5 : monExp (e <<< 16) 5 = 0 := by unfold monExp; simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
          dsimp only; unfold noByteOverflow; unfold monDeg6 at hu20
          simp only [show 8 * 2 = 16 from rfl, hv1, huv, hm0, hm1, hm2, hm3, hm4, hm5, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨⟨⟨⟨⟨trivial, trivial⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
        rw [ih _ (fun a ha' => hl a (List.Mem.tail _ ha')), evalPoly6R_addPoly,
            evalPoly6R_mulPoly _ _ x hno, evalPoly6R_embedPoly1To6_2 tgt x (fun t ht => by have := hhd.1 t ht; omega),
            hsp.1, hek]
        ring
  simpa [contractC3A, evalPoly6R] using hgen aTotal [] ha

theorem evalPoly6R_contractC3B (bTotal : List (Ev4 × List (ℕ × ℕ × ℤ))) (sB : List (Ev4 × SparseIntPoly))
    (x : Fin 6 → ℝ) (f : Ev4 → ℝ)
    (hs : ∀ e ∈ sB, evalPoly6R e.2 x = f e.1 ∧ ∀ u ∈ e.2, isValidMonKey6 u.1 = true ∧ monDeg6 u.1 ≤ 20)
    (hb : ∀ b ∈ bTotal, (∀ t ∈ b.2, t.1 ≤ 20 ∧ t.2.1 ≤ 20) ∧ (sB.find? fun e => e.1 == b.1).isSome = true) :
    evalPoly6R (contractC3B bTotal sB) x =
      (bTotal.map fun (ev4, tgt) => evalPoly2R (x 0) (x 1) tgt * f ev4).sum := by
  have hgen : ∀ (l : List (Ev4 × List (ℕ × ℕ × ℤ))) (acc : SparseIntPoly),
      (∀ b ∈ l, (∀ t ∈ b.2, t.1 ≤ 20 ∧ t.2.1 ≤ 20) ∧ (sB.find? fun e => e.1 == b.1).isSome = true) →
      evalPoly6R (l.foldl (fun a (ev4, tgt) =>
        match sB.find? (fun e => e.1 == ev4) with
        | some (_, sp) => addPoly a (mulPoly (embedPoly2To6 0 1 tgt) sp)
        | none => a) acc) x =
      evalPoly6R acc x + (l.map fun (ev4, tgt) => evalPoly2R (x 0) (x 1) tgt * f ev4).sum := by
    intro l; induction l with
    | nil => intro acc _; simp
    | cons hd tl ih =>
      intro acc hl; rcases hd with ⟨ev4, tgt⟩
      have hhd := hl (ev4, tgt) (List.Mem.head tl)
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      cases hfd : sB.find? (fun e => e.1 == ev4) with
      | none => rw [hfd] at hhd; simp at hhd
      | some ent =>
        rcases ent with ⟨ek, sp⟩
        have hmem := List.mem_of_find?_eq_some hfd
        have hek : ek = ev4 := beq_iff_eq.mp (by simpa using List.find?_some hfd)
        have hsp := hs (ek, sp) hmem
        have hno : ∀ t ∈ embedPoly2To6 0 1 tgt, ∀ u ∈ sp, noByteOverflow t.1 u.1 = true := by
          intro t ht u hu
          rcases List.mem_map.mp ht with ⟨⟨e0, e1, c⟩, hec, rfl⟩
          have he0 : e0 ≤ 20 := (hhd.1 (e0, e1, c) hec).1
          have he1 : e1 ≤ 20 := (hhd.1 (e0, e1, c) hec).2
          have huv := (hsp.2 u hu).1
          have hu20 := (hsp.2 u hu).2
          have hv1 : isValidMonKey6 ((e0 <<< 0) + (e1 <<< 8)) = true := by
            unfold isValidMonKey6; simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
          have hm0 : monExp ((e0 <<< 0) + (e1 <<< 8)) 0 = e0 := by unfold monExp; simp [Nat.shiftLeft_eq]; omega
          have hm1 : monExp ((e0 <<< 0) + (e1 <<< 8)) 1 = e1 := by unfold monExp; simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
          have hm2 : monExp ((e0 <<< 0) + (e1 <<< 8)) 2 = 0 := by unfold monExp; simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
          have hm3 : monExp ((e0 <<< 0) + (e1 <<< 8)) 3 = 0 := by unfold monExp; simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
          have hm4 : monExp ((e0 <<< 0) + (e1 <<< 8)) 4 = 0 := by unfold monExp; simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
          have hm5 : monExp ((e0 <<< 0) + (e1 <<< 8)) 5 = 0 := by unfold monExp; simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
          dsimp only; unfold noByteOverflow; unfold monDeg6 at hu20
          simp only [show 8 * 0 = 0 from rfl, show 8 * 1 = 8 from rfl, hv1, huv, hm0, hm1, hm2, hm3, hm4, hm5, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨⟨⟨⟨⟨trivial, trivial⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
        rw [ih _ (fun b hb' => hl b (List.Mem.tail _ hb')), evalPoly6R_addPoly,
            evalPoly6R_mulPoly _ _ x hno,
            evalPoly6R_embedPoly2To6_01 tgt (fun t ht => ⟨by have := (hhd.1 t ht).1; omega, by have := (hhd.1 t ht).2; omega⟩) x,
            hsp.1, hek]
        ring
  simpa [contractC3B, evalPoly6R] using hgen bTotal [] hb

/-! ## 7. Convenience Evaluation Bridges & Parallel-Sharded `checkSPow4Table` -/

theorem evalPoly6R_eq_of_sparsePolyEq (p q : SparseIntPoly)
    (h : sparsePolyEq p q = true) (x : Fin 6 → ℝ) :
    evalPoly6R p x = evalPoly6R q x := by
  rw [← eval_toMvPolyR, ← eval_toMvPolyR, toMvPolyR_eq_of_sparsePolyEq p q h]

theorem evalPoly6R_embedPoly1To6_0 (p : List (ℕ × ℤ))
    (hdeg : ∀ t ∈ p, t.1 < 256) (x : Fin 6 → ℝ) :
    evalPoly6R (embedPoly1To6 0 p) x = evalPoly1R p (x 0) :=
  evalPoly6R_embedPoly1To6 0 (by decide) p hdeg x

/-- Single-entry predicate matching `checkSPow4Table` for parallel sharding of `sBase3B` & `sBase4`. -/
def checkSPow4Entry (maxDeg : Nat) (L0 L1 L2 L3 : SparseIntPoly)
    (tbl : List ((ℕ × ℕ × ℕ × ℕ) × SparseIntPoly))
    (entry : (ℕ × ℕ × ℕ × ℕ) × SparseIntPoly) : Bool :=
  let ((e0, e1, e2, e3), P) := entry
  let lookup (k : ℕ × ℕ × ℕ × ℕ) : Option SparseIntPoly :=
    (tbl.find? fun e => e.1 == k).map Prod.snd
  checkPolyDegLe maxDeg P &&
  if e0 == 0 && e1 == 0 && e2 == 0 && e3 == 0 then
    sparsePolyEq P [(0, 1)]
  else if e0 > 0 then
    match lookup (e0 - 1, e1, e2, e3) with
    | some Q => sparsePolyEq P (mulPoly Q L0)
    | none => false
  else if e1 > 0 then
    match lookup (e0, e1 - 1, e2, e3) with
    | some Q => sparsePolyEq P (mulPoly Q L1)
    | none => false
  else if e2 > 0 then
    match lookup (e0, e1, e2 - 1, e3) with
    | some Q => sparsePolyEq P (mulPoly Q L2)
    | none => false
  else
    match lookup (e0, e1, e2, e3 - 1) with
    | some Q => sparsePolyEq P (mulPoly Q L3)
    | none => false

theorem checkSPow4Table_of_chunks (maxDeg : Nat) (L0 L1 L2 L3 : SparseIntPoly)
    (chunks : List (List ((ℕ × ℕ × ℕ × ℕ) × SparseIntPoly)))
    (hdeg : maxDeg ≤ 20)
    (hlin : checkPolyDegLe 1 L0 && checkPolyDegLe 1 L1 && checkPolyDegLe 1 L2 && checkPolyDegLe 1 L3 = true)
    (hchunks : ∀ c ∈ chunks, c.all (checkSPow4Entry maxDeg L0 L1 L2 L3 chunks.flatten) = true) :
    checkSPow4Table maxDeg L0 L1 L2 L3 chunks.flatten = true := by
  unfold checkSPow4Table
  have hall : chunks.flatten.all (checkSPow4Entry maxDeg L0 L1 L2 L3 chunks.flatten) = true := by
    rw [List.all_eq_true]; intro e he
    rcases List.mem_flatten.mp he with ⟨c, hc, hec⟩
    exact List.all_eq_true.mp (hchunks c hc) e hec
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hdeg, hlin⟩, hall⟩

/-- Lockstep chunk-append theorem for `checkS4PrefConvOverReps`, enabling parallel sharding of
    high-degree `PrefMul` blocks across all 255 cores! -/
theorem checkS4PrefConvOverReps_append (pre : SparseIntPoly) (qTree : BTree (MonKey6 × Int))
    (qSz maxDegQ : Nat)
    (r1 r2 : List MonKey6) (o1 o2 : SparseIntPoly) (h1 h2 : List (List Nat))
    (hr1 : checkS4PrefConvOverReps pre qTree qSz maxDegQ r1 o1 h1 = true)
    (hr2 : checkS4PrefConvOverReps pre qTree qSz maxDegQ r2 o2 h2 = true)
    (hsep : ∀ k ∈ r1, ∀ t ∈ o2, t.1 ≠ k) :
    checkS4PrefConvOverReps pre qTree qSz maxDegQ (r1 ++ r2) (o1 ++ o2) (h1 ++ h2) = true := by
  induction r1 generalizing o1 h1 with
  | nil =>
    cases o1 with
    | cons _ _ => unfold checkS4PrefConvOverReps at hr1; cases hr1
    | nil =>
      cases h1 with
      | cons _ _ => unfold checkS4PrefConvOverReps at hr1; cases hr1
      | nil => simpa using hr2
  | cons mk rrest ih =>
    cases h1 with
    | nil => unfold checkS4PrefConvOverReps at hr1; cases hr1
    | cons hs hrest =>
      have hsep_tl : ∀ k ∈ rrest, ∀ t ∈ o2, t.1 ≠ k := fun k hk t ht => hsep k (List.Mem.tail _ hk) t ht
      cases o1 with
      | nil =>
        unfold checkS4PrefConvOverReps at hr1
        have hsp := Bool.and_eq_true _ _ |>.mp hr1
        simp only [List.cons_append, List.nil_append]
        unfold checkS4PrefConvOverReps
        cases ho2 : o2 with
        | nil =>
          simp only [Bool.and_eq_true]
          have hih := ih [] hrest hsp.2 hsep_tl
          simpa [ho2] using And.intro hsp.1 hih
        | cons o2hd o2tl =>
          rcases o2hd with ⟨mk', exp_v⟩
          have hne : mk' ≠ mk := hsep mk (List.Mem.head _) (mk', exp_v) (by rw [ho2]; exact List.Mem.head _)
          have hbf : (mk' == mk) = false := beq_false_of_ne hne
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
          have hih := ih [] hrest hsp.2 hsep_tl
          simpa [ho2] using And.intro hsp.1 hih
      | cons o1hd o1tl =>
        rcases o1hd with ⟨mk', exp_v⟩
        unfold checkS4PrefConvOverReps at hr1
        simp only [List.cons_append]
        unfold checkS4PrefConvOverReps
        by_cases heq : mk' = mk
        · have hbt : (mk' == mk) = true := beq_iff_eq.mpr heq
          simp only [hbt, ↓reduceIte, Bool.and_eq_true] at hr1 ⊢
          exact ⟨hr1.1, ih o1tl hrest hr1.2 hsep_tl⟩
        · have hbf : (mk' == mk) = false := beq_false_of_ne heq
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hr1 ⊢
          exact ⟨hr1.1, ih ((mk', exp_v) :: o1tl) hrest hr1.2 hsep_tl⟩

end ProofrunSdpV2
end