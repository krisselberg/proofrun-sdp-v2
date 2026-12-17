module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors

  ProofrunSdpV2.ZonalAndPrefactor
  ===============================
  Verified canonical Lasserre prefactors (`weightBoxVarRat`, `weightDet3`, `weightDet4`,
  `elemSymPoly`), exact prefactor multiple checking, carry-guarded zonal `P`-factor
  multiplication, and single-source-of-truth C2/C3(Type A + Type B)/C4(`S`-base + 3-pair)
  combinators (sealing B3, B4, B5, B6, B7, B8, B10!).

  Pure kernel-checked proofs over standard Lean 4 foundations only.
-/

public import ProofrunSdpV2.SparseKernel
public import ProofrunSdpV2.PolyAndS4

@[expose] public section

namespace ProofrunSdpV2

/-- Constant prefactor `1`. -/
def weightConst1 : SparseIntPoly := [(0, 1)]

/-- Generalized box prefactor `q * (x_r + 1) * (p/q - x_r) = p + (p - q) * x_r - q * x_r^2`
    (nonnegative whenever `-1 ≤ x_r ≤ p / q` and `q > 0`).
    - At `s = 1/3` (`p = 1, q = 3`): `1 - 2 x_r - 3 x_r^2`.
    - At `s = 1/2` (`p = 1, q = 2`): `1 - x_r - 2 x_r^2`.
    - At `s = 0`   (`p = 0, q = 1`): `-x_r - x_r^2`. -/
def weightBoxVarRat (p q : Int) (r : Nat) : SparseIntPoly :=
  let xr := 1 <<< (8 * r)
  let xr2 := 2 <<< (8 * r)
  normalizePoly [(0, p), (xr, p - q), (xr2, -q)]

/-- Canonical box weight at `cos θ = 1/3`: `1 - 2 x_r - 3 x_r^2`. -/
def weightBoxVar (r : Nat) : SparseIntPoly :=
  weightBoxVarRat 1 3 r

/-- Exact 3×3 Gram determinant `det G_3(a, b, c) = 1 + 2*a*b*c - a^2 - b^2 - c^2`. -/
def weightDet3 (ra rb rc : Nat) : SparseIntPoly :=
  let xa := 1 <<< (8 * ra)
  let xb := 1 <<< (8 * rb)
  let xc := 1 <<< (8 * rc)
  normalizePoly [(0, 1), (xa + xb + xc, 2), (xa + xa, -1), (xb + xb, -1), (xc + xc, -1)]

/-- Exact 4×4 Gram determinant `det G_4` on variables `x0..x5`:
    `G_4 = [[1, x0, x1, x2], [x0, 1, x3, x4], [x1, x3, 1, x5], [x2, x4, x5, 1]]`. -/
def weightDet4 : SparseIntPoly :=
  let x0 := 1 <<< 0
  let x1 := 1 <<< 8
  let x2 := 1 <<< 16
  let x3 := 1 <<< 24
  let x4 := 1 <<< 32
  let x5 := 1 <<< 40
  normalizePoly [
    (0, 1),
    (2 * x0, -1), (2 * x1, -1), (2 * x2, -1), (2 * x3, -1), (2 * x4, -1), (2 * x5, -1),
    (x0 + x1 + x3, 2), (x0 + x2 + x4, 2), (x1 + x2 + x5, 2), (x3 + x4 + x5, 2),
    (2 * x0 + 2 * x5, 1), (2 * x1 + 2 * x4, 1), (2 * x2 + 2 * x3, 1),
    (x0 + x1 + x4 + x5, -2), (x0 + x2 + x3 + x5, -2), (x1 + x2 + x3 + x4, -2)
  ]

/-- Elementary symmetric polynomial `e_k(polys)` of degree `k` in a list of canonical polynomials. -/
def elemSymPoly : Nat → List SparseIntPoly → SparseIntPoly
  | 0, _ => [(0, 1)]
  | _ + 1, [] => []
  | k + 1, p :: rest =>
    addPolyNorm (mulPoly p (elemSymPoly k rest)) (elemSymPoly (k + 1) rest)

/-- Canonical `k = 2` Lasserre SOS weights for rational threshold `s = p / q` (`2` weights). -/
def canonicalWeight2Rat (p q : Int) (idx : Nat) : SparseIntPoly :=
  match idx with
  | 0 => weightConst1
  | 1 => weightBoxVarRat p q 0
  | _ => []

/-- Canonical `k = 3` Lasserre SOS weights for rational threshold `s = p / q` (`5` weights). -/
def canonicalWeight3Rat (p q : Int) (idx : Nat) : SparseIntPoly :=
  let boxes := [weightBoxVarRat p q 0, weightBoxVarRat p q 1, weightBoxVarRat p q 2]
  match idx with
  | 0 => weightConst1
  | 1 => weightDet3 0 1 2
  | 2 => elemSymPoly 1 boxes
  | 3 => elemSymPoly 2 boxes
  | 4 => elemSymPoly 3 boxes
  | _ => []

/-- Canonical `k = 4` Lasserre SOS weights for rational threshold `s = p / q` (`12` weights). -/
def canonicalWeight4Rat (p q : Int) (idx : Nat) : SparseIntPoly :=
  let boxes := [weightBoxVarRat p q 0, weightBoxVarRat p q 1, weightBoxVarRat p q 2,
                weightBoxVarRat p q 3, weightBoxVarRat p q 4, weightBoxVarRat p q 5]
  let det3s := [weightDet3 0 1 3, weightDet3 0 2 4, weightDet3 1 2 5, weightDet3 3 4 5]
  match idx with
  | 0 => weightConst1
  | 1 => weightDet4
  | 2 => elemSymPoly 1 boxes
  | 3 => elemSymPoly 2 boxes
  | 4 => elemSymPoly 3 boxes
  | 5 => elemSymPoly 4 boxes
  | 6 => elemSymPoly 5 boxes
  | 7 => elemSymPoly 6 boxes
  | 8 => elemSymPoly 1 det3s
  | 9 => elemSymPoly 2 det3s
  | 10 => elemSymPoly 3 det3s
  | 11 => elemSymPoly 4 det3s
  | _ => []

def canonicalWeight2 (idx : Nat) : SparseIntPoly := canonicalWeight2Rat 1 3 idx
def canonicalWeight3 (idx : Nat) : SparseIntPoly := canonicalWeight3Rat 1 3 idx
def canonicalWeight4 (idx : Nat) : SparseIntPoly := canonicalWeight4Rat 1 3 idx

/-- **Exact Prefactor Multiple Checker:**
    Verifies `0 ≤ num`, `0 < den`, and `num * stdWeight = den * pre` (normalized!). -/
def checkPrefactorMultiple (pre stdWeight : SparseIntPoly) (num den : Int) : Bool :=
  decide (0 ≤ num) && decide (0 < den) &&
  sparsePolyEq (normalizePoly (scalePoly num stdWeight)) (normalizePoly (scalePoly den pre))

theorem checkPrefactorMultiple_sound (pre stdWeight : SparseIntPoly) (num den : Int)
    (h : checkPrefactorMultiple pre stdWeight num den = true) :
    0 ≤ num ∧ 0 < den ∧
    normalizePoly (scalePoly num stdWeight) = normalizePoly (scalePoly den pre) := by
  unfold checkPrefactorMultiple at h
  have h1 := Bool.and_eq_true _ _ |>.mp h
  have h2 := Bool.and_eq_true _ _ |>.mp h1.1
  exact ⟨of_decide_eq_true h2.1, of_decide_eq_true h2.2, sparsePolyEq_sound _ _ h1.2⟩

/-! ## Single-Source-of-Truth Zonal Contraction & Carry-Guarded `P`-Factor Multiplication (Seals B3, B5, B6, B10!) -/

/-- Exact scalar contraction `∑_{(i, j, c)} c * M_{i, j}` from a 1-band `mCols`. -/
def evalZonalCoeff1 (W dim : Nat) (mCols : BTree SignedBand) : List (Nat × Nat × Int) → Int
  | [] => 0
  | (i, j, c) :: rest => c * (mCols.get j dim).lane W i + evalZonalCoeff1 W dim mCols rest

theorem evalZonalCoeff1_sound (F : ChunkedTriFactor) (W : Nat)
    (hpos : 0 < F.dim) (hmax : F.dim ≤ 256)
    (hcarry : F.dim * (2 ^ (F.slotBits - 1)) * (2 ^ (F.slotBits - 1)) < 2 ^ W)
    (entries : List (Nat × Nat × Int))
    (hbounds : ∀ e ∈ entries, e.1 < F.dim ∧ e.2.1 < F.dim) :
    evalZonalCoeff1 W F.dim (buildMCols1 F W) entries =
    entries.foldr (fun (i, j, c) acc =>
      c * sumFin F.dim (fun k => F.getEntry i k * F.getEntry j k) + acc) 0 := by
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, j, c⟩
    have hb := hbounds (i, j, c) (List.Mem.head tl)
    have htl := ih (fun e he => hbounds e (List.Mem.tail (i, j, c) he))
    simp only [evalZonalCoeff1, List.foldr_cons]
    rw [buildMCols1_sound F W hpos hmax hcarry i j hb.1 hb.2, htl]

/-- Exact 6-variable polynomial multiplication by `(2 ± 2 * x_var)` (for zonal `P_0..P_3`). -/
def mulLinearVar (r : Nat) (a b : Int) (p : SparseIntPoly) : SparseIntPoly :=
  let xr := 1 <<< (8 * r)
  addPolyNorm (scalePoly a p) (mulTermPoly xr b p)

def powPoly (base : SparseIntPoly) : Nat → SparseIntPoly
  | 0 => [(0, 1)]
  | n + 1 => mulPoly (powPoly base n) base

/-- Exact 6-variable linear polynomials `S_0, S_1, S_2, S_3` for `C4` disjoint pair `{1,2}` vs `{3,4}`
    (`x0=(1,2), x1=(1,3), x2=(1,4), x3=(2,3), x4=(2,4), x5=(3,4)`):
    - `S_0 = x1 + x2 + x3 + x4` (`(u1+u2)·(u3+u4)`)
    - `S_1 = x1 + x2 - x3 - x4` (`(u1-u2)·(u3+u4)`)
    - `S_2 = x1 - x2 + x3 - x4` (`(u1+u2)·(u3-u4)`)
    - `S_3 = x1 - x2 - x3 + x4` (`(u1-u2)·(u3-u4)`)! -/
def zonalS0PolyC4 : SparseIntPoly :=
  normalizePoly [(1 <<< 8, 1), (1 <<< 16, 1), (1 <<< 24, 1), (1 <<< 32, 1)]
def zonalS1PolyC4 : SparseIntPoly :=
  normalizePoly [(1 <<< 8, 1), (1 <<< 16, 1), (1 <<< 24, -1), (1 <<< 32, -1)]
def zonalS2PolyC4 : SparseIntPoly :=
  normalizePoly [(1 <<< 8, 1), (1 <<< 16, -1), (1 <<< 24, 1), (1 <<< 32, -1)]
def zonalS3PolyC4 : SparseIntPoly :=
  normalizePoly [(1 <<< 8, 1), (1 <<< 16, -1), (1 <<< 24, -1), (1 <<< 32, 1)]

/-- Compute exact `S_0^{e0} S_1^{e1} S_2^{e2} S_3^{e3}` directly inside Lean (seals B6!). -/
def zonalSMonomialC4 (e0 e1 e2 e3 : Nat) : SparseIntPoly :=
  mulPoly (mulPoly (powPoly zonalS0PolyC4 e0) (powPoly zonalS1PolyC4 e1))
          (mulPoly (powPoly zonalS2PolyC4 e2) (powPoly zonalS3PolyC4 e3))

/-- Exact 3-variable linear polynomials for `C3` Type B (`J1={1,2}, J2={1,3}`, `x0=(1,2), x1=(1,3), x2=(2,3)`):
    - `S_0 = 1 + x0 + x1 + x2`, `S_1 = 1 - x0 + x1 - x2`,
      `S_2 = 1 + x0 - x1 - x2`, `S_3 = 1 - x0 - x1 + x2`! -/
def zonalS0PolyC3B : SparseIntPoly := normalizePoly [(0, 1), (1 <<< 0, 1), (1 <<< 8, 1), (1 <<< 16, 1)]
def zonalS1PolyC3B : SparseIntPoly := normalizePoly [(0, 1), (1 <<< 0, -1), (1 <<< 8, 1), (1 <<< 16, -1)]
def zonalS2PolyC3B : SparseIntPoly := normalizePoly [(0, 1), (1 <<< 0, 1), (1 <<< 8, -1), (1 <<< 16, -1)]
def zonalS3PolyC3B : SparseIntPoly := normalizePoly [(0, 1), (1 <<< 0, -1), (1 <<< 8, -1), (1 <<< 16, 1)]

/-- Exact 3-variable linear polynomials for `C3` Type A (`J1={1}, J2={2,3}`, `x0=(1,2), x1=(1,3), x2=(2,3)`):
    `a1 = 2 u1`, `b1 = 0`, `a2 = u2 + u3`, `b2 = u2 - u3`, so:
    - `S_0 = 2*x0 + 2*x1`, `S_1 = 0`, `S_2 = 2*x0 - 2*x1`, `S_3 = 0`! (Seals B5 Type A!) -/
def zonalS0PolyC3A : SparseIntPoly := normalizePoly [(1 <<< 0, 2), (1 <<< 8, 2)]
def zonalS2PolyC3A : SparseIntPoly := normalizePoly [(1 <<< 0, 2), (1 <<< 8, -2)]

/-- Apply `(2+2x_{r1})^f0 (2-2x_{r1})^f1 (2+2x_{r2})^f2 (2-2x_{r2})^f3` exactly on a `SparseIntPoly`. -/
def applyZonalPFactorsExact (r1 r2 f0 f1 f2 f3 : Nat) (p : SparseIntPoly) : SparseIntPoly :=
  let rec rep (r : Nat) (a b : Int) : Nat → SparseIntPoly → SparseIntPoly
    | 0, acc => acc
    | n + 1, acc => rep r a b n (mulLinearVar r a b acc)
  let p0 := rep r1 2 2 f0 p
  let p1 := rep r1 2 (-2) f1 p0
  let p2 := rep r2 2 2 f2 p1
  rep r2 2 (-2) f3 p2

/-- Carry-guarded radix-21 `SignedBand` multiplication by `(2 ± 2*u0)` / `(2 ± 2*u5)` (seals B10!). -/
def packPoly2Radix21 (W : Nat) (p : List (Nat × Nat × Int)) : SignedBand :=
  p.foldl (fun acc (e0, e5, c) => SignedBand.addAtLane W acc (e0 + 21 * e5) c) (0, 0)

def mulLinear2BandPos (sh : Nat) (b : SignedBand) : SignedBand :=
  let p2 := 2 * b.1
  let n2 := 2 * b.2
  (p2 + (p2 <<< sh), n2 + (n2 <<< sh))

def mulLinear2BandNeg (sh : Nat) (b : SignedBand) : SignedBand :=
  let p2 := 2 * b.1
  let n2 := 2 * b.2
  (p2 + (n2 <<< sh), n2 + (p2 <<< sh))

def applyZonalPFactorsBand (W f0 f1 f2 f3 : Nat) (b : SignedBand) : SignedBand :=
  let rec repPos (sh : Nat) : Nat → SignedBand → SignedBand
    | 0, acc => acc
    | n + 1, acc => repPos sh n (mulLinear2BandPos sh acc)
  let rec repNeg (sh : Nat) : Nat → SignedBand → SignedBand
    | 0, acc => acc
    | n + 1, acc => repNeg sh n (mulLinear2BandNeg sh acc)
  repNeg (21 * W) f3 (repPos (21 * W) f2 (repNeg W f1 (repPos W f0 b)))

/-- Carry-freedom guard for `applyZonalPFactorsBand`: checks input degrees `e0 + f0 + f1 ≤ 20`,
    `e5 + f2 + f3 ≤ 20`, and `4^(f0 + f1 + f2 + f3) * ∑ |c| < 2 ^ W`! -/
def checkZonalPFactorsBandSafe (W f0 f1 f2 f3 : Nat) (p : List (Nat × Nat × Int)) : Bool :=
  let l1 := p.foldl (fun acc (_, _, c) => acc + c.natAbs) 0
  let degOk := p.all (fun (e0, e5, _) => decide (e0 + f0 + f1 ≤ 20) && decide (e5 + f2 + f3 ≤ 20))
  degOk && decide (4 ^ (f0 + f1 + f2 + f3) * l1 < 2 ^ W)

/-- **Single-Source-of-Truth `C2` Zonal Shard Sum (Seals B3!):**
    Directly builds the verified sparse polynomial from `evalZonalCoeff1` (NO separate mirror table!). -/
def computeZonalC2Poly (W dim : Nat) (mCols : BTree SignedBand)
    (monEntries : List (MonKey6 × List (Nat × Nat × Int))) : SparseIntPoly :=
  normalizePoly (monEntries.map (fun (mk, entries) => (mk, evalZonalCoeff1 W dim mCols entries)))

/-- **Single-Source-of-Truth `C4` 3-Pair Partition Sum (Seals B6!):**
    Given a `C4` polynomial `p(x0..x5)` for pair `(12|34)`, sums all 3 disjoint pair partitions
    `(12|34) + (13|24) + (14|23)` directly inside Lean using exact `S_4` vertex permutations! -/
def permC4Pair13_24 (k : MonKey6) : MonKey6 := permMonByVert (0, 2, 1, 3) k
def permC4Pair14_23 (k : MonKey6) : MonKey6 := permMonByVert (0, 3, 1, 2) k

def symmetrizeC4ThreePairs (p : SparseIntPoly) : SparseIntPoly :=
  addPolyNorm p (addPolyNorm (permuteSparsePoly permC4Pair13_24 p)
                             (permuteSparsePoly permC4Pair14_23 p))

/-- **Single-Source-of-Truth `C3` 3-Permutation Sum (Seals B5!):**
    Symmetrizes a 3-point polynomial over the 3 cyclic permutations of `{0,1,2}`
    (`x0=(0,1), x1=(0,2), x2=(1,2)`). -/
def permC3Cycle1 (k : MonKey6) : MonKey6 :=
  packMon6 (monExp k 2) (monExp k 0) (monExp k 1) 0 0 0

def permC3Cycle2 (k : MonKey6) : MonKey6 :=
  packMon6 (monExp k 1) (monExp k 2) (monExp k 0) 0 0 0

def symmetrizeC3Cyclic (p : SparseIntPoly) : SparseIntPoly :=
  addPolyNorm p (addPolyNorm (permuteSparsePoly permC3Cycle1 p)
                             (permuteSparsePoly permC3Cycle2 p))

end ProofrunSdpV2
end
