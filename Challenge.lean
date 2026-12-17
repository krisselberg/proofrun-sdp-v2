module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors

  Challenge
  =========
  Human-readable formal problem statements over `EuclideanSpace ℝ (Fin n)` + Mathlib `v4.36.0`,
  matching the Tomar (`tejasvi/kissing-numbers-lasserre`) & Houlberg
  (`joangorting/zonal-psd-kissing-numbers`) `IsSphericalCode` and `ZonalPSD` interfaces.
  Note: `A6Cos13Statement` is conditional on `ZonalPSD 6 cfg6_cos13` and imports project
  configuration data (`A6Cos13.ZonalCfg`), so this is a conditional GitHub release rather
  than a standalone Palomar Registry intake statement.
-/

public import ProofrunSdpV2.A3Cos90.Witness
public import ProofrunSdpV2.A6Cos13.ZonalCfg

@[expose] public section

namespace Challenge

open ProofrunSdpV2
open ProofrunSdpV2.A3Cos90
open ProofrunSdpV2.A6Cos13

/-- **Target Statement 1 (Dim-6 Spherical-Code Bound `A(6, arccos 1/3) ≤ 33`):**
    Conditional ONLY on Tomar/Houlberg's `ZonalPSD 6 cfg6_cos13`, every finite spherical
    code `C ⊂ S^5 ⊂ ℝ^6` with pairwise inner products `≤ 1/3` satisfies `C.card ≤ 33`. -/
def A6Cos13Statement : Prop :=
  ZonalPSD 6 cfg6_cos13 →
    ∀ C : Finset (EuclideanSpace ℝ (Fin 6)), IsSphericalCode 6 (1 / 3 : ℝ) C → C.card ≤ 33

/-- **Target Statement 2 (Dim-3 Sharp Octahedron Bound, Conditional on `ZonalPSD 3 cfg3_0`):** -/
def A3Cos90ConditionalStatement : Prop :=
  ZonalPSD 3 cfg3_0 →
    ∀ C : Finset (EuclideanSpace ℝ (Fin 3)), IsSphericalCode 3 0 C → C.card ≤ 6

/-- **Target Statement 3 (Dim-3 Sharp Octahedron Bound, Unconditional):** -/
def A3Cos90UnconditionalStatement : Prop :=
  ∀ C : Finset (EuclideanSpace ℝ (Fin 3)), IsSphericalCode 3 0 C → C.card ≤ 6

/-- **Target Statement 4 (Dim-3 Tightness Witness — 6-Point Octahedron):** -/
def A3OctahedronSharpness : Prop :=
  ∃ C : Finset (EuclideanSpace ℝ (Fin 3)), IsSphericalCode 3 0 C ∧ C.card = 6

/-- **Target Statement 5 (Dim-6 Non-Vacuity Witness — 12-Point Cross-Polytope):** -/
def A6CrossPolytopeWitness : Prop :=
  ∃ C : Finset (EuclideanSpace ℝ (Fin 6)), IsSphericalCode 6 (1 / 3) C ∧ C.card = 12

end Challenge
end
