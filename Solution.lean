module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors

  Solution
  ========
  Complete pure-kernel proofs of the statements in `Challenge` over standard
  Lean 4 foundations (`[propext, Classical.choice, Quot.sound]`) only.
-/

public import Challenge
public import ProofrunSdpV2.A3Cos90.Proof
public import ProofrunSdpV2.A6Cos13.Proof

@[expose] public section

namespace Solution

open ProofrunSdpV2
open ProofrunSdpV2.A3Cos90
open ProofrunSdpV2.A6Cos13

theorem a6_cos13_le_33 (h_zonal : ZonalPSD 6 cfg6_cos13) :
    ∀ C : Finset (EuclideanSpace ℝ (Fin 6)), IsSphericalCode 6 (1 / 3 : ℝ) C → C.card ≤ 33 :=
  ProofrunSdpV2.A6Cos13.a6_cos13_le_33 h_zonal

theorem a6_cos13_le_33_statement : Challenge.A6Cos13Statement :=
  a6_cos13_le_33

theorem a3_cos90_le_6 : Challenge.A3Cos90ConditionalStatement :=
  ProofrunSdpV2.A3Cos90.a3_cos90_le_6

theorem a3_cos90_le_6_unconditional : Challenge.A3Cos90UnconditionalStatement :=
  ProofrunSdpV2.A3Cos90.a3_cos90_le_6_unconditional

theorem a3_octahedron_sharp : Challenge.A3OctahedronSharpness :=
  ⟨octahedron3, octahedron3_isSphericalCode, octahedron3_card⟩

theorem a6_cross_polytope_witness : Challenge.A6CrossPolytopeWitness :=
  ⟨crossPolytope6, crossPolytope6_isSphericalCode, crossPolytope6_card⟩

theorem not_a3_le_5 : ¬ (∀ C : Finset (EuclideanSpace ℝ (Fin 3)), IsSphericalCode 3 0 C → C.card ≤ 5) :=
  not_a3_cos90_le_5

theorem not_a6_le_11 : ¬ (∀ C : Finset (EuclideanSpace ℝ (Fin 6)), IsSphericalCode 6 (1 / 3) C → C.card ≤ 11) :=
  not_a6_cos13_le_11

end Solution

#print axioms Solution.a6_cos13_le_33
#print axioms Solution.a3_cos90_le_6
#print axioms Solution.a3_cos90_le_6_unconditional
#print axioms Solution.a3_octahedron_sharp
#print axioms Solution.a6_cross_polytope_witness
end
