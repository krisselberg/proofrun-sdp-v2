/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 Kristoffer Selberg / ProofRun Contributors

  scripts/verify_axioms.lean
  ==========================
  Prints types and foundational axiom dependencies for every headline theorem
  in `Solution` and the standalone `ProofrunSdpV2.HoulbergBridge` module.
  Run after `lake build Solution ProofrunSdpV2.HoulbergBridge`:
    lake env lean scripts/verify_axioms.lean
-/
import Solution
import ProofrunSdpV2.HoulbergBridge

#check Solution.a6_cos13_le_33
#print axioms Solution.a6_cos13_le_33

#check Solution.a3_cos90_le_6
#print axioms Solution.a3_cos90_le_6

#check Solution.a3_cos90_le_6_unconditional
#print axioms Solution.a3_cos90_le_6_unconditional

#check ProofrunSdpV2.A3Cos90.a3_cos90_le_6_unconditional
#print axioms ProofrunSdpV2.A3Cos90.a3_cos90_le_6_unconditional

#check Solution.a3_octahedron_sharp
#print axioms Solution.a3_octahedron_sharp

#check Solution.a6_cross_polytope_witness
#print axioms Solution.a6_cross_polytope_witness

#check ProofrunSdpV2.HoulbergBridge.transport676
#print axioms ProofrunSdpV2.HoulbergBridge.transport676

#check ProofrunSdpV2.HoulbergBridge.not_zonalPSD_perturbed
#print axioms ProofrunSdpV2.HoulbergBridge.not_zonalPSD_perturbed
