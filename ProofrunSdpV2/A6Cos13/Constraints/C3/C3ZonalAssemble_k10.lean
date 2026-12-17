module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors
  Parallel checkSumPoly2ByEv4 shard 10/50 for C3ZonalAssemble.
-/

public import ProofrunSdpV2
public import ProofrunSdpV2.FastMerge
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_0_0
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_10_0
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_10_1
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_10_2
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_10_3
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_10_4
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_11_0
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_11_1
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_11_2
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_11_3
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_12_0
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_12_1
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_12_2
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_13_0
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_13_1
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_14_0
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_1_0
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_2_0
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_2_1
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_2_2
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_3_0
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_3_1
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_3_2
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_4_0
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_4_1
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_4_2
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_4_3
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_4_4
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_5_0
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_5_1
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_5_2
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_5_3
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_5_4
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_6_0
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_6_1
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_6_2
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_6_3
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_6_4
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_6_5
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_6_6
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_7_0
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_7_1
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_7_2
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_7_3
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_7_4
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_7_5
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_7_6
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_8_0
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_8_1
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_8_2
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_8_3
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_8_4
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_8_5
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_8_6
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_9_0
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_9_1
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_9_2
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_9_3
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_9_4
public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_9_5
public import ProofrunSdpV2.A6Cos13.Constraints.C3.C3ZonalAssemble_b10

@[expose] public section

namespace ProofrunSdpV2.A6Cos13.Constraints.C3.C3ZonalAssemble_k10
open ProofrunSdpV2
open ProofrunSdpV2.A6Cos13.Constraints
set_option maxHeartbeats 200000000
set_option maxRecDepth 200000

theorem chunk_ok : C3ZonalAssemble_b10.bChunk.all (checkSumPoly2Entry 1 [Zonal22_0_0.targets,Zonal22_10_0.targets,Zonal22_10_1.targets,Zonal22_10_2.targets,Zonal22_10_3.targets,Zonal22_10_4.targets,Zonal22_11_0.targets,Zonal22_11_1.targets,Zonal22_11_2.targets,Zonal22_11_3.targets,Zonal22_12_0.targets,Zonal22_12_1.targets,Zonal22_12_2.targets,Zonal22_13_0.targets,Zonal22_13_1.targets,Zonal22_14_0.targets,Zonal22_1_0.targets,Zonal22_2_0.targets,Zonal22_2_1.targets,Zonal22_2_2.targets,Zonal22_3_0.targets,Zonal22_3_1.targets,Zonal22_3_2.targets,Zonal22_4_0.targets,Zonal22_4_1.targets,Zonal22_4_2.targets,Zonal22_4_3.targets,Zonal22_4_4.targets,Zonal22_5_0.targets,Zonal22_5_1.targets,Zonal22_5_2.targets,Zonal22_5_3.targets,Zonal22_5_4.targets,Zonal22_6_0.targets,Zonal22_6_1.targets,Zonal22_6_2.targets,Zonal22_6_3.targets,Zonal22_6_4.targets,Zonal22_6_5.targets,Zonal22_6_6.targets,Zonal22_7_0.targets,Zonal22_7_1.targets,Zonal22_7_2.targets,Zonal22_7_3.targets,Zonal22_7_4.targets,Zonal22_7_5.targets,Zonal22_7_6.targets,Zonal22_8_0.targets,Zonal22_8_1.targets,Zonal22_8_2.targets,Zonal22_8_3.targets,Zonal22_8_4.targets,Zonal22_8_5.targets,Zonal22_8_6.targets,Zonal22_9_0.targets,Zonal22_9_1.targets,Zonal22_9_2.targets,Zonal22_9_3.targets,Zonal22_9_4.targets,Zonal22_9_5.targets]) = true := by decide +kernel

end ProofrunSdpV2.A6Cos13.Constraints.C3.C3ZonalAssemble_k10
end
