module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors
-/

public import ProofrunSdpV2
public import ProofrunSdpV2.A6Cos13.Constraints.C4.ZonalC4BTotal
public import ProofrunSdpV2.A6Cos13.Constraints.C4.ZonalC4SBase

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open ProofrunSdpV2 ProofrunSdpV2.A6Cos13 ProofrunSdpV2.A6Cos13.Constraints.C4

namespace ProofrunSdpV2.A6Cos13.Constraints.C4.ZonalC4Nodup

theorem bTotal_nodup : (ZonalC4BTotal.bTotal.map Prod.fst).Nodup := by decide +kernel
theorem sBase4_nodup : (ZonalC4SBaseData.sBase4.map Prod.fst).Nodup := by decide +kernel

end ProofrunSdpV2.A6Cos13.Constraints.C4.ZonalC4Nodup
end
