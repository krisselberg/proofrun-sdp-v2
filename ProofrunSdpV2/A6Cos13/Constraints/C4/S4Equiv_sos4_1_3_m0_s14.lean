module
public import ProofrunSdpV2
public import ProofrunSdpV2.FastBuckets
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_data

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open ProofrunSdpV2
open ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_data

namespace ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_m0_s14

theorem slice_ok : checkBucketsSlice 910 65 bkts_p0 basis_p0 = true := by decide +kernel

end ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_m0_s14
end
