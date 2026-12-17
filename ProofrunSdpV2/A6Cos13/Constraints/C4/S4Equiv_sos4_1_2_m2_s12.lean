module
public import ProofrunSdpV2
public import ProofrunSdpV2.FastBuckets
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_2_data

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open ProofrunSdpV2
open ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_2_data

namespace ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_2_m2_s12

theorem slice_ok : checkBucketsSlice 660 55 bkts_p2 basis_p2 = true := by decide +kernel

end ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_2_m2_s12
end
