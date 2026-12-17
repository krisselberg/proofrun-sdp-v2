module
public import ProofrunSdpV2
public import ProofrunSdpV2.FastS4Equiv
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_data

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open ProofrunSdpV2
open ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_data

namespace ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_e12

theorem rows_s12 : checkBasisRowsRange permMonS12 npre 780 d_s12 rho_s12 basis 65 = true := by decide +kernel
theorem rows_c1234 : checkBasisRowsRange permMonC1234 npre 780 d_c1234 rho_c1234 basis 65 = true := by decide +kernel

end ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_e12
end
