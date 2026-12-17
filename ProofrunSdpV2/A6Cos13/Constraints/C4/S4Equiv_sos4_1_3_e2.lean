module
public import ProofrunSdpV2
public import ProofrunSdpV2.FastS4Equiv
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_data

@[expose] public section
open ProofrunSdpV2
open ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_data

namespace ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_e2

theorem rows_s12 : checkBasisRowsRange permMonS12 npre 130 d_s12 rho_s12 basis 65 = true := by decide +kernel
theorem rows_c1234 : checkBasisRowsRange permMonC1234 npre 130 d_c1234 rho_c1234 basis 65 = true := by decide +kernel

end ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_e2
end
