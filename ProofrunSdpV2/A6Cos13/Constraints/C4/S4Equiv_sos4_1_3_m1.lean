module
public import ProofrunSdpV2
public import ProofrunSdpV2.FastBuckets
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_data
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_m1_s0
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_m1_s1
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_m1_s2
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_m1_s3
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_m1_s4
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_m1_s5
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_m1_s6
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_m1_s7
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_m1_s8
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_m1_s9
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_m1_s10
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_m1_s11
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_m1_s12
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_m1_s13
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_m1_s14
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_m1_s15

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open ProofrunSdpV2
open ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_data

namespace ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_m1

theorem bkts_p1_match : checkBucketsMatchBasis 1040 bkts_p1 basis_p1 = true := by
  have h0 : checkBucketsMatchBasis.loop basis_p1 (bucketsToRowArray 1040 bkts_p1) 0 = true := rfl
  have h1 := checkBucketsSlice_step 1040 0 65 bkts_p1 basis_p1 (by omega) h0 S4Equiv_sos4_1_3_m1_s0.slice_ok
  have h2 := checkBucketsSlice_step 1040 65 65 bkts_p1 basis_p1 (by omega) h1 S4Equiv_sos4_1_3_m1_s1.slice_ok
  have h3 := checkBucketsSlice_step 1040 130 65 bkts_p1 basis_p1 (by omega) h2 S4Equiv_sos4_1_3_m1_s2.slice_ok
  have h4 := checkBucketsSlice_step 1040 195 65 bkts_p1 basis_p1 (by omega) h3 S4Equiv_sos4_1_3_m1_s3.slice_ok
  have h5 := checkBucketsSlice_step 1040 260 65 bkts_p1 basis_p1 (by omega) h4 S4Equiv_sos4_1_3_m1_s4.slice_ok
  have h6 := checkBucketsSlice_step 1040 325 65 bkts_p1 basis_p1 (by omega) h5 S4Equiv_sos4_1_3_m1_s5.slice_ok
  have h7 := checkBucketsSlice_step 1040 390 65 bkts_p1 basis_p1 (by omega) h6 S4Equiv_sos4_1_3_m1_s6.slice_ok
  have h8 := checkBucketsSlice_step 1040 455 65 bkts_p1 basis_p1 (by omega) h7 S4Equiv_sos4_1_3_m1_s7.slice_ok
  have h9 := checkBucketsSlice_step 1040 520 65 bkts_p1 basis_p1 (by omega) h8 S4Equiv_sos4_1_3_m1_s8.slice_ok
  have h10 := checkBucketsSlice_step 1040 585 65 bkts_p1 basis_p1 (by omega) h9 S4Equiv_sos4_1_3_m1_s9.slice_ok
  have h11 := checkBucketsSlice_step 1040 650 65 bkts_p1 basis_p1 (by omega) h10 S4Equiv_sos4_1_3_m1_s10.slice_ok
  have h12 := checkBucketsSlice_step 1040 715 65 bkts_p1 basis_p1 (by omega) h11 S4Equiv_sos4_1_3_m1_s11.slice_ok
  have h13 := checkBucketsSlice_step 1040 780 65 bkts_p1 basis_p1 (by omega) h12 S4Equiv_sos4_1_3_m1_s12.slice_ok
  have h14 := checkBucketsSlice_step 1040 845 65 bkts_p1 basis_p1 (by omega) h13 S4Equiv_sos4_1_3_m1_s13.slice_ok
  have h15 := checkBucketsSlice_step 1040 910 65 bkts_p1 basis_p1 (by omega) h14 S4Equiv_sos4_1_3_m1_s14.slice_ok
  have h16 := checkBucketsSlice_step 1040 975 65 bkts_p1 basis_p1 (by omega) h15 S4Equiv_sos4_1_3_m1_s15.slice_ok
  exact checkBucketsMatchBasis_of_loop 1040 bkts_p1 basis_p1 h16

theorem bkts_p1_valid : checkG4BucketsValid 1040 10 bkts_p1 = true := by decide +kernel
theorem bas_p1_deg : ∀ i < 1040, ∀ t ∈ basis_p1 i, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ 10 := by decide +kernel

end ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_3_m1
end
