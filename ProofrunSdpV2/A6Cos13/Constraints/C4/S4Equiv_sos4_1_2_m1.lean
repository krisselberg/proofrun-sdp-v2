module
public import ProofrunSdpV2
public import ProofrunSdpV2.FastBuckets
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_2_data
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_2_m1_s0
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_2_m1_s1
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_2_m1_s2
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_2_m1_s3
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_2_m1_s4
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_2_m1_s5
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_2_m1_s6
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_2_m1_s7
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_2_m1_s8
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_2_m1_s9
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_2_m1_s10
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_2_m1_s11
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_2_m1_s12
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_2_m1_s13
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_2_m1_s14
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_2_m1_s15

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open ProofrunSdpV2
open ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_2_data

namespace ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_2_m1

theorem bkts_p1_match : checkBucketsMatchBasis 878 bkts_p1 basis_p1 = true := by
  have h0 : checkBucketsMatchBasis.loop basis_p1 (bucketsToRowArray 878 bkts_p1) 0 = true := rfl
  have h1 := checkBucketsSlice_step 878 0 55 bkts_p1 basis_p1 (by omega) h0 S4Equiv_sos4_1_2_m1_s0.slice_ok
  have h2 := checkBucketsSlice_step 878 55 55 bkts_p1 basis_p1 (by omega) h1 S4Equiv_sos4_1_2_m1_s1.slice_ok
  have h3 := checkBucketsSlice_step 878 110 55 bkts_p1 basis_p1 (by omega) h2 S4Equiv_sos4_1_2_m1_s2.slice_ok
  have h4 := checkBucketsSlice_step 878 165 55 bkts_p1 basis_p1 (by omega) h3 S4Equiv_sos4_1_2_m1_s3.slice_ok
  have h5 := checkBucketsSlice_step 878 220 55 bkts_p1 basis_p1 (by omega) h4 S4Equiv_sos4_1_2_m1_s4.slice_ok
  have h6 := checkBucketsSlice_step 878 275 55 bkts_p1 basis_p1 (by omega) h5 S4Equiv_sos4_1_2_m1_s5.slice_ok
  have h7 := checkBucketsSlice_step 878 330 55 bkts_p1 basis_p1 (by omega) h6 S4Equiv_sos4_1_2_m1_s6.slice_ok
  have h8 := checkBucketsSlice_step 878 385 55 bkts_p1 basis_p1 (by omega) h7 S4Equiv_sos4_1_2_m1_s7.slice_ok
  have h9 := checkBucketsSlice_step 878 440 55 bkts_p1 basis_p1 (by omega) h8 S4Equiv_sos4_1_2_m1_s8.slice_ok
  have h10 := checkBucketsSlice_step 878 495 55 bkts_p1 basis_p1 (by omega) h9 S4Equiv_sos4_1_2_m1_s9.slice_ok
  have h11 := checkBucketsSlice_step 878 550 55 bkts_p1 basis_p1 (by omega) h10 S4Equiv_sos4_1_2_m1_s10.slice_ok
  have h12 := checkBucketsSlice_step 878 605 55 bkts_p1 basis_p1 (by omega) h11 S4Equiv_sos4_1_2_m1_s11.slice_ok
  have h13 := checkBucketsSlice_step 878 660 55 bkts_p1 basis_p1 (by omega) h12 S4Equiv_sos4_1_2_m1_s12.slice_ok
  have h14 := checkBucketsSlice_step 878 715 55 bkts_p1 basis_p1 (by omega) h13 S4Equiv_sos4_1_2_m1_s13.slice_ok
  have h15 := checkBucketsSlice_step 878 770 55 bkts_p1 basis_p1 (by omega) h14 S4Equiv_sos4_1_2_m1_s14.slice_ok
  have h16 := checkBucketsSlice_step 878 825 53 bkts_p1 basis_p1 (by omega) h15 S4Equiv_sos4_1_2_m1_s15.slice_ok
  exact checkBucketsMatchBasis_of_loop 878 bkts_p1 basis_p1 h16

theorem bkts_p1_valid : checkG4BucketsValid 878 10 bkts_p1 = true := by decide +kernel
theorem bas_p1_deg : ∀ i < 878, ∀ t ∈ basis_p1 i, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ 10 := by decide +kernel

end ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_1_2_m1
end
