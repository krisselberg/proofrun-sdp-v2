module
/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 ProofRun Contributors
  Parallel-sharded PrefMul umbrella for sos4_12_3 (15 shards).
-/

public import ProofrunSdpV2
public import ProofrunSdpV2.A6Cos13.CanonReps20
public import ProofrunSdpV2.A6Cos13.Witness.W_sos4_12_3
public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_sos4_12_3
public import ProofrunSdpV2.A6Cos13.Constraints.C4.Sos4_sos4_12_3_p0_s0
public import ProofrunSdpV2.A6Cos13.Constraints.C4.Sos4_sos4_12_3_p1_s0
public import ProofrunSdpV2.A6Cos13.Constraints.C4.Sos4_sos4_12_3_p2_s0
public import ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_sos4_12_3_base
public import ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_sos4_12_3_s0
public import ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_sos4_12_3_s1
public import ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_sos4_12_3_s2
public import ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_sos4_12_3_s3
public import ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_sos4_12_3_s4
public import ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_sos4_12_3_s5
public import ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_sos4_12_3_s6
public import ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_sos4_12_3_s7
public import ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_sos4_12_3_s8
public import ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_sos4_12_3_s9
public import ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_sos4_12_3_s10
public import ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_sos4_12_3_s11
public import ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_sos4_12_3_s12
public import ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_sos4_12_3_s13
public import ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_sos4_12_3_s14

@[expose] public section

namespace ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_sos4_12_3
open ProofrunSdpV2
open ProofrunSdpV2.A6Cos13
set_option maxRecDepth 200000
set_option maxHeartbeats 200000000

def blockC4Scaled : List (MonKey6 × Int) := [PrefMul_sos4_12_3_s0.out,PrefMul_sos4_12_3_s1.out,PrefMul_sos4_12_3_s2.out,PrefMul_sos4_12_3_s3.out,PrefMul_sos4_12_3_s4.out,PrefMul_sos4_12_3_s5.out,PrefMul_sos4_12_3_s6.out,PrefMul_sos4_12_3_s7.out,PrefMul_sos4_12_3_s8.out,PrefMul_sos4_12_3_s9.out,PrefMul_sos4_12_3_s10.out,PrefMul_sos4_12_3_s11.out,PrefMul_sos4_12_3_s12.out,PrefMul_sos4_12_3_s13.out,PrefMul_sos4_12_3_s14.out].flatten
private def convHints : List (List Nat) := [PrefMul_sos4_12_3_s0.hints,PrefMul_sos4_12_3_s1.hints,PrefMul_sos4_12_3_s2.hints,PrefMul_sos4_12_3_s3.hints,PrefMul_sos4_12_3_s4.hints,PrefMul_sos4_12_3_s5.hints,PrefMul_sos4_12_3_s6.hints,PrefMul_sos4_12_3_s7.hints,PrefMul_sos4_12_3_s8.hints,PrefMul_sos4_12_3_s9.hints,PrefMul_sos4_12_3_s10.hints,PrefMul_sos4_12_3_s11.hints,PrefMul_sos4_12_3_s12.hints,PrefMul_sos4_12_3_s13.hints,PrefMul_sos4_12_3_s14.hints].flatten

private theorem out_sort : isSortedNoDup blockC4Scaled = true := by decide +kernel
private theorem prefConv_ok : checkS4PrefConvOverReps S4Equiv_sos4_12_3.pre (buildPolyBTree PrefMul_sos4_12_3_base.qExpected) PrefMul_sos4_12_3_base.qExpected.length 8 canonReps20 blockC4Scaled convHints = true := by
  have h_14 := PrefMul_sos4_12_3_s14.conv_ok
  have hsep_13 : ∀ k ∈ PrefMul_sos4_12_3_s13.reps, ∀ t ∈ PrefMul_sos4_12_3_s14.out, t.1 ≠ k := by
    have hlt : PrefMul_sos4_12_3_s13.reps.all (fun k => decide (k < 1112447059460)) = true := by decide +kernel
    have hge : (PrefMul_sos4_12_3_s14.out).all (fun t => decide (1112447059460 ≤ t.1)) = true := by decide +kernel
    intro k hk t ht
    have hk' : k < 1112447059460 := of_decide_eq_true (List.all_eq_true.mp hlt k hk)
    have ht' : 1112447059460 ≤ t.1 := of_decide_eq_true (List.all_eq_true.mp hge t ht)
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hk' ht')
  have h_13 := checkS4PrefConvOverReps_append S4Equiv_sos4_12_3.pre PrefMul_sos4_12_3_base.qTree PrefMul_sos4_12_3_base.qExpected.length 8 PrefMul_sos4_12_3_s13.reps _ PrefMul_sos4_12_3_s13.out _ PrefMul_sos4_12_3_s13.hints _ PrefMul_sos4_12_3_s13.conv_ok h_14 hsep_13
  have hsep_12 : ∀ k ∈ PrefMul_sos4_12_3_s12.reps, ∀ t ∈ (PrefMul_sos4_12_3_s13.out ++ PrefMul_sos4_12_3_s14.out), t.1 ≠ k := by
    have hlt : PrefMul_sos4_12_3_s12.reps.all (fun k => decide (k < 1108135379973)) = true := by decide +kernel
    have hge : ((PrefMul_sos4_12_3_s13.out ++ PrefMul_sos4_12_3_s14.out)).all (fun t => decide (1108135379973 ≤ t.1)) = true := by decide +kernel
    intro k hk t ht
    have hk' : k < 1108135379973 := of_decide_eq_true (List.all_eq_true.mp hlt k hk)
    have ht' : 1108135379973 ≤ t.1 := of_decide_eq_true (List.all_eq_true.mp hge t ht)
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hk' ht')
  have h_12 := checkS4PrefConvOverReps_append S4Equiv_sos4_12_3.pre PrefMul_sos4_12_3_base.qTree PrefMul_sos4_12_3_base.qExpected.length 8 PrefMul_sos4_12_3_s12.reps _ PrefMul_sos4_12_3_s12.out _ PrefMul_sos4_12_3_s12.hints _ PrefMul_sos4_12_3_s12.conv_ok h_13 hsep_12
  have hsep_11 : ∀ k ∈ PrefMul_sos4_12_3_s11.reps, ∀ t ∈ (PrefMul_sos4_12_3_s12.out ++ (PrefMul_sos4_12_3_s13.out ++ PrefMul_sos4_12_3_s14.out)), t.1 ≠ k := by
    have hlt : PrefMul_sos4_12_3_s11.reps.all (fun k => decide (k < 1103840739588)) = true := by decide +kernel
    have hge : ((PrefMul_sos4_12_3_s12.out ++ (PrefMul_sos4_12_3_s13.out ++ PrefMul_sos4_12_3_s14.out))).all (fun t => decide (1103840739588 ≤ t.1)) = true := by decide +kernel
    intro k hk t ht
    have hk' : k < 1103840739588 := of_decide_eq_true (List.all_eq_true.mp hlt k hk)
    have ht' : 1103840739588 ≤ t.1 := of_decide_eq_true (List.all_eq_true.mp hge t ht)
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hk' ht')
  have h_11 := checkS4PrefConvOverReps_append S4Equiv_sos4_12_3.pre PrefMul_sos4_12_3_base.qTree PrefMul_sos4_12_3_base.qExpected.length 8 PrefMul_sos4_12_3_s11.reps _ PrefMul_sos4_12_3_s11.out _ PrefMul_sos4_12_3_s11.hints _ PrefMul_sos4_12_3_s11.conv_ok h_12 hsep_11
  have hsep_10 : ∀ k ∈ PrefMul_sos4_12_3_s10.reps, ∀ t ∈ (PrefMul_sos4_12_3_s11.out ++ (PrefMul_sos4_12_3_s12.out ++ (PrefMul_sos4_12_3_s13.out ++ PrefMul_sos4_12_3_s14.out))), t.1 ≠ k := by
    have hlt : PrefMul_sos4_12_3_s10.reps.all (fun k => decide (k < 8707900160)) = true := by decide +kernel
    have hge : ((PrefMul_sos4_12_3_s11.out ++ (PrefMul_sos4_12_3_s12.out ++ (PrefMul_sos4_12_3_s13.out ++ PrefMul_sos4_12_3_s14.out)))).all (fun t => decide (8707900160 ≤ t.1)) = true := by decide +kernel
    intro k hk t ht
    have hk' : k < 8707900160 := of_decide_eq_true (List.all_eq_true.mp hlt k hk)
    have ht' : 8707900160 ≤ t.1 := of_decide_eq_true (List.all_eq_true.mp hge t ht)
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hk' ht')
  have h_10 := checkS4PrefConvOverReps_append S4Equiv_sos4_12_3.pre PrefMul_sos4_12_3_base.qTree PrefMul_sos4_12_3_base.qExpected.length 8 PrefMul_sos4_12_3_s10.reps _ PrefMul_sos4_12_3_s10.out _ PrefMul_sos4_12_3_s10.hints _ PrefMul_sos4_12_3_s10.conv_ok h_11 hsep_10
  have hsep_9 : ∀ k ∈ PrefMul_sos4_12_3_s9.reps, ∀ t ∈ (PrefMul_sos4_12_3_s10.out ++ (PrefMul_sos4_12_3_s11.out ++ (PrefMul_sos4_12_3_s12.out ++ (PrefMul_sos4_12_3_s13.out ++ PrefMul_sos4_12_3_s14.out)))), t.1 ≠ k := by
    have hlt : PrefMul_sos4_12_3_s9.reps.all (fun k => decide (k < 8640464640)) = true := by decide +kernel
    have hge : ((PrefMul_sos4_12_3_s10.out ++ (PrefMul_sos4_12_3_s11.out ++ (PrefMul_sos4_12_3_s12.out ++ (PrefMul_sos4_12_3_s13.out ++ PrefMul_sos4_12_3_s14.out))))).all (fun t => decide (8640464640 ≤ t.1)) = true := by decide +kernel
    intro k hk t ht
    have hk' : k < 8640464640 := of_decide_eq_true (List.all_eq_true.mp hlt k hk)
    have ht' : 8640464640 ≤ t.1 := of_decide_eq_true (List.all_eq_true.mp hge t ht)
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hk' ht')
  have h_9 := checkS4PrefConvOverReps_append S4Equiv_sos4_12_3.pre PrefMul_sos4_12_3_base.qTree PrefMul_sos4_12_3_base.qExpected.length 8 PrefMul_sos4_12_3_s9.reps _ PrefMul_sos4_12_3_s9.out _ PrefMul_sos4_12_3_s9.hints _ PrefMul_sos4_12_3_s9.conv_ok h_10 hsep_9
  have hsep_8 : ∀ k ∈ PrefMul_sos4_12_3_s8.reps, ∀ t ∈ (PrefMul_sos4_12_3_s9.out ++ (PrefMul_sos4_12_3_s10.out ++ (PrefMul_sos4_12_3_s11.out ++ (PrefMul_sos4_12_3_s12.out ++ (PrefMul_sos4_12_3_s13.out ++ PrefMul_sos4_12_3_s14.out))))), t.1 ≠ k := by
    have hlt : PrefMul_sos4_12_3_s8.reps.all (fun k => decide (k < 4396090624)) = true := by decide +kernel
    have hge : ((PrefMul_sos4_12_3_s9.out ++ (PrefMul_sos4_12_3_s10.out ++ (PrefMul_sos4_12_3_s11.out ++ (PrefMul_sos4_12_3_s12.out ++ (PrefMul_sos4_12_3_s13.out ++ PrefMul_sos4_12_3_s14.out)))))).all (fun t => decide (4396090624 ≤ t.1)) = true := by decide +kernel
    intro k hk t ht
    have hk' : k < 4396090624 := of_decide_eq_true (List.all_eq_true.mp hlt k hk)
    have ht' : 4396090624 ≤ t.1 := of_decide_eq_true (List.all_eq_true.mp hge t ht)
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hk' ht')
  have h_8 := checkS4PrefConvOverReps_append S4Equiv_sos4_12_3.pre PrefMul_sos4_12_3_base.qTree PrefMul_sos4_12_3_base.qExpected.length 8 PrefMul_sos4_12_3_s8.reps _ PrefMul_sos4_12_3_s8.out _ PrefMul_sos4_12_3_s8.hints _ PrefMul_sos4_12_3_s8.conv_ok h_9 hsep_8
  have hsep_7 : ∀ k ∈ PrefMul_sos4_12_3_s7.reps, ∀ t ∈ (PrefMul_sos4_12_3_s8.out ++ (PrefMul_sos4_12_3_s9.out ++ (PrefMul_sos4_12_3_s10.out ++ (PrefMul_sos4_12_3_s11.out ++ (PrefMul_sos4_12_3_s12.out ++ (PrefMul_sos4_12_3_s13.out ++ PrefMul_sos4_12_3_s14.out)))))), t.1 ≠ k := by
    have hlt : PrefMul_sos4_12_3_s7.reps.all (fun k => decide (k < 4362340097)) = true := by decide +kernel
    have hge : ((PrefMul_sos4_12_3_s8.out ++ (PrefMul_sos4_12_3_s9.out ++ (PrefMul_sos4_12_3_s10.out ++ (PrefMul_sos4_12_3_s11.out ++ (PrefMul_sos4_12_3_s12.out ++ (PrefMul_sos4_12_3_s13.out ++ PrefMul_sos4_12_3_s14.out))))))).all (fun t => decide (4362340097 ≤ t.1)) = true := by decide +kernel
    intro k hk t ht
    have hk' : k < 4362340097 := of_decide_eq_true (List.all_eq_true.mp hlt k hk)
    have ht' : 4362340097 ≤ t.1 := of_decide_eq_true (List.all_eq_true.mp hge t ht)
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hk' ht')
  have h_7 := checkS4PrefConvOverReps_append S4Equiv_sos4_12_3.pre PrefMul_sos4_12_3_base.qTree PrefMul_sos4_12_3_base.qExpected.length 8 PrefMul_sos4_12_3_s7.reps _ PrefMul_sos4_12_3_s7.out _ PrefMul_sos4_12_3_s7.hints _ PrefMul_sos4_12_3_s7.conv_ok h_8 hsep_7
  have hsep_6 : ∀ k ∈ PrefMul_sos4_12_3_s6.reps, ∀ t ∈ (PrefMul_sos4_12_3_s7.out ++ (PrefMul_sos4_12_3_s8.out ++ (PrefMul_sos4_12_3_s9.out ++ (PrefMul_sos4_12_3_s10.out ++ (PrefMul_sos4_12_3_s11.out ++ (PrefMul_sos4_12_3_s12.out ++ (PrefMul_sos4_12_3_s13.out ++ PrefMul_sos4_12_3_s14.out))))))), t.1 ≠ k := by
    have hlt : PrefMul_sos4_12_3_s6.reps.all (fun k => decide (k < 4345367300)) = true := by decide +kernel
    have hge : ((PrefMul_sos4_12_3_s7.out ++ (PrefMul_sos4_12_3_s8.out ++ (PrefMul_sos4_12_3_s9.out ++ (PrefMul_sos4_12_3_s10.out ++ (PrefMul_sos4_12_3_s11.out ++ (PrefMul_sos4_12_3_s12.out ++ (PrefMul_sos4_12_3_s13.out ++ PrefMul_sos4_12_3_s14.out)))))))).all (fun t => decide (4345367300 ≤ t.1)) = true := by decide +kernel
    intro k hk t ht
    have hk' : k < 4345367300 := of_decide_eq_true (List.all_eq_true.mp hlt k hk)
    have ht' : 4345367300 ≤ t.1 := of_decide_eq_true (List.all_eq_true.mp hge t ht)
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hk' ht')
  have h_6 := checkS4PrefConvOverReps_append S4Equiv_sos4_12_3.pre PrefMul_sos4_12_3_base.qTree PrefMul_sos4_12_3_base.qExpected.length 8 PrefMul_sos4_12_3_s6.reps _ PrefMul_sos4_12_3_s6.out _ PrefMul_sos4_12_3_s6.hints _ PrefMul_sos4_12_3_s6.conv_ok h_7 hsep_6
  have hsep_5 : ∀ k ∈ PrefMul_sos4_12_3_s5.reps, ∀ t ∈ (PrefMul_sos4_12_3_s6.out ++ (PrefMul_sos4_12_3_s7.out ++ (PrefMul_sos4_12_3_s8.out ++ (PrefMul_sos4_12_3_s9.out ++ (PrefMul_sos4_12_3_s10.out ++ (PrefMul_sos4_12_3_s11.out ++ (PrefMul_sos4_12_3_s12.out ++ (PrefMul_sos4_12_3_s13.out ++ PrefMul_sos4_12_3_s14.out)))))))), t.1 ≠ k := by
    have hlt : PrefMul_sos4_12_3_s5.reps.all (fun k => decide (k < 4328589829)) = true := by decide +kernel
    have hge : ((PrefMul_sos4_12_3_s6.out ++ (PrefMul_sos4_12_3_s7.out ++ (PrefMul_sos4_12_3_s8.out ++ (PrefMul_sos4_12_3_s9.out ++ (PrefMul_sos4_12_3_s10.out ++ (PrefMul_sos4_12_3_s11.out ++ (PrefMul_sos4_12_3_s12.out ++ (PrefMul_sos4_12_3_s13.out ++ PrefMul_sos4_12_3_s14.out))))))))).all (fun t => decide (4328589829 ≤ t.1)) = true := by decide +kernel
    intro k hk t ht
    have hk' : k < 4328589829 := of_decide_eq_true (List.all_eq_true.mp hlt k hk)
    have ht' : 4328589829 ≤ t.1 := of_decide_eq_true (List.all_eq_true.mp hge t ht)
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hk' ht')
  have h_5 := checkS4PrefConvOverReps_append S4Equiv_sos4_12_3.pre PrefMul_sos4_12_3_base.qTree PrefMul_sos4_12_3_base.qExpected.length 8 PrefMul_sos4_12_3_s5.reps _ PrefMul_sos4_12_3_s5.out _ PrefMul_sos4_12_3_s5.hints _ PrefMul_sos4_12_3_s5.conv_ok h_6 hsep_5
  have hsep_4 : ∀ k ∈ PrefMul_sos4_12_3_s4.reps, ∀ t ∈ (PrefMul_sos4_12_3_s5.out ++ (PrefMul_sos4_12_3_s6.out ++ (PrefMul_sos4_12_3_s7.out ++ (PrefMul_sos4_12_3_s8.out ++ (PrefMul_sos4_12_3_s9.out ++ (PrefMul_sos4_12_3_s10.out ++ (PrefMul_sos4_12_3_s11.out ++ (PrefMul_sos4_12_3_s12.out ++ (PrefMul_sos4_12_3_s13.out ++ PrefMul_sos4_12_3_s14.out))))))))), t.1 ≠ k := by
    have hlt : PrefMul_sos4_12_3_s4.reps.all (fun k => decide (k < 167969539)) = true := by decide +kernel
    have hge : ((PrefMul_sos4_12_3_s5.out ++ (PrefMul_sos4_12_3_s6.out ++ (PrefMul_sos4_12_3_s7.out ++ (PrefMul_sos4_12_3_s8.out ++ (PrefMul_sos4_12_3_s9.out ++ (PrefMul_sos4_12_3_s10.out ++ (PrefMul_sos4_12_3_s11.out ++ (PrefMul_sos4_12_3_s12.out ++ (PrefMul_sos4_12_3_s13.out ++ PrefMul_sos4_12_3_s14.out)))))))))).all (fun t => decide (167969539 ≤ t.1)) = true := by decide +kernel
    intro k hk t ht
    have hk' : k < 167969539 := of_decide_eq_true (List.all_eq_true.mp hlt k hk)
    have ht' : 167969539 ≤ t.1 := of_decide_eq_true (List.all_eq_true.mp hge t ht)
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hk' ht')
  have h_4 := checkS4PrefConvOverReps_append S4Equiv_sos4_12_3.pre PrefMul_sos4_12_3_base.qTree PrefMul_sos4_12_3_base.qExpected.length 8 PrefMul_sos4_12_3_s4.reps _ PrefMul_sos4_12_3_s4.out _ PrefMul_sos4_12_3_s4.hints _ PrefMul_sos4_12_3_s4.conv_ok h_5 hsep_4
  have hsep_3 : ∀ k ∈ PrefMul_sos4_12_3_s3.reps, ∀ t ∈ (PrefMul_sos4_12_3_s4.out ++ (PrefMul_sos4_12_3_s5.out ++ (PrefMul_sos4_12_3_s6.out ++ (PrefMul_sos4_12_3_s7.out ++ (PrefMul_sos4_12_3_s8.out ++ (PrefMul_sos4_12_3_s9.out ++ (PrefMul_sos4_12_3_s10.out ++ (PrefMul_sos4_12_3_s11.out ++ (PrefMul_sos4_12_3_s12.out ++ (PrefMul_sos4_12_3_s13.out ++ PrefMul_sos4_12_3_s14.out)))))))))), t.1 ≠ k := by
    have hlt : PrefMul_sos4_12_3_s3.reps.all (fun k => decide (k < 84476164)) = true := by decide +kernel
    have hge : ((PrefMul_sos4_12_3_s4.out ++ (PrefMul_sos4_12_3_s5.out ++ (PrefMul_sos4_12_3_s6.out ++ (PrefMul_sos4_12_3_s7.out ++ (PrefMul_sos4_12_3_s8.out ++ (PrefMul_sos4_12_3_s9.out ++ (PrefMul_sos4_12_3_s10.out ++ (PrefMul_sos4_12_3_s11.out ++ (PrefMul_sos4_12_3_s12.out ++ (PrefMul_sos4_12_3_s13.out ++ PrefMul_sos4_12_3_s14.out))))))))))).all (fun t => decide (84476164 ≤ t.1)) = true := by decide +kernel
    intro k hk t ht
    have hk' : k < 84476164 := of_decide_eq_true (List.all_eq_true.mp hlt k hk)
    have ht' : 84476164 ≤ t.1 := of_decide_eq_true (List.all_eq_true.mp hge t ht)
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hk' ht')
  have h_3 := checkS4PrefConvOverReps_append S4Equiv_sos4_12_3.pre PrefMul_sos4_12_3_base.qTree PrefMul_sos4_12_3_base.qExpected.length 8 PrefMul_sos4_12_3_s3.reps _ PrefMul_sos4_12_3_s3.out _ PrefMul_sos4_12_3_s3.hints _ PrefMul_sos4_12_3_s3.conv_ok h_4 hsep_3
  have hsep_2 : ∀ k ∈ PrefMul_sos4_12_3_s2.reps, ∀ t ∈ (PrefMul_sos4_12_3_s3.out ++ (PrefMul_sos4_12_3_s4.out ++ (PrefMul_sos4_12_3_s5.out ++ (PrefMul_sos4_12_3_s6.out ++ (PrefMul_sos4_12_3_s7.out ++ (PrefMul_sos4_12_3_s8.out ++ (PrefMul_sos4_12_3_s9.out ++ (PrefMul_sos4_12_3_s10.out ++ (PrefMul_sos4_12_3_s11.out ++ (PrefMul_sos4_12_3_s12.out ++ (PrefMul_sos4_12_3_s13.out ++ PrefMul_sos4_12_3_s14.out))))))))))), t.1 ≠ k := by
    have hlt : PrefMul_sos4_12_3_s2.reps.all (fun k => decide (k < 50987524)) = true := by decide +kernel
    have hge : ((PrefMul_sos4_12_3_s3.out ++ (PrefMul_sos4_12_3_s4.out ++ (PrefMul_sos4_12_3_s5.out ++ (PrefMul_sos4_12_3_s6.out ++ (PrefMul_sos4_12_3_s7.out ++ (PrefMul_sos4_12_3_s8.out ++ (PrefMul_sos4_12_3_s9.out ++ (PrefMul_sos4_12_3_s10.out ++ (PrefMul_sos4_12_3_s11.out ++ (PrefMul_sos4_12_3_s12.out ++ (PrefMul_sos4_12_3_s13.out ++ PrefMul_sos4_12_3_s14.out)))))))))))).all (fun t => decide (50987524 ≤ t.1)) = true := by decide +kernel
    intro k hk t ht
    have hk' : k < 50987524 := of_decide_eq_true (List.all_eq_true.mp hlt k hk)
    have ht' : 50987524 ≤ t.1 := of_decide_eq_true (List.all_eq_true.mp hge t ht)
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hk' ht')
  have h_2 := checkS4PrefConvOverReps_append S4Equiv_sos4_12_3.pre PrefMul_sos4_12_3_base.qTree PrefMul_sos4_12_3_base.qExpected.length 8 PrefMul_sos4_12_3_s2.reps _ PrefMul_sos4_12_3_s2.out _ PrefMul_sos4_12_3_s2.hints _ PrefMul_sos4_12_3_s2.conv_ok h_3 hsep_2
  have hsep_1 : ∀ k ∈ PrefMul_sos4_12_3_s1.reps, ∀ t ∈ (PrefMul_sos4_12_3_s2.out ++ (PrefMul_sos4_12_3_s3.out ++ (PrefMul_sos4_12_3_s4.out ++ (PrefMul_sos4_12_3_s5.out ++ (PrefMul_sos4_12_3_s6.out ++ (PrefMul_sos4_12_3_s7.out ++ (PrefMul_sos4_12_3_s8.out ++ (PrefMul_sos4_12_3_s9.out ++ (PrefMul_sos4_12_3_s10.out ++ (PrefMul_sos4_12_3_s11.out ++ (PrefMul_sos4_12_3_s12.out ++ (PrefMul_sos4_12_3_s13.out ++ PrefMul_sos4_12_3_s14.out)))))))))))), t.1 ≠ k := by
    have hlt : PrefMul_sos4_12_3_s1.reps.all (fun k => decide (k < 33882375)) = true := by decide +kernel
    have hge : ((PrefMul_sos4_12_3_s2.out ++ (PrefMul_sos4_12_3_s3.out ++ (PrefMul_sos4_12_3_s4.out ++ (PrefMul_sos4_12_3_s5.out ++ (PrefMul_sos4_12_3_s6.out ++ (PrefMul_sos4_12_3_s7.out ++ (PrefMul_sos4_12_3_s8.out ++ (PrefMul_sos4_12_3_s9.out ++ (PrefMul_sos4_12_3_s10.out ++ (PrefMul_sos4_12_3_s11.out ++ (PrefMul_sos4_12_3_s12.out ++ (PrefMul_sos4_12_3_s13.out ++ PrefMul_sos4_12_3_s14.out))))))))))))).all (fun t => decide (33882375 ≤ t.1)) = true := by decide +kernel
    intro k hk t ht
    have hk' : k < 33882375 := of_decide_eq_true (List.all_eq_true.mp hlt k hk)
    have ht' : 33882375 ≤ t.1 := of_decide_eq_true (List.all_eq_true.mp hge t ht)
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hk' ht')
  have h_1 := checkS4PrefConvOverReps_append S4Equiv_sos4_12_3.pre PrefMul_sos4_12_3_base.qTree PrefMul_sos4_12_3_base.qExpected.length 8 PrefMul_sos4_12_3_s1.reps _ PrefMul_sos4_12_3_s1.out _ PrefMul_sos4_12_3_s1.hints _ PrefMul_sos4_12_3_s1.conv_ok h_2 hsep_1
  have hsep_0 : ∀ k ∈ PrefMul_sos4_12_3_s0.reps, ∀ t ∈ (PrefMul_sos4_12_3_s1.out ++ (PrefMul_sos4_12_3_s2.out ++ (PrefMul_sos4_12_3_s3.out ++ (PrefMul_sos4_12_3_s4.out ++ (PrefMul_sos4_12_3_s5.out ++ (PrefMul_sos4_12_3_s6.out ++ (PrefMul_sos4_12_3_s7.out ++ (PrefMul_sos4_12_3_s8.out ++ (PrefMul_sos4_12_3_s9.out ++ (PrefMul_sos4_12_3_s10.out ++ (PrefMul_sos4_12_3_s11.out ++ (PrefMul_sos4_12_3_s12.out ++ (PrefMul_sos4_12_3_s13.out ++ PrefMul_sos4_12_3_s14.out))))))))))))), t.1 ≠ k := by
    have hlt : PrefMul_sos4_12_3_s0.reps.all (fun k => decide (k < 17040138)) = true := by decide +kernel
    have hge : ((PrefMul_sos4_12_3_s1.out ++ (PrefMul_sos4_12_3_s2.out ++ (PrefMul_sos4_12_3_s3.out ++ (PrefMul_sos4_12_3_s4.out ++ (PrefMul_sos4_12_3_s5.out ++ (PrefMul_sos4_12_3_s6.out ++ (PrefMul_sos4_12_3_s7.out ++ (PrefMul_sos4_12_3_s8.out ++ (PrefMul_sos4_12_3_s9.out ++ (PrefMul_sos4_12_3_s10.out ++ (PrefMul_sos4_12_3_s11.out ++ (PrefMul_sos4_12_3_s12.out ++ (PrefMul_sos4_12_3_s13.out ++ PrefMul_sos4_12_3_s14.out)))))))))))))).all (fun t => decide (17040138 ≤ t.1)) = true := by decide +kernel
    intro k hk t ht
    have hk' : k < 17040138 := of_decide_eq_true (List.all_eq_true.mp hlt k hk)
    have ht' : 17040138 ≤ t.1 := of_decide_eq_true (List.all_eq_true.mp hge t ht)
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hk' ht')
  have h_0 := checkS4PrefConvOverReps_append S4Equiv_sos4_12_3.pre PrefMul_sos4_12_3_base.qTree PrefMul_sos4_12_3_base.qExpected.length 8 PrefMul_sos4_12_3_s0.reps _ PrefMul_sos4_12_3_s0.out _ PrefMul_sos4_12_3_s0.hints _ PrefMul_sos4_12_3_s0.conv_ok h_1 hsep_0
  have hreps : (PrefMul_sos4_12_3_s0.reps ++ (PrefMul_sos4_12_3_s1.reps ++ (PrefMul_sos4_12_3_s2.reps ++ (PrefMul_sos4_12_3_s3.reps ++ (PrefMul_sos4_12_3_s4.reps ++ (PrefMul_sos4_12_3_s5.reps ++ (PrefMul_sos4_12_3_s6.reps ++ (PrefMul_sos4_12_3_s7.reps ++ (PrefMul_sos4_12_3_s8.reps ++ (PrefMul_sos4_12_3_s9.reps ++ (PrefMul_sos4_12_3_s10.reps ++ (PrefMul_sos4_12_3_s11.reps ++ (PrefMul_sos4_12_3_s12.reps ++ (PrefMul_sos4_12_3_s13.reps ++ PrefMul_sos4_12_3_s14.reps)))))))))))))) = canonReps20 := by
    simp only [canonReps20, canonReps20Chunks, PrefMul_sos4_12_3_s0.reps,PrefMul_sos4_12_3_s1.reps,PrefMul_sos4_12_3_s2.reps,PrefMul_sos4_12_3_s3.reps,PrefMul_sos4_12_3_s4.reps,PrefMul_sos4_12_3_s5.reps,PrefMul_sos4_12_3_s6.reps,PrefMul_sos4_12_3_s7.reps,PrefMul_sos4_12_3_s8.reps,PrefMul_sos4_12_3_s9.reps,PrefMul_sos4_12_3_s10.reps,PrefMul_sos4_12_3_s11.reps,PrefMul_sos4_12_3_s12.reps,PrefMul_sos4_12_3_s13.reps,PrefMul_sos4_12_3_s14.reps, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  have hout : (PrefMul_sos4_12_3_s0.out ++ (PrefMul_sos4_12_3_s1.out ++ (PrefMul_sos4_12_3_s2.out ++ (PrefMul_sos4_12_3_s3.out ++ (PrefMul_sos4_12_3_s4.out ++ (PrefMul_sos4_12_3_s5.out ++ (PrefMul_sos4_12_3_s6.out ++ (PrefMul_sos4_12_3_s7.out ++ (PrefMul_sos4_12_3_s8.out ++ (PrefMul_sos4_12_3_s9.out ++ (PrefMul_sos4_12_3_s10.out ++ (PrefMul_sos4_12_3_s11.out ++ (PrefMul_sos4_12_3_s12.out ++ (PrefMul_sos4_12_3_s13.out ++ PrefMul_sos4_12_3_s14.out)))))))))))))) = blockC4Scaled := by
    simp only [blockC4Scaled, List.flatten_cons, List.flatten_nil, List.append_nil]
  have hhints : (PrefMul_sos4_12_3_s0.hints ++ (PrefMul_sos4_12_3_s1.hints ++ (PrefMul_sos4_12_3_s2.hints ++ (PrefMul_sos4_12_3_s3.hints ++ (PrefMul_sos4_12_3_s4.hints ++ (PrefMul_sos4_12_3_s5.hints ++ (PrefMul_sos4_12_3_s6.hints ++ (PrefMul_sos4_12_3_s7.hints ++ (PrefMul_sos4_12_3_s8.hints ++ (PrefMul_sos4_12_3_s9.hints ++ (PrefMul_sos4_12_3_s10.hints ++ (PrefMul_sos4_12_3_s11.hints ++ (PrefMul_sos4_12_3_s12.hints ++ (PrefMul_sos4_12_3_s13.hints ++ PrefMul_sos4_12_3_s14.hints)))))))))))))) = convHints := by
    simp only [convHints, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [hreps, hout, hhints] at h_0
  exact h_0

theorem block_coeff_eq : ∀ mk ∈ canonReps20, isValidMonKey6 mk = true →
    S4Equiv_sos4_12_3.block_mv.coeff (monToFinsupp mk) = (polyCoeff blockC4Scaled mk : ℝ) := by
  have hQ_match : ∀ k : MonKey6, isValidMonKey6 k = true → monDeg6 k ≤ 8 → k = s4CanonRep k →
      S4Equiv_sos4_12_3.Q_mv.coeff (monToFinsupp k) = (polyCoeff PrefMul_sos4_12_3_base.qExpected k : ℝ) := by
    have hcov := checkS4QCoverage_sound 29 4 8 Witness.W_sos4_12_3.F canonReps20 canonReps20_mem
      [(21731147187750000, S4Equiv_sos4_12_3.basis_p0, S4Equiv_sos4_12_3.bkts_p0, PrefMul_sos4_12_3_base.allChks_p0),(10865573593875000, S4Equiv_sos4_12_3.basis_p1, S4Equiv_sos4_12_3.bkts_p1, PrefMul_sos4_12_3_base.allChks_p1),(32596720781625000, S4Equiv_sos4_12_3.basis_p2, S4Equiv_sos4_12_3.bkts_p2, PrefMul_sos4_12_3_base.allChks_p2)] ?_ PrefMul_sos4_12_3_base.qExpected PrefMul_sos4_12_3_base.qCov_ok
    · intro k hv hd hrep
      have hk := hcov k hv hd hrep
      have hsum_eq : ([(21731147187750000, S4Equiv_sos4_12_3.basis_p0, S4Equiv_sos4_12_3.bkts_p0, PrefMul_sos4_12_3_base.allChks_p0),(10865573593875000, S4Equiv_sos4_12_3.basis_p1, S4Equiv_sos4_12_3.bkts_p1, PrefMul_sos4_12_3_base.allChks_p1),(32596720781625000, S4Equiv_sos4_12_3.basis_p2, S4Equiv_sos4_12_3.bkts_p2, PrefMul_sos4_12_3_base.allChks_p2)].map fun (p : S4PartSpec) => MvPolynomial.C (p.1 : ℝ) * quadFormMvPoly 29 Witness.W_sos4_12_3.F p.2.1).sum = S4Equiv_sos4_12_3.Q_mv := by
        unfold S4Equiv_sos4_12_3.Q_mv; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; push_cast; ring
      rw [← hsum_eq]; exact hk
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · refine ⟨S4Equiv_sos4_12_3.bkts_p0_match, S4Equiv_sos4_12_3.bkts_p0_valid, fun e he t ht hlt => ?_⟩
        simp only [PrefMul_sos4_12_3_base.allChks_p0, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with ⟨l, hl, hmem⟩
        subst hl; exact Sos4_sos4_12_3_p0_s0.entries_sound e hmem t ht hlt
      · refine ⟨S4Equiv_sos4_12_3.bkts_p1_match, S4Equiv_sos4_12_3.bkts_p1_valid, fun e he t ht hlt => ?_⟩
        simp only [PrefMul_sos4_12_3_base.allChks_p1, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with ⟨l, hl, hmem⟩
        subst hl; exact Sos4_sos4_12_3_p1_s0.entries_sound e hmem t ht hlt
      · refine ⟨S4Equiv_sos4_12_3.bkts_p2_match, S4Equiv_sos4_12_3.bkts_p2_valid, fun e he t ht hlt => ?_⟩
        simp only [PrefMul_sos4_12_3_base.allChks_p2, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with ⟨l, hl, hmem⟩
        subst hl; exact Sos4_sos4_12_3_p2_s0.entries_sound e hmem t ht hlt
  have hq_can : ∀ t ∈ PrefMul_sos4_12_3_base.qExpected, isValidMonKey6 t.1 = true ∧ t.1 = s4CanonRep t.1 := by
    have h := PrefMul_sos4_12_3_base.qExpected_canon; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; exact h
  exact checkS4PrefConvOverReps_sound S4Equiv_sos4_12_3.pre PrefMul_sos4_12_3_base.qExpected blockC4Scaled 8 canonReps20 convHints S4Equiv_sos4_12_3.Q_mv
    canonReps20_pairwise out_sort PrefMul_sos4_12_3_base.qExpected_sort PrefMul_sos4_12_3_base.qExpected_len hq_can S4Equiv_sos4_12_3.Q_mv_deg_le S4Equiv_sos4_12_3.Q_mv_s4_inv hQ_match S4Equiv_sos4_12_3.pre_valid prefConv_ok


end ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_sos4_12_3
end
