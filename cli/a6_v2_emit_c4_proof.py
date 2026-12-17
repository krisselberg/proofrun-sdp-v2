#!/usr/bin/env python3
"""
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 ProofRun Contributors

a6_v2_emit_c4_proof.py — Complete C4 (60 S4Equiv + sharded Sos4 + 60 PrefMul
+ ZonalC4SBase + ZonalC4BTotal + 16 ZonalC4Contract + 10 AssembleC4_grp + AssembleC4)
and final `A6Cos13/Proof.lean` emitters for `proofrun-sdp-v2` A(6, arccos 1/3) <= 33.
"""

from __future__ import annotations

from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import permutations
from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple

import a6_v2_data as D
from a6_v2_emit_c3 import _build_spow_table
from a6_v2_emit_w_c1_c3 import HEADER

ALL_VERT_PERMS = list(permutations([0, 1, 2, 3]))
EDGE_PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
EDGE_MAP = {p: i for i, p in enumerate(EDGE_PAIRS)}


def perm_mon_by_vert_py(vp_vert: Tuple[int, ...], k: int) -> int:
    ev = D.unpack_ev_key(k, 6)
    out = []
    for a, b in EDGE_PAIRS:
        na, nb = vp_vert[a], vp_vert[b]
        if na > nb:
            na, nb = nb, na
        out.append(ev[EDGE_MAP[(na, nb)]])
    return D.pack_ev_key(out)


def find_vert_perm_idx(diff_k: int, canon_k: int) -> int:
    for pid, vp in enumerate(ALL_VERT_PERMS):
        if perm_mon_by_vert_py(vp, diff_k) == canon_k:
            return pid
    raise RuntimeError(f"No S_4 vert perm maps {D.unpack_ev_key(diff_k)} -> {D.unpack_ev_key(canon_k)}")


def _emit_one_sos4_block(args: Tuple[str, str, str, str, Dict[Tuple[int, ...], Tuple[Tuple[int, ...], int]], Dict[Tuple[int, ...], Set[Tuple[int, int]]], List[int]]) -> Tuple[str, Dict[int, int], Dict[str, object]]:
    bn, pfac_dir_s, poly_dir_s, out_dir_s, rep_map, canon_by_g4, canon_keys = args
    pfac_dir, poly_dir, out_dir = Path(pfac_dir_s), Path(poly_dir_s), Path(out_dir_s)
    c4_dir = out_dir / "Constraints" / "C4"
    c4_dir.mkdir(parents=True, exist_ok=True)

    dim, _, _, rows = D.load_pfac(pfac_dir / f"{bn}.pfac")
    M = D.compute_M_from_rows(rows)
    npre, nvec, parts = D.parse_poly_file(poly_dir / f"poly_4_{bn}.txt")
    assert dim == nvec
    use_band1 = dim <= 256

    # Common prefactor w0 (scaled by den_p0)
    den_p0 = 1
    for _, c in parts[0][0]:
        den_p0 = D.lcm(den_p0, c.denominator)
    w0_dict = {D.pack_ev_key(ev): int(c * den_p0) for ev, c in parts[0][0]}
    widx, wnum, wden = D.match_canonical_weight(w0_dict, 4)
    k0 = min(w0_dict.keys())
    pre0_q = {D.pack_ev_key(ev): c for ev, c in parts[0][0]}
    ratios_q = [{D.pack_ev_key(ev): c for ev, c in parts[p][0]}[k0] / pre0_q[k0] for p in range(npre)]

    vecs_int: List[List[Dict[int, int]]] = []
    q_part_mults: List[int] = []
    max_deg_b = 0
    for p_idx in range(npre):
        pre_raw, vecs_raw = parts[p_idx]
        dp = 1
        for _, c in pre_raw:
            dp = D.lcm(dp, c.denominator)
        dv = 1
        for v in vecs_raw:
            for ev, c in v:
                dv = D.lcm(dv, c.denominator)
                max_deg_b = max(max_deg_b, sum(ev))
        sp = D.DELTA_4 // (dp * dv * dv)
        assert sp * dp * dv * dv == D.DELTA_4
        m_q = Fraction(sp * dp, den_p0) * ratios_q[p_idx]
        assert m_q.denominator == 1 and m_q.numerator > 0
        q_part_mults.append(int(m_q))
        vecs_int.append([{D.pack_ev_key(ev): int(c * dv) for ev, c in v} for v in vecs_raw])

    pre_deg = max(sum(D.unpack_ev_key(k, 6)) for k in w0_dict.keys())
    max_deg_q = 20 - pre_deg
    assert 2 * max_deg_b <= max_deg_q

    # Solve S_4 equivariance on q_part_mults!
    d_s12, rho_s12 = D.solve_s4_rho(vecs_int, q_part_mults, D.GEN_S12)
    d_c1234, rho_c1234 = D.solve_s4_rho(vecs_int, q_part_mults, D.GEN_C1234)

    # Build g4Buckets per part (single source of truth!)
    part_bkts: List[Dict[int, Dict[Tuple[int, int], List[Tuple[int, int]]]]] = []
    for p_idx in range(npre):
        bkts: Dict[int, Dict[Tuple[int, int], List[Tuple[int, int]]]] = {}
        for a, vdict in enumerate(vecs_int[p_idx]):
            for mk, ci in vdict.items():
                ev = D.unpack_ev_key(mk, 6)
                g4k = D.pack_ev_key((0, 0, ev[2], ev[3], ev[4], ev[5]))
                bkts.setdefault(g4k, {}).setdefault((ev[0], ev[1]), []).append((a, ci))
        part_bkts.append(bkts)

    # 1. Emit S4Equiv_<bn>.lean
    eq_mod = f"S4Equiv_{bn}"
    eq_lines: List[str] = [
        HEADER,
        "",
        "public import ProofrunSdpV2",
        f"public import ProofrunSdpV2.A6Cos13.Witness.W_{bn}",
        "",
        "@[expose] public section",
        "",
        f"namespace ProofrunSdpV2.A6Cos13.Constraints.C4.{eq_mod}",
        "open ProofrunSdpV2",
        "open ProofrunSdpV2.A6Cos13",
        "set_option maxRecDepth 30000",
        "set_option maxHeartbeats 200000000",
        "set_option maxRecDepth 200000",
        "",
        f"def dim : Nat := {dim}",
        f"def npre : Nat := {npre}",
        f"def maxDegB : Nat := {max_deg_b}",
        f"def maxDegQ : Nat := {max_deg_q}",
        f"def pre : SparseIntPoly := {D.fmt_poly_compact(sorted(w0_dict.items()))}",
        f"theorem pre_ok : checkPrefactorMultiple pre (canonicalWeight4 {widx}) {D.fmt_int_compact(wnum)} {D.fmt_int_compact(wden)} = true := by decide +kernel",
        "theorem pre_valid : ∀ t ∈ pre, isValidMonKey6 t.1 = true := by decide +kernel",
        f"theorem pre_deg_le : ∀ t ∈ pre, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ {pre_deg} := by decide +kernel",
        "",
        "def alpha : Nat → Int",
    ]
    for p_idx, qm in enumerate(q_part_mults):
        eq_lines.append(f"  | {p_idx} => {D.fmt_int_compact(qm)}")
    eq_lines.append("  | _ => 0")
    eq_lines.append("")
    eq_lines.append(f"def d_s12 : Int := {D.fmt_int_compact(d_s12)}")
    eq_lines.append("def rho_s12 : Nat → Nat → Int")
    for p in range(npre):
        for q in range(npre):
            if rho_s12[p][q] != 0:
                eq_lines.append(f"  | {p}, {q} => {D.fmt_int_compact(rho_s12[p][q])}")
    eq_lines.append("  | _, _ => 0")
    eq_lines.append(f"def d_c1234 : Int := {D.fmt_int_compact(d_c1234)}")
    eq_lines.append("def rho_c1234 : Nat → Nat → Int")
    for p in range(npre):
        for q in range(npre):
            if rho_c1234[p][q] != 0:
                eq_lines.append(f"  | {p}, {q} => {D.fmt_int_compact(rho_c1234[p][q])}")
    eq_lines.append("  | _, _ => 0")
    eq_lines.append("")

    for p_idx in range(npre):
        bkt_items = []
        for g4k in sorted(part_bkts[p_idx].keys()):
            es = ",".join(
                f"({e0},{e1},[" + ",".join(f"({a},{D.fmt_int_compact(c)})" for a, c in cp) + "])"
                for (e0, e1), cp in sorted(part_bkts[p_idx][g4k].items())
            )
            bkt_items.append(f"({g4k},[{es}])")
        D.emit_chunked_list_def(eq_lines, f"bkts_p{p_idx}", "Nat × List G4MonEntry", bkt_items, chunk_size=32, per_line=1)
        # Emit basis_p{p_idx} as a balanced BTree SparseIntPoly or pattern match (pattern match <= 1040 rows -> 1040 lines << 10,000!)
        eq_lines.append(f"def basis_p{p_idx} : Nat → SparseIntPoly")
        for a in range(nvec):
            ts = sorted(vecs_int[p_idx][a].items())
            eq_lines.append(f"  | {a} => {D.fmt_poly_compact(ts)}")
        eq_lines.append("  | _ => []")
        eq_lines.append(f"theorem bkts_p{p_idx}_match : checkBucketsMatchBasis {dim} bkts_p{p_idx} basis_p{p_idx} = true := by decide +kernel")
        eq_lines.append(f"theorem bkts_p{p_idx}_valid : checkG4BucketsValid {dim} {max_deg_b} bkts_p{p_idx} = true := by decide +kernel")
        eq_lines.append(f"theorem bas_p{p_idx}_deg : ∀ i < {dim}, ∀ t ∈ basis_p{p_idx} i, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ {max_deg_b} := by decide +kernel")
        eq_lines.append("")

    eq_lines.append("def basis : Nat → Nat → SparseIntPoly")
    for p_idx in range(npre):
        eq_lines.append(f"  | {p_idx} => basis_p{p_idx}")
    eq_lines.append("  | _ => fun _ => []")
    eq_lines.extend([
        "",
        "theorem equiv_ok : checkBlockS4Equiv npre dim alpha pre d_s12 rho_s12 d_c1234 rho_c1234 basis = true := by decide +kernel",
        "theorem equiv_Q_ok : checkBlockS4Equiv npre dim alpha [(0, 1)] d_s12 rho_s12 d_c1234 rho_c1234 basis = true := by",
        "  have h := equiv_ok",
        "  unfold checkBlockS4Equiv at h ⊢",
        "  simp only [Bool.and_eq_true] at h ⊢",
        "  exact ⟨⟨⟨⟨⟨by decide, by decide⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩",
        "",
        f"noncomputable def Q_mv : MvPolynomial (Fin 6) ℝ :=",
        "  (" + " + ".join(f"MvPolynomial.C ({D.fmt_int_compact(q_part_mults[p])} : ℝ) * quadFormMvPoly {dim} Witness.W_{bn}.F basis_p{p}" for p in range(npre)) + ")",
        "",
        "noncomputable def block_mv : MvPolynomial (Fin 6) ℝ := toMvPolyR pre * Q_mv",
        "",
        "theorem Q_mv_eval (x : Fin 6 → ℝ) :",
        "    MvPolynomial.eval x Q_mv = ∑ p ∈ Finset.range npre, (alpha p : ℝ) *",
        f"      ∑ i ∈ Finset.range dim, ∑ j ∈ Finset.range dim,",
        f"        ((sumFin Witness.W_{bn}.F.dim (fun k => Witness.W_{bn}.F.getEntry i k * Witness.W_{bn}.F.getEntry j k) : ℤ) : ℝ) *",
        "        evalPoly6R (basis p i) x * evalPoly6R (basis p j) x := by",
        f"  have hsum : ∀ (f : ℕ → SparseIntPoly),",
        f"      (∑ i ∈ Finset.range {dim}, ∑ j ∈ Finset.range {dim},",
        f"        evalPoly6R (f i) x *",
        f"          ((sumFin Witness.W_{bn}.F.dim (fun k => Witness.W_{bn}.F.getEntry i k * Witness.W_{bn}.F.getEntry j k) : ℤ) : ℝ) *",
        f"          evalPoly6R (f j) x) =",
        f"      ∑ i ∈ Finset.range {dim}, ∑ j ∈ Finset.range {dim},",
        f"        ((sumFin Witness.W_{bn}.F.dim (fun k => Witness.W_{bn}.F.getEntry i k * Witness.W_{bn}.F.getEntry j k) : ℤ) : ℝ) *",
        f"        evalPoly6R (f i) x * evalPoly6R (f j) x :=",
        "    fun f => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring",
        "  unfold Q_mv npre dim",
        "  rw [" + ", ".join(["Finset.sum_range_succ"] * npre + ["Finset.sum_range_zero", "zero_add"]) + "]",
        ("  simp only [map_add, map_mul, MvPolynomial.eval_C, eval_quadFormMvPoly, alpha, basis, hsum]"
         if npre > 1 else
         "  simp only [map_mul, MvPolynomial.eval_C, eval_quadFormMvPoly, alpha, basis, hsum]"),
        "  ring",
        "",
        "theorem Q_mv_s4_inv : ∀ σ ∈ allS4VertPerms, ∀ x : Fin 6 → ℝ,",
        "    MvPolynomial.eval (permVec6 σ x) Q_mv = MvPolynomial.eval x Q_mv := by",
        "  intro σ hσ x",
        f"  have h := checkBlockS4Equiv_sound npre dim alpha [(0, 1)] d_s12 rho_s12 d_c1234 rho_c1234 basis",
        f"    (fun i j => sumFin Witness.W_{bn}.F.dim (fun k => Witness.W_{bn}.F.getEntry i k * Witness.W_{bn}.F.getEntry j k)) equiv_Q_ok σ hσ x",
        "  dsimp only at h",
        "  have hw : ∀ y, evalPoly6R [(0, 1)] y = 1 := fun y => by simp [evalPoly6R, evalMon6R_zero]",
        "  rw [hw, hw, one_mul, one_mul] at h",
        "  rw [Q_mv_eval, Q_mv_eval, h]",
        "",
        "theorem block_mv_s4_inv : ∀ σ ∈ allS4VertPerms, ∀ x : Fin 6 → ℝ,",
        "    MvPolynomial.eval (permVec6 σ x) block_mv = MvPolynomial.eval x block_mv := by",
        "  intro σ hσ x",
        f"  have h := checkBlockS4Equiv_sound npre dim alpha pre d_s12 rho_s12 d_c1234 rho_c1234 basis",
        f"    (fun i j => sumFin Witness.W_{bn}.F.dim (fun k => Witness.W_{bn}.F.getEntry i k * Witness.W_{bn}.F.getEntry j k)) equiv_ok σ hσ x",
        "  dsimp only at h",
        "  unfold block_mv; simp only [map_mul, eval_toMvPolyR, Q_mv_eval]; exact h",
        "",
        "theorem Q_mv_deg_le : ∀ m ∈ Q_mv.support, ∑ r : Fin 6, m r ≤ maxDegQ := by",
        "  unfold Q_mv",
    ])
    if npre == 1:
        eq_lines.append(f"  intro m hm; have h0 : ∀ m' ∈ (MvPolynomial.C ({D.fmt_int_compact(q_part_mults[0])} : ℝ) : MvPolynomial (Fin 6) ℝ).support, ∑ r : Fin 6, m' r ≤ 0 := fun m' hm' => by rw [MvPolynomial.C_apply] at hm'; have := MvPolynomial.support_monomial_subset hm'; rw [Finset.mem_singleton] at this; subst this; simp")
        eq_lines.append(f"  have hq := support_quadFormMvPoly_deg_le {dim} Witness.W_{bn}.F basis_p0 {max_deg_b} bas_p0_deg")
        eq_lines.append(f"  have h1 := support_mul_deg_le _ _ 0 ({max_deg_b} + {max_deg_b}) h0 hq m hm; unfold maxDegQ; omega")
    else:
        eq_lines.append("  have hC : ∀ (c : ℝ) (P : MvPolynomial (Fin 6) ℝ), (∀ m ∈ P.support, ∑ r : Fin 6, m r ≤ maxDegQ) → ∀ m ∈ (MvPolynomial.C c * P).support, ∑ r : Fin 6, m r ≤ maxDegQ := fun c P hP m hm => by")
        eq_lines.append("    have h0 : ∀ m' ∈ (MvPolynomial.C c : MvPolynomial (Fin 6) ℝ).support, ∑ r : Fin 6, m' r ≤ 0 := fun m' hm' => by rw [MvPolynomial.C_apply] at hm'; have := MvPolynomial.support_monomial_subset hm'; rw [Finset.mem_singleton] at this; subst this; simp")
        eq_lines.append("    simpa using support_mul_deg_le _ _ 0 maxDegQ h0 hP m hm")
        for p in range(npre):
            eq_lines.append(f"  have hp{p} : ∀ m ∈ (MvPolynomial.C ({D.fmt_int_compact(q_part_mults[p])} : ℝ) * quadFormMvPoly {dim} Witness.W_{bn}.F basis_p{p}).support, ∑ r : Fin 6, m r ≤ maxDegQ :=")
            eq_lines.append(f"    hC _ _ fun m hm => le_trans (support_quadFormMvPoly_deg_le {dim} Witness.W_{bn}.F basis_p{p} {max_deg_b} bas_p{p}_deg m hm) (by decide)")
        acc_e = "hp0"
        for p in range(1, npre):
            acc_e = f"support_add_deg_le _ _ maxDegQ ({acc_e}) hp{p}"
        eq_lines.append(f"  exact {acc_e}")

    eq_lines.extend([
        "",
        "theorem block_mv_deg_le : ∀ m ∈ block_mv.support, ∑ r : Fin 6, m r ≤ 20 := by",
        "  unfold block_mv",
        f"  have h1 := support_mul_deg_le _ _ {pre_deg} maxDegQ (support_toMvPolyR_deg_le pre {pre_deg} pre_deg_le) Q_mv_deg_le",
        "  intro m hm; have := h1 m hm; unfold maxDegQ at this; omega",
        "",
        "theorem block_mv_nonneg (a b c d : EuclideanSpace ℝ (Fin 6))",
        "    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)",
        "    (hab : inner ℝ a b ≤ 1 / 3) (hac : inner ℝ a c ≤ 1 / 3) (had : inner ℝ a d ≤ 1 / 3)",
        "    (hbc : inner ℝ b c ≤ 1 / 3) (hbd : inner ℝ b d ≤ 1 / 3) (hcd : inner ℝ c d ≤ 1 / 3) :",
        "    0 ≤ MvPolynomial.eval ![inner ℝ a b, inner ℝ a c, inner ℝ a d, inner ℝ b c, inner ℝ b d, inner ℝ c d] block_mv := by",
        ("  unfold block_mv Q_mv; simp only [map_mul, map_add, eval_toMvPolyR, MvPolynomial.eval_C]"
         if npre > 1 else
         "  unfold block_mv Q_mv; simp only [map_mul, eval_toMvPolyR, MvPolynomial.eval_C]"),
        f"  have hpre : 0 ≤ evalPoly6R pre ![inner ℝ a b, inner ℝ a c, inner ℝ a d, inner ℝ b c, inner ℝ b d, inner ℝ c d] :=",
        f"    prefactor_nonneg_of_check _ _ _ _ pre_ok _ (canonicalWeight4_nonneg_R a b c d ha hb hc hd hab hac had hbc hbd hcd _ rfl rfl rfl rfl rfl rfl {widx})",
    ])
    for p in range(npre):
        eq_lines.append(f"  have hq{p} : 0 ≤ MvPolynomial.eval ![inner ℝ a b, inner ℝ a c, inner ℝ a d, inner ℝ b c, inner ℝ b d, inner ℝ c d] (quadFormMvPoly {dim} Witness.W_{bn}.F basis_p{p}) := eval_quadFormMvPoly_nonneg _ _ _ rfl _")
    eq_lines.extend([
        "  positivity",
        "",
        f"end ProofrunSdpV2.A6Cos13.Constraints.C4.{eq_mod}",
        "end",
    ])
    D.write_lean_checked(c4_dir / f"{eq_mod}.lean", eq_lines)

    # 2. Compute exact canonical Q_p per part + emit sharded Sos4_<bn>_p<p>_s<s>.lean!
    q_combined: Dict[int, int] = {}
    shard_mods_by_part: List[List[str]] = []
    total_shards = 0
    for p_idx in range(npre):
        bkts = part_bkts[p_idx]
        bkt_keys = sorted(bkts.keys())
        # Group bucket pairs by target g4Key
        target_pairs: Dict[int, List[Tuple[int, int]]] = {}
        for k1 in bkt_keys:
            for k2 in bkt_keys:
                tk = k1 + k2
                ev_t = D.unpack_ev_key(tk, 6)
                g4_t = ev_t[2:]
                if sum(g4_t) <= max_deg_q and g4_t in canon_by_g4:
                    target_pairs.setdefault(tk, []).append((k1, k2))

        # Compute exact canonical Q_p values for each target g4Key
        entries_p: List[Tuple[int, int, List[Tuple[int, int]], int]] = []  # (g4Key, mask, tgts, cost)
        for tk in sorted(target_pairs.keys()):
            g4_t = D.unpack_ev_key(tk, 6)[2:]
            rem_deg = max_deg_q - sum(g4_t)
            canon_inners = sorted((e0, e1) for (e0, e1) in canon_by_g4[g4_t] if e0 + e1 <= rem_deg)
            if not canon_inners:
                continue
            mask = 0
            lane_set: Set[int] = set()
            for e0, e1 in canon_inners:
                ln = D.tri_index(e0 + e1, e1)
                mask |= 1 << ln
                lane_set.add(ln)
            lane_vals: Dict[int, int] = {ln: 0 for ln in lane_set}
            cost = 0
            for k1, k2 in target_pairs[tk]:
                b1, b2 = bkts[k1], bkts[k2]
                cost += len(b1) * len(b2)
                for (e02, e12), cp2 in b2.items():
                    colW = [sum(c2 * M[a][b] for b, c2 in cp2) for a in range(dim)]
                    for (e01, e11), cp1 in b1.items():
                        d01 = e01 + e02 + e11 + e12
                        if d01 <= rem_deg:
                            ln = D.tri_index(d01, e11 + e12)
                            if ln in lane_vals:
                                lane_vals[ln] += sum(c1 * colW[a] for a, c1 in cp1)
            tgts = sorted((ln, lane_vals[ln]) for ln in lane_set)
            entries_p.append((tk, mask, tgts, max(1, cost)))
            qm = q_part_mults[p_idx]
            for e0, e1 in canon_inners:
                ln = D.tri_index(e0 + e1, e1)
                v = lane_vals[ln]
                if v:
                    mk = tk + e0 + (e1 << 8)
                    nv = q_combined.get(mk, 0) + qm * v
                    if nv:
                        q_combined[mk] = nv
                    else:
                        q_combined.pop(mk, None)

        # Shard entries_p by cost cap so each shard compiles in ~15-60s!
        cost_cap = 250000 if not use_band1 else 400000
        shards: List[List[Tuple[int, int, List[Tuple[int, int]]]]] = []
        cur_sh: List[Tuple[int, int, List[Tuple[int, int]]]] = []
        cur_cost = 0
        for tk, mask, tgts, cst in entries_p:
            if cur_sh and (cur_cost + cst > cost_cap or len(cur_sh) >= 128):
                shards.append(cur_sh)
                cur_sh = []
                cur_cost = 0
            cur_sh.append((tk, mask, tgts))
            cur_cost += cst
        if cur_sh:
            shards.append(cur_sh)
        if not shards:
            shards.append([])

        p_shard_mods: List[str] = []
        for s_idx, sh_ents in enumerate(shards):
            sm = f"Sos4_{bn}_p{p_idx}_s{s_idx}"
            p_shard_mods.append(sm)
            total_shards += 1
            sh_lines: List[str] = [
                HEADER,
                "",
                "public import ProofrunSdpV2",
                f"public import ProofrunSdpV2.A6Cos13.Witness.W_{bn}",
            ]
            if not use_band1:
                sh_lines.append(f"public import ProofrunSdpV2.A6Cos13.Witness.M_{bn}")
                sh_lines.append(f"public import ProofrunSdpV2.A6Cos13.Witness.CheckM_{bn}")
            sh_lines.extend([
                f"public import ProofrunSdpV2.A6Cos13.Constraints.C4.{eq_mod}",
                "",
                "@[expose] public section",
                "",
                f"namespace ProofrunSdpV2.A6Cos13.Constraints.C4.{sm}",
                "open ProofrunSdpV2",
                "open ProofrunSdpV2.A6Cos13",
                "set_option maxRecDepth 30000",
                "set_option maxHeartbeats 200000000",
        "set_option maxRecDepth 200000",
                "",
            ])
            chk_items = [
                f"({tk},0x{msk:x},[" + ",".join(f"({ln},{D.fmt_int_compact(v)})" for ln, v in tgts) + "])"
                for tk, msk, tgts in sh_ents
            ]
            D.emit_chunked_list_def(sh_lines, "entries", "G4CheckEntry", chk_items, chunk_size=32, per_line=1)
            sh_lines.append("")
            if use_band1:
                sh_lines.extend([
                    f"theorem chk_ok : checkG4Shard1 {D.W_M1} 208 {dim} Witness.W_{bn}.maxM {max_deg_b} Witness.W_{bn}.mCols {eq_mod}.bkts_p{p_idx} entries = true := by decide +kernel",
                    f"theorem entries_sound : ∀ e ∈ entries, ∀ t ∈ e.2.2, t.1 < 231 →",
                    f"    t.2 = exactMultiPairLane (fun i j => sumFin Witness.W_{bn}.F.dim (fun r => Witness.W_{bn}.F.getEntry i r * Witness.W_{bn}.F.getEntry j r))",
                    f"      e.2.1 t.1 (g4PairsForTarget {eq_mod}.bkts_p{p_idx} e.1) :=",
                    f"  checkG4Shard1_sound {D.W_M1} 208 {max_deg_b} Witness.W_{bn}.maxM {max_deg_b} Witness.W_{bn}.F Witness.W_{bn}.mCols {eq_mod}.bkts_p{p_idx} entries",
                    f"    {eq_mod}.bkts_p{p_idx}_valid Witness.W_{bn}.mCols_exact Witness.W_{bn}.mCols_lane chk_ok",
                ])
            else:
                sh_lines.extend([
                    f"theorem chk_ok : checkG4Shard5 {D.W_M5} 208 {dim} Witness.M_{bn}.maxM {max_deg_b} Witness.M_{bn}.mCols {eq_mod}.bkts_p{p_idx} entries = true := by decide +kernel",
                    f"theorem entries_sound : ∀ e ∈ entries, ∀ t ∈ e.2.2, t.1 < 231 →",
                    f"    t.2 = exactMultiPairLane (fun i j => sumFin Witness.W_{bn}.F.dim (fun r => Witness.W_{bn}.F.getEntry i r * Witness.W_{bn}.F.getEntry j r))",
                    f"      e.2.1 t.1 (g4PairsForTarget {eq_mod}.bkts_p{p_idx} e.1) :=",
                    f"  checkG4Shard5_sound {D.W_M5} 208 {max_deg_b} Witness.M_{bn}.maxM {max_deg_b} Witness.W_{bn}.F Witness.M_{bn}.mCols {eq_mod}.bkts_p{p_idx} entries",
                    f"    (by decide) {eq_mod}.bkts_p{p_idx}_valid Witness.CheckM_{bn}.mCols_exact Witness.CheckM_{bn}.mCols_eq chk_ok",
                ])
            sh_lines.extend([
                "",
                f"end ProofrunSdpV2.A6Cos13.Constraints.C4.{sm}",
                "end",
            ])
            D.write_lean_checked(c4_dir / f"{sm}.lean", sh_lines)
        shard_mods_by_part.append(p_shard_mods)

    # 3. Compute exact prefactor-multiplied canonical blockC4Scaled + packed hints!
    w0_sorted = sorted(w0_dict.items())
    w0_evs = [(D.unpack_ev_key(k, 6), c) for k, c in w0_sorted]
    q_sorted = sorted(q_combined.items())
    q_k2idx = {k: i for i, (k, _) in enumerate(q_sorted)}
    q_sz = len(q_sorted)

    blk_scaled_canon: Dict[int, int] = {}
    hints_per_rep: List[List[int]] = []
    for mk in canon_keys:
        ev = D.unpack_ev_key(mk, 6)
        acc_v = 0
        hs: List[int] = []
        for pev, pc in w0_evs:
            if all(ev[r] >= pev[r] for r in range(6)):
                diff_ev = tuple(ev[r] - pev[r] for r in range(6))
                if sum(diff_ev) <= max_deg_q:
                    rep_ev, _ = rep_map[diff_ev]
                    rk = D.pack_ev_key(rep_ev)
                    if rk in q_k2idx:
                        qi = q_k2idx[rk]
                        pid = find_vert_perm_idx(D.pack_ev_key(diff_ev), rk)
                        hs.append(qi * 24 + pid)
                        acc_v += pc * q_combined[rk]
                    else:
                        hs.append(q_sz * 24)
        hints_per_rep.append(hs)
        if acc_v != 0:
            blk_scaled_canon[mk] = acc_v

    # 4. Emit PrefMul_<bn>.lean
    pm_mod = f"PrefMul_{bn}"
    pm_lines: List[str] = [
        HEADER,
        "",
        "public import ProofrunSdpV2",
        "public import ProofrunSdpV2.A6Cos13.CanonReps20",
        f"public import ProofrunSdpV2.A6Cos13.Witness.W_{bn}",
        f"public import ProofrunSdpV2.A6Cos13.Constraints.C4.{eq_mod}",
    ]
    for p_idx in range(npre):
        for sm in shard_mods_by_part[p_idx]:
            pm_lines.append(f"public import ProofrunSdpV2.A6Cos13.Constraints.C4.{sm}")
    pm_lines.extend([
        "",
        "@[expose] public section",
        "",
        f"namespace ProofrunSdpV2.A6Cos13.Constraints.C4.{pm_mod}",
        "open ProofrunSdpV2",
        "open ProofrunSdpV2.A6Cos13",
        "set_option maxRecDepth 30000",
        "set_option maxHeartbeats 200000000",
        "set_option maxRecDepth 200000",
        "",
    ])
    for p_idx in range(npre):
        sh_list = ",".join(f"{sm}.entries" for sm in shard_mods_by_part[p_idx])
        pm_lines.append(f"private def allChks_p{p_idx} : List G4CheckEntry := [{sh_list}].flatten")
    D.emit_chunked_list_def(
        pm_lines, "qExpected", "MonKey6 × Int",
        [f"({k},{D.fmt_int_compact(v)})" for k, v in q_sorted],
        chunk_size=128, per_line=12, is_private=True,
    )
    D.emit_chunked_list_def(
        pm_lines, "blockC4Scaled", "MonKey6 × Int",
        [f"({k},{D.fmt_int_compact(v)})" for k, v in sorted(blk_scaled_canon.items())],
        chunk_size=128, per_line=12,
    )
    D.emit_chunked_list_def(
        pm_lines, "convHints", "List Nat",
        ["[" + ",".join(str(h) for h in hs) + "]" for hs in hints_per_rep],
        chunk_size=256, per_line=16, is_private=True,
    )

    parts_data_expr = "[" + ",".join(
        f"({D.fmt_int_compact(q_part_mults[p])}, {eq_mod}.bkts_p{p}, allChks_p{p})" for p in range(npre)
    ) + "]"
    parts_spec_expr = "[" + ",".join(
        f"({D.fmt_int_compact(q_part_mults[p])}, {eq_mod}.basis_p{p}, {eq_mod}.bkts_p{p}, allChks_p{p})" for p in range(npre)
    ) + "]"

    pm_lines.extend([
        "",
        f"private theorem qCov_ok : checkS4QCoverage {max_deg_q} canonReps20 {parts_data_expr} qExpected = true := by decide +kernel",
        "private theorem qExpected_sort : isSortedNoDup qExpected = true := by decide +kernel",
        "private theorem qExpected_len : qExpected.length < 65536 := by decide +kernel",
        "private theorem qExpected_canon : qExpected.all (fun t => isValidMonKey6 t.1 && decide (t.1 = s4CanonRep t.1)) = true := by decide +kernel",
        "private theorem out_sort : isSortedNoDup blockC4Scaled = true := by decide +kernel",
        f"private theorem prefConv_ok : checkS4PrefConvOverReps {eq_mod}.pre (buildPolyBTree qExpected) qExpected.length {max_deg_q} canonReps20 blockC4Scaled convHints = true := by decide +kernel",
        "",
        f"theorem block_coeff_eq : ∀ mk ∈ canonReps20, isValidMonKey6 mk = true →",
        f"    {eq_mod}.block_mv.coeff (monToFinsupp mk) = (polyCoeff blockC4Scaled mk : ℝ) := by",
        f"  have hQ_match : ∀ k : MonKey6, isValidMonKey6 k = true → monDeg6 k ≤ {max_deg_q} → k = s4CanonRep k →",
        f"      {eq_mod}.Q_mv.coeff (monToFinsupp k) = (polyCoeff qExpected k : ℝ) := by",
        f"    have hcov := checkS4QCoverage_sound {dim} {max_deg_b} {max_deg_q} Witness.W_{bn}.F canonReps20 canonReps20_mem",
        f"      {parts_spec_expr} ?_ qExpected qCov_ok",
        f"    · intro k hv hd hrep",
        f"      have hk := hcov k hv hd hrep",
        f"      have hsum_eq : ({parts_spec_expr}.map fun (p : S4PartSpec) => MvPolynomial.C (p.1 : ℝ) * quadFormMvPoly {dim} Witness.W_{bn}.F p.2.1).sum = {eq_mod}.Q_mv := by",
        f"        unfold {eq_mod}.Q_mv; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ring",
        f"      rw [← hsum_eq]; exact hk",
        f"    · intro p hp",
        f"      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp",
    ])
    if npre == 1:
        pm_lines.append("      subst hp")
        pm_lines.append(f"      refine ⟨{eq_mod}.bkts_p0_match, {eq_mod}.bkts_p0_valid, fun e he t ht hlt => ?_⟩")
        pm_lines.append("      simp only [allChks_p0, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he")
        pm_lines.append("      rcases he with ⟨l, hl, hmem⟩")
        if len(shard_mods_by_part[0]) == 1:
            pm_lines.append(f"      subst hl; exact {shard_mods_by_part[0][0]}.entries_sound e hmem t ht hlt")
        else:
            pm_lines.append("      rcases hl with " + " | ".join("rfl" for _ in shard_mods_by_part[0]))
            for sm in shard_mods_by_part[0]:
                pm_lines.append(f"      · exact {sm}.entries_sound e hmem t ht hlt")
    else:
        pm_lines.append("      rcases hp with " + " | ".join("rfl" for _ in range(npre)))
        for p_idx in range(npre):
            pm_lines.append(f"      · refine ⟨{eq_mod}.bkts_p{p_idx}_match, {eq_mod}.bkts_p{p_idx}_valid, fun e he t ht hlt => ?_⟩")
            pm_lines.append(f"        simp only [allChks_p{p_idx}, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he")
            pm_lines.append("        rcases he with ⟨l, hl, hmem⟩")
            if len(shard_mods_by_part[p_idx]) == 1:
                pm_lines.append(f"        subst hl; exact {shard_mods_by_part[p_idx][0]}.entries_sound e hmem t ht hlt")
            else:
                pm_lines.append("        rcases hl with " + " | ".join("rfl" for _ in shard_mods_by_part[p_idx]))
                for sm in shard_mods_by_part[p_idx]:
                    pm_lines.append(f"        · exact {sm}.entries_sound e hmem t ht hlt")

    pm_lines.extend([
        "  have hq_can : ∀ t ∈ qExpected, isValidMonKey6 t.1 = true ∧ t.1 = s4CanonRep t.1 := by",
        "    have h := qExpected_canon; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; exact h",
        f"  exact checkS4PrefConvOverReps_sound {eq_mod}.pre qExpected blockC4Scaled {max_deg_q} canonReps20 convHints {eq_mod}.Q_mv",
        f"    canonReps20_pairwise out_sort qExpected_sort qExpected_len hq_can {eq_mod}.Q_mv_deg_le {eq_mod}.Q_mv_s4_inv hQ_match {eq_mod}.pre_valid prefConv_ok",
        "",
        f"end ProofrunSdpV2.A6Cos13.Constraints.C4.{pm_mod}",
        "end",
    ])
    D.write_lean_checked(c4_dir / f"{pm_mod}.lean", pm_lines)
    return bn, blk_scaled_canon, {"shards": total_shards, "q_terms": len(q_sorted), "out_terms": len(blk_scaled_canon)}


def emit_c4_and_proof(
    zonal22_targets: Dict[str, Dict[Tuple[int, int, int, int], Dict[Tuple[int, int], int]]],
    pfac_dir: Path,
    poly_dir: Path,
    znames: Sequence[str],
    out_dir: Path,
    rep_map: Dict[Tuple[int, ...], Tuple[Tuple[int, ...], int]],
    canon_by_g4: Dict[Tuple[int, ...], Set[Tuple[int, int]]],
    canon_keys: List[int],
    e1_num: int,
    e2_num: int,
    e3_num: int,
    max_workers: int = 8,
    sos4_subset: Sequence[str] | None = None,
) -> Tuple[int, Dict[str, object]]:
    c4_dir = out_dir / "Constraints" / "C4"
    c4_dir.mkdir(parents=True, exist_ok=True)

    sos4_files = sorted(poly_dir.glob("poly_4_sos4_*.txt"))
    sos4_names = [f.stem[len("poly_4_"):] for f in sos4_files]
    if sos4_subset is not None:
        sos4_names = [bn for bn in sos4_names if bn in set(sos4_subset)]

    # 1. Emit all 60 SOS4 blocks (S4Equiv + Sos4 shards + PrefMul) in parallel!
    tasks = [(bn, str(pfac_dir), str(poly_dir), str(out_dir), rep_map, canon_by_g4, canon_keys) for bn in sos4_names]
    sos4_canon_by_blk: Dict[str, Dict[int, int]] = {}
    sos4_stats: Dict[str, Dict[str, object]] = {}
    if max_workers <= 1 or len(tasks) <= 2:
        for t in tasks:
            bn, blk_c, st = _emit_one_sos4_block(t)
            sos4_canon_by_blk[bn] = blk_c
            sos4_stats[bn] = st
    else:
        with ProcessPoolExecutor(max_workers=max_workers) as ex:
            for bn, blk_c, st in ex.map(_emit_one_sos4_block, tasks):
                sos4_canon_by_blk[bn] = blk_c
                sos4_stats[bn] = st

    if sos4_subset is not None:
        return 0, {"smoke_sos4": sos4_stats}

    # 2. Zonal C4: ZonalC4BTotal + ZonalC4SBase + 16 ZonalC4Contract_*
    scale_34 = D.DELTA_4 // D.DELTA_3  # 3456
    b_total_c4: Dict[Tuple[int, int, int, int], Dict[Tuple[int, int], int]] = {}
    for zn in znames:
        for ev4, p in zonal22_targets[zn].items():
            d = b_total_c4.setdefault(ev4, {})
            for k2, v in p.items():
                nv = d.get(k2, 0) + scale_34 * v
                if nv:
                    d[k2] = nv
                else:
                    d.pop(k2, None)
    b_total_c4 = {k: v for k, v in b_total_c4.items() if v}

    # ZonalC4BTotal.lean
    bt_lines: List[str] = [
        HEADER,
        "",
        "public import ProofrunSdpV2",
        "public import ProofrunSdpV2.A6Cos13.ZonalCfg",
        "public import ProofrunSdpV2.A6Cos13.ZonalBlocks",
    ]
    for zn in znames:
        _, l1s, l2s = zn.split("_")
        bt_lines.append(f"public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_{l1s}_{l2s}")
    bt_lines.extend([
        "",
        "@[expose] public section",
        "",
        "namespace ProofrunSdpV2.A6Cos13.Constraints.C4.ZonalC4BTotal",
        "open ProofrunSdpV2",
        "open ProofrunSdpV2.A6Cos13",
        "open ProofrunSdpV2.A6Cos13.Constraints",
        "set_option maxRecDepth 30000",
        "set_option maxHeartbeats 200000000",
        "set_option maxRecDepth 200000",
        "",
    ])
    D.emit_chunked_list_def(
        bt_lines, "bTotal", "Ev4 × List (ℕ × ℕ × ℤ)",
        [f"(({e[0]},{e[1]},{e[2]},{e[3]}),[" + ",".join(f"({e0},{e5},{D.fmt_int_compact(c)})" for (e0, e5), c in sorted(p.items())) + "])"
         for e, p in sorted(b_total_c4.items())],
        chunk_size=32, per_line=1,
    )
    z22_list = "[" + ",".join(f"Zonal22_{zn.split('_')[1]}_{zn.split('_')[2]}.targets" for zn in znames) + "]"
    bt_lines.extend([
        "",
        f"theorem bTotal_ok : checkSumPoly2ByEv4 {scale_34} {z22_list} bTotal = true := by decide +kernel",
        "theorem bTotal_deg : bTotal.all (fun (ev4, tgt) => tgt.all fun (e0, e5, _) => decide (e0 + e5 + ev4.1 + ev4.2.1 + ev4.2.2.1 + ev4.2.2.2 ≤ 20)) = true := by decide +kernel",
        "",
        "noncomputable def zonal4BaseMv : MvPolynomial (Fin 6) ℝ :=",
        "  (bTotal.map fun (ev4, tgt) => poly2ToMv 0 5 tgt * zonalS4PowMv ev4).sum",
        "",
        "noncomputable def zonal4TotalMv : MvPolynomial (Fin 6) ℝ :=",
        "  zonal4BaseMv + MvPolynomial.rename (edgePermOfVert vertP1324) zonal4BaseMv +",
        "    MvPolynomial.rename (edgePermOfVert vertP1423) zonal4BaseMv",
        "",
        "theorem zonal4BaseMv_eq_blocks :",
        "    zonal4BaseMv = (allZonalBlocks.map fun p => zonalBlockC4BaseMv cfg6_cos13 DELTA_4 p.1 p.2).sum := by",
        f"  have hs := checkSumPoly2ByEv4_sound 0 5 {scale_34} {z22_list} bTotal zonalS4PowMv bTotal_ok",
        "  unfold zonal4BaseMv; rw [hs]",
        "  have hscale_blk : ∀ l B, zonalBlockC4BaseMv cfg6_cos13 DELTA_4 l B =",
        f"      MvPolynomial.C ({scale_34} : ℝ) * zonalBlockC4BaseMv cfg6_cos13 DELTA_3 l B := by",
        "    intro l B; unfold zonalBlockC4BaseMv",
        f"    have hD : ((2 * DELTA_4 : ℤ) : ℝ) = ({scale_34} : ℝ) * ((2 * DELTA_3 : ℤ) : ℝ) := by unfold DELTA_4 DELTA_3; push_cast; norm_num",
        "    rw [hD, map_mul, mul_assoc]",
        "  unfold allZonalBlocks",
        "  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hscale_blk, mul_add]",
    ])
    for zn in znames:
        _, l1s, l2s = zn.split("_")
        bt_lines.append(f"  rw [← Zonal22_{l1s}_{l2s}.c4_base_eq]")
    bt_lines.extend([
        "  ring",
        "",
        "theorem zonal4TotalMv_eq_blocks :",
        "    zonal4TotalMv = (allZonalBlocks.map fun p => zonalBlockC4Mv cfg6_cos13 DELTA_4 p.1 p.2).sum := by",
        "  unfold zonal4TotalMv; rw [zonal4BaseMv_eq_blocks]",
        "  have hmap : ∀ l : List ((ℕ × ℕ) × ChunkedTriFactor),",
        "      (l.map fun p => zonalBlockC4Mv cfg6_cos13 DELTA_4 p.1 p.2).sum =",
        "      (l.map fun p => zonalBlockC4BaseMv cfg6_cos13 DELTA_4 p.1 p.2).sum +",
        "      MvPolynomial.rename (edgePermOfVert vertP1324) (l.map fun p => zonalBlockC4BaseMv cfg6_cos13 DELTA_4 p.1 p.2).sum +",
        "      MvPolynomial.rename (edgePermOfVert vertP1423) (l.map fun p => zonalBlockC4BaseMv cfg6_cos13 DELTA_4 p.1 p.2).sum := by",
        "    intro l; induction l with",
        "    | nil => simp",
        "    | cons hd tl ih => simp only [List.map_cons, List.sum_cons, map_add, zonalBlockC4Mv, ih]; ring",
        "  exact (hmap allZonalBlocks).symm",
        "",
        "theorem zonal4TotalMv_s4_inv : ∀ σ ∈ allS4VertPerms, ∀ x : Fin 6 → ℝ,",
        "    MvPolynomial.eval (permVec6 σ x) zonal4TotalMv = MvPolynomial.eval x zonal4TotalMv := by",
        "  intro σ hσ x; rw [zonal4TotalMv_eq_blocks]",
        "  simp only [map_list_sum, List.map_map]",
        "  congr 1; apply List.map_congr_left; intro p _",
        "  exact zonalBlockC4Mv_s4_invariant cfg6_cos13 DELTA_4 p.1 p.2 σ hσ x",
        "",
        "theorem zonal4TotalMv_eval_fiber (a b c d : EuclideanSpace ℝ (Fin 6))",
        "    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :",
        "    (DELTA_4 : ℝ) * (allZonalBlocks.map fun p => zonalBlockFiber cfg6_cos13 p.1 p.2 {a, b, c, d}).sum =",
        "    MvPolynomial.eval ![inner ℝ a b, inner ℝ a c, inner ℝ a d, inner ℝ b c, inner ℝ b d, inner ℝ c d] zonal4TotalMv := by",
        "  rw [zonal4TotalMv_eq_blocks, map_list_sum, List.map_map, ← List.sum_map_mul_left]",
        "  congr 1; apply List.map_congr_left; intro p _",
        "  dsimp only [Function.comp]",
        "  rw [eval_zonalBlockC4Mv, zonalBlockFiber_card4 cfg6_valid p.1 p.2 a b c d hab hac had hbc hbd hcd]",
        "  ring",
        "",
        "end ProofrunSdpV2.A6Cos13.Constraints.C4.ZonalC4BTotal",
        "end",
    ])
    D.write_lean_checked(c4_dir / "ZonalC4BTotal.lean", bt_lines)

    # ZonalC4SBase.lean (exact S_0^e0 S_1^e1 S_2^e2 S_3^e3 in vars x1, x2, x3, x4!)
    x1k, x2k, x3k, x4k = 1 << 8, 1 << 16, 1 << 24, 1 << 32
    L4 = [
        {x1k: 1, x2k: 1, x3k: 1, x4k: 1},
        {x1k: 1, x2k: 1, x3k: -1, x4k: -1},
        {x1k: 1, x2k: -1, x3k: 1, x4k: -1},
        {x1k: 1, x2k: -1, x3k: -1, x4k: 1},
    ]
    s4_tbl = _build_spow_table(list(b_total_c4.keys()), L4)
    s4_map = dict(s4_tbl)
    sb4_lines: List[str] = [
        HEADER,
        "",
        "public import ProofrunSdpV2",
        "public import ProofrunSdpV2.A6Cos13.Constraints.C4.ZonalC4BTotal",
        "",
        "@[expose] public section",
        "",
        "namespace ProofrunSdpV2.A6Cos13.Constraints.C4.ZonalC4SBase",
        "open ProofrunSdpV2",
        "set_option maxRecDepth 30000",
        "set_option maxHeartbeats 200000000",
        "set_option maxRecDepth 200000",
        "",
        f"def L4_0 : SparseIntPoly := {D.fmt_poly_compact(sorted(L4[0].items()))}",
        f"def L4_1 : SparseIntPoly := {D.fmt_poly_compact(sorted(L4[1].items()))}",
        f"def L4_2 : SparseIntPoly := {D.fmt_poly_compact(sorted(L4[2].items()))}",
        f"def L4_3 : SparseIntPoly := {D.fmt_poly_compact(sorted(L4[3].items()))}",
        "",
    ]
    # Emit each entry's SparseIntPoly as sorted list; chunk outer table
    D.emit_chunked_list_def(
        sb4_lines, "sBase4", "Ev4 × SparseIntPoly",
        [f"(({e[0]},{e[1]},{e[2]},{e[3]}),{D.fmt_poly_compact(sorted(p.items()))})" for e, p in s4_tbl],
        chunk_size=16, per_line=1,
    )
    sb4_lines.extend([
        "",
        "theorem sBase4_ok : checkSPow4Table 14 L4_0 L4_1 L4_2 L4_3 sBase4 = true := by decide +kernel",
        "theorem sBase4_meta_ok : sBase4.all (fun e => isSortedNoDup e.2 && decide (e.2.length < 65536) && e.2.all (fun t => isValidMonKey6 t.1 && decide (monExp t.1 0 = 0) && decide (monExp t.1 5 = 0))) = true := by decide +kernel",
        "theorem bTotal_cov_ok : ZonalC4BTotal.bTotal.all (fun b => (sBase4.find? fun e => e.1 == b.1).isSome) = true := by decide +kernel",
        "",
        "theorem sBase4_sort : ∀ e ∈ sBase4, isSortedNoDup e.2 = true ∧ e.2.length < 65536 := by",
        "  have h := sBase4_meta_ok; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h",
        "  exact fun e he => ⟨(h e he).1.1, (h e he).1.2⟩",
        "theorem sBase4_mid : ∀ e ∈ sBase4, ∀ t ∈ e.2, isValidMonKey6 t.1 = true ∧ monExp t.1 0 = 0 ∧ monExp t.1 5 = 0 := by",
        "  have h := sBase4_meta_ok; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h",
        "  exact fun e he t ht => ⟨((h e he).2 t ht).1.1, ((h e he).2 t ht).1.2, ((h e he).2 t ht).2⟩",
        "theorem sBase4_pow : ∀ e ∈ sBase4, toMvPolyR e.2 = zonalS4PowMv e.1 := by",
        "  intro e he",
        "  have hs := (checkSPow4Table_sound 14 L4_0 L4_1 L4_2 L4_3 sBase4 sBase4_ok e he).2",
        "  rw [hs]; unfold zonalS4PowMv",
        "  have hL : toMvPolyR L4_0 = MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.X 3 + MvPolynomial.X 4 ∧",
        "      toMvPolyR L4_1 = MvPolynomial.X 1 + MvPolynomial.X 2 - MvPolynomial.X 3 - MvPolynomial.X 4 ∧",
        "      toMvPolyR L4_2 = MvPolynomial.X 1 - MvPolynomial.X 2 + MvPolynomial.X 3 - MvPolynomial.X 4 ∧",
        "      toMvPolyR L4_3 = MvPolynomial.X 1 - MvPolynomial.X 2 - MvPolynomial.X 3 + MvPolynomial.X 4 := by",
        "    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply MvPolynomial.funext <;> intro x <;> simp [eval_toMvPolyR, L4_0, L4_1, L4_2, L4_3, evalPoly6R, evalMon6R, monExp] <;> ring",
        "  rw [hL.1, hL.2.1, hL.2.2.1, hL.2.2.2]",
        "theorem sBase4_deg : ∀ e ∈ sBase4, ∀ m ∈ (zonalS4PowMv e.1).support, ∑ r : Fin 6, m r ≤ e.1.1 + e.1.2.1 + e.1.2.2.1 + e.1.2.2.2 := by",
        "  intro e he m hm",
        "  rw [← sBase4_pow e he] at hm",
        "  have hdeg := (checkSPow4Table_sound 14 L4_0 L4_1 L4_2 L4_3 sBase4 sBase4_ok e he).1",
        "  have hsum : ∀ p : MvPolynomial (Fin 6) ℝ, ∀ m' ∈ p.support, (p = zonalS4PowMv e.1) → ∑ r : Fin 6, m' r ≤ e.1.1 + e.1.2.1 + e.1.2.2.1 + e.1.2.2.2 := by",
        "    intro p m' hm' hp; subst hp; unfold zonalS4PowMv at hm'",
        "    have hlin : ∀ (a b c d : ℝ), ∀ m0 ∈ (MvPolynomial.C a * MvPolynomial.X (1 : Fin 6) + MvPolynomial.C b * MvPolynomial.X 2 + MvPolynomial.C c * MvPolynomial.X 3 + MvPolynomial.C d * MvPolynomial.X 4).support, ∑ r : Fin 6, m0 r ≤ 1 := by",
        "      intro a b c d m0 hm0",
        "      have hx : ∀ (r0 : Fin 6) (v : ℝ), ∀ m1 ∈ (MvPolynomial.C v * (MvPolynomial.X r0 : MvPolynomial (Fin 6) ℝ)).support, ∑ r : Fin 6, m1 r ≤ 1 := fun r0 v m1 hm1 => by",
        "        rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one] at hm1",
        "        have := MvPolynomial.support_monomial_subset hm1; rw [Finset.mem_singleton] at this; subst this; simp",
        "      exact support_add_deg_le _ _ 1 (support_add_deg_le _ _ 1 (support_add_deg_le _ _ 1 (hx 1 a) (hx 2 b)) (hx 3 c)) (hx 4 d) m0 hm0",
        "    have hpow : ∀ (q : MvPolynomial (Fin 6) ℝ) (n : ℕ), (∀ m0 ∈ q.support, ∑ r : Fin 6, m0 r ≤ 1) → ∀ m0 ∈ (q ^ n).support, ∑ r : Fin 6, m0 r ≤ n := by",
        "      intro q n hq; induction n with",
        "      | zero => intro m0 hm0; rw [pow_zero, MvPolynomial.one_eq_C_one, MvPolynomial.C_apply] at hm0; have := MvPolynomial.support_monomial_subset hm0; rw [Finset.mem_singleton] at this; subst this; simp",
        "      | succ k ih => intro m0 hm0; rw [pow_succ] at hm0; exact support_mul_deg_le _ _ k 1 ih hq m0 hm0",
        "    have hl0 : ∀ m0 ∈ ((MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.X 3 + MvPolynomial.X 4 : MvPolynomial (Fin 6) ℝ)).support, ∑ r : Fin 6, m0 r ≤ 1 := by simpa using hlin 1 1 1 1",
        "    have hl1 : ∀ m0 ∈ ((MvPolynomial.X 1 + MvPolynomial.X 2 - MvPolynomial.X 3 - MvPolynomial.X 4 : MvPolynomial (Fin 6) ℝ)).support, ∑ r : Fin 6, m0 r ≤ 1 := by",
        "      have heq : (MvPolynomial.X 1 + MvPolynomial.X 2 - MvPolynomial.X 3 - MvPolynomial.X 4 : MvPolynomial (Fin 6) ℝ) = MvPolynomial.C 1 * MvPolynomial.X 1 + MvPolynomial.C 1 * MvPolynomial.X 2 + MvPolynomial.C (-1) * MvPolynomial.X 3 + MvPolynomial.C (-1) * MvPolynomial.X 4 := by simp [sub_eq_add_neg]",
        "      rw [heq]; exact hlin 1 1 (-1) (-1)",
        "    have hl2 : ∀ m0 ∈ ((MvPolynomial.X 1 - MvPolynomial.X 2 + MvPolynomial.X 3 - MvPolynomial.X 4 : MvPolynomial (Fin 6) ℝ)).support, ∑ r : Fin 6, m0 r ≤ 1 := by",
        "      have heq : (MvPolynomial.X 1 - MvPolynomial.X 2 + MvPolynomial.X 3 - MvPolynomial.X 4 : MvPolynomial (Fin 6) ℝ) = MvPolynomial.C 1 * MvPolynomial.X 1 + MvPolynomial.C (-1) * MvPolynomial.X 2 + MvPolynomial.C 1 * MvPolynomial.X 3 + MvPolynomial.C (-1) * MvPolynomial.X 4 := by simp [sub_eq_add_neg]",
        "      rw [heq]; exact hlin 1 (-1) 1 (-1)",
        "    have hl3 : ∀ m0 ∈ ((MvPolynomial.X 1 - MvPolynomial.X 2 - MvPolynomial.X 3 + MvPolynomial.X 4 : MvPolynomial (Fin 6) ℝ)).support, ∑ r : Fin 6, m0 r ≤ 1 := by",
        "      have heq : (MvPolynomial.X 1 - MvPolynomial.X 2 - MvPolynomial.X 3 + MvPolynomial.X 4 : MvPolynomial (Fin 6) ℝ) = MvPolynomial.C 1 * MvPolynomial.X 1 + MvPolynomial.C (-1) * MvPolynomial.X 2 + MvPolynomial.C (-1) * MvPolynomial.X 3 + MvPolynomial.C 1 * MvPolynomial.X 4 := by simp [sub_eq_add_neg]",
        "      rw [heq]; exact hlin 1 (-1) (-1) 1",
        "    exact support_mul_deg_le _ _ _ _ (support_mul_deg_le _ _ _ _ (support_mul_deg_le _ _ _ _ (hpow _ _ hl0) (hpow _ _ hl1)) (hpow _ _ hl2)) (hpow _ _ hl3) m' hm'",
        "  rw [sBase4_pow e he] at hm; exact hsum _ m hm rfl",
        "",
        "theorem zonal4TotalMv_deg_le : ∀ m ∈ ZonalC4BTotal.zonal4TotalMv.support, ∑ r : Fin 6, m r ≤ 20 := by",
        "  have hbase : ∀ m ∈ ZonalC4BTotal.zonal4BaseMv.support, ∑ r : Fin 6, m r ≤ 20 := by",
        "    unfold ZonalC4BTotal.zonal4BaseMv",
        "    refine support_list_sum_deg_le _ 20 fun p hp => ?_",
        "    rcases List.mem_map.mp hp with ⟨⟨ev4, tgt⟩, hmem, rfl⟩",
        "    have hcov := bTotal_cov_ok; simp only [List.all_eq_true] at hcov",
        "    have hfd_s := hcov (ev4, tgt) hmem",
        "    cases hfd : sBase4.find? (fun e => e.1 == ev4) with",
        "    | none => rw [hfd] at hfd_s; simp at hfd_s",
        "    | some ent =>",
        "      have hmem_s := List.mem_of_find?_eq_some hfd",
        "      have heq_e : ent.1 = ev4 := beq_iff_eq.mp (by simpa using List.find?_some hfd)",
        "      have hdeg_s := sBase4_deg ent hmem_s; rw [heq_e] at hdeg_s",
        "      have hdeg_b := ZonalC4BTotal.bTotal_deg; simp only [List.all_eq_true, decide_eq_true_eq] at hdeg_b",
        "      have hbt := hdeg_b (ev4, tgt) hmem",
        "      have hp2 := support_poly2ToMv_deg_le 0 5 tgt (20 - (ev4.1 + ev4.2.1 + ev4.2.2.1 + ev4.2.2.2)) (fun t ht => by have := hbt t ht; omega)",
        "      intro m hm; have hmul := support_mul_deg_le _ _ _ _ hp2 hdeg_s m hm",
        "      have hle20 : ev4.1 + ev4.2.1 + ev4.2.2.1 + ev4.2.2.2 ≤ 20 := by",
        "        cases tgt with",
        "        | nil => simp [poly2ToMv] at hm",
        "        | cons t0 _ => have := hbt t0 (List.Mem.head _); omega",
        "      omega",
        "  unfold ZonalC4BTotal.zonal4TotalMv",
        "  exact support_add_deg_le _ _ 20 (support_add_deg_le _ _ 20 hbase (support_rename_perm_deg_le _ _ 20 hbase)) (support_rename_perm_deg_le _ _ 20 hbase)",
        "",
        "end ProofrunSdpV2.A6Cos13.Constraints.C4.ZonalC4SBase",
        "end",
    ])
    D.write_lean_checked(c4_dir / "ZonalC4SBase.lean", sb4_lines)

    # 3. 16 Parallel ZonalC4Contract_<c>.lean chunks!
    vp1324 = (0, 2, 1, 3)
    vp1423 = (0, 3, 1, 2)

    def zonal4_base_coeff(mk: int) -> int:
        ev = D.unpack_ev_key(mk, 6)
        e0, e5 = ev[0], ev[5]
        mid_k = D.pack_ev_key((0, ev[1], ev[2], ev[3], ev[4], 0))
        acc = 0
        for ev4, tgt in b_total_c4.items():
            c2 = tgt.get((e0, e5), 0)
            if c2:
                sc = s4_map[ev4].get(mid_k, 0)
                if sc:
                    acc += c2 * sc
        return acc

    zonal4_canon: Dict[int, int] = {}
    for mk in canon_keys:
        v = (
            zonal4_base_coeff(mk)
            + zonal4_base_coeff(perm_mon_by_vert_py(vp1324, mk))
            + zonal4_base_coeff(perm_mon_by_vert_py(vp1423, mk))
        )
        if v:
            zonal4_canon[mk] = v

    n_chunks = 16
    chunk_sz = (len(canon_keys) + n_chunks - 1) // n_chunks
    zc_mods: List[str] = []
    for c_idx in range(n_chunks):
        lo = c_idx * chunk_sz
        hi = min(len(canon_keys), lo + chunk_sz)
        reps_c = canon_keys[lo:hi]
        out_c = [(mk, zonal4_canon[mk]) for mk in reps_c if mk in zonal4_canon]
        cm = f"ZonalC4Contract_{c_idx}"
        zc_mods.append(cm)
        cl: List[str] = [
            HEADER,
            "",
            "public import ProofrunSdpV2",
            "public import ProofrunSdpV2.A6Cos13.Constraints.C4.ZonalC4BTotal",
            "public import ProofrunSdpV2.A6Cos13.Constraints.C4.ZonalC4SBase",
            "",
            "@[expose] public section",
            "",
            f"namespace ProofrunSdpV2.A6Cos13.Constraints.C4.{cm}",
            "open ProofrunSdpV2",
            "set_option maxRecDepth 30000",
            "set_option maxHeartbeats 200000000",
        "set_option maxRecDepth 200000",
            "",
        ]
        D.emit_chunked_list_def(cl, "repsChunk", "MonKey6", [str(k) for k in reps_c], chunk_size=256, per_line=24)
        D.emit_chunked_list_def(cl, "outPoly", "MonKey6 × Int", [f"({k},{D.fmt_int_compact(v)})" for k, v in out_c], chunk_size=128, per_line=12)
        cl.extend([
            "",
            "theorem out_sort : isSortedNoDup outPoly = true := by decide +kernel",
            "theorem out_len : outPoly.length < 65536 := by decide +kernel",
            "theorem chk_ok : checkZonalC4ContractChunk ZonalC4BTotal.bTotal (buildZonalS4Entries ZonalC4SBase.sBase4) repsChunk outPoly = true := by decide +kernel",
            "theorem chunk_coeff_eq : ∀ m ∈ repsChunk, isValidMonKey6 m = true →",
            "    ZonalC4BTotal.zonal4TotalMv.coeff (monToFinsupp m) = (polyCoeff outPoly m : ℝ) := by",
            "  have hcov : ∀ b ∈ ZonalC4BTotal.bTotal, (ZonalC4SBase.sBase4.find? fun e => e.1 == b.1).isSome = true :=",
            "    List.all_eq_true.mp ZonalC4SBase.bTotal_cov_ok",
            "  exact checkZonalC4ContractChunk_sound ZonalC4BTotal.bTotal ZonalC4SBase.sBase4",
            "    ZonalC4SBase.sBase4_sort ZonalC4SBase.sBase4_mid ZonalC4SBase.sBase4_pow hcov repsChunk outPoly out_sort out_len chk_ok",
            "",
            f"end ProofrunSdpV2.A6Cos13.Constraints.C4.{cm}",
            "end",
        ])
        D.write_lean_checked(c4_dir / f"{cm}.lean", cl)

    # 4. 10 Parallel AssembleC4_grp_<g>.lean (6 PrefMul blocks each) + AssembleC4.lean!
    grp_mods: List[str] = []
    grp_totals: List[Dict[int, int]] = []
    for g_idx in range(0, len(sos4_names), 6):
        grp_bns = sos4_names[g_idx : g_idx + 6]
        gid = g_idx // 6
        gm = f"AssembleC4_grp_{gid}"
        grp_mods.append(gm)
        gtot: Dict[int, int] = {}
        for bn in grp_bns:
            gtot = D.poly_add_dict(gtot, sos4_canon_by_blk[bn])
        grp_totals.append(gtot)
        gl: List[str] = [
            HEADER,
            "",
            "public import ProofrunSdpV2",
            "public import ProofrunSdpV2.A6Cos13.CanonReps20",
        ]
        for bn in grp_bns:
            gl.append(f"public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_{bn}")
            gl.append(f"public import ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_{bn}")
        gl.extend([
            "",
            "@[expose] public section",
            "",
            f"namespace ProofrunSdpV2.A6Cos13.Constraints.C4.{gm}",
            "open ProofrunSdpV2",
            "open ProofrunSdpV2.A6Cos13",
            "set_option maxRecDepth 30000",
            "set_option maxHeartbeats 200000000",
        "set_option maxRecDepth 200000",
            "",
        ])
        D.emit_chunked_list_def(
            gl, "grpPoly", "MonKey6 × Int",
            [f"({k},{D.fmt_int_compact(v)})" for k, v in sorted(gtot.items())],
            chunk_size=128, per_line=12,
        )
        gl.extend([
            "theorem grpPoly_eq : mergeAddSortedList [" + ",".join(f"PrefMul_{bn}.blockC4Scaled" for bn in grp_bns) + "] = grpPoly := by decide +kernel",
            "",
            "noncomputable def grp_mv : MvPolynomial (Fin 6) ℝ :=",
            "  " + " + ".join(f"S4Equiv_{bn}.block_mv" for bn in grp_bns),
            "",
            "theorem grp_deg_le : ∀ m ∈ grp_mv.support, ∑ r : Fin 6, m r ≤ 20 := by",
            "  unfold grp_mv",
        ])
        acc_d = f"S4Equiv_{grp_bns[0]}.block_mv_deg_le"
        for bn in grp_bns[1:]:
            acc_d = f"support_add_deg_le _ _ 20 ({acc_d}) S4Equiv_{bn}.block_mv_deg_le"
        gl.extend([
            f"  exact {acc_d}",
            "",
            "theorem grp_s4_inv : ∀ σ ∈ allS4VertPerms, ∀ x : Fin 6 → ℝ,",
            "    MvPolynomial.eval (permVec6 σ x) grp_mv = MvPolynomial.eval x grp_mv := by",
            "  intro σ hσ x; unfold grp_mv; simp only [map_add]",
            "  rw [" + ", ".join(f"S4Equiv_{bn}.block_mv_s4_inv σ hσ x" for bn in grp_bns) + "]",
            "",
            "theorem grp_coeff_eq : ∀ mk ∈ canonReps20, isValidMonKey6 mk = true →",
            "    grp_mv.coeff (monToFinsupp mk) = (polyCoeff grpPoly mk : ℝ) := by",
            "  intro mk hmk hv",
            "  have hsum := congrArg (fun p => polyCoeff p mk) grpPoly_eq",
            "  rw [polyCoeff_mergeAddSortedList] at hsum; rw [← hsum]",
            "  unfold grp_mv; simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add]",
            "  rw [" + ", ".join(f"PrefMul_{bn}.block_coeff_eq mk hmk hv" for bn in grp_bns) + "]",
            "  ring",
            "",
            "theorem grp_nonneg (a b c d : EuclideanSpace ℝ (Fin 6))",
            "    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)",
            "    (hab : inner ℝ a b ≤ 1 / 3) (hac : inner ℝ a c ≤ 1 / 3) (had : inner ℝ a d ≤ 1 / 3)",
            "    (hbc : inner ℝ b c ≤ 1 / 3) (hbd : inner ℝ b d ≤ 1 / 3) (hcd : inner ℝ c d ≤ 1 / 3) :",
            "    0 ≤ MvPolynomial.eval ![inner ℝ a b, inner ℝ a c, inner ℝ a d, inner ℝ b c, inner ℝ b d, inner ℝ c d] grp_mv := by",
            "  unfold grp_mv; simp only [map_add]",
        ])
        for i, bn in enumerate(grp_bns):
            gl.append(f"  have h{i} := S4Equiv_{bn}.block_mv_nonneg a b c d ha hb hc hd hab hac had hbc hbd hcd")
        gl.extend([
            "  positivity",
            "",
            f"end ProofrunSdpV2.A6Cos13.Constraints.C4.{gm}",
            "end",
        ])
        D.write_lean_checked(c4_dir / f"{gm}.lean", gl)

    # AssembleC4.lean!
    c4_total: Dict[int, int] = dict(zonal4_canon)
    for gtot in grp_totals:
        c4_total = D.poly_add_dict(c4_total, gtot)
    e4_num = sum(abs(v) * rep_map[D.unpack_ev_key(k, 6)][1] for k, v in c4_total.items())

    ac_lines: List[str] = [
        HEADER,
        "",
        "public import ProofrunSdpV2",
        "public import ProofrunSdpV2.A6Cos13.ZonalCfg",
        "public import ProofrunSdpV2.A6Cos13.ZonalBlocks",
        "public import ProofrunSdpV2.A6Cos13.CanonReps20",
        "public import ProofrunSdpV2.A6Cos13.Constraints.C4.ZonalC4BTotal",
        "public import ProofrunSdpV2.A6Cos13.Constraints.C4.ZonalC4SBase",
    ]
    for cm in zc_mods:
        ac_lines.append(f"public import ProofrunSdpV2.A6Cos13.Constraints.C4.{cm}")
    for gm in grp_mods:
        ac_lines.append(f"public import ProofrunSdpV2.A6Cos13.Constraints.C4.{gm}")
    ac_lines.extend([
        "",
        "@[expose] public section",
        "",
        "namespace ProofrunSdpV2.A6Cos13.Constraints.C4.AssembleC4",
        "open ProofrunSdpV2",
        "open ProofrunSdpV2.A6Cos13",
        "set_option maxRecDepth 30000",
        "set_option maxHeartbeats 200000000",
        "set_option maxRecDepth 200000",
        "",
    ])
    D.emit_chunked_list_def(
        ac_lines, "zonal4CanonAll", "MonKey6 × Int",
        [f"({k},{D.fmt_int_compact(v)})" for k, v in sorted(zonal4_canon.items())],
        chunk_size=128, per_line=12,
    )
    D.emit_chunked_list_def(
        ac_lines, "c4CanonRes", "MonKey6 × Int",
        [f"({k},{D.fmt_int_compact(v)})" for k, v in sorted(c4_total.items())],
        chunk_size=128, per_line=12,
    )
    ac_lines.extend([
        "",
        "theorem chunks_cover_reps : [" + ",".join(f"{cm}.repsChunk" for cm in zc_mods) + "].flatten = canonReps20 := by decide +kernel",
        "theorem c4CanonRes_eq : mergeAddSortedList (zonal4CanonAll :: [" + ",".join(f"{gm}.grpPoly" for gm in grp_mods) + "]) = c4CanonRes := by decide +kernel",
        "theorem c4CanonRes_l1_ok : checkCanonResidualL1 c4CanonRes 20 e4_num = true := by decide +kernel",
        "",
        "noncomputable def sos4_mv : MvPolynomial (Fin 6) ℝ :=",
        "  " + " + ".join(f"{gm}.grp_mv" for gm in grp_mods),
        "",
        "noncomputable def c4_total_mv : MvPolynomial (Fin 6) ℝ := ZonalC4BTotal.zonal4TotalMv + sos4_mv",
        "",
        "theorem sos4_mv_nonneg (a b c d : EuclideanSpace ℝ (Fin 6))",
        "    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)",
        "    (hab : inner ℝ a b ≤ 1 / 3) (hac : inner ℝ a c ≤ 1 / 3) (had : inner ℝ a d ≤ 1 / 3)",
        "    (hbc : inner ℝ b c ≤ 1 / 3) (hbd : inner ℝ b d ≤ 1 / 3) (hcd : inner ℝ c d ≤ 1 / 3) :",
        "    0 ≤ MvPolynomial.eval ![inner ℝ a b, inner ℝ a c, inner ℝ a d, inner ℝ b c, inner ℝ b d, inner ℝ c d] sos4_mv := by",
        "  unfold sos4_mv; simp only [map_add]",
    ])
    for i, gm in enumerate(grp_mods):
        ac_lines.append(f"  have h{i} := {gm}.grp_nonneg a b c d ha hb hc hd hab hac had hbc hbd hcd")
    ac_lines.extend([
        "  positivity",
        "",
        "private theorem zonal4_coeff_all : ∀ mk ∈ canonReps20, isValidMonKey6 mk = true →",
        "    ZonalC4BTotal.zonal4TotalMv.coeff (monToFinsupp mk) = (polyCoeff zonal4CanonAll mk : ℝ) := by",
        "  intro mk hmk hv",
        "  have hmem_flat : mk ∈ [" + ",".join(f"{cm}.repsChunk" for cm in zc_mods) + "].flatten := by rw [chunks_cover_reps]; exact hmk",
        "  have hchunks_strict : isSortedNoDup zonal4CanonAll = true := by decide +kernel",
        "  -- Use exact `lookupSortedTree` on `zonal4CanonAll` vs each chunk's `outPoly`!",
        "  have hchunk_sub : [" + ",".join(f"({cm}.repsChunk, {cm}.outPoly)" for cm in zc_mods) + "].all (fun (rs, op) =>",
        "      rs.all fun k => polyCoeff op k == lookupSortedTree (buildPolyBTree zonal4CanonAll) zonal4CanonAll.length k) = true := by decide +kernel",
        "  have hlen_z : zonal4CanonAll.length < 65536 := by decide +kernel",
        "  simp only [List.all_eq_true, beq_iff_eq] at hchunk_sub",
        "  simp only [List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at hmem_flat",
        "  rcases hmem_flat with ⟨rc, hrc, hmrc⟩",
        "  rcases hrc with " + " | ".join("rfl" for _ in zc_mods),
    ])
    for cm in zc_mods:
        ac_lines.append(f"  · rw [{cm}.chunk_coeff_eq mk hmrc hv, hchunk_sub ({cm}.repsChunk, {cm}.outPoly) (by simp) mk hmrc, lookupSortedTree_sound zonal4CanonAll mk hchunks_strict hlen_z]")

    ac_lines.extend([
        "",
        "theorem c4_res_bound (a b c d : EuclideanSpace ℝ (Fin 6))",
        "    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)",
        "    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :",
        "    (DELTA_ALL : ℝ) * (allZonalBlocks.map fun p => zonalBlockFiber cfg6_cos13 p.1 p.2 {a, b, c, d}).sum +",
        "      MvPolynomial.eval ![inner ℝ a b, inner ℝ a c, inner ℝ a d, inner ℝ b c, inner ℝ b d, inner ℝ c d] sos4_mv ≤ (e4_num : ℝ) := by",
        "  set x : Fin 6 → ℝ := ![inner ℝ a b, inner ℝ a c, inner ℝ a d, inner ℝ b c, inner ℝ b d, inner ℝ c d]",
        "  have hdeg : ∀ m ∈ c4_total_mv.support, ∑ r : Fin 6, m r ≤ 20 := by",
        "    unfold c4_total_mv sos4_mv",
    ])
    acc_g = f"{grp_mods[0]}.grp_deg_le"
    for gm in grp_mods[1:]:
        acc_g = f"support_add_deg_le _ _ 20 ({acc_g}) {gm}.grp_deg_le"
    ac_lines.extend([
        f"    exact support_add_deg_le _ _ 20 ZonalC4SBase.zonal4TotalMv_deg_le ({acc_g})",
        "  have hinv : ∀ σ ∈ allS4VertPerms, ∀ y : Fin 6 → ℝ, MvPolynomial.eval (permVec6 σ y) c4_total_mv = MvPolynomial.eval y c4_total_mv := by",
        "    intro σ hσ y; unfold c4_total_mv sos4_mv; simp only [map_add]",
        "    rw [ZonalC4BTotal.zonal4TotalMv_s4_inv σ hσ y, " + ", ".join(f"{gm}.grp_s4_inv σ hσ y" for gm in grp_mods) + "]",
        "  have hmatch : ∀ k : MonKey6, isValidMonKey6 k = true → monDeg6 k ≤ 20 → k = s4CanonRep k →",
        "      c4_total_mv.coeff (monToFinsupp k) = (polyCoeff c4CanonRes k : ℝ) := by",
        "    intro k hv hdk hrep",
        "    have hmk := canonReps20_mem k hv hdk hrep",
        "    have hsum := congrArg (fun p => polyCoeff p k) c4CanonRes_eq",
        "    rw [polyCoeff_mergeAddSortedList] at hsum; rw [← hsum]",
        "    unfold c4_total_mv sos4_mv",
        "    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add]",
        "    rw [zonal4_coeff_all k hmk hv, " + ", ".join(f"{gm}.grp_coeff_eq k hmk hv" for gm in grp_mods) + "]",
        "    ring",
        "  have hx : ∀ r : Fin 6, |x r| ≤ 1 := by",
        "    intro r; fin_cases r",
        "    · exact inner_abs_le_one ha hb",
        "    · exact inner_abs_le_one ha hc",
        "    · exact inner_abs_le_one ha hd",
        "    · exact inner_abs_le_one hb hc",
        "    · exact inner_abs_le_one hb hd",
        "    · exact inner_abs_le_one hc hd",
        "  have habs := s4_eval_abs_le_orbit_l1 c4_total_mv 20 e4_num (by decide) hdeg hinv c4CanonRes hmatch c4CanonRes_l1_ok x hx",
        "  have hval : (DELTA_ALL : ℝ) * (allZonalBlocks.map fun p => zonalBlockFiber cfg6_cos13 p.1 p.2 {a, b, c, d}).sum +",
        "      MvPolynomial.eval x sos4_mv = MvPolynomial.eval x c4_total_mv := by",
        "    unfold c4_total_mv; rw [map_add, ← ZonalC4BTotal.zonal4TotalMv_eval_fiber a b c d hab hac had hbc hbd hcd]; rfl",
        "  rw [hval]; exact le_trans (le_abs_self _) habs",
        "",
        "end ProofrunSdpV2.A6Cos13.Constraints.C4.AssembleC4",
        "end",
    ])
    D.write_lean_checked(c4_dir / "AssembleC4.lean", ac_lines)

    # 5. Final Proof.lean constructing `certA6 : VerifiedLasserreCert 6 (1/3 : ℝ) cfg6_cos13 34`!
    pf_lines: List[str] = [
        HEADER,
        "",
        "public import ProofrunSdpV2",
        "public import ProofrunSdpV2.A6Cos13.ZonalCfg",
        "public import ProofrunSdpV2.A6Cos13.ZonalBlocks",
        "public import ProofrunSdpV2.A6Cos13.Witness.W_zonal_0_0",
        "public import ProofrunSdpV2.A6Cos13.Constraints.C1",
        "public import ProofrunSdpV2.A6Cos13.Constraints.C2",
        "public import ProofrunSdpV2.A6Cos13.Constraints.C3",
        "public import ProofrunSdpV2.A6Cos13.Constraints.C4.AssembleC4",
        "",
        "@[expose] public section",
        "",
        "namespace ProofrunSdpV2.A6Cos13",
        "open ProofrunSdpV2",
        "open ProofrunSdpV2.A6Cos13.Constraints",
        "",
        "def B_num_a6 : Int :=",
        "  sumFin Witness.W_zonal_0_0.F.dim (fun k => Witness.W_zonal_0_0.F.getEntry 0 k * Witness.W_zonal_0_0.F.getEntry 0 k) * DELTA_ALL",
        "",
        "theorem a6_closing_ineq :",
        "    B_num_a6 +",
        "      (Nat.choose 34 1 : ℤ) * (e1_num : ℤ) +",
        "      (Nat.choose 34 2 : ℤ) * (e2_num : ℤ) +",
        "      (Nat.choose 34 3 : ℤ) * (e3_num : ℤ) +",
        "      (Nat.choose 34 4 : ℤ) * (e4_num : ℤ) < (34 : ℤ) * D_all := by",
        "  decide +kernel",
        "",
        "private noncomputable def gram2 (S : Finset (EuclideanSpace ℝ (Fin 6))) : ℝ :=",
        "  if h : S.card = 2 then",
        "    let a := (Finset.card_eq_two.mp h).choose",
        "    let b := (Finset.card_eq_two.mp h).choose_spec.choose",
        "    inner ℝ a b",
        "  else 0",
        "",
        "private noncomputable def gram3Vec6 (S : Finset (EuclideanSpace ℝ (Fin 6))) : Fin 6 → ℝ :=",
        "  if h : S.card = 3 then",
        "    let a := (Finset.card_eq_three.mp h).choose",
        "    let h1 := (Finset.card_eq_three.mp h).choose_spec",
        "    let b := h1.choose",
        "    let c := h1.choose_spec.choose",
        "    ![inner ℝ a b, inner ℝ a c, inner ℝ b c, 0, 0, 0]",
        "  else fun _ => 0",
        "",
        "private noncomputable def gram4Vec6 (S : Finset (EuclideanSpace ℝ (Fin 6))) : Fin 6 → ℝ :=",
        "  if _h : S.card = 4 then",
        "    let L := S.toList",
        "    let a := L.getD 0 0; let b := L.getD 1 0; let c := L.getD 2 0; let d := L.getD 3 0",
        "    ![inner ℝ a b, inner ℝ a c, inner ℝ a d, inner ℝ b c, inner ℝ b d, inner ℝ c d]",
        "  else fun _ => 0",
        "",
        "private theorem a6_zonal_decomp (C : Finset (EuclideanSpace ℝ (Fin 6)))",
        "    (hC : IsSphericalCode 6 (1 / 3 : ℝ) C) (h_zonal : ZonalPSD 6 cfg6_cos13) :",
        "    0 ≤ (B_num_a6 : ℝ) +",
        "      (∑ S ∈ C.powersetCard 1, (DELTA_ALL : ℝ) * (allZonalBlocks.map fun p => zonalBlockFiber cfg6_cos13 p.1 p.2 S).sum) +",
        "      (∑ S ∈ C.powersetCard 2, (DELTA_ALL : ℝ) * (allZonalBlocks.map fun p => zonalBlockFiber cfg6_cos13 p.1 p.2 S).sum) +",
        "      (∑ S ∈ C.powersetCard 3, (DELTA_ALL : ℝ) * (allZonalBlocks.map fun p => zonalBlockFiber cfg6_cos13 p.1 p.2 S).sum) +",
        "      (∑ S ∈ C.powersetCard 4, (DELTA_ALL : ℝ) * (allZonalBlocks.map fun p => zonalBlockFiber cfg6_cos13 p.1 p.2 S).sum) := by",
        "  have hblk : ∀ p ∈ allZonalBlocks,",
        "      0 ≤ zonalBlockPairVal cfg6_cos13 p.1 p.2 [] [] +",
        "        (∑ S ∈ C.powersetCard 1, zonalBlockFiber cfg6_cos13 p.1 p.2 S) +",
        "        (∑ S ∈ C.powersetCard 2, zonalBlockFiber cfg6_cos13 p.1 p.2 S) +",
        "        (∑ S ∈ C.powersetCard 3, zonalBlockFiber cfg6_cos13 p.1 p.2 S) +",
        "        (∑ S ∈ C.powersetCard 4, zonalBlockFiber cfg6_cos13 p.1 p.2 S) := fun p hp =>",
        "    zonalFiberSum_decomp_nonneg h_zonal p.1 (allZonalBlocks_valid p hp) p.2 C hC.1",
        "  have hsum_nn : 0 ≤ (allZonalBlocks.map fun p =>",
        "      zonalBlockPairVal cfg6_cos13 p.1 p.2 [] [] +",
        "        (∑ S ∈ C.powersetCard 1, zonalBlockFiber cfg6_cos13 p.1 p.2 S) +",
        "        (∑ S ∈ C.powersetCard 2, zonalBlockFiber cfg6_cos13 p.1 p.2 S) +",
        "        (∑ S ∈ C.powersetCard 3, zonalBlockFiber cfg6_cos13 p.1 p.2 S) +",
        "        (∑ S ∈ C.powersetCard 4, zonalBlockFiber cfg6_cos13 p.1 p.2 S)).sum :=",
        "    List.sum_nonneg fun r hr => by rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩; exact hblk p hp",
        "  have hD_nn : (0 : ℝ) ≤ (DELTA_ALL : ℝ) := by unfold DELTA_ALL; norm_num",
        "  have hscaled := mul_nonneg hD_nn hsum_nn",
        "  have hswap : ∀ (k : ℕ),",
        "      (∑ S ∈ C.powersetCard k, (DELTA_ALL : ℝ) * (allZonalBlocks.map fun p => zonalBlockFiber cfg6_cos13 p.1 p.2 S).sum) =",
        "      (DELTA_ALL : ℝ) * (allZonalBlocks.map fun p => ∑ S ∈ C.powersetCard k, zonalBlockFiber cfg6_cos13 p.1 p.2 S).sum := by",
        "    intro k; rw [← Finset.mul_sum]; congr 1",
        "    induction allZonalBlocks with",
        "    | nil => simp",
        "    | cons hd tl ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]",
        "  have hempty_eq : (DELTA_ALL : ℝ) * (allZonalBlocks.map fun p => zonalBlockPairVal cfg6_cos13 p.1 p.2 [] []).sum = (B_num_a6 : ℝ) := by",
        "    have h00 : zonalBlockPairVal cfg6_cos13 (0, 0) Witness.W_zonal_0_0.F [] [] =",
        "        ((sumFin Witness.W_zonal_0_0.F.dim (fun k => Witness.W_zonal_0_0.F.getEntry 0 k * Witness.W_zonal_0_0.F.getEntry 0 k) : ℤ) : ℝ) :=",
        "      zonalBlockPairVal_empty_eq cfg6_cos13 Witness.W_zonal_0_0.F (by decide)",
        "    have hne00 : ∀ l : ℕ × ℕ, ∀ B : ChunkedTriFactor, l ≠ (0, 0) → zonalBlockPairVal cfg6_cos13 l B [] [] = 0 := by",
        "      intro l B hne; unfold zonalBlockPairVal; simp [admTuples]",
        "      intro h1 h2; exact absurd (Prod.ext h1 h2) hne",
        "    unfold allZonalBlocks B_num_a6",
        "    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h00]",
        "    have hzero : ∀ l : ℕ × ℕ, l ≠ (0, 0) → ∀ B, zonalBlockPairVal cfg6_cos13 l B [] [] = 0 := fun l h B => hne00 l B h",
        "    simp only [hne00 _ _ (by decide), add_zero, zero_add, Int.cast_mul]; ring",
        "  have hsplit_sum : ∀ (l : List ((ℕ × ℕ) × ChunkedTriFactor)) (f0 f1 f2 f3 f4 : ((ℕ × ℕ) × ChunkedTriFactor) → ℝ),",
        "      (l.map fun p => f0 p + f1 p + f2 p + f3 p + f4 p).sum =",
        "      (l.map f0).sum + (l.map f1).sum + (l.map f2).sum + (l.map f3).sum + (l.map f4).sum := by",
        "    intro l f0 f1 f2 f3 f4; induction l with | nil => simp | cons h t ih => simp [ih]; ring",
        "  rw [hswap 1, hswap 2, hswap 3, hswap 4, ← hempty_eq]",
        "  rw [hsplit_sum] at hscaled; linarith",
        "",
        "/-- **Complete Kernel-Verified Lasserre Level-2 Certificate for `A(6, arccos 1/3) ≤ 33`:**",
        "    ZERO `True` fields, ZERO unused fields, ZERO mirror tables, standard axioms only! -/",
        "noncomputable def certA6 : VerifiedLasserreCert 6 (1 / 3 : ℝ) cfg6_cos13 34 where",
        "  D := D_all",
        "  B_num := B_num_a6",
        "  e1 := e1_num",
        "  e2 := e2_num",
        "  e3 := e3_num",
        "  e4 := e4_num",
        "  zonal1 := fun S => (DELTA_ALL : ℝ) * (allZonalBlocks.map fun p => zonalBlockFiber cfg6_cos13 p.1 p.2 S).sum",
        "  zonal2 := fun S => (DELTA_ALL : ℝ) * (allZonalBlocks.map fun p => zonalBlockFiber cfg6_cos13 p.1 p.2 S).sum",
        "  zonal3 := fun S => (DELTA_ALL : ℝ) * (allZonalBlocks.map fun p => zonalBlockFiber cfg6_cos13 p.1 p.2 S).sum",
        "  zonal4 := fun S => (DELTA_ALL : ℝ) * (allZonalBlocks.map fun p => zonalBlockFiber cfg6_cos13 p.1 p.2 S).sum",
        "  sos1 := fun _ => (DELTA_ALL : ℝ) * (C1.sos1M00 : ℝ)",
        "  sos2 := fun S => C2.sos2Val (gram2 S)",
        "  sos3 := fun S => C3.sos3Val (gram3Vec6 S)",
        "  sos4 := fun S => MvPolynomial.eval (gram4Vec6 S) C4.AssembleC4.sos4_mv",
        "  h_zonal_decomp := a6_zonal_decomp",
        "  h_sos1_nonneg := fun _ _ _ _ => mul_nonneg (by unfold DELTA_ALL; norm_num) C1.sos1M00_nonneg",
        "  h_sos2_nonneg := fun C hC S hS => by",
        "    rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩",
        "    unfold gram2; simp only [hcard, ↓reduceDIte]",
        "    set a := (Finset.card_eq_two.mp hcard).choose",
        "    set b := (Finset.card_eq_two.mp hcard).choose_spec.choose",
        "    have hspec := (Finset.card_eq_two.mp hcard).choose_spec.choose_spec",
        "    have haC : a ∈ C := hsub (by rw [hspec.2]; simp)",
        "    have hbC : b ∈ C := hsub (by rw [hspec.2]; simp)",
        "    exact C2.sos2Val_nonneg _ (abs_le.mp (inner_abs_le_one (hC.1 a haC) (hC.1 b hbC))).1 (hC.2 a haC b hbC hspec.1)",
        "  h_sos3_nonneg := fun C hC S hS => by",
        "    rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩",
        "    unfold gram3Vec6; simp only [hcard, ↓reduceDIte]",
        "    set a := (Finset.card_eq_three.mp hcard).choose",
        "    set h1 := (Finset.card_eq_three.mp hcard).choose_spec",
        "    set b := h1.choose; set c := h1.choose_spec.choose",
        "    have hspec := h1.choose_spec.choose_spec",
        "    have haC : a ∈ C := hsub (by rw [hspec.2.2.2]; simp)",
        "    have hbC : b ∈ C := hsub (by rw [hspec.2.2.2]; simp)",
        "    have hcC : c ∈ C := hsub (by rw [hspec.2.2.2]; simp)",
        "    exact C3.sos3Val_nonneg a b c (hC.1 a haC) (hC.1 b hbC) (hC.1 c hcC)",
        "      (hC.2 a haC b hbC hspec.1) (hC.2 a haC c hcC hspec.2.1) (hC.2 b hbC c hcC hspec.2.2.1)",
        "  h_sos4_nonneg := fun C hC S hS => by",
        "    rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩",
        "    unfold gram4Vec6; simp only [hcard, ↓reduceDIte]",
        "    have hlen : S.toList.length = 4 := by rw [Finset.length_toList, hcard]",
        "    have hnd : S.toList.Nodup := S.nodup_toList",
        "    have hmem : ∀ i < 4, S.toList.getD i 0 ∈ C := fun i hi => by",
        "      have hilt : i < S.toList.length := by omega",
        "      exact hsub (Finset.mem_toList.mp (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt]; exact List.getElem_mem hilt))",
        "    have hne : ∀ i j, i < 4 → j < 4 → i ≠ j → S.toList.getD i 0 ≠ S.toList.getD j 0 := fun i j hi hj hij heq => by",
        "      have hi' : i < S.toList.length := by omega; have hj' : j < S.toList.length := by omega",
        "      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj'] at heq",
        "      exact hij ((List.Nodup.getElem_inj_iff hnd).mp heq)",
        "    exact C4.AssembleC4.sos4_mv_nonneg _ _ _ _",
        "      (hC.1 _ (hmem 0 (by decide))) (hC.1 _ (hmem 1 (by decide))) (hC.1 _ (hmem 2 (by decide))) (hC.1 _ (hmem 3 (by decide)))",
        "      (hC.2 _ (hmem 0 (by decide)) _ (hmem 1 (by decide)) (hne 0 1 (by decide) (by decide) (by decide)))",
        "      (hC.2 _ (hmem 0 (by decide)) _ (hmem 2 (by decide)) (hne 0 2 (by decide) (by decide) (by decide)))",
        "      (hC.2 _ (hmem 0 (by decide)) _ (hmem 3 (by decide)) (hne 0 3 (by decide) (by decide) (by decide)))",
        "      (hC.2 _ (hmem 1 (by decide)) _ (hmem 2 (by decide)) (hne 1 2 (by decide) (by decide) (by decide)))",
        "      (hC.2 _ (hmem 1 (by decide)) _ (hmem 3 (by decide)) (hne 1 3 (by decide) (by decide) (by decide)))",
        "      (hC.2 _ (hmem 2 (by decide)) _ (hmem 3 (by decide)) (hne 2 3 (by decide) (by decide) (by decide)))",
        "  h_c1_res := fun C hC S hS => by",
        "    rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩",
        "    rcases Finset.card_eq_one.mp hcard with ⟨u, rfl⟩",
        "    exact C1.c1_res_bound u (hC.1 u (hsub (Finset.mem_singleton_self u)))",
        "  h_c2_res := fun C hC S hS => by",
        "    rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩",
        "    unfold gram2; simp only [hcard, ↓reduceDIte]",
        "    set a := (Finset.card_eq_two.mp hcard).choose",
        "    set b := (Finset.card_eq_two.mp hcard).choose_spec.choose",
        "    have hspec := (Finset.card_eq_two.mp hcard).choose_spec.choose_spec",
        "    have haC : a ∈ C := hsub (by rw [hspec.2]; simp)",
        "    have hbC : b ∈ C := hsub (by rw [hspec.2]; simp)",
        "    rw [hspec.2]; exact C2.c2_res_bound a b (hC.1 a haC) (hC.1 b hbC) hspec.1",
        "  h_c3_res := fun C hC S hS => by",
        "    rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩",
        "    unfold gram3Vec6; simp only [hcard, ↓reduceDIte]",
        "    set a := (Finset.card_eq_three.mp hcard).choose",
        "    set h1 := (Finset.card_eq_three.mp hcard).choose_spec",
        "    set b := h1.choose; set c := h1.choose_spec.choose",
        "    have hspec := h1.choose_spec.choose_spec",
        "    have haC : a ∈ C := hsub (by rw [hspec.2.2.2]; simp)",
        "    have hbC : b ∈ C := hsub (by rw [hspec.2.2.2]; simp)",
        "    have hcC : c ∈ C := hsub (by rw [hspec.2.2.2]; simp)",
        "    rw [hspec.2.2.2]",
        "    exact C3.c3_res_bound a b c (hC.1 a haC) (hC.1 b hbC) (hC.1 c hcC) hspec.1 hspec.2.1 hspec.2.2.1",
        "  h_c4_res := fun C hC S hS => by",
        "    rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩",
        "    unfold gram4Vec6; simp only [hcard, ↓reduceDIte]",
        "    have hlen : S.toList.length = 4 := by rw [Finset.length_toList, hcard]",
        "    have hnd : S.toList.Nodup := S.nodup_toList",
        "    have hmem : ∀ i < 4, S.toList.getD i 0 ∈ C := fun i hi => by",
        "      have hilt : i < S.toList.length := by omega",
        "      exact hsub (Finset.mem_toList.mp (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt]; exact List.getElem_mem hilt))",
        "    have hne : ∀ i j, i < 4 → j < 4 → i ≠ j → S.toList.getD i 0 ≠ S.toList.getD j 0 := fun i j hi hj hij heq => by",
        "      have hi' : i < S.toList.length := by omega; have hj' : j < S.toList.length := by omega",
        "      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj'] at heq",
        "      exact hij ((List.Nodup.getElem_inj_iff hnd).mp heq)",
        "    have hSeq : S = {S.toList.getD 0 0, S.toList.getD 1 0, S.toList.getD 2 0, S.toList.getD 3 0} := by",
        "      cases hL : S.toList with",
        "      | nil => simp [hL] at hlen",
        "      | cons a l1 => cases l1 with",
        "        | nil => simp [hL] at hlen",
        "        | cons b l2 => cases l2 with",
        "          | nil => simp [hL] at hlen",
        "          | cons c l3 => cases l3 with",
        "            | nil => simp [hL] at hlen",
        "            | cons d l4 => cases l4 with",
        "              | cons _ _ => simp [hL] at hlen",
        "              | nil =>",
        "                ext x; rw [← Finset.mem_toList, hL]; simp",
        "    rw [hSeq]",
        "    exact C4.AssembleC4.c4_res_bound _ _ _ _",
        "      (hC.1 _ (hmem 0 (by decide))) (hC.1 _ (hmem 1 (by decide))) (hC.1 _ (hmem 2 (by decide))) (hC.1 _ (hmem 3 (by decide)))",
        "      (hne 0 1 (by decide) (by decide) (by decide)) (hne 0 2 (by decide) (by decide) (by decide))",
        "      (hne 0 3 (by decide) (by decide) (by decide)) (hne 1 2 (by decide) (by decide) (by decide))",
        "      (hne 1 3 (by decide) (by decide) (by decide)) (hne 2 3 (by decide) (by decide) (by decide))",
        "  h_closes := a6_closing_ineq",
        "",
        "/-- **MAIN THEOREM (`A(6, arccos 1/3) ≤ 33`):**",
        "    Assuming ONLY the canonical Tomar/Houlberg `ZonalPSD 6 cfg6_cos13` harmonic-analysis",
        "    hypothesis, EVERY spherical code `C ⊂ S^5 ⊂ ℝ^6` with pairwise inner products `≤ 1/3`",
        "    has cardinality **`C.card ≤ 33`**! -/",
        "theorem a6_cos13_le_33 (h_zonal : ZonalPSD 6 cfg6_cos13) :",
        "    ∀ C : Finset (EuclideanSpace ℝ (Fin 6)), IsSphericalCode 6 (1 / 3 : ℝ) C → C.card ≤ 33 :=",
        "  spherical_code_bound_of_verified_cert certA6 h_zonal",
        "",
        "end ProofrunSdpV2.A6Cos13",
        "end",
    ]
    D.write_lean_checked(out_dir / "Proof.lean", pf_lines)
    return e4_num, {
        "sos4_blocks": len(sos4_names),
        "total_sos4_shards": sum(int(s["shards"]) for s in sos4_stats.values()),
        "zonal4_sbase_entries": len(s4_tbl),
        "zonal4_contract_chunks": len(zc_mods),
        "e4_num": e4_num,
    }
