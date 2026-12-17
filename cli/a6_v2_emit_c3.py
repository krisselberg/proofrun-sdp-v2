#!/usr/bin/env python3
"""
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 ProofRun Contributors

a6_v2_emit_c3.py — Complete C3 emitters (15 C3ZonalA + C3ZonalSBase + C3ZonalAssemble
+ 15 C3Sos + C3.lean) for `proofrun-sdp-v2` A(6, arccos 1/3) <= 33.
"""

from __future__ import annotations

from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple

import a6_v2_data as D
from a6_v2_emit_w_c1_c3 import HEADER


def _ev4_closure(evs: Sequence[Tuple[int, int, int, int]]) -> List[Tuple[int, int, int, int]]:
    """Compute downward-closed set of 4-tuples required by `checkSPow4Table`."""
    seen: Set[Tuple[int, int, int, int]] = {(0, 0, 0, 0)}
    stack = list(evs)
    while stack:
        e = stack.pop()
        if e in seen:
            continue
        seen.add(e)
        e0, e1, e2, e3 = e
        if e0 > 0:
            stack.append((e0 - 1, e1, e2, e3))
        elif e1 > 0:
            stack.append((e0, e1 - 1, e2, e3))
        elif e2 > 0:
            stack.append((e0, e1, e2 - 1, e3))
        elif e3 > 0:
            stack.append((e0, e1, e2, e3 - 1))
    return sorted(seen, key=lambda x: (sum(x), x))


def _build_spow_table(
    evs: Sequence[Tuple[int, int, int, int]],
    Ls: Sequence[Dict[int, int]],
) -> List[Tuple[Tuple[int, int, int, int], Dict[int, int]]]:
    closed = _ev4_closure(evs)
    tbl: Dict[Tuple[int, int, int, int], Dict[int, int]] = {(0, 0, 0, 0): {0: 1}}
    for e in closed:
        if e == (0, 0, 0, 0):
            continue
        e0, e1, e2, e3 = e
        if e0 > 0:
            tbl[e] = D.poly_mul_dict(tbl[(e0 - 1, e1, e2, e3)], Ls[0])
        elif e1 > 0:
            tbl[e] = D.poly_mul_dict(tbl[(e0, e1 - 1, e2, e3)], Ls[1])
        elif e2 > 0:
            tbl[e] = D.poly_mul_dict(tbl[(e0, e1, e2 - 1, e3)], Ls[2])
        else:
            tbl[e] = D.poly_mul_dict(tbl[(e0, e1, e2, e3 - 1)], Ls[3])
    return [(e, tbl[e]) for e in closed]


def _perm_poly_c3(poly: Dict[int, int], pid: int) -> Dict[int, int]:
    out: Dict[int, int] = {}
    for k, c in poly.items():
        e0, e1, e2, _, _, _ = D.unpack_ev_key(k, 6)
        if pid == 1:
            nk = D.pack_ev_key((e0, e2, e1, 0, 0, 0))
        else:
            nk = D.pack_ev_key((e2, e0, e1, 0, 0, 0))
        nv = out.get(nk, 0) + c
        if nv:
            out[nk] = nv
        else:
            out.pop(nk, None)
    return out


def emit_c3_full(
    table: Dict[Tuple[int, int, int, int], List[Tuple[Tuple[int, int, int, int], int, int]]],
    zonal22_targets: Dict[str, Dict[Tuple[int, int, int, int], Dict[Tuple[int, int], int]]],
    pfac_dir: Path,
    poly_dir: Path,
    znames: Sequence[str],
    out_dir: Path,
) -> Tuple[int, Dict[str, object]]:
    c3_dir = out_dir / "Constraints" / "C3"
    c3_dir.mkdir(parents=True, exist_ok=True)

    # 1. C3ZonalA for all 15 l2 = 0 zonal blocks
    znames_l2_0 = [zn for zn in znames if int(zn.split("_")[2]) == 0]
    a_total: Dict[Tuple[int, int, int, int], Dict[int, int]] = {}
    c3a_mods: List[str] = []
    for zn in znames_l2_0:
        _, l1s, _ = zn.split("_")
        l1 = int(l1s)
        _, _, _, rows = D.load_pfac(pfac_dir / f"{zn}.pfac")
        M = D.compute_M_from_rows(rows)
        tgts = D.compute_zonal_c3a_targets(table, D.DELTA_3, l1, 0, M)
        for (ep, em), p in tgts.items():
            d = a_total.setdefault((ep, em, 0, 0), {})
            for e2, v in p.items():
                nv = d.get(e2, 0) + v
                if nv:
                    d[e2] = nv
                else:
                    d.pop(e2, None)
        mod = f"C3ZonalA_{l1}_0"
        c3a_mods.append(mod)
        lines: List[str] = [
            HEADER,
            "",
            "public import ProofrunSdpV2",
            "public import ProofrunSdpV2.A6Cos13.ZonalCfg",
            f"public import ProofrunSdpV2.A6Cos13.Witness.W_{zn}",
            "",
            "@[expose] public section",
            "",
            f"namespace ProofrunSdpV2.A6Cos13.Constraints.C3.{mod}",
            "open ProofrunSdpV2",
            "open ProofrunSdpV2.A6Cos13",
            "set_option maxRecDepth 30000",
            "set_option maxHeartbeats 200000000",
        "set_option maxRecDepth 200000",
            "",
        ]
        items = []
        for (ep, em), p in sorted(tgts.items()):
            ps = "[" + ",".join(f"({e},{D.fmt_int_compact(c)})" for e, c in sorted(p.items())) + "]"
            items.append(f"(({ep},{em}),{ps})")
        D.emit_chunked_list_def(lines, "targets", "(ℕ × ℕ) × List (ℕ × ℤ)", items, chunk_size=64, per_line=4)
        lines.extend([
            "def targets4 : List (Ev4 × List (ℕ × ℤ)) := targets.map fun ((ep, em), p) => ((ep, em, 0, 0), p)",
            f"private theorem chk_fast : checkC3ATargets cfg6_cos13 DELTA_3 ({l1}, 0)",
            f"    (fun i j => if i < Witness.W_{zn}.F.dim ∧ j < Witness.W_{zn}.F.dim then (Witness.W_{zn}.mCols.get j Witness.W_{zn}.F.dim).lane 176 i else 0)",
            "    targets = true := by decide +kernel",
            f"theorem chk_exact : checkC3ATargets cfg6_cos13 DELTA_3 ({l1}, 0)",
            f"    (fun i j => sumFin Witness.W_{zn}.F.dim (fun k => Witness.W_{zn}.F.getEntry i k * Witness.W_{zn}.F.getEntry j k))",
            "    targets = true := by",
            f"  rw [← Witness.W_{zn}.mCols_fun_eq]; exact chk_fast",
            "",
            "theorem c3a_eval_eq (u v w : EuclideanSpace ℝ (Fin 6)) (hu : ‖u‖ = 1) :",
            f"    (targets4.map fun ((e0, e1, _, _), tgt) => evalPoly1R tgt (inner ℝ v w) *",
            "      ((2 * inner ℝ u v + 2 * inner ℝ u w) ^ e0 * (2 * inner ℝ u v - 2 * inner ℝ u w) ^ e1)).sum =",
            f"    2 * (DELTA_3 : ℝ) * zonalBlockPairVal cfg6_cos13 ({l1}, 0) Witness.W_{zn}.F [u] [v, w] := by",
            "  have h := checkC3ATargets_sound cfg6_cos13 DELTA_3 (" + f"{l1}, 0" + f") Witness.W_{zn}.F u v w hu (inner ℝ u v) (inner ℝ u w) (inner ℝ v w) rfl rfl rfl targets chk_exact",
            "  rw [← h]; unfold targets4; rw [List.map_map]; congr 1; apply List.map_congr_left; intro p _; rcases p with ⟨⟨ep, em⟩, tgt⟩; simp only [Function.comp_apply]; ring",
            "",
            f"end ProofrunSdpV2.A6Cos13.Constraints.C3.{mod}",
            "end",
        ])
        D.write_lean_checked(c3_dir / f"{mod}.lean", lines)
    a_total = {k: v for k, v in a_total.items() if v}

    # Sum all 60 Zonal22 targets -> b_total
    b_total: Dict[Tuple[int, int, int, int], Dict[Tuple[int, int], int]] = {}
    for zn in znames:
        for ev4, p in zonal22_targets[zn].items():
            d = b_total.setdefault(ev4, {})
            for k2, v in p.items():
                nv = d.get(k2, 0) + v
                if nv:
                    d[k2] = nv
                else:
                    d.pop(k2, None)
    b_total = {k: v for k, v in b_total.items() if v}

    # 2. C3ZonalSBase.lean (sBase3A + sBase3B)
    x0k, x1k, x2k = 1, 1 << 8, 1 << 16
    L3A = [{x0k: 2, x1k: 2}, {x0k: 2, x1k: -2}, {}, {}]
    L3B = [
        {0: 1, x0k: 1, x1k: 1, x2k: 1},
        {0: 1, x0k: -1, x1k: 1, x2k: -1},
        {0: 1, x0k: 1, x1k: -1, x2k: -1},
        {0: 1, x0k: -1, x1k: -1, x2k: 1},
    ]
    s3a_tbl = _build_spow_table(list(a_total.keys()), L3A)
    s3b_tbl = _build_spow_table(list(b_total.keys()), L3B)
    sb_lines: List[str] = [
        HEADER,
        "",
        "public import ProofrunSdpV2",
        "",
        "@[expose] public section",
        "",
        "namespace ProofrunSdpV2.A6Cos13.Constraints.C3.C3ZonalSBase",
        "open ProofrunSdpV2",
        "set_option maxRecDepth 30000",
        "set_option maxHeartbeats 200000000",
        "set_option maxRecDepth 200000",
        "",
        f"def L3A_0 : SparseIntPoly := {D.fmt_poly_compact(sorted(L3A[0].items()))}",
        f"def L3A_1 : SparseIntPoly := {D.fmt_poly_compact(sorted(L3A[1].items()))}",
        "def L3A_2 : SparseIntPoly := []",
        "def L3A_3 : SparseIntPoly := []",
        f"def L3B_0 : SparseIntPoly := {D.fmt_poly_compact(sorted(L3B[0].items()))}",
        f"def L3B_1 : SparseIntPoly := {D.fmt_poly_compact(sorted(L3B[1].items()))}",
        f"def L3B_2 : SparseIntPoly := {D.fmt_poly_compact(sorted(L3B[2].items()))}",
        f"def L3B_3 : SparseIntPoly := {D.fmt_poly_compact(sorted(L3B[3].items()))}",
        "",
    ]
    D.emit_chunked_list_def(
        sb_lines, "sBase3A", "Ev4 × SparseIntPoly",
        [f"(({e[0]},{e[1]},{e[2]},{e[3]}),{D.fmt_poly_compact(sorted(p.items()))})" for e, p in s3a_tbl],
        chunk_size=32, per_line=1,
    )
    D.emit_chunked_list_def(
        sb_lines, "sBase3B", "Ev4 × SparseIntPoly",
        [f"(({e[0]},{e[1]},{e[2]},{e[3]}),{D.fmt_poly_compact(sorted(p.items()))})" for e, p in s3b_tbl],
        chunk_size=32, per_line=1,
    )
    sb_lines.extend([
        "",
        "theorem sBase3A_ok : checkSPow4Table 14 L3A_0 L3A_1 L3A_2 L3A_3 sBase3A = true := by decide +kernel",
        "theorem sBase3B_ok : checkSPow4Table 14 L3B_0 L3B_1 L3B_2 L3B_3 sBase3B = true := by decide +kernel",
        "",
        "theorem sBase3A_eval (x0 x1 x2 : ℝ) : ∀ e ∈ sBase3A,",
        "    evalPoly6R e.2 ![x0, x1, x2, 0, 0, 0] = (2 * x0 + 2 * x1) ^ e.1.1 * (2 * x0 - 2 * x1) ^ e.1.2.1 ∧",
        "    (∀ u ∈ e.2, isValidMonKey6 u.1 = true ∧ monDeg6 u.1 ≤ 20) := by",
        "  intro e he",
        "  have hs := checkSPow4Table_sound 14 L3A_0 L3A_1 L3A_2 L3A_3 sBase3A sBase3A_ok e he",
        "  refine ⟨?_, fun u hu => ⟨(hs.1 u hu).1, by have := (hs.1 u hu).2; omega⟩⟩",
        "  have hev := congrArg (MvPolynomial.eval ![x0, x1, x2, 0, 0, 0]) hs.2",
        "  rw [eval_toMvPolyR] at hev; rw [hev]",
        "  have hzero : e.1.2.2.1 = 0 ∧ e.1.2.2.2 = 0 := by",
        "    revert e he; decide",
        "  simp only [map_mul, map_pow, eval_toMvPolyR, L3A_0, L3A_1, L3A_2, L3A_3, hzero.1, hzero.2, pow_zero, mul_one]",
        "  simp [evalPoly6R, evalMon6R, monExp]; ring",
        "",
        "theorem sBase3B_eval (x0 x1 x2 : ℝ) : ∀ e ∈ sBase3B,",
        "    evalPoly6R e.2 ![x0, x1, x2, 0, 0, 0] =",
        "      (1 + x0 + x1 + x2) ^ e.1.1 * (1 - x0 + x1 - x2) ^ e.1.2.1 *",
        "      (1 + x0 - x1 - x2) ^ e.1.2.2.1 * (1 - x0 - x1 + x2) ^ e.1.2.2.2 ∧",
        "    (∀ u ∈ e.2, isValidMonKey6 u.1 = true ∧ monDeg6 u.1 ≤ 20) := by",
        "  intro e he",
        "  have hs := checkSPow4Table_sound 14 L3B_0 L3B_1 L3B_2 L3B_3 sBase3B sBase3B_ok e he",
        "  refine ⟨?_, fun u hu => ⟨(hs.1 u hu).1, by have := (hs.1 u hu).2; omega⟩⟩",
        "  have hev := congrArg (MvPolynomial.eval ![x0, x1, x2, 0, 0, 0]) hs.2",
        "  rw [eval_toMvPolyR] at hev; rw [hev]",
        "  simp only [map_mul, map_pow, eval_toMvPolyR, L3B_0, L3B_1, L3B_2, L3B_3]",
        "  simp [evalPoly6R, evalMon6R, monExp]",
        "  congr 1; congr 1; congr 1 <;> congr 1 <;> ring",
        "",
        "end ProofrunSdpV2.A6Cos13.Constraints.C3.C3ZonalSBase",
        "end",
    ])
    D.write_lean_checked(c3_dir / "C3ZonalSBase.lean", sb_lines)

    # 3. C3ZonalAssemble.lean
    s3a_map = dict(s3a_tbl)
    s3b_map = dict(s3b_tbl)
    c3_asym: Dict[int, int] = {}
    for ev4, p1 in a_total.items():
        p_emb = {e2 << 16: c for e2, c in p1.items()}
        c3_asym = D.poly_add_dict(c3_asym, D.poly_mul_dict(p_emb, s3a_map[ev4]))
    for ev4, p2 in b_total.items():
        p_emb = {e0 + (e1 << 8): c for (e0, e1), c in p2.items()}
        c3_asym = D.poly_add_dict(c3_asym, D.poly_mul_dict(p_emb, s3b_map[ev4]))
    zonal_c3_total = D.poly_add_dict(
        D.poly_add_dict(c3_asym, _perm_poly_c3(c3_asym, 1)),
        _perm_poly_c3(c3_asym, 2),
    )

    za_lines: List[str] = [
        HEADER,
        "",
        "public import ProofrunSdpV2",
        "public import ProofrunSdpV2.A6Cos13.ZonalCfg",
        "public import ProofrunSdpV2.A6Cos13.ZonalBlocks",
        "public import ProofrunSdpV2.A6Cos13.Constraints.C3.C3ZonalSBase",
    ]
    for mod in c3a_mods:
        za_lines.append(f"public import ProofrunSdpV2.A6Cos13.Constraints.C3.{mod}")
    for zn in znames:
        _, l1s, l2s = zn.split("_")
        za_lines.append(f"public import ProofrunSdpV2.A6Cos13.Constraints.Zonal22_{l1s}_{l2s}")
    za_lines.extend([
        "",
        "@[expose] public section",
        "",
        "namespace ProofrunSdpV2.A6Cos13.Constraints.C3.C3ZonalAssemble",
        "open ProofrunSdpV2",
        "open ProofrunSdpV2.A6Cos13",
        "open ProofrunSdpV2.A6Cos13.Constraints",
        "set_option maxRecDepth 30000",
        "set_option maxHeartbeats 200000000",
        "set_option maxRecDepth 200000",
        "",
    ])
    D.emit_chunked_list_def(
        za_lines, "aTotal", "Ev4 × List (ℕ × ℤ)",
        [f"(({e[0]},{e[1]},{e[2]},{e[3]}),[" + ",".join(f"({k},{D.fmt_int_compact(c)})" for k, c in sorted(p.items())) + "])"
         for e, p in sorted(a_total.items())],
        chunk_size=32, per_line=2,
    )
    D.emit_chunked_list_def(
        za_lines, "bTotal", "Ev4 × List (ℕ × ℕ × ℤ)",
        [f"(({e[0]},{e[1]},{e[2]},{e[3]}),[" + ",".join(f"({e0},{e1},{D.fmt_int_compact(c)})" for (e0, e1), c in sorted(p.items())) + "])"
         for e, p in sorted(b_total.items())],
        chunk_size=32, per_line=1,
    )
    D.emit_chunked_list_def(
        za_lines, "c3AsymPoly", "MonKey6 × Int",
        [f"({k},{D.fmt_int_compact(v)})" for k, v in sorted(c3_asym.items())],
        chunk_size=128, per_line=12,
    )
    D.emit_chunked_list_def(
        za_lines, "zonalC3Total", "MonKey6 × Int",
        [f"({k},{D.fmt_int_compact(v)})" for k, v in sorted(zonal_c3_total.items())],
        chunk_size=128, per_line=12,
    )
    a_list_expr = "[" + ",".join(f"{m}.targets4" for m in c3a_mods) + "]"
    b_list_expr = "[" + ",".join(f"Zonal22_{zn.split('_')[1]}_{zn.split('_')[2]}.targets" for zn in znames) + "]"
    za_lines.extend([
        "",
        f"theorem aTotal_ok : checkSumPoly1ByEv4 {a_list_expr} aTotal = true := by decide +kernel",
        f"theorem bTotal_ok : checkSumPoly2ByEv4 1 {b_list_expr} bTotal = true := by decide +kernel",
        "theorem aTotal_cov : aTotal.all (fun a => a.2.all (fun t => decide (t.1 ≤ 20)) && (C3ZonalSBase.sBase3A.find? fun e => e.1 == a.1).isSome) = true := by decide +kernel",
        "theorem bTotal_cov : bTotal.all (fun b => b.2.all (fun t => decide (t.1 ≤ 20) && decide (t.2.1 ≤ 20)) && (C3ZonalSBase.sBase3B.find? fun e => e.1 == b.1).isSome) = true := by decide +kernel",
        "theorem asym_ok : sparsePolyEq (addPoly (contractC3A aTotal C3ZonalSBase.sBase3A) (contractC3B bTotal C3ZonalSBase.sBase3B)) c3AsymPoly = true := by decide +kernel",
        "theorem asym_vars3 : c3AsymPoly.all (fun t => decide (monExp t.1 3 = 0) && decide (monExp t.1 4 = 0) && decide (monExp t.1 5 = 0)) = true := by decide +kernel",
        "theorem total_ok : sparsePolyEq (addPoly c3AsymPoly (addPoly (permPolyC3 1 c3AsymPoly) (permPolyC3 2 c3AsymPoly))) zonalC3Total = true := by decide +kernel",
        "",
        "private theorem asym_eval_eq (u v w : EuclideanSpace ℝ (Fin 6)) (hu : ‖u‖ = 1) :",
        "    2 * (DELTA_3 : ℝ) * (allZonalBlocks.map fun p =>",
        "      zonalBlockPairVal cfg6_cos13 p.1 p.2 [u] [v, w] + zonalBlockPairVal cfg6_cos13 p.1 p.2 [u, v] [u, w]).sum =",
        "    evalPoly6R c3AsymPoly ![inner ℝ u v, inner ℝ u w, inner ℝ v w, 0, 0, 0] := by",
        "  set x0 := inner ℝ u v; set x1 := inner ℝ u w; set x2 := inner ℝ v w",
        "  have hA_cov : ∀ a ∈ aTotal, (∀ t ∈ a.2, t.1 ≤ 20) ∧ (C3ZonalSBase.sBase3A.find? fun e => e.1 == a.1).isSome = true := by",
        "    have h := aTotal_cov; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h",
        "    exact fun a ha => ⟨(h a ha).1, (h a ha).2⟩",
        "  have hB_cov : ∀ b ∈ bTotal, (∀ t ∈ b.2, t.1 ≤ 20 ∧ t.2.1 ≤ 20) ∧ (C3ZonalSBase.sBase3B.find? fun e => e.1 == b.1).isSome = true := by",
        "    have h := bTotal_cov; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h",
        "    exact fun b hb => ⟨(h b hb).1, (h b hb).2⟩",
        "  have hcA := evalPoly6R_contractC3A aTotal C3ZonalSBase.sBase3A ![x0, x1, x2, 0, 0, 0]",
        "    (fun (e0, e1, _, _) => (2 * x0 + 2 * x1) ^ e0 * (2 * x0 - 2 * x1) ^ e1) (C3ZonalSBase.sBase3A_eval x0 x1 x2) hA_cov",
        "  have hcB := evalPoly6R_contractC3B bTotal C3ZonalSBase.sBase3B ![x0, x1, x2, 0, 0, 0]",
        "    (fun (e0, e1, e2, e3) => (1 + x0 + x1 + x2) ^ e0 * (1 - x0 + x1 - x2) ^ e1 * (1 + x0 - x1 - x2) ^ e2 * (1 - x0 - x1 + x2) ^ e3)",
        "    (C3ZonalSBase.sBase3B_eval x0 x1 x2) hB_cov",
        "  have hsumA := checkSumPoly1ByEv4_sound " + a_list_expr + " aTotal x2",
        "    (fun (e0, e1, _, _) => (2 * x0 + 2 * x1) ^ e0 * (2 * x0 - 2 * x1) ^ e1) aTotal_ok",
        "  have hsumB_mv := checkSumPoly2ByEv4_sound 0 1 1 " + b_list_expr + " bTotal",
        "    (fun (e0, e1, e2, e3) => MvPolynomial.C ((1 + x0 + x1 + x2) ^ e0 * (1 - x0 + x1 - x2) ^ e1 * (1 + x0 - x1 - x2) ^ e2 * (1 - x0 - x1 + x2) ^ e3)) bTotal_ok",
        "  have hsumB := congrArg (MvPolynomial.eval ![x0, x1, x2, 0, 0, 0]) hsumB_mv",
        "  simp only [map_mul, map_list_sum, List.map_map, MvPolynomial.eval_C, Int.cast_one, one_mul] at hsumB",
        "  have hpoly2_ev : ∀ tgt : List (ℕ × ℕ × ℤ), MvPolynomial.eval ![x0, x1, x2, 0, 0, 0] (poly2ToMv 0 1 tgt) = evalPoly2R x0 x1 tgt := by",
        "    intro tgt; induction tgt with",
        "    | nil => simp [poly2ToMv, evalPoly2R]",
        "    | cons hd tl ih => rcases hd with ⟨a, b, c⟩; simp [poly2ToMv, evalPoly2R, ih]",
        "  rw [← evalPoly6R_eq_of_sparsePolyEq _ _ asym_ok, evalPoly6R_addPoly, hcA, hcB]",
        "  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]",
        "  rw [hsumA]",
        "  have hB_eq : (bTotal.map fun (ev4, tgt) => evalPoly2R x0 x1 tgt * ((1 + x0 + x1 + x2) ^ ev4.1 * (1 - x0 + x1 - x2) ^ ev4.2.1 * (1 + x0 - x1 - x2) ^ ev4.2.2.1 * (1 - x0 - x1 + x2) ^ ev4.2.2.2)).sum =",
        "      (" + b_list_expr + ".map fun bt => (bt.map fun (ev4, tgt) => evalPoly2R x0 x1 tgt * ((1 + x0 + x1 + x2) ^ ev4.1 * (1 - x0 + x1 - x2) ^ ev4.2.1 * (1 + x0 - x1 - x2) ^ ev4.2.2.1 * (1 - x0 - x1 + x2) ^ ev4.2.2.2)).sum).sum := by",
        "    simpa [Function.comp, hpoly2_ev] using hsumB",
        "  rw [hB_eq]",
        "  have hzero_l2 : ∀ l1 l2 (B : ChunkedTriFactor), l2 ≠ 0 → zonalBlockPairVal cfg6_cos13 (l1, l2) B [u] [v, w] = 0 := by",
        "    intro l1 l2 B hne; unfold zonalBlockPairVal; simp [admTuples, beq_false_of_ne hne]",
        "  unfold allZonalBlocks",
        "  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_add]",
    ])
    # Rewrite each C3ZonalA and Zonal22 term!
    for mod in c3a_mods:
        za_lines.append(f"  rw [{mod}.c3a_eval_eq u v w hu]")
    for zn in znames:
        _, l1s, l2s = zn.split("_")
        za_lines.append(f"  rw [show (Zonal22_{l1s}_{l2s}.targets.map fun (ev4, tgt) => evalPoly2R x0 x1 tgt * ((1 + x0 + x1 + x2) ^ ev4.1 * (1 - x0 + x1 - x2) ^ ev4.2.1 * (1 + x0 - x1 - x2) ^ ev4.2.2.1 * (1 - x0 - x1 + x2) ^ ev4.2.2.2)).sum = 2 * (DELTA_3 : ℝ) * zonalBlockPairVal cfg6_cos13 ({l1s}, {l2s}) Witness.W_{zn}.F [u, v] [u, w] from by simpa [mul_assoc] using (Zonal22_{l1s}_{l2s}.c3b_eval_eq u v w hu).symm]")
        if int(l2s) > 0:
            za_lines.append(f"  rw [hzero_l2 {l1s} {l2s} Witness.W_{zn}.F (by decide)]")
    za_lines.extend([
        "  ring",
        "",
        "theorem zonal_c3_eq (u v w : EuclideanSpace ℝ (Fin 6)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)",
        "    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :",
        "    (DELTA_3 : ℝ) * (allZonalBlocks.map fun p => zonalBlockFiber cfg6_cos13 p.1 p.2 {u, v, w}).sum =",
        "    evalPoly6R zonalC3Total ![inner ℝ u v, inner ℝ u w, inner ℝ v w, 0, 0, 0] := by",
        "  have h3 : ∀ t ∈ c3AsymPoly, monExp t.1 3 = 0 ∧ monExp t.1 4 = 0 ∧ monExp t.1 5 = 0 := by",
        "    have h := asym_vars3; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h",
        "    exact fun t ht => ⟨(h t ht).1.1, (h t ht).1.2, (h t ht).2⟩",
        "  rw [← evalPoly6R_eq_of_sparsePolyEq _ _ total_ok, evalPoly6R_addPoly, evalPoly6R_addPoly,",
        "      evalPoly6R_permPolyC3_1 c3AsymPoly h3, evalPoly6R_permPolyC3_2 c3AsymPoly h3]",
        "  have h1 := asym_eval_eq u v w hu",
        "  have h2 := asym_eval_eq v u w hv",
        "  have h3' := asym_eval_eq w u v hw",
        "  simp only [real_inner_comm v u, real_inner_comm w u, real_inner_comm w v] at h2 h3'",
        "  rw [← h1, ← h2, ← h3']",
        "  have hfib : ∀ p ∈ allZonalBlocks, zonalBlockFiber cfg6_cos13 p.1 p.2 {u, v, w} =",
        "      (2 * zonalBlockPairVal cfg6_cos13 p.1 p.2 [u] [v, w] + 2 * zonalBlockPairVal cfg6_cos13 p.1 p.2 [v] [u, w] +",
        "       2 * zonalBlockPairVal cfg6_cos13 p.1 p.2 [w] [u, v]) +",
        "      (2 * zonalBlockPairVal cfg6_cos13 p.1 p.2 [u, v] [u, w] + 2 * zonalBlockPairVal cfg6_cos13 p.1 p.2 [v, u] [v, w] +",
        "       2 * zonalBlockPairVal cfg6_cos13 p.1 p.2 [w, u] [w, v]) :=",
        "    fun p _ => zonalBlockFiber_card3 cfg6_valid p.1 p.2 u v w huv huw hvw",
        "  rw [List.map_congr_left hfib]",
        "  have hlin : ∀ (l : List ((ℕ × ℕ) × ChunkedTriFactor)) (a b c : ((ℕ × ℕ) × ChunkedTriFactor) → ℝ),",
        "      (l.map fun p => 2 * a p + 2 * b p + 2 * c p).sum = 2 * (l.map a).sum + 2 * (l.map b).sum + 2 * (l.map c).sum := by",
        "    intro l a b c; induction l with | nil => simp | cons h t ih => simp [ih]; ring",
        "  have hsplit : (allZonalBlocks.map fun p =>",
        "      (2 * zonalBlockPairVal cfg6_cos13 p.1 p.2 [u] [v, w] + 2 * zonalBlockPairVal cfg6_cos13 p.1 p.2 [v] [u, w] +",
        "       2 * zonalBlockPairVal cfg6_cos13 p.1 p.2 [w] [u, v]) +",
        "      (2 * zonalBlockPairVal cfg6_cos13 p.1 p.2 [u, v] [u, w] + 2 * zonalBlockPairVal cfg6_cos13 p.1 p.2 [v, u] [v, w] +",
        "       2 * zonalBlockPairVal cfg6_cos13 p.1 p.2 [w, u] [w, v])).sum =",
        "      (allZonalBlocks.map fun p =>",
        "        2 * (zonalBlockPairVal cfg6_cos13 p.1 p.2 [u] [v, w] + zonalBlockPairVal cfg6_cos13 p.1 p.2 [u, v] [u, w]) +",
        "        2 * (zonalBlockPairVal cfg6_cos13 p.1 p.2 [v] [u, w] + zonalBlockPairVal cfg6_cos13 p.1 p.2 [v, u] [v, w]) +",
        "        2 * (zonalBlockPairVal cfg6_cos13 p.1 p.2 [w] [u, v] + zonalBlockPairVal cfg6_cos13 p.1 p.2 [w, u] [w, v])).sum := by",
        "    congr 1; apply List.map_congr_left; intro p _; ring",
        "  rw [hsplit, hlin]; ring",
        "",
        "end ProofrunSdpV2.A6Cos13.Constraints.C3.C3ZonalAssemble",
        "end",
    ])
    D.write_lean_checked(c3_dir / "C3ZonalAssemble.lean", za_lines)

    # 4. 15 SOS3 blocks (C3Sos_<bname>.lean)
    sos3_files = sorted(poly_dir.glob("poly_3_sos3_*.txt"))
    sos3_mods: List[str] = []
    sos3_sum_all: Dict[int, int] = dict(zonal_c3_total)
    for f in sos3_files:
        bn = f.stem[len("poly_3_"):]
        dim, _, _, rows = D.load_pfac(pfac_dir / f"{bn}.pfac")
        M = D.compute_M_from_rows(rows)
        npre, nvec, parts = D.parse_poly_file(f)
        assert dim == nvec and dim <= 256
        mod = f"C3Sos_{bn}"
        sos3_mods.append(mod)
        lines = [
            HEADER,
            "",
            "public import ProofrunSdpV2",
            "public import ProofrunSdpV2.A6Cos13.ZonalCfg",
            f"public import ProofrunSdpV2.A6Cos13.Witness.W_{bn}",
            "",
            "@[expose] public section",
            "",
            f"namespace ProofrunSdpV2.A6Cos13.Constraints.C3.{mod}",
            "open ProofrunSdpV2",
            "open ProofrunSdpV2.A6Cos13",
            "set_option maxRecDepth 30000",
            "set_option maxHeartbeats 200000000",
        "set_option maxRecDepth 200000",
            "",
        ]
        blk_scaled: Dict[int, int] = {}
        part_meta = []
        for p_idx in range(npre):
            pre_raw, vecs_raw = parts[p_idx]
            dp = 1
            for _, c in pre_raw:
                dp = D.lcm(dp, c.denominator)
            pre_int = {D.pack_ev_key(ev): int(c * dp) for ev, c in pre_raw}
            widx, wnum, wden = D.match_canonical_weight(pre_int, 3)
            dv = 1
            for v in vecs_raw:
                for _, c in v:
                    dv = D.lcm(dv, c.denominator)
            sp = D.DELTA_3 // (dp * dv * dv)
            assert sp * dp * dv * dv == D.DELTA_3
            max_deg_b = max(sum(ev) for v in vecs_raw for ev, _ in v)
            pre_deg = max(sum(ev) for ev, _ in pre_raw)
            max_deg_q = 20 - pre_deg
            assert 2 * max_deg_b <= max_deg_q

            # Group by g4Key = e2 << 16
            e2_bkts: Dict[int, Dict[Tuple[int, int], List[Tuple[int, int]]]] = {}
            for a, v in enumerate(vecs_raw):
                for ev, c in v:
                    e2_bkts.setdefault(ev[2], {}).setdefault((ev[0], ev[1]), []).append((a, int(c * dv)))
            q_exact: Dict[int, int] = {}
            for e2_1, b1 in e2_bkts.items():
                for e2_2, b2 in e2_bkts.items():
                    for (e02, e12), cp2 in b2.items():
                        colW = [sum(c2 * M[a][b] for b, c2 in cp2) for a in range(dim)]
                        for (e01, e11), cp1 in b1.items():
                            val = sum(c1 * colW[a] for a, c1 in cp1)
                            if val:
                                k = D.pack_ev_key((e01 + e02, e11 + e12, e2_1 + e2_2, 0, 0, 0))
                                q_exact[k] = q_exact.get(k, 0) + val
            pq_exact = D.poly_mul_dict(pre_int, q_exact)
            blk_scaled = D.poly_add_dict(blk_scaled, pq_exact, sp)
            sos3_sum_all = D.poly_add_dict(sos3_sum_all, pq_exact, sp)

            # Build G4CheckEntry list for all e2_out with non-empty pairs
            chk_entries = []
            for e2_out in range(max_deg_q + 1):
                if not any((e2_out - e1k) in e2_bkts for e1k in e2_bkts):
                    continue
                mask = 0
                tgts = []
                for e0 in range(max_deg_q - e2_out + 1):
                    for e1 in range(max_deg_q - e2_out - e0 + 1):
                        ln = D.tri_index(e0 + e1, e1)
                        mask |= 1 << ln
                        k = D.pack_ev_key((e0, e1, e2_out, 0, 0, 0))
                        tgts.append((ln, q_exact.get(k, 0)))
                chk_entries.append((e2_out << 16, mask, tgts))

            lines.append(f"def pre_p{p_idx} : SparseIntPoly := {D.fmt_poly_compact(sorted(pre_int.items()))}")
            lines.append(f"theorem pre_p{p_idx}_ok : checkPrefactorMultiple pre_p{p_idx} (canonicalWeight3 {widx}) {D.fmt_int_compact(wnum)} {D.fmt_int_compact(wden)} = true := by decide +kernel")
            lines.append(f"def basis_p{p_idx} : Nat → SparseIntPoly")
            for a in range(nvec):
                ts = sorted((D.pack_ev_key(ev), int(c * dv)) for ev, c in vecs_raw[a])
                lines.append(f"  | {a} => {D.fmt_poly_compact(ts)}")
            lines.append("  | _ => []")
            bkt_items = []
            for e2_k in sorted(e2_bkts.keys()):
                es = ",".join(
                    f"({e0},{e1},[" + ",".join(f"({a},{D.fmt_int_compact(c)})" for a, c in cp) + "])"
                    for (e0, e1), cp in sorted(e2_bkts[e2_k].items())
                )
                bkt_items.append(f"({e2_k << 16},[{es}])")
            D.emit_chunked_list_def(lines, f"bkts_p{p_idx}", "Nat × List G4MonEntry", bkt_items, chunk_size=32, per_line=1, is_private=True)
            chk_items = [
                f"({g4k},0x{msk:x},[" + ",".join(f"({ln},{D.fmt_int_compact(v)})" for ln, v in ts) + "])"
                for g4k, msk, ts in chk_entries
            ]
            D.emit_chunked_list_def(lines, f"chks_p{p_idx}", "G4CheckEntry", chk_items, chunk_size=32, per_line=1, is_private=True)
            D.emit_chunked_list_def(
                lines, f"q_p{p_idx}", "MonKey6 × Int",
                [f"({k},{D.fmt_int_compact(v)})" for k, v in sorted(q_exact.items())],
                chunk_size=128, per_line=12, is_private=True,
            )
            D.emit_chunked_list_def(
                lines, f"pq_p{p_idx}", "MonKey6 × Int",
                [f"({k},{D.fmt_int_compact(v)})" for k, v in sorted(pq_exact.items())],
                chunk_size=128, per_line=12,
            )
            lines.extend([
                f"private theorem bkts_p{p_idx}_match : checkBucketsMatchBasis {dim} bkts_p{p_idx} basis_p{p_idx} = true := by decide +kernel",
                f"private theorem bkts_p{p_idx}_valid : checkG4BucketsValid {dim} {max_deg_b} bkts_p{p_idx} = true := by decide +kernel",
                f"private theorem sh_p{p_idx}_ok : checkG4Shard1 {D.W_M1} 208 {dim} Witness.W_{bn}.maxM {max_deg_b} Witness.W_{bn}.mCols bkts_p{p_idx} chks_p{p_idx} = true := by decide +kernel",
                f"private theorem cov_p{p_idx}_ok : checkC3QCoverage {max_deg_q} bkts_p{p_idx} chks_p{p_idx} q_p{p_idx} = true := by decide +kernel",
                f"private theorem pq_p{p_idx}_ok : sparsePolyEq (mulPoly pre_p{p_idx} q_p{p_idx}) pq_p{p_idx} = true := by decide +kernel",
                f"private theorem bas_p{p_idx}_deg : ∀ i < {dim}, ∀ t ∈ basis_p{p_idx} i, isValidMonKey6 t.1 = true ∧ monDeg6 t.1 ≤ {max_deg_b} ∧ monExp t.1 3 = 0 ∧ monExp t.1 4 = 0 ∧ monExp t.1 5 = 0 := by decide +kernel",
                f"private theorem noov_p{p_idx} : ∀ t ∈ pre_p{p_idx}, ∀ u ∈ q_p{p_idx}, noByteOverflow t.1 u.1 = true := by decide +kernel",
                f"theorem pq_p{p_idx}_nonneg (u v w : EuclideanSpace ℝ (Fin 6)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)",
                f"    (huv : inner ℝ u v ≤ 1 / 3) (huw : inner ℝ u w ≤ 1 / 3) (hvw : inner ℝ v w ≤ 1 / 3) :",
                f"    0 ≤ evalPoly6R pq_p{p_idx} ![inner ℝ u v, inner ℝ u w, inner ℝ v w, 0, 0, 0] := by",
                f"  have hqf : quadFormMvPoly {dim} Witness.W_{bn}.F basis_p{p_idx} = toMvPolyR q_p{p_idx} :=",
                f"    checkC3QCoverage_sound {dim} {max_deg_b} {max_deg_q} Witness.W_{bn}.F bkts_p{p_idx} basis_p{p_idx} chks_p{p_idx} q_p{p_idx}",
                f"      (by decide) bkts_p{p_idx}_match bkts_p{p_idx}_valid bas_p{p_idx}_deg",
                f"      (checkG4Shard1_sound {D.W_M1} 208 {max_deg_b} Witness.W_{bn}.maxM {max_deg_b} Witness.W_{bn}.F Witness.W_{bn}.mCols bkts_p{p_idx} chks_p{p_idx} bkts_p{p_idx}_valid Witness.W_{bn}.mCols_exact Witness.W_{bn}.mCols_lane sh_p{p_idx}_ok) cov_p{p_idx}_ok",
                f"  rw [← evalPoly6R_eq_of_sparsePolyEq _ _ pq_p{p_idx}_ok, evalPoly6R_mulPoly _ _ _ noov_p{p_idx}, ← eval_toMvPolyR q_p{p_idx}, ← hqf]",
                f"  refine mul_nonneg (prefactor_nonneg_of_check _ _ _ _ pre_p{p_idx}_ok _ (canonicalWeight3_nonneg_R u v w hu hv hw huv huw hvw _ rfl rfl rfl {widx})) (eval_quadFormMvPoly_nonneg _ _ _ rfl _)",
                "",
            ])
            part_meta.append((p_idx, sp))

        D.emit_chunked_list_def(
            lines, "blockC3Scaled", "MonKey6 × Int",
            [f"({k},{D.fmt_int_compact(v)})" for k, v in sorted(blk_scaled.items())],
            chunk_size=128, per_line=12,
        )
        sum_expr = f"scalePoly {part_meta[0][1]} pq_p0"
        for p_idx, sp in part_meta[1:]:
            sum_expr = f"addPoly ({sum_expr}) (scalePoly {sp} pq_p{p_idx})"
        lines.extend([
            f"theorem blockC3Scaled_eq : sparsePolyEq ({sum_expr}) blockC3Scaled = true := by decide +kernel",
            "",
            "theorem blockC3Scaled_nonneg (u v w : EuclideanSpace ℝ (Fin 6)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)",
            "    (huv : inner ℝ u v ≤ 1 / 3) (huw : inner ℝ u w ≤ 1 / 3) (hvw : inner ℝ v w ≤ 1 / 3) :",
            "    0 ≤ evalPoly6R blockC3Scaled ![inner ℝ u v, inner ℝ u w, inner ℝ v w, 0, 0, 0] := by",
            "  rw [← evalPoly6R_eq_of_sparsePolyEq _ _ blockC3Scaled_eq]",
            "  simp only [evalPoly6R_addPoly, evalPoly6R_scalePoly]",
        ])
        for p_idx, _ in part_meta:
            lines.append(f"  have h{p_idx} := pq_p{p_idx}_nonneg u v w hu hv hw huv huw hvw")
        lines.extend([
            "  positivity",
            "",
            f"end ProofrunSdpV2.A6Cos13.Constraints.C3.{mod}",
            "end",
        ])
        D.write_lean_checked(c3_dir / f"{mod}.lean", lines)

    # 5. C3.lean combining C3ZonalAssemble + all 15 C3Sos_*
    scale_to_all = D.DELTA_ALL // D.DELTA_3
    e3_num = sum(abs(v) for v in sos3_sum_all.values()) * scale_to_all
    c3_res_sorted = sorted((k, v * scale_to_all) for k, v in sos3_sum_all.items() if v != 0)
    c3_lines: List[str] = [
        HEADER,
        "",
        "public import ProofrunSdpV2",
        "public import ProofrunSdpV2.A6Cos13.ZonalCfg",
        "public import ProofrunSdpV2.A6Cos13.ZonalBlocks",
        "public import ProofrunSdpV2.A6Cos13.Constraints.C3.C3ZonalAssemble",
    ]
    for sm in sos3_mods:
        c3_lines.append(f"public import ProofrunSdpV2.A6Cos13.Constraints.C3.{sm}")
    c3_lines.extend([
        "",
        "@[expose] public section",
        "",
        "namespace ProofrunSdpV2.A6Cos13.Constraints.C3",
        "open ProofrunSdpV2",
        "open ProofrunSdpV2.A6Cos13",
        "set_option maxRecDepth 30000",
        "set_option maxHeartbeats 200000000",
        "set_option maxRecDepth 200000",
        "",
    ])
    D.emit_chunked_list_def(
        c3_lines, "c3ResPoly", "MonKey6 × Int",
        [f"({k},{D.fmt_int_compact(v)})" for k, v in c3_res_sorted],
        chunk_size=128, per_line=12,
    )
    all_c3_polys = ["C3ZonalAssemble.zonalC3Total"] + [f"{sm}.blockC3Scaled" for sm in sos3_mods]
    c3_lines.extend([
        f"theorem c3ResPoly_eq : scalePoly {scale_to_all} (mergeAddSortedList [{','.join(all_c3_polys)}]) = c3ResPoly := by decide +kernel",
        "theorem c3Res_l1_le : poly6L1 c3ResPoly ≤ (e3_num : Int) := by decide +kernel",
        "",
        "private theorem evalPoly6R_mergeAddSorted (a b : SparseIntPoly) (x : Fin 6 → ℝ) :",
        "    evalPoly6R (mergeAddSorted a b) x = evalPoly6R a x + evalPoly6R b x := by",
        "  induction a generalizing b with",
        "  | nil => simp [mergeAddSorted, evalPoly6R]",
        "  | cons p1 t1 ih1 =>",
        "    rcases p1 with ⟨k1, c1⟩",
        "    induction b with",
        "    | nil => simp [mergeAddSorted, evalPoly6R]",
        "    | cons p2 t2 ih2 =>",
        "      rcases p2 with ⟨k2, c2⟩",
        "      unfold mergeAddSorted; split",
        "      · simp only [evalPoly6R, ih1 ((k2, c2) :: t2)]; ring",
        "      · next h12 => split",
        "        · simp only [evalPoly6R, ih2]; ring",
        "        · next h21 =>",
        "          have hkeq : k1 = k2 := Nat.le_antisymm (Nat.not_lt.mp h21) (Nat.not_lt.mp h12)",
        "          subst hkeq; dsimp only; split",
        "          · next hc0 =>",
        "            have h0 : (c1 : ℝ) + (c2 : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp hc0",
        "            rw [ih1 t2]; simp only [evalPoly6R]; linear_combination -h0 * evalMon6R x k1",
        "          · simp only [evalPoly6R, ih1 t2, Int.cast_add]; ring",
        "",
        "private theorem evalPoly6R_mergeAddSortedList (ps : List SparseIntPoly) (x : Fin 6 → ℝ) :",
        "    evalPoly6R (mergeAddSortedList ps) x = (ps.map fun p => evalPoly6R p x).sum := by",
        "  induction ps with",
        "  | nil => simp [mergeAddSortedList, evalPoly6R]",
        "  | cons h t ih => simp only [mergeAddSortedList, List.map_cons, List.sum_cons, evalPoly6R_mergeAddSorted, ih]",
        "",
        "noncomputable def sos3Val (x : Fin 6 → ℝ) : ℝ :=",
        f"  ({scale_to_all} : ℝ) * (" + " + ".join(f"evalPoly6R {sm}.blockC3Scaled x" for sm in sos3_mods) + ")",
        "",
        "theorem sos3Val_nonneg (u v w : EuclideanSpace ℝ (Fin 6)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)",
        "    (huv : inner ℝ u v ≤ 1 / 3) (huw : inner ℝ u w ≤ 1 / 3) (hvw : inner ℝ v w ≤ 1 / 3) :",
        "    0 ≤ sos3Val ![inner ℝ u v, inner ℝ u w, inner ℝ v w, 0, 0, 0] := by",
        "  unfold sos3Val",
    ])
    for i, sm in enumerate(sos3_mods):
        c3_lines.append(f"  have h{i} := {sm}.blockC3Scaled_nonneg u v w hu hv hw huv huw hvw")
    c3_lines.extend([
        "  positivity",
        "",
        "theorem c3_res_bound (u v w : EuclideanSpace ℝ (Fin 6)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)",
        "    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :",
        "    (DELTA_ALL : ℝ) * (allZonalBlocks.map fun p => zonalBlockFiber cfg6_cos13 p.1 p.2 {u, v, w}).sum +",
        "      sos3Val ![inner ℝ u v, inner ℝ u w, inner ℝ v w, 0, 0, 0] ≤ (e3_num : ℝ) := by",
        "  set x : Fin 6 → ℝ := ![inner ℝ u v, inner ℝ u w, inner ℝ v w, 0, 0, 0]",
        "  have hscale : (DELTA_ALL : ℝ) = (" + str(scale_to_all) + " : ℝ) * (DELTA_3 : ℝ) := by unfold DELTA_ALL DELTA_3; norm_num",
        "  have hz := C3ZonalAssemble.zonal_c3_eq u v w hu hv hw huv huw hvw",
        "  have hval : (DELTA_ALL : ℝ) * (allZonalBlocks.map fun p => zonalBlockFiber cfg6_cos13 p.1 p.2 {u, v, w}).sum + sos3Val x =",
        "      evalPoly6R c3ResPoly x := by",
        "    rw [← c3ResPoly_eq, evalPoly6R_scalePoly, evalPoly6R_mergeAddSortedList, hscale, mul_assoc, hz]",
        "    unfold sos3Val; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ring",
        "  rw [hval]",
        "  have hvec : ∀ r : Fin 6, |x r| ≤ 1 := by",
        "    intro r; fin_cases r",
        "    · exact inner_abs_le_one hu hv",
        "    · exact inner_abs_le_one hu hw",
        "    · exact inner_abs_le_one hv hw",
        "    all_goals simp [x]",
        "  have hl1 := evalPoly6R_abs_le_l1 c3ResPoly x hvec",
        "  have hbd : (poly6L1 c3ResPoly : ℝ) ≤ (e3_num : ℝ) := by exact_mod_cast c3Res_l1_le",
        "  exact le_trans (le_abs_self _) (le_trans hl1 hbd)",
        "",
        "end ProofrunSdpV2.A6Cos13.Constraints.C3",
        "end",
    ])
    D.write_lean_checked(out_dir / "Constraints" / "C3.lean", c3_lines)
    return e3_num, {
        "c3a_mods": len(c3a_mods),
        "sos3_mods": len(sos3_mods),
        "s3a_count": len(s3a_tbl),
        "s3b_count": len(s3b_tbl),
        "e3_num": e3_num,
    }
