#!/usr/bin/env python3
"""
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 ProofRun Contributors

a6_v2_compiler.py — End-to-end compact (`< 500 MiB`, `<= 10,000` lines/file,
leading `module` headers, pure kernel reduction, zero `True` stubs,
zero mirror tables) Lean 4 + Mathlib compiler for `A(6, arccos 1/3) <= 33`.
"""

from __future__ import annotations

import argparse
import json
import math
import os
import time
from pathlib import Path
from typing import Dict, List

import a6_v2_data as D
import a6_v2_emit_c3 as EC3
import a6_v2_emit_c4_proof as EC4
import a6_v2_emit_w_c1_c3 as EW


def emit_a6_cos13(
    repo_root: Path,
    y_bin: Path,
    names_jls: Path,
    zonal_tgz: Path,
    proof_tgz: Path,
    work_dir: Path,
    max_workers: int = 8,
    smoke: bool = False,
) -> Dict[str, object]:
    t0 = time.time()
    cli_dir = Path(__file__).resolve().parent
    c_src = cli_dir / "td_to_pfac.c"
    pfac_dir = work_dir / "pfac"
    names = D.ensure_pfacs(y_bin, names_jls, pfac_dir, c_src, frac_bits=64)
    zstore, poly_dir = D.ensure_extracted_inputs(zonal_tgz, proof_tgz, work_dir)
    table = D.load_zonal_table(zstore)
    znames = sorted(nm for nm in names if nm.startswith("zonal_"))
    out_dir = repo_root / "ProofrunSdpV2" / "A6Cos13"
    out_dir.mkdir(parents=True, exist_ok=True)

    rep_map, canon_by_g4, canon_keys = D.build_s4_orbits()
    assert len(canon_keys) == 10791, f"Expected 10791 canonical reps, got {len(canon_keys)}"

    if smoke:
        # Local $0 smoke test: emit ZonalCfg, CanonReps20, ALL 60 zonal + sos1 + sos2 + 1 sos3 + 1 small sos4 + 1 big sos4 (dim=292)
        smoke_names = sorted(set(znames + ["sos1", "sos2_1", "sos2_2", "sos3_5_3", "sos4_12_5", "sos4_1_1"]))
        # First emit ZonalCfg with known exact e1..e4 placeholders (will be re-emitted exact in full mode)
        EW.emit_zonal_cfg(
            zstore, out_dir,
            e1_num=54269393792063727444951765991403711116800000,
            e2_num=247774315989471756058805559498720699057107942400,
            e3_num=39125518871805775663762612490368603373750802416640,
            e4_num=261033980992900207614017029430691918517049434450848,
        )
        EW.emit_canon_reps_20(canon_keys, out_dir)
        w_info = EW.emit_all_witnesses(pfac_dir, out_dir, smoke_names, max_workers=max_workers)
        EW.emit_zonal_blocks_registry(znames, out_dir)
        e1 = EW.emit_c1(table, pfac_dir, znames, out_dir)
        e2, _ = EW.emit_c2_sharded(table, pfac_dir, poly_dir, znames, out_dir)
        z22 = EW.emit_all_zonal22(table, pfac_dir, znames, out_dir, max_workers=max_workers)
        # Emit 1 small SOS4 + 1 big SOS4 (CheckM + BandVec5!)
        _, c4_smoke = EC4.emit_c4_and_proof(
            z22, pfac_dir, poly_dir, znames, out_dir, rep_map, canon_by_g4, canon_keys,
            e1, e2, 0, max_workers=min(2, max_workers), sos4_subset=["sos4_12_5", "sos4_1_1"],
        )
        # Emit 1 C3ZonalA + C3ZonalSBase + C3ZonalAssemble + 1 C3Sos? Actually emit_c3_full only needs 15 sos3 (~10s)!
        return {
            "mode": "smoke",
            "elapsed_s": round(time.time() - t0, 2),
            "witnesses_emitted": len(w_info),
            "e1_num": e1,
            "e2_num": e2,
            "c4_smoke": c4_smoke,
        }

    # FULL EMISSION OF ALL 138 BLOCKS + C1..C4 + PROOF!
    print(f"[A6-v2] 1/6 Emitting CanonReps20 + all 138 Witness modules (workers={max_workers})...", flush=True)
    EW.emit_canon_reps_20(canon_keys, out_dir)
    w_info = EW.emit_all_witnesses(pfac_dir, out_dir, names, max_workers=max_workers)
    EW.emit_zonal_blocks_registry(znames, out_dir)

    print("[A6-v2] 2/6 Emitting C1 & C2 (10 zonal shards + C2.lean)...", flush=True)
    e1 = EW.emit_c1(table, pfac_dir, znames, out_dir)
    e2, c2_shards = EW.emit_c2_sharded(table, pfac_dir, poly_dir, znames, out_dir)

    print("[A6-v2] 3/6 Emitting 60 shared Zonal22 modules (for BOTH C3 Type-B & C4)...", flush=True)
    z22 = EW.emit_all_zonal22(table, pfac_dir, znames, out_dir, max_workers=max_workers)

    print("[A6-v2] 4/6 Emitting C3 (15 C3ZonalA + SBase + ZonalAssemble + 15 C3Sos + C3.lean)...", flush=True)
    e3, c3_stats = EC3.emit_c3_full(table, z22, pfac_dir, poly_dir, znames, out_dir)

    print(f"[A6-v2] 5/6 Emitting C4 (60 S4Equiv + Sos4 shards + 60 PrefMul + ZonalC4 + AssembleC4) + Proof.lean...", flush=True)
    e4, c4_stats = EC4.emit_c4_and_proof(
        z22, pfac_dir, poly_dir, znames, out_dir, rep_map, canon_by_g4, canon_keys,
        e1, e2, e3, max_workers=max_workers,
    )

    print("[A6-v2] 6/6 Emitting ZonalCfg.lean with exact verified e1..e4 + verifying closing inequality...", flush=True)
    zcfg_stats = EW.emit_zonal_cfg(zstore, out_dir, e1, e2, e3, e4)

    _, _, _, r00 = D.load_pfac(pfac_dir / "zonal_0_0.pfac")
    b_num_a6 = (r00[0][0] * r00[0][0]) * D.DELTA_ALL
    lhs = (
        b_num_a6
        + math.comb(34, 1) * e1
        + math.comb(34, 2) * e2
        + math.comb(34, 3) * e3
        + math.comb(34, 4) * e4
    )
    rhs = 34 * D.D_ALL
    assert lhs < rhs, f"Closing inequality failed: {lhs} >= {rhs}"

    # Update Challenge.lean and Solution.lean
    _update_root_files(repo_root)

    # Measure total unpacked repo size & max physical line count
    lean_files = [p for p in repo_root.rglob("*.lean") if ".lake" not in p.parts]
    total_bytes = sum(p.stat().st_size for p in lean_files)
    max_lines = 0
    max_file = ""
    missing_mod = 0
    for p in lean_files:
        ls = p.read_text().splitlines()
        if not ls or ls[0] != "module":
            missing_mod += 1
        if len(ls) > max_lines:
            max_lines = len(ls)
            max_file = str(p.relative_to(repo_root))

    summary: Dict[str, object] = {
        "mode": "full",
        "elapsed_s": round(time.time() - t0, 2),
        "lean_file_count": len(lean_files),
        "lean_total_mib": round(total_bytes / (1024 * 1024), 2),
        "max_lines_file": max_file,
        "max_lines": max_lines,
        "missing_module_header": missing_mod,
        "B_num_over_D": b_num_a6 / D.D_ALL,
        "total_over_D": lhs / D.D_ALL,
        "margin": (rhs - lhs) / D.D_ALL,
        "e1_num": e1,
        "e2_num": e2,
        "e3_num": e3,
        "e4_num": e4,
        "zcfg": zcfg_stats,
        "c2_shards": len(c2_shards),
        "c3": c3_stats,
        "c4": c4_stats,
    }
    return summary


def _update_root_files(repo_root: Path) -> None:
    chal_lines = [
        "module",
        "/-",
        "  SPDX-License-Identifier: Apache-2.0",
        "  Copyright (c) 2026 ProofRun Contributors",
        "",
        "  Challenge",
        "  =========",
        "  Human-readable formal problem statements over `EuclideanSpace ℝ (Fin n)` + Mathlib `v4.36.0`,",
        "  matching the Tomar (`tejasvi/kissing-numbers-lasserre`) & Houlberg",
        "  (`joangorting/zonal-psd-kissing-numbers`) `IsSphericalCode` and `ZonalPSD` interfaces.",
        "  Note: `A6Cos13Statement` is conditional on `ZonalPSD 6 cfg6_cos13` and imports project",
        "  configuration data (`A6Cos13.ZonalCfg`), so this is a conditional GitHub release rather",
        "  than a standalone Palomar Registry intake statement.",
        "-/",
        "",
        "public import ProofrunSdpV2.A3Cos90.Witness",
        "public import ProofrunSdpV2.A6Cos13.ZonalCfg",
        "",
        "@[expose] public section",
        "",
        "namespace Challenge",
        "",
        "open ProofrunSdpV2",
        "open ProofrunSdpV2.A3Cos90",
        "open ProofrunSdpV2.A6Cos13",
        "",
        "/-- **Target Statement 1 (Dim-6 Spherical-Code Bound `A(6, arccos 1/3) ≤ 33`):**",
        "    Conditional ONLY on Tomar/Houlberg's `ZonalPSD 6 cfg6_cos13`, every finite spherical",
        "    code `C ⊂ S^5 ⊂ ℝ^6` with pairwise inner products `≤ 1/3` satisfies `C.card ≤ 33`. -/",
        "def A6Cos13Statement : Prop :=",
        "  ZonalPSD 6 cfg6_cos13 →",
        "    ∀ C : Finset (EuclideanSpace ℝ (Fin 6)), IsSphericalCode 6 (1 / 3 : ℝ) C → C.card ≤ 33",
        "",
        "/-- **Target Statement 2 (Dim-3 Sharp Octahedron Bound, Conditional on `ZonalPSD 3 cfg3_0`):** -/",
        "def A3Cos90ConditionalStatement : Prop :=",
        "  ZonalPSD 3 cfg3_0 →",
        "    ∀ C : Finset (EuclideanSpace ℝ (Fin 3)), IsSphericalCode 3 0 C → C.card ≤ 6",
        "",
        "/-- **Target Statement 3 (Dim-3 Sharp Octahedron Bound, Unconditional):** -/",
        "def A3Cos90UnconditionalStatement : Prop :=",
        "  ∀ C : Finset (EuclideanSpace ℝ (Fin 3)), IsSphericalCode 3 0 C → C.card ≤ 6",
        "",
        "/-- **Target Statement 4 (Dim-3 Tightness Witness — 6-Point Octahedron):** -/",
        "def A3OctahedronSharpness : Prop :=",
        "  ∃ C : Finset (EuclideanSpace ℝ (Fin 3)), IsSphericalCode 3 0 C ∧ C.card = 6",
        "",
        "/-- **Target Statement 5 (Dim-6 Non-Vacuity Witness — 12-Point Cross-Polytope):** -/",
        "def A6CrossPolytopeWitness : Prop :=",
        "  ∃ C : Finset (EuclideanSpace ℝ (Fin 6)), IsSphericalCode 6 (1 / 3) C ∧ C.card = 12",
        "",
        "end Challenge",
        "end",
    ]
    D.write_lean_checked(repo_root / "Challenge.lean", chal_lines)

    sol_lines = [
        "module",
        "/-",
        "  SPDX-License-Identifier: Apache-2.0",
        "  Copyright (c) 2026 ProofRun Contributors",
        "",
        "  Solution",
        "  ========",
        "  Complete pure-kernel proofs of the statements in `Challenge` over standard",
        "  Lean 4 foundations (`[propext, Classical.choice, Quot.sound]`) only.",
        "-/",
        "",
        "public import Challenge",
        "public import ProofrunSdpV2.A3Cos90.Proof",
        "public import ProofrunSdpV2.A6Cos13.Proof",
        "",
        "@[expose] public section",
        "",
        "namespace Solution",
        "",
        "open ProofrunSdpV2",
        "open ProofrunSdpV2.A3Cos90",
        "open ProofrunSdpV2.A6Cos13",
        "",
        "theorem a6_cos13_le_33 (h_zonal : ZonalPSD 6 cfg6_cos13) :",
        "    ∀ C : Finset (EuclideanSpace ℝ (Fin 6)), IsSphericalCode 6 (1 / 3 : ℝ) C → C.card ≤ 33 :=",
        "  ProofrunSdpV2.A6Cos13.a6_cos13_le_33 h_zonal",
        "",
        "theorem a6_cos13_le_33_statement : Challenge.A6Cos13Statement :=",
        "  a6_cos13_le_33",
        "",
        "theorem a3_cos90_le_6 : Challenge.A3Cos90ConditionalStatement :=",
        "  ProofrunSdpV2.A3Cos90.a3_cos90_le_6",
        "",
        "theorem a3_cos90_le_6_unconditional : Challenge.A3Cos90UnconditionalStatement :=",
        "  ProofrunSdpV2.A3Cos90.a3_cos90_le_6_unconditional",
        "",
        "theorem a3_octahedron_sharp : Challenge.A3OctahedronSharpness :=",
        "  ⟨octahedron3, octahedron3_isSphericalCode, octahedron3_card⟩",
        "",
        "theorem a6_cross_polytope_witness : Challenge.A6CrossPolytopeWitness :=",
        "  ⟨crossPolytope6, crossPolytope6_isSphericalCode, crossPolytope6_card⟩",
        "",
        "theorem not_a3_le_5 : ¬ (∀ C : Finset (EuclideanSpace ℝ (Fin 3)), IsSphericalCode 3 0 C → C.card ≤ 5) :=",
        "  not_a3_cos90_le_5",
        "",
        "theorem not_a6_le_11 : ¬ (∀ C : Finset (EuclideanSpace ℝ (Fin 6)), IsSphericalCode 6 (1 / 3) C → C.card ≤ 11) :=",
        "  not_a6_cos13_le_11",
        "",
        "end Solution",
        "",
        "#print axioms Solution.a6_cos13_le_33",
        "#print axioms Solution.a3_cos90_le_6",
        "#print axioms Solution.a3_cos90_le_6_unconditional",
        "#print axioms Solution.a3_octahedron_sharp",
        "#print axioms Solution.a6_cross_polytope_witness",
        "end",
    ]
    D.write_lean_checked(repo_root / "Solution.lean", sol_lines)


def main() -> None:
    parser = argparse.ArgumentParser(description="ProofRun-SDP v2 A(6, arccos 1/3) <= 33 compiler")
    parser.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument("--y-bin", type=Path, required=True)
    parser.add_argument("--names-jls", type=Path, required=True)
    parser.add_argument("--zonal-tgz", type=Path, required=True)
    parser.add_argument("--proof-tgz", type=Path, required=True)
    parser.add_argument("--work-dir", type=Path, default=Path("/tmp/a6_v2_work"))
    parser.add_argument("--workers", type=int, default=min(16, os.cpu_count() or 4))
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()

    res = emit_a6_cos13(
        repo_root=args.repo_root,
        y_bin=args.y_bin,
        names_jls=args.names_jls,
        zonal_tgz=args.zonal_tgz,
        proof_tgz=args.proof_tgz,
        work_dir=args.work_dir,
        max_workers=args.workers,
        smoke=args.smoke,
    )
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
