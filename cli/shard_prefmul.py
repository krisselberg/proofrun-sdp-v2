import re
import sys
from pathlib import Path


def fmt_int(v: int) -> str:
    return f"({v})" if v < 0 else str(v)


def emit_poly_chunks(prefix: str, pairs: list[tuple[int, int]], chunk_size: int = 256, per_line: int = 12) -> list[str]:
    if len(pairs) <= chunk_size:
        lines = [f"def {prefix} : List (MonKey6 × Int) := ["]
        for i in range(0, len(pairs), per_line):
            seg = ",".join(f"({k},{fmt_int(v)})" for k, v in pairs[i:i + per_line])
            comma = "," if i + per_line < len(pairs) else ""
            lines.append(f" {seg}{comma}")
        lines.append("]")
        return lines
    lines = []
    cnames = []
    for ci, start in enumerate(range(0, len(pairs), chunk_size)):
        cn = f"{prefix}_c{ci}"
        cnames.append(cn)
        sub = pairs[start:start + chunk_size]
        lines.append(f"private def {cn} : List (MonKey6 × Int) := [")
        for i in range(0, len(sub), per_line):
            seg = ",".join(f"({k},{fmt_int(v)})" for k, v in sub[i:i + per_line])
            comma = "," if i + per_line < len(sub) else ""
            lines.append(f" {seg}{comma}")
        lines.append("]")
    lines.append(f"def {prefix} : List (MonKey6 × Int) := [" + ",".join(cnames) + "].flatten")
    return lines


def main():
    repo = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent
    root = repo / "ProofrunSdpV2" / "A6Cos13"
    c4 = root / "Constraints" / "C4"

    # 1. Clean unused evalPoly6R_addPoly warning in single-part C3Sos_*.lean
    n_c3_clean = 0
    for p in sorted((root / "Constraints" / "C3").glob("C3Sos_*.lean")):
        s = p.read_text()
        if "theorem blockC3Scaled_eq" in s and "theorem blockC3Scaled_nonneg" in s:
            mid = s.split("theorem blockC3Scaled_eq")[1].split("theorem blockC3Scaled_nonneg")[0]
            if "addPoly" not in mid:
                s2 = s.replace("simp only [evalPoly6R_addPoly, evalPoly6R_scalePoly]", "simp only [evalPoly6R_scalePoly]")
                if s2 != s:
                    p.write_text(s2)
                    n_c3_clean += 1
    print(f"Cleaned unused evalPoly6R_addPoly in {n_c3_clean} single-part C3Sos files.")

    # 2. Load the 43 CanonReps20_s{i}.reps key lists
    canon_chunks = []
    for i in range(43):
        t = (root / f"CanonReps20_s{i}.lean").read_text()
        m = re.search(r"def chunk : List \(MonKey6\) := \[(.*?)\]", t, re.S)
        assert m, f"Missing chunk in CanonReps20_s{i}.lean"
        ks = [int(x.strip()) for x in m.group(1).split(",") if x.strip()]
        canon_chunks.append(ks)
    print(f"Loaded {len(canon_chunks)} CanonReps20 chunks, total {sum(len(c) for c in canon_chunks)} reps.")

    def shard_one(bn: str, k_shards: int):
        orig_path = c4 / f"PrefMul_{bn}.lean"
        s = orig_path.read_text()
        if f"PrefMul_{bn}_base" in s:
            return

        imports = re.findall(r"^public import .+$", s, re.M)
        m_start = re.search(r"^private def allChks_", s, re.M)
        m_blk_start = re.search(r"^def blockC4Scaled", s, re.M)
        assert m_start and m_blk_start, f"Could not find allChks/blockC4Scaled in {bn}"
        q_section = s[m_start.start():m_blk_start.start()].rstrip()
        q_section_pub = re.sub(r"^private def (allChks_p\d+|qExpected )", r"def \1", q_section, flags=re.M)

        m_ch_start = re.search(r"^private def convHints_c0", s, re.M)
        assert m_ch_start, f"Could not find convHints_c0 in {bn}"
        blk_section = s[m_blk_start.start():m_ch_start.start()]
        pairs = [(int(a), int(b)) for a, b in re.findall(r"\((\d+),\s*\(?(-?\d+)\)?\)", blk_section)]
        assert len(pairs) > 0, f"No pairs parsed in {bn}"

        m_ch_end = re.search(r"^private def convHints :", s, re.M)
        assert m_ch_end, f"Could not find convHints def in {bn}"
        ch_section = s[m_ch_start.start():m_ch_end.start()]
        hint_blocks = {}
        matches = list(re.finditer(r"^private def convHints_c(\d+) : List \(List Nat\) := \[", ch_section, re.M))
        assert len(matches) == 43, f"Expected 43 convHints chunks in {bn}, got {len(matches)}"
        for idx, m in enumerate(matches):
            cid = int(m.group(1))
            end_pos = matches[idx + 1].start() if idx + 1 < len(matches) else len(ch_section)
            hint_blocks[cid] = ch_section[m.start():end_pos].rstrip()

        m_qcov = re.search(r"^private theorem qCov_ok : .+$", s, re.M)
        m_pref = re.search(
            r"^private theorem prefConv_ok : checkS4PrefConvOverReps S4Equiv_(\S+)\.pre \(buildPolyBTree qExpected\) qExpected\.length (\d+) canonReps20 blockC4Scaled convHints = true := by decide(?: \+kernel)?$",
            s,
            re.M,
        )
        m_bcoeff = re.search(r"^theorem block_coeff_eq :.*?(?=\nend ProofrunSdpV2)", s, re.M | re.S)
        assert m_qcov and m_pref and m_bcoeff, f"Missing theorems in {bn}"
        max_deg_q = int(m_pref.group(2))
        qcov_line = m_qcov.group(0).replace("private theorem qCov_ok", "theorem qCov_ok")
        bcoeff_body = m_bcoeff.group(0)
        bcoeff_body = re.sub(r"\ballChks_p(\d+)\b", rf"PrefMul_{bn}_base.allChks_p\1", bcoeff_body)
        bcoeff_body = re.sub(r"\bqExpected\b", f"PrefMul_{bn}_base.qExpected", bcoeff_body)
        bcoeff_body = re.sub(r"\bqCov_ok\b", f"PrefMul_{bn}_base.qCov_ok", bcoeff_body)
        bcoeff_body = re.sub(r"\bqExpected_sort\b", f"PrefMul_{bn}_base.qExpected_sort", bcoeff_body)
        bcoeff_body = re.sub(r"\bqExpected_len\b", f"PrefMul_{bn}_base.qExpected_len", bcoeff_body)
        bcoeff_body = re.sub(r"\bqExpected_canon\b", f"PrefMul_{bn}_base.qExpected_canon", bcoeff_body)

        groups = []
        base_sz = 43 // k_shards
        rem = 43 % k_shards
        cur = 0
        for j in range(k_shards):
            sz = base_sz + (1 if j < rem else 0)
            groups.append(list(range(cur, cur + sz)))
            cur += sz
        assert cur == 43

        shard_outs = []
        for g in groups:
            g_set = {k for cid in g for k in canon_chunks[cid]}
            out_g = [(k, v) for k, v in pairs if k in g_set]
            shard_outs.append(out_g)
        assert [x for o in shard_outs for x in o] == pairs, f"Output partition mismatch in {bn}"

        base_lines = [
            "module",
            "/-",
            "  SPDX-License-Identifier: Apache-2.0",
            "  Copyright (c) 2026 ProofRun Contributors",
            "  Parallel-sharded base data for PrefMul.",
            "-/",
            "",
            *imports,
            "",
            "@[expose] public section",
            "",
            f"namespace ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_{bn}_base",
            "open ProofrunSdpV2",
            "open ProofrunSdpV2.A6Cos13",
            "set_option maxRecDepth 200000",
            "set_option maxHeartbeats 200000000",
            "",
            q_section_pub,
            "def qTree : BTree (MonKey6 × Int) := buildPolyBTree qExpected",
            "",
            qcov_line,
            "theorem qExpected_sort : isSortedNoDup qExpected = true := by decide +kernel",
            "theorem qExpected_len : qExpected.length < 65536 := by decide +kernel",
            "theorem qExpected_canon : qExpected.all (fun t => isValidMonKey6 t.1 && decide (t.1 = s4CanonRep t.1)) = true := by decide +kernel",
            "",
            f"end ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_{bn}_base",
            "end",
        ]
        (c4 / f"PrefMul_{bn}_base.lean").write_text("\n".join(base_lines) + "\n")

        has_qtree = (c4 / f"PrefMul_{bn}_qtree.lean").exists()
        for j, g in enumerate(groups):
            s_imports = [
                "public import ProofrunSdpV2",
                *[f"public import ProofrunSdpV2.A6Cos13.CanonReps20_s{cid}" for cid in g],
                f"public import ProofrunSdpV2.A6Cos13.Constraints.C4.S4Equiv_{bn}",
                f"public import ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_{bn}_base",
            ]
            if has_qtree:
                s_imports.append(f"public import ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_{bn}_qtree")
            reps_expr = "[" + ",".join(f"CanonReps20_s{cid}.chunk" for cid in g) + "].flatten"
            hints_expr = "[" + ",".join(f"convHints_c{cid}" for cid in g) + "].flatten"
            if has_qtree:
                conv_lines = [
                    f"private theorem conv_ok_lit : checkS4PrefConvOverReps S4Equiv_{bn}.pre PrefMul_{bn}_qtree.qTreeLit PrefMul_{bn}_base.qExpected.length {max_deg_q} reps out hints = true := by decide +kernel",
                    f"theorem conv_ok : checkS4PrefConvOverReps S4Equiv_{bn}.pre PrefMul_{bn}_base.qTree PrefMul_{bn}_base.qExpected.length {max_deg_q} reps out hints = true := by",
                    f"  rw [← PrefMul_{bn}_qtree.qTreeLit_eq]; exact conv_ok_lit",
                ]
            else:
                conv_lines = [
                    f"theorem conv_ok : checkS4PrefConvOverReps S4Equiv_{bn}.pre PrefMul_{bn}_base.qTree PrefMul_{bn}_base.qExpected.length {max_deg_q} reps out hints = true := by decide +kernel",
                ]
            s_lines = [
                "module",
                "/-",
                "  SPDX-License-Identifier: Apache-2.0",
                "  Copyright (c) 2026 ProofRun Contributors",
                f"  Parallel PrefMul shard {j}/{k_shards} for {bn}.",
                "-/",
                "",
                *s_imports,
                "",
                "@[expose] public section",
                "",
                f"namespace ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_{bn}_s{j}",
                "open ProofrunSdpV2",
                "open ProofrunSdpV2.A6Cos13",
                "set_option maxRecDepth 1000000",
                "set_option maxHeartbeats 0",
                "",
                f"def reps : List MonKey6 := {reps_expr}",
                *emit_poly_chunks("out", shard_outs[j]),
                *[hint_blocks[cid] for cid in g],
                f"def hints : List (List Nat) := {hints_expr}",
                "",
                *conv_lines,
                "",
                f"end ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_{bn}_s{j}",
                "end",
            ]
            (c4 / f"PrefMul_{bn}_s{j}.lean").write_text("\n".join(s_lines) + "\n")

        u_imports = [
            *imports,
            f"public import ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_{bn}_base",
            *[f"public import ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_{bn}_s{j}" for j in range(k_shards)],
        ]
        out_list_expr = "[" + ",".join(f"PrefMul_{bn}_s{j}.out" for j in range(k_shards)) + "].flatten"
        hints_list_expr = "[" + ",".join(f"PrefMul_{bn}_s{j}.hints" for j in range(k_shards)) + "].flatten"

        def rassoc(field: str, start: int) -> str:
            if start == k_shards - 1:
                return f"PrefMul_{bn}_s{start}.{field}"
            return f"(PrefMul_{bn}_s{start}.{field} ++ {rassoc(field, start + 1)})"

        chain_lines = [f"  have h_{k_shards - 1} := PrefMul_{bn}_s{k_shards - 1}.conv_ok"]
        for j in range(k_shards - 2, -1, -1):
            bound = canon_chunks[groups[j + 1][0]][0]
            to_expr = rassoc("out", j + 1)
            chain_lines.append(f"  have hsep_{j} : ∀ k ∈ PrefMul_{bn}_s{j}.reps, ∀ t ∈ {to_expr}, t.1 ≠ k := by")
            chain_lines.append(f"    have hlt : PrefMul_{bn}_s{j}.reps.all (fun k => decide (k < {bound})) = true := by decide +kernel")
            chain_lines.append(f"    have hge : ({to_expr}).all (fun t => decide ({bound} ≤ t.1)) = true := by decide +kernel")
            chain_lines.append("    intro k hk t ht")
            chain_lines.append(f"    have hk' : k < {bound} := of_decide_eq_true (List.all_eq_true.mp hlt k hk)")
            chain_lines.append(f"    have ht' : {bound} ≤ t.1 := of_decide_eq_true (List.all_eq_true.mp hge t ht)")
            chain_lines.append("    omega")
            chain_lines.append(
                f"  have h_{j} := checkS4PrefConvOverReps_append S4Equiv_{bn}.pre PrefMul_{bn}_base.qTree "
                f"PrefMul_{bn}_base.qExpected.length {max_deg_q} "
                f"PrefMul_{bn}_s{j}.reps _ PrefMul_{bn}_s{j}.out _ PrefMul_{bn}_s{j}.hints _ "
                f"PrefMul_{bn}_s{j}.conv_ok h_{j + 1} hsep_{j}"
            )

        s_reps_defs = ",".join(f"PrefMul_{bn}_s{j}.reps" for j in range(k_shards))
        u_lines = [
            "module",
            "/-",
            "  SPDX-License-Identifier: Apache-2.0",
            "  Copyright (c) 2026 ProofRun Contributors",
            f"  Parallel-sharded PrefMul umbrella for {bn} ({k_shards} shards).",
            "-/",
            "",
            *u_imports,
            "",
            "@[expose] public section",
            "",
            f"namespace ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_{bn}",
            "open ProofrunSdpV2",
            "open ProofrunSdpV2.A6Cos13",
            "set_option maxRecDepth 200000",
            "set_option maxHeartbeats 200000000",
            "",
            f"def blockC4Scaled : List (MonKey6 × Int) := {out_list_expr}",
            f"private def convHints : List (List Nat) := {hints_list_expr}",
            "",
            "private theorem out_sort : isSortedNoDup blockC4Scaled = true := by decide +kernel",
            f"private theorem prefConv_ok : checkS4PrefConvOverReps S4Equiv_{bn}.pre (buildPolyBTree PrefMul_{bn}_base.qExpected) PrefMul_{bn}_base.qExpected.length {max_deg_q} canonReps20 blockC4Scaled convHints = true := by",
            *chain_lines,
            f"  have hreps : {rassoc('reps', 0)} = canonReps20 := by",
            f"    simp only [canonReps20, canonReps20Chunks, {s_reps_defs}, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]",
            f"  have hout : {rassoc('out', 0)} = blockC4Scaled := by",
            "    simp only [blockC4Scaled, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]",
            f"  have hhints : {rassoc('hints', 0)} = convHints := by",
            "    simp only [convHints, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]",
            "  rw [hreps, hout, hhints] at h_0",
            "  exact h_0",
            "",
            bcoeff_body,
            "",
            f"end ProofrunSdpV2.A6Cos13.Constraints.C4.PrefMul_{bn}",
            "end",
        ]
        orig_path.write_text("\n".join(u_lines) + "\n")

    n_sharded = 0
    for p in sorted(c4.glob("PrefMul_*.lean")):
        if p.stem.endswith("_base") or re.search(r"_s\d+$", p.stem):
            continue
        bn = p.stem[len("PrefMul_"):]
        s4t = (c4 / f"S4Equiv_{bn}.lean").read_text()
        m = re.search(r"def pre : SparseIntPoly := \[(.*?)\]", s4t, re.S)
        npre = m.group(1).count("(") if m else 0
        if npre >= 400:
            shard_one(bn, 15)
            n_sharded += 1
        elif npre >= 30:
            shard_one(bn, 8)
            n_sharded += 1
    print(f"Successfully parallel-sharded {n_sharded} heavy PrefMul blocks!")


if __name__ == "__main__":
    main()
