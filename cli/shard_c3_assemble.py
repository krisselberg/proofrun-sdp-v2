import re
import sys
from collections import defaultdict
from pathlib import Path


def fmt_int(v: int) -> str:
    return f"({v})" if v < 0 else str(v)


def emit_poly_chunks(prefix: str, pairs: list[tuple[int, int]], chunk_size: int = 256, per_line: int = 12) -> list[str]:
    if len(pairs) <= chunk_size:
        lines = [f"def {prefix} : SparseIntPoly := ["]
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
        lines.append(f"def {cn} : SparseIntPoly := [")
        for i in range(0, len(sub), per_line):
            seg = ",".join(f"({k},{fmt_int(v)})" for k, v in sub[i:i + per_line])
            comma = "," if i + per_line < len(sub) else ""
            lines.append(f" {seg}{comma}")
        lines.append("]")
    lines.append(f"def {prefix} : SparseIntPoly := [" + ",".join(cnames) + "].flatten")
    return lines


def load_sbase3b(c3_dir: Path) -> dict[tuple[int, int, int, int], list[tuple[int, int]]]:
    sbase = {}
    for f in sorted(c3_dir.glob("C3ZonalSBase_d*.lean")):
        s = f.read_text()
        # Handle BOTH chunked (`def sBase3B_c*_e*_c*`) and inline formats!
        poly_defs = {}
        for m in re.finditer(r"^def (sBase3B_\w+_e\d+_c\d+) : SparseIntPoly := \[(.*?)\]$", s, re.M):
            terms = [(int(a), int(b)) for a, b in re.findall(r"\((\d+),\(?(-?\d+)\)?\)", m.group(2))]
            poly_defs[m.group(1)] = terms
        for m in re.finditer(r"^def (sBase3B_\w+_e\d+) : SparseIntPoly := \[(.*?)\]\.flatten$", s, re.M):
            names = [x.strip() for x in m.group(2).split(",") if x.strip()]
            terms = []
            for nm in names:
                terms.extend(poly_defs[nm])
            poly_defs[m.group(1)] = terms
        # Parse main list entries: either `((e0,e1,e2,e3),[(k,v),...])` or `((e0,e1,e2,e3),name)`
        m_main = re.search(r"def sBase3B_c\d+ : List \(Ev4 × SparseIntPoly\) := \[\n(.*?)\n\]", s, re.S)
        assert m_main, f"Missing sBase3B_c* in {f.name}"
        body = m_main.group(1)
        for line in body.splitlines():
            line = line.strip().rstrip(",")
            if not line:
                continue
            m_ref = re.match(r"^\(\((\d+),(\d+),(\d+),(\d+)\),(sBase3B_\w+_e\d+)\)$", line)
            if m_ref:
                ev = (int(m_ref.group(1)), int(m_ref.group(2)), int(m_ref.group(3)), int(m_ref.group(4)))
                sbase[ev] = poly_defs[m_ref.group(5)]
                continue
            m_inl = re.match(r"^\(\((\d+),(\d+),(\d+),(\d+)\),\[(.*)\]\)$", line)
            if m_inl:
                ev = (int(m_inl.group(1)), int(m_inl.group(2)), int(m_inl.group(3)), int(m_inl.group(4)))
                terms = [(int(a), int(b)) for a, b in re.findall(r"\((\d+),\(?(-?\d+)\)?\)", m_inl.group(5))]
                sbase[ev] = terms
                continue
            raise AssertionError(f"Unparsed line in {f.name}: {line[:80]}")
    return sbase


def parse_btotal(s: str) -> list[tuple[tuple[int, int, int, int], list[tuple[int, int, int]]]]:
    m_start = re.search(r"^def bTotal_c0 :", s, re.M)
    m_end = re.search(r"^def bTotal :", s, re.M)
    assert m_start and m_end
    sec = s[m_start.start():m_end.start()]
    entries = []
    for m in re.finditer(r"\(\((\d+),(\d+),(\d+),(\d+)\),\[(.*?)\]\)", sec):
        ev = (int(m.group(1)), int(m.group(2)), int(m.group(3)), int(m.group(4)))
        tgt = [(int(a), int(b), int(c)) for a, b, c in re.findall(r"\((\d+),(\d+),\(?(-?\d+)\)?\)", m.group(5))]
        entries.append((ev, tgt))
    return entries


def contract_chunk(chunk, sbase) -> list[tuple[int, int]]:
    acc = defaultdict(int)
    for ev, tgt in chunk:
        sp = sbase[ev]
        for e0, e1, c1 in tgt:
            mk1 = e0 + (e1 << 8)
            for mk2, c2 in sp:
                acc[mk1 + mk2] += c1 * c2
    return sorted((k, v) for k, v in acc.items() if v != 0)


def fmt_btotal_entry(ev, tgt) -> str:
    ev_s = f"({ev[0]},{ev[1]},{ev[2]},{ev[3]})"
    t_s = ",".join(f"({a},{b},{fmt_int(c)})" for a, b, c in tgt)
    return f" ({ev_s},[{t_s}])"


def tree_add(exprs: list[str]) -> str:
    if len(exprs) == 1:
        return exprs[0]
    mid = len(exprs) // 2
    return f"(addPoly {tree_add(exprs[:mid])} {tree_add(exprs[mid:])})"


def main():
    repo = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent
    c3 = repo / "ProofrunSdpV2" / "A6Cos13" / "Constraints" / "C3"
    orig_path = c3 / "C3ZonalAssemble.lean"
    s = orig_path.read_text()
    if "C3ZonalAssemble_b0" in s:
        print("C3ZonalAssemble already sharded.")
        return

    sbase = load_sbase3b(c3)
    print(f"Loaded sBase3B: {len(sbase)} Ev4 entries.")
    entries = parse_btotal(s)
    print(f"Parsed bTotal: {len(entries)} Ev4 entries.")

    # Split into ~50 shards of 16 entries each
    shard_sz = 16
    chunks = [entries[i:i + shard_sz] for i in range(0, len(entries), shard_sz)]
    n_shards = len(chunks)
    print(f"Creating {n_shards} parallel C3ZonalAssemble_b* shards...")

    # Sanity-check sum of partial polynomials matches c3AsymPoly - contractC3A!
    for idx, ch in enumerate(chunks):
        part_poly = contract_chunk(ch, sbase)
        lines = [
            "module",
            "/-",
            "  SPDX-License-Identifier: Apache-2.0",
            "  Copyright (c) 2026 ProofRun Contributors",
            f"  Parallel C3ZonalAssemble contraction shard {idx}/{n_shards}.",
            "-/",
            "",
            "public import ProofrunSdpV2",
            "public import ProofrunSdpV2.A6Cos13.Constraints.C3.C3ZonalSBaseData",
            "public import ProofrunSdpV2.A6Cos13.Constraints.C3.C3ZonalSBase",
            "",
            "@[expose] public section",
            "",
            f"namespace ProofrunSdpV2.A6Cos13.Constraints.C3.C3ZonalAssemble_b{idx}",
            "open ProofrunSdpV2",
            "open ProofrunSdpV2.A6Cos13.Constraints.C3.C3ZonalSBaseData",
            "set_option maxHeartbeats 200000000",
            "set_option maxRecDepth 200000",
            "",
            "def bChunk : List (Ev4 × List (ℕ × ℕ × ℤ)) := [",
            ",\n".join(fmt_btotal_entry(ev, tgt) for ev, tgt in ch),
            "]",
            "",
            *emit_poly_chunks("partPoly", part_poly),
            "",
            "theorem part_cov : bChunk.all (fun b => b.2.all (fun t => decide (t.1 ≤ 20) && decide (t.2.1 ≤ 20)) && (sBase3B.find? fun e => e.1 == b.1).isSome) = true := by decide +kernel",
            "theorem part_ok : sparsePolyEq (contractC3B bChunk sBase3B) partPoly = true := by decide +kernel",
            "",
            "theorem part_eval (x0 x1 x2 : ℝ) :",
            "    evalPoly6R partPoly ![x0, x1, x2, 0, 0, 0] =",
            "      (bChunk.map fun (ev4, tgt) => evalPoly2R x0 x1 tgt *",
            "        ((1 + x0 + x1 + x2) ^ ev4.1 * (1 - x0 + x1 - x2) ^ ev4.2.1 *",
            "         (1 + x0 - x1 - x2) ^ ev4.2.2.1 * (1 - x0 - x1 + x2) ^ ev4.2.2.2)).sum := by",
            "  have hcov : ∀ b ∈ bChunk, (∀ t ∈ b.2, t.1 ≤ 20 ∧ t.2.1 ≤ 20) ∧ (sBase3B.find? fun e => e.1 == b.1).isSome = true := by",
            "    have h := part_cov; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h",
            "    exact fun b hb => ⟨(h b hb).1, (h b hb).2⟩",
            "  rw [← evalPoly6R_eq_of_sparsePolyEq _ _ part_ok]",
            "  have hc := evalPoly6R_contractC3B bChunk sBase3B ![x0, x1, x2, 0, 0, 0]",
            "    (fun (e0, e1, e2, e3) => (1 + x0 + x1 + x2) ^ e0 * (1 - x0 + x1 - x2) ^ e1 * (1 + x0 - x1 - x2) ^ e2 * (1 - x0 - x1 + x2) ^ e3)",
            "    (C3ZonalSBase.sBase3B_eval x0 x1 x2) hcov",
            "  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons] using hc",
            "",
            f"end ProofrunSdpV2.A6Cos13.Constraints.C3.C3ZonalAssemble_b{idx}",
            "end",
        ]
        (c3 / f"C3ZonalAssemble_b{idx}.lean").write_text("\n".join(lines) + "\n")

    # Rewrite C3ZonalAssemble.lean to import b0..b{n-1} and use tree_add!
    b_imports = "\n".join(f"public import ProofrunSdpV2.A6Cos13.Constraints.C3.C3ZonalAssemble_b{i}" for i in range(n_shards))
    s_new = s.replace(
        "public import ProofrunSdpV2.A6Cos13.Constraints.C3.C3ZonalSBase\n",
        f"public import ProofrunSdpV2.A6Cos13.Constraints.C3.C3ZonalSBase\n{b_imports}\n",
        1,
    )

    # Replace bTotal_c0..bTotal with flattened shard bChunks
    m_b0 = re.search(r"^def bTotal_c0 :", s_new, re.M)
    m_bt = re.search(r"^def bTotal :.*$", s_new, re.M)
    assert m_b0 and m_bt
    b_list = ",".join(f"C3ZonalAssemble_b{i}.bChunk" for i in range(n_shards))
    s_new = s_new[:m_b0.start()] + f"def bTotal : List (Ev4 × List (ℕ × ℕ × ℤ)) := [{b_list}].flatten" + s_new[m_bt.end():]

    # Replace bTotal_cov + asym_ok with tree_add of partPolys
    tree_expr = tree_add([f"C3ZonalAssemble_b{i}.partPoly" for i in range(n_shards)])
    s_new = re.sub(r"^theorem bTotal_cov :.*$\n", "", s_new, flags=re.M)
    s_new = re.sub(
        r"^theorem asym_ok :.*$",
        f"theorem asym_ok : sparsePolyEq (addPoly (contractC3A aTotal C3ZonalSBaseData.sBase3A) {tree_expr}) c3AsymPoly = true := by decide +kernel",
        s_new,
        flags=re.M,
    )

    # Replace hB_cov + hcB in asym_eval_eq with sum of part_evals!
    old_hbc = """  have hB_cov : ∀ b ∈ bTotal, (∀ t ∈ b.2, t.1 ≤ 20 ∧ t.2.1 ≤ 20) ∧ (C3ZonalSBase.sBase3B.find? fun e => e.1 == b.1).isSome = true := by
    have h := bTotal_cov; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    exact fun b hb => ⟨(h b hb).1, (h b hb).2⟩
  have hcA := evalPoly6R_contractC3A aTotal C3ZonalSBase.sBase3A ![x0, x1, x2, 0, 0, 0]
    (fun (e0, e1, _, _) => (2 * x0 + 2 * x1) ^ e0 * (2 * x0 - 2 * x1) ^ e1) (C3ZonalSBase.sBase3A_eval x0 x1 x2) hA_cov
  have hcB := evalPoly6R_contractC3B bTotal C3ZonalSBase.sBase3B ![x0, x1, x2, 0, 0, 0]
    (fun (e0, e1, e2, e3) => (1 + x0 + x1 + x2) ^ e0 * (1 - x0 + x1 - x2) ^ e1 * (1 + x0 - x1 - x2) ^ e2 * (1 - x0 - x1 + x2) ^ e3)
    (C3ZonalSBase.sBase3B_eval x0 x1 x2) hB_cov"""
    part_evals = ", ".join(f"C3ZonalAssemble_b{i}.part_eval x0 x1 x2" for i in range(n_shards))
    new_hbc = f"""  have hcA := evalPoly6R_contractC3A aTotal C3ZonalSBaseData.sBase3A ![x0, x1, x2, 0, 0, 0]
    (fun (e0, e1, _, _) => (2 * x0 + 2 * x1) ^ e0 * (2 * x0 - 2 * x1) ^ e1) (C3ZonalSBase.sBase3A_eval x0 x1 x2) hA_cov
  have hcB : evalPoly6R {tree_expr} ![x0, x1, x2, 0, 0, 0] =
      (bTotal.map fun (ev4, tgt) => evalPoly2R x0 x1 tgt * ((1 + x0 + x1 + x2) ^ ev4.1 * (1 - x0 + x1 - x2) ^ ev4.2.1 * (1 + x0 - x1 - x2) ^ ev4.2.2.1 * (1 - x0 - x1 + x2) ^ ev4.2.2.2)).sum := by
    simp only [evalPoly6R_addPoly, bTotal, List.map_flatten, List.sum_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, {part_evals}]
    ring"""
    assert old_hbc in s_new, "old_hbc not found in C3ZonalAssemble.lean"
    s_new = s_new.replace(old_hbc, new_hbc, 1)
    # Also ensure C3ZonalSBaseData is imported for sBase3A ref
    if "C3ZonalSBaseData" not in s_new.split("@[expose]")[0]:
        s_new = s_new.replace(
            "public import ProofrunSdpV2.A6Cos13.Constraints.C3.C3ZonalSBase\n",
            "public import ProofrunSdpV2.A6Cos13.Constraints.C3.C3ZonalSBaseData\npublic import ProofrunSdpV2.A6Cos13.Constraints.C3.C3ZonalSBase\n",
            1,
        )
    s_new = s_new.replace("C3ZonalSBase.sBase3A", "C3ZonalSBaseData.sBase3A")
    orig_path.write_text(s_new)
    print(f"Successfully sharded C3ZonalAssemble into {n_shards} parallel shards!")


if __name__ == "__main__":
    main()
