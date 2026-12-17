import re
import sys
from pathlib import Path


def tree_merge(exprs: list[str]) -> str:
    if len(exprs) == 1:
        return exprs[0]
    mid = len(exprs) // 2
    return f"(mergePoly {tree_merge(exprs[:mid])} {tree_merge(exprs[mid:])})"


def main():
    repo = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent
    c3 = repo / "ProofrunSdpV2" / "A6Cos13" / "Constraints" / "C3"
    c4 = repo / "ProofrunSdpV2" / "A6Cos13" / "Constraints" / "C4"

    # ---- PART 1: C3ZonalAssemble ----
    c3_path = c3 / "C3ZonalAssemble.lean"
    s = c3_path.read_text()
    if "ProofrunSdpV2.FastMerge" not in s:
        z22_imports = re.findall(r"^public import ProofrunSdpV2\.A6Cos13\.Constraints\.Zonal22_\d+_\d+$", s, re.M)
        m_btok = re.search(r"^theorem bTotal_ok : checkSumPoly2ByEv4 1 (\[.*?\]) bTotal = true := by decide(?: \+kernel)?$", s, re.M)
        assert m_btok, "Missing bTotal_ok in C3ZonalAssemble.lean"
        z22_list = m_btok.group(1)

        n_shards = len(list(c3.glob("C3ZonalAssemble_b*.lean")))
        assert n_shards == 50, f"Expected 50 C3ZonalAssemble_b shards, got {n_shards}"

        # Emit 50 tiny parallel C3ZonalAssemble_k{i}.lean check shards
        for i in range(n_shards):
            klines = [
                "module",
                "/-",
                "  SPDX-License-Identifier: Apache-2.0",
                "  Copyright (c) 2026 ProofRun Contributors",
                f"  Parallel checkSumPoly2ByEv4 shard {i}/{n_shards} for C3ZonalAssemble.",
                "-/",
                "",
                "public import ProofrunSdpV2",
                "public import ProofrunSdpV2.FastMerge",
                *z22_imports,
                f"public import ProofrunSdpV2.A6Cos13.Constraints.C3.C3ZonalAssemble_b{i}",
                "",
                "@[expose] public section",
                "",
                f"namespace ProofrunSdpV2.A6Cos13.Constraints.C3.C3ZonalAssemble_k{i}",
                "open ProofrunSdpV2",
                "open ProofrunSdpV2.A6Cos13.Constraints",
                "set_option maxHeartbeats 200000000",
                "set_option maxRecDepth 200000",
                "",
                f"theorem chunk_ok : C3ZonalAssemble_b{i}.bChunk.all (checkSumPoly2Entry 1 {z22_list}) = true := by decide +kernel",
                "",
                f"end ProofrunSdpV2.A6Cos13.Constraints.C3.C3ZonalAssemble_k{i}",
                "end",
            ]
            (c3 / f"C3ZonalAssemble_k{i}.lean").write_text("\n".join(klines) + "\n")

        # Rewrite C3ZonalAssemble.lean
        k_imports = "\n".join(f"public import ProofrunSdpV2.A6Cos13.Constraints.C3.C3ZonalAssemble_k{i}" for i in range(n_shards))
        s = s.replace(
            "public import ProofrunSdpV2\n",
            f"public import ProofrunSdpV2\npublic import ProofrunSdpV2.FastMerge\n{k_imports}\n",
            1,
        )

        chunks_expr = "[" + ",".join(f"C3ZonalAssemble_b{i}.bChunk" for i in range(n_shards)) + "]"
        rfls = " | ".join(["rfl"] * n_shards)
        bullets = "\n".join(f"  · exact C3ZonalAssemble_k{i}.chunk_ok" for i in range(n_shards))
        new_btok = "\n".join([
            f"theorem bTotal_ok : checkSumPoly2ByEv4 1 {z22_list} bTotal = true := by",
            f"  refine checkSumPoly2ByEv4_of_chunks 1 {z22_list} {chunks_expr} (by decide) (by decide) ?_",
            "  intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc",
            f"  rcases hc with {rfls}",
            bullets,
        ])
        s = s.replace(m_btok.group(0), new_btok, 1)

        # Replace asym_ok and total_ok with O(N) mergePoly!
        m_tree = tree_merge([f"C3ZonalAssemble_b{i}.partPoly" for i in range(n_shards)])
        s = re.sub(
            r"^theorem asym_ok : .*$",
            f"theorem asym_ok : mergePoly (normalizePoly (contractC3A aTotal C3ZonalSBaseData.sBase3A)) {m_tree} = c3AsymPoly := by decide +kernel",
            s,
            flags=re.M,
        )
        s = re.sub(
            r"^theorem total_ok : .*$",
            "theorem total_ok : mergePoly c3AsymPoly (mergePoly (normalizePoly (permPolyC3 1 c3AsymPoly)) (normalizePoly (permPolyC3 2 c3AsymPoly))) = zonalC3Total := by decide +kernel",
            s,
            flags=re.M,
        )
        # Update hcB and rw lines in asym_eval_eq and zonal_c3_eq
        s = re.sub(
            r"have hcB : evalPoly6R \(addPoly .*?\) !\[x0, x1, x2, 0, 0, 0\] =",
            f"have hcB : evalPoly6R {m_tree} ![x0, x1, x2, 0, 0, 0] =",
            s,
        )
        s = s.replace("simp only [evalPoly6R_addPoly, bTotal,", "simp only [evalPoly6R_mergePoly, bTotal,")
        s = s.replace(
            "rw [← evalPoly6R_eq_of_sparsePolyEq _ _ asym_ok, evalPoly6R_addPoly, hcA, hcB]",
            "rw [← asym_ok, evalPoly6R_mergePoly, evalPoly6R_normalizePoly, hcA, hcB]",
        )
        s = s.replace(
            "rw [← evalPoly6R_eq_of_sparsePolyEq _ _ total_ok, evalPoly6R_addPoly, evalPoly6R_addPoly,",
            "rw [← total_ok, evalPoly6R_mergePoly, evalPoly6R_mergePoly, evalPoly6R_normalizePoly, evalPoly6R_normalizePoly,",
        )
        c3_path.write_text(s)
        print(f"Upgraded C3ZonalAssemble to O(N) mergePoly + {n_shards} parallel checkSumPoly2ByEv4 shards!")

    # ---- PART 2: ZonalC4BTotal ----
    c4_path = c4 / "ZonalC4BTotal.lean"
    s4 = c4_path.read_text()
    if "ProofrunSdpV2.FastMerge" not in s4:
        z22_imports4 = re.findall(r"^public import ProofrunSdpV2\.A6Cos13\.Constraints\.Zonal22_\d+_\d+$", s4, re.M)
        m_btok4 = re.search(r"^theorem bTotal_ok : checkSumPoly2ByEv4 3456 (\[.*?\]) bTotal = true := by decide(?: \+kernel)?$", s4, re.M)
        assert m_btok4, "Missing bTotal_ok in ZonalC4BTotal.lean"
        z22_list4 = m_btok4.group(1)

        m_b0 = re.search(r"^def bTotal_c0 :", s4, re.M)
        m_bt = re.search(r"^def bTotal :.*$", s4, re.M)
        assert m_b0 and m_bt
        data_sec = s4[m_b0.start():m_bt.end()]
        n_chunks4 = len(re.findall(r"^def bTotal_c(\d+) :", data_sec, re.M))
        assert n_chunks4 == 25, f"Expected 25 chunks in ZonalC4BTotal, got {n_chunks4}"

        # Write ZonalC4BTotal_data.lean
        dlines = [
            "module",
            "/-",
            "  SPDX-License-Identifier: Apache-2.0",
            "  Copyright (c) 2026 ProofRun Contributors",
            "  Data module for parallel ZonalC4BTotal verification.",
            "-/",
            "",
            "public import ProofrunSdpV2",
            "",
            "@[expose] public section",
            "",
            "namespace ProofrunSdpV2.A6Cos13.Constraints.C4.ZonalC4BTotal_data",
            "open ProofrunSdpV2",
            "set_option maxHeartbeats 200000000",
            "set_option maxRecDepth 200000",
            "",
            data_sec,
            "",
            "end ProofrunSdpV2.A6Cos13.Constraints.C4.ZonalC4BTotal_data",
            "end",
        ]
        (c4 / "ZonalC4BTotal_data.lean").write_text("\n".join(dlines) + "\n")

        # Write 25 parallel ZonalC4BTotal_k{i}.lean shards
        for i in range(n_chunks4):
            klines = [
                "module",
                "/-",
                "  SPDX-License-Identifier: Apache-2.0",
                "  Copyright (c) 2026 ProofRun Contributors",
                f"  Parallel checkSumPoly2ByEv4 shard {i}/{n_chunks4} for ZonalC4BTotal.",
                "-/",
                "",
                "public import ProofrunSdpV2",
                "public import ProofrunSdpV2.FastMerge",
                *z22_imports4,
                "public import ProofrunSdpV2.A6Cos13.Constraints.C4.ZonalC4BTotal_data",
                "",
                "@[expose] public section",
                "",
                f"namespace ProofrunSdpV2.A6Cos13.Constraints.C4.ZonalC4BTotal_k{i}",
                "open ProofrunSdpV2",
                "open ProofrunSdpV2.A6Cos13.Constraints",
                "set_option maxHeartbeats 200000000",
                "set_option maxRecDepth 200000",
                "",
                f"theorem chunk_ok : ZonalC4BTotal_data.bTotal_c{i}.all (checkSumPoly2Entry 3456 {z22_list4}) = true := by decide +kernel",
                "",
                f"end ProofrunSdpV2.A6Cos13.Constraints.C4.ZonalC4BTotal_k{i}",
                "end",
            ]
            (c4 / f"ZonalC4BTotal_k{i}.lean").write_text("\n".join(klines) + "\n")

        # Rewrite ZonalC4BTotal.lean
        k4_imports = "\n".join(
            ["public import ProofrunSdpV2.FastMerge", "public import ProofrunSdpV2.A6Cos13.Constraints.C4.ZonalC4BTotal_data"]
            + [f"public import ProofrunSdpV2.A6Cos13.Constraints.C4.ZonalC4BTotal_k{i}" for i in range(n_chunks4)]
        )
        s4 = s4.replace("public import ProofrunSdpV2\n", f"public import ProofrunSdpV2\n{k4_imports}\n", 1)
        chunks4_expr = "[" + ",".join(f"ZonalC4BTotal_data.bTotal_c{i}" for i in range(n_chunks4)) + "]"
        s4 = s4[:s4.index("def bTotal_c0 :")] + f"def bTotal : List (Ev4 × List (ℕ × ℕ × ℤ)) := {chunks4_expr}.flatten" + s4[s4.index("\n\ntheorem bTotal_ok"):]
        rfls4 = " | ".join(["rfl"] * n_chunks4)
        bullets4 = "\n".join(f"  · exact ZonalC4BTotal_k{i}.chunk_ok" for i in range(n_chunks4))
        new_btok4 = "\n".join([
            f"theorem bTotal_ok : checkSumPoly2ByEv4 3456 {z22_list4} bTotal = true := by",
            f"  refine checkSumPoly2ByEv4_of_chunks 3456 {z22_list4} {chunks4_expr} (by decide) (by decide) ?_",
            "  intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc",
            f"  rcases hc with {rfls4}",
            bullets4,
        ])
        s4 = s4.replace(m_btok4.group(0), new_btok4, 1)
        c4_path.write_text(s4)
        print(f"Upgraded ZonalC4BTotal to {n_chunks4} parallel checkSumPoly2ByEv4 shards!")


if __name__ == "__main__":
    main()
