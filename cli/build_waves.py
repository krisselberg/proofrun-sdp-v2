import re
import subprocess
import sys
import time
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
SRC = REPO / "ProofrunSdpV2" / "A6Cos13"
OLEAN = REPO / ".lake" / "build" / "lib" / "lean" / "ProofrunSdpV2" / "A6Cos13"


def mod_name(p: Path) -> str:
    rel = p.relative_to(REPO).with_suffix("")
    return ".".join(rel.parts)


def is_built(p: Path) -> bool:
    rel = p.relative_to(SRC).with_suffix(".olean")
    return (OLEAN / rel).exists()


def cgroup_peak_gib() -> str:
    for fn in ("/sys/fs/cgroup/memory.peak", "/sys/fs/cgroup/memory.current"):
        p = Path(fn)
        if p.exists():
            try:
                v = int(p.read_text().strip()) / (1024 ** 3)
                return f"{p.name}={v:.1f}GiB"
            except Exception:
                pass
    return "mem=?"


def is_mega_block(name: str) -> bool:
    return bool(re.search(r"sos4_1_", name))


def is_heavy_block(name: str) -> bool:
    return bool(re.search(r"sos4_[1234]_", name))


def run_batches(label: str, files: list[Path], batch_size: int):
    pending = [f for f in files if not is_built(f)]
    if not pending:
        print(f"[{label}] 0 pending (all {len(files)} already built).", flush=True)
        return
    total_batches = (len(pending) + batch_size - 1) // batch_size
    print(f"\n=== [{label}] {len(pending)} pending / {len(files)} total (batch_size={batch_size}, {total_batches} batches) ===", flush=True)
    t_wave = time.time()
    for bi in range(total_batches):
        batch = pending[bi * batch_size : (bi + 1) * batch_size]
        targets = [mod_name(f) for f in batch]
        t0 = time.time()
        print(f"  [{label}] batch {bi + 1}/{total_batches} ({len(targets)} targets): {targets[0]} .. {targets[-1]}", flush=True)
        res = subprocess.run(["lake", "build", *targets], cwd=REPO)
        dt = time.time() - t0
        if res.returncode != 0:
            # Check if any subset still failed; retry remaining once cleanly if partial progress was made
            rem = [f for f in batch if not is_built(f)]
            if rem and len(rem) < len(batch):
                print(f"  RETRY: [{label}] batch {bi + 1} retrying {len(rem)} remaining targets...", flush=True)
                res2 = subprocess.run(["lake", "build", *[mod_name(f) for f in rem]], cwd=REPO)
                if res2.returncode != 0:
                    print(f"  ERROR: [{label}] batch {bi + 1} retry failed with rc={res2.returncode}! ({cgroup_peak_gib()})", flush=True)
                    sys.exit(res2.returncode)
            else:
                print(f"  ERROR: [{label}] batch {bi + 1} failed with rc={res.returncode} after {dt:.1f}s! ({cgroup_peak_gib()})", flush=True)
                sys.exit(res.returncode)
        done_cnt = sum(1 for _ in OLEAN.rglob("*.olean"))
        print(f"  [{label}] batch {bi + 1}/{total_batches} OK in {time.time() - t0:.1f}s | oleans={done_cnt} | {cgroup_peak_gib()}", flush=True)
    print(f"=== [{label}] COMPLETE in {time.time() - t_wave:.1f}s ===", flush=True)


def main():
    t_start = time.time()
    w_dir = SRC / "Witness"
    c3_dir = SRC / "Constraints" / "C3"
    c4_dir = SRC / "Constraints" / "C4"

    # Layer 1: Witness W_* and M_*
    run_batches("L1a Witness/W", sorted(w_dir.glob("W_*.lean")), 4)
    run_batches("L1b Witness/M", sorted(w_dir.glob("M_*.lean")), 16)

    # Layer 2: Witness CheckM shards (RAM-safe: 16 for dim=1236 sos4_1_*, 48 for sos4_{2,3,4}_*, 64 for light)
    checkm_shards = sorted(f for f in w_dir.glob("CheckM_*.lean") if re.search(r"_s\d+$", f.stem))
    checkm_mega = [f for f in checkm_shards if is_mega_block(f.stem)]
    checkm_mid = [f for f in checkm_shards if is_heavy_block(f.stem) and not is_mega_block(f.stem)]
    checkm_light = [f for f in checkm_shards if not is_heavy_block(f.stem)]
    checkm_glue = sorted(f for f in w_dir.glob("CheckM_*.lean") if not re.search(r"_s\d+$", f.stem))
    run_batches("L2a CheckM light shards", checkm_light, 64)
    run_batches("L2b CheckM mid shards (sos4_2..4)", checkm_mid, 48)
    run_batches("L2c CheckM mega shards (sos4_1_*)", checkm_mega, 16)
    run_batches("L2d CheckM glue", checkm_glue, 64)

    # Layer 3: C3 (SBase -> Assemble -> C3Sos -> C3)
    run_batches("L3a C3ZonalSBase_d", sorted(c3_dir.glob("C3ZonalSBase_d*.lean")), 16)
    run_batches("L3b C3ZonalSBaseData", [c3_dir / "C3ZonalSBaseData.lean"], 1)
    run_batches("L3c C3ZonalSBase_s", sorted(c3_dir.glob("C3ZonalSBase_s*.lean")), 32)
    run_batches("L3d C3ZonalSBase", [c3_dir / "C3ZonalSBase.lean"], 1)
    run_batches("L3e0 C3ZonalAssemble_b", sorted(c3_dir.glob("C3ZonalAssemble_b*.lean")), 50)
    run_batches("L3e1 C3ZonalAssemble_k", sorted(c3_dir.glob("C3ZonalAssemble_k*.lean")), 50)
    run_batches("L3e C3ZonalAssemble", [c3_dir / "C3ZonalAssemble.lean"], 1)
    run_batches("L3f C3Sos", sorted(c3_dir.glob("C3Sos_*.lean")), 12)
    run_batches("L3g C3", [SRC / "Constraints" / "C3.lean"], 1)

    # Layer 4: ZonalC4 (SBase -> BTotal -> Contract)
    run_batches("L4a ZonalC4SBase_d", sorted(c4_dir.glob("ZonalC4SBase_d*.lean")), 16)
    run_batches("L4b ZonalC4SBaseData", [c4_dir / "ZonalC4SBaseData.lean"], 1)
    run_batches("L4c ZonalC4SBase_s", sorted(c4_dir.glob("ZonalC4SBase_s*.lean")), 48)
    run_batches("L4d0 ZonalC4BTotal_data", [c4_dir / "ZonalC4BTotal_data.lean"], 1)
    run_batches("L4d1 ZonalC4BTotal_k", sorted(c4_dir.glob("ZonalC4BTotal_k*.lean")), 25)
    run_batches("L4d2 ZonalC4BTotal", [c4_dir / "ZonalC4BTotal.lean"], 1)
    run_batches("L4e ZonalC4SBase", [c4_dir / "ZonalC4SBase.lean"], 1)
    run_batches("L4f ZonalC4Contract", sorted(c4_dir.glob("ZonalC4Contract_*.lean")), 16)

    # Layer 5: S4Equiv (larger RAM per file -> conservative batch size 16)
    run_batches("L5 S4Equiv", sorted(c4_dir.glob("S4Equiv_*.lean")), 16)

    # Layer 6: Sos4 shards (RAM-safe: 48 for heavy dim>=500 blocks, 96 for light blocks)
    sos4_all = sorted(c4_dir.glob("Sos4_*.lean"))
    sos4_light = [f for f in sos4_all if not is_heavy_block(f.stem)]
    sos4_heavy = [f for f in sos4_all if is_heavy_block(f.stem)]
    run_batches("L6a Sos4 light", sos4_light, 96)
    run_batches("L6b Sos4 heavy", sos4_heavy, 48)

    # Layer 7: PrefMul base -> shards -> umbrellas
    pm_base = sorted(c4_dir.glob("PrefMul_*_base.lean"))
    pm_shards = sorted(f for f in c4_dir.glob("PrefMul_*.lean") if re.search(r"_s\d+$", f.stem))
    pm_umb = sorted(f for f in c4_dir.glob("PrefMul_*.lean") if not f.stem.endswith("_base") and not re.search(r"_s\d+$", f.stem))
    run_batches("L7a PrefMul_base", pm_base, 32)
    run_batches("L7b PrefMul_shards", pm_shards, 64)
    run_batches("L7c PrefMul_umb", pm_umb, 32)

    # Layer 8: AssembleC4 -> Proof -> Challenge & Solution
    run_batches("L8a AssembleC4_grp", sorted(c4_dir.glob("AssembleC4_grp_*.lean")), 16)
    run_batches("L8b AssembleC4", [c4_dir / "AssembleC4.lean"], 1)
    run_batches("L8c Proof", [SRC / "Proof.lean"], 1)

    print("\n=== L9 FINAL: lake build Challenge Solution ===", flush=True)
    res = subprocess.run(["lake", "build", "Challenge", "Solution"], cwd=REPO)
    if res.returncode != 0:
        sys.exit(res.returncode)
    print(f"\nALL WAVES + CHALLENGE + SOLUTION BUILT 100% GREEN in {(time.time() - t_start)/60:.2f} min! ({cgroup_peak_gib()})", flush=True)


if __name__ == "__main__":
    main()
