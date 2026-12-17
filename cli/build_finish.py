#!/usr/bin/env python3
"""Optional Linux cgroup wave-scheduling helper for A6Cos13 builds.
Skips modules with existing .olean files; always conclude with an unconditional
`lake build Solution ProofrunSdpV2.HoulbergBridge`."""
import re, subprocess, time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OLEAN = ROOT / ".lake/build/lib/lean"
C4 = ROOT / "ProofrunSdpV2/A6Cos13/Constraints/C4"

def mod_of(p: Path) -> str:
    return ".".join(p.relative_to(ROOT).with_suffix("").parts)

def is_built(mod: str) -> bool:
    return (OLEAN / Path(*mod.split(".")).with_suffix(".olean")).exists()

def mem_gib() -> float:
    return int(open("/sys/fs/cgroup/memory.current").read().strip()) / 1073741824.0

def run_wave(name: str, mods: list[str], batch: int):
    todo = [m for m in mods if not is_built(m)]
    print(f"\n=== [{name}] total={len(mods)}, done={len(mods)-len(todo)}, todo={len(todo)}, batch={batch}, mem={mem_gib():.1f}GiB ===", flush=True)
    if not todo:
        return
    nb = (len(todo) + batch - 1) // batch
    for i in range(0, len(todo), batch):
        chunk = [m for m in todo[i:i+batch] if not is_built(m)]
        if not chunk:
            continue
        t0 = time.time()
        print(f"  [{name}] batch {i//batch+1}/{nb} ({len(chunk)} mods: {chunk[0].split('.')[-1]}..{chunk[-1].split('.')[-1]})...", flush=True)
        res = subprocess.run(["lake", "build", *chunk], cwd=ROOT)
        dt = time.time() - t0
        if res.returncode != 0:
            raise SystemExit(f"ERROR: [{name}] batch {i//batch+1}/{nb} failed rc={res.returncode} after {dt:.1f}s (mem={mem_gib():.1f}GiB)")
        print(f"  [{name}] batch {i//batch+1}/{nb} DONE in {dt:.1f}s (mem={mem_gib():.1f}GiB)", flush=True)

all_pm = sorted(C4.glob("PrefMul_*.lean"))
pm_qtrees = [mod_of(p) for p in all_pm if p.stem.endswith("_qtree")]
pm_shards = [mod_of(p) for p in all_pm if re.search(r"_s\d+$", p.stem)]
pm_umbs = [mod_of(p) for p in all_pm if not p.stem.endswith("_base") and not p.stem.endswith("_qtree") and not re.search(r"_s\d+$", p.stem)]

# With FastBTree qTreeLit, even the heaviest shard takes ~103s & ~4.9 GiB -> 100 workers = ~490 GiB (<50% RAM)!
run_wave("W5q PrefMul _qtree", pm_qtrees, 35)
run_wave("W5b PrefMul _s* (FastBTree)", pm_shards, 100)
run_wave("W5c PrefMul umbrellas", pm_umbs, 60)

run_wave("W6a AssembleC4_grp_0..9", [f"ProofrunSdpV2.A6Cos13.Constraints.C4.AssembleC4_grp_{i}" for i in range(10)], 10)
run_wave("W6b AssembleC4", ["ProofrunSdpV2.A6Cos13.Constraints.C4.AssembleC4"], 1)
run_wave("W6c Proof", ["ProofrunSdpV2.A6Cos13.Proof"], 1)
run_wave("W6d Challenge Solution", ["Challenge", "Solution"], 2)

print("\nScheduling waves finished; run `lake build Solution ProofrunSdpV2.HoulbergBridge` to confirm final freshness.", flush=True)
