#!/usr/bin/env python3
"""
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 ProofRun Contributors

a6_v2_data.py — Pure-Python data parsing, quad-double PFAC generation,
exact zonal/SOS arithmetic, S_4 equivariance solver, and compact (< 500 MiB, <= 10,000 lines/file)
Lean 4 formatting helpers for `proofrun-sdp-v2`.
"""

from __future__ import annotations

import math
import shutil
import struct
import subprocess
import tarfile
from fractions import Fraction
from itertools import permutations
from math import gcd
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

MAX_LINES_PER_FILE = 10_000

DELTA_1 = 16298360390812500
DELTA_2 = 16298360390812500
DELTA_3 = 32596720781625000
DELTA_4 = 112654267021296000000
DELTA_ALL = 112654267021296000000
D_ALL = (1 << 128) * DELTA_ALL
W_M1 = 176
W_M5 = 160
W_Z22 = 288


def lcm(a: int, b: int) -> int:
    return abs(a * b) // gcd(a, b) if a and b else 0


def tri_index(i: int, j: int) -> int:
    return i * (i + 1) // 2 + j


def pack_ev_key(ev: Sequence[int]) -> int:
    k = 0
    for idx, e in enumerate(ev):
        k |= (e & 0xFF) << (8 * idx)
    return k


def unpack_ev_key(k: int, nvars: int = 6) -> Tuple[int, ...]:
    return tuple((k >> (8 * i)) & 0xFF for i in range(nvars))


def encode_slot(val: int, slot_bits: int) -> int:
    half = 1 << (slot_bits - 1)
    if val < -half or val >= half:
        raise ValueError(f"Entry {val} out of signed {slot_bits}-bit range [{-half}, {half})")
    return val & ((1 << slot_bits) - 1)


def pack_chunk(vals: Sequence[int], slot_bits: int) -> int:
    acc = 0
    for j, v in enumerate(vals):
        acc |= encode_slot(v, slot_bits) << (j * slot_bits)
    return acc


def parse_names_jls(path: Path) -> List[str]:
    """Parse Julia Serialization vector of 138 block names in zero-dependency pure Python."""
    raw = path.read_bytes()
    if not raw.startswith(b"7JL"):
        raise ValueError(f"Not a Julia Serialization file: {path}")
    pos = 15
    names: List[str] = []
    while pos < len(raw):
        tag = raw[pos]
        if tag == 0x15 and raw[pos : pos + 4] == b"\x15\x00\x08\xe1":
            l1, l2 = struct.unpack_from("<qq", raw, pos + 4)
            names.append(f"zonal_{l1}_{l2}")
            pos += 20
        elif tag == 0x01:
            slen = raw[pos + 1]
            names.append(raw[pos + 2 : pos + 2 + slen].decode())
            pos += 2 + slen
        elif tag == 0x14:
            tlen = raw[pos + 1]
            pos += 2
            elems: List[object] = []
            for _ in range(tlen):
                et = raw[pos]
                if et == 0x01:
                    slen = raw[pos + 1]
                    elems.append(raw[pos + 2 : pos + 2 + slen].decode())
                    pos += 2 + slen
                elif et >= 0xDF:
                    elems.append(et - 0xDF)
                    pos += 1
                else:
                    raise ValueError(f"Unexpected tuple tag 0x{et:02x} at {pos}")
            names.append("_".join(str(x) for x in elems))
        else:
            raise ValueError(f"Unexpected JLS tag 0x{tag:02x} at {pos}")
    return names


def ensure_pfacs(
    y_bin: Path,
    names_jls: Path,
    pfac_dir: Path,
    c_src: Path,
    frac_bits: int = 64,
) -> List[str]:
    """Ensure all 138 `*.pfac` files exist in `pfac_dir` using `td_to_pfac.c`."""
    names = parse_names_jls(names_jls)
    pfac_dir.mkdir(parents=True, exist_ok=True)
    if all((pfac_dir / f"{nm}.pfac").exists() for nm in names):
        return names
    names_txt = pfac_dir / "names.txt"
    names_txt.write_text("\n".join(names) + "\n")
    exe = pfac_dir / "td_to_pfac"
    cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    if not cc:
        raise RuntimeError("No C compiler (cc/gcc/clang) found to compile td_to_pfac.c")
    subprocess.run(
        [cc, "-O3", "-fno-fast-math", "-ffp-contract=off", str(c_src), "-o", str(exe), "-lm"],
        check=True,
    )
    subprocess.run([str(exe), str(y_bin), str(names_txt), str(pfac_dir), str(frac_bits)], check=True)
    return names


def ensure_extracted_inputs(zonal_tgz: Path, proof_tgz: Path, work_dir: Path) -> Tuple[Path, Path]:
    zonal_dir = work_dir / "zonal"
    poly_dir = work_dir / "poly"
    zstore = zonal_dir / "cache" / "zonalstore" / "6"
    if not zstore.exists() or len(list(zstore.glob("pol-6-2-*.txt"))) < 490:
        zonal_dir.mkdir(parents=True, exist_ok=True)
        with tarfile.open(zonal_tgz, "r:gz") as tf:
            tf.extractall(zonal_dir)
    if not poly_dir.exists() or len(list(poly_dir.glob("poly_*.txt"))) < 78:
        poly_dir.mkdir(parents=True, exist_ok=True)
        with tarfile.open(proof_tgz, "r:gz") as tf:
            for m in tf.getmembers():
                if m.isfile() and "/poly_" in m.name and m.name.endswith(".txt"):
                    f = tf.extractfile(m)
                    assert f is not None
                    (poly_dir / Path(m.name).name).write_bytes(f.read())
    return zstore, poly_dir


def load_pfac(path: Path) -> Tuple[int, int, int, List[List[int]]]:
    raw = path.read_bytes()
    if raw[:4] != b"PFAC":
        raise ValueError(f"Invalid PFAC magic in {path}")
    dim, frac_bits, slot_bits = struct.unpack_from("<III", raw, 4)
    nbytes = (slot_bits + 7) // 8
    pos = 16
    rows: List[List[int]] = []
    for i in range(dim):
        row: List[int] = []
        for _ in range(i + 1):
            row.append(int.from_bytes(raw[pos : pos + nbytes], "little", signed=True))
            pos += nbytes
        rows.append(row)
    return dim, frac_bits, slot_bits, rows


def compute_M_from_rows(rows: Sequence[Sequence[int]]) -> List[List[int]]:
    dim = len(rows)
    M: List[List[int]] = [[0] * dim for _ in range(dim)]
    for i in range(dim):
        ri = rows[i]
        Mi = M[i]
        for j in range(i + 1):
            rj = rows[j]
            s = 0
            for k in range(j + 1):
                s += ri[k] * rj[k]
            Mi[j] = s
            M[j][i] = s
    return M


def parse_poly_file(
    path: Path,
) -> Tuple[int, int, List[Tuple[List[Tuple[Tuple[int, ...], Fraction]], List[List[Tuple[Tuple[int, ...], Fraction]]]]]]:
    lines = path.read_text().splitlines()
    npre, nvec = map(int, lines[0].split())
    blocks: List[List[Tuple[Tuple[int, ...], Fraction]]] = []
    cur: List[Tuple[Tuple[int, ...], Fraction]] = []
    for line in lines[1:]:
        s = line.strip()
        if not s:
            if cur:
                blocks.append(cur)
                cur = []
        else:
            parts = s.split()
            c = Fraction(parts[0].replace("//", "/"))
            ev = tuple(int(x) for x in parts[1:])
            cur.append((ev, c))
    if cur:
        blocks.append(cur)
    if len(blocks) != npre * (1 + nvec):
        raise ValueError(f"Block count mismatch in {path}: {len(blocks)} vs {npre*(1+nvec)}")
    pres = blocks[:npre]
    return npre, nvec, [(pres[p], blocks[npre + p * nvec : npre + (p + 1) * nvec]) for p in range(npre)]


def load_zonal_table(zstore: Path) -> Dict[Tuple[int, int, int, int], List[Tuple[Tuple[int, int, int, int], int, int]]]:
    """Load all 490 `pol-6-2-[l1, l2]-ii-jj.txt` files."""
    table: Dict[Tuple[int, int, int, int], List[Tuple[Tuple[int, int, int, int], int, int]]] = {}
    for p in sorted(zstore.glob("pol-6-2-*.txt")):
        fn = p.name
        b1 = fn.index("[")
        b2 = fn.index("]")
        l1, l2 = [int(x.strip()) for x in fn[b1 + 1 : b2].split(",")]
        rest = fn[b2 + 2 : -4].split("-")
        ii, jj = int(rest[0]), int(rest[1])
        terms: List[Tuple[Tuple[int, int, int, int], int, int]] = []
        for line in p.read_text().splitlines():
            s = line.strip()
            if not s:
                continue
            ps = s.split()
            ev4 = (int(ps[0]), int(ps[1]), int(ps[2]), int(ps[3]))
            cf = Fraction(ps[4].replace("//", "/"))
            terms.append((ev4, cf.numerator, cf.denominator))
        table[(l1, l2, ii, jj)] = terms
    return table


def weven(l1: int, l2: int) -> List[int]:
    return [k for k in range(l1 - l2 + 1) if (l2 + k) % 2 == 0]


def adm_tuples(d2: int, l1: int, l2: int, orb: int) -> List[Tuple[int, int]]:
    dt = (d2 - (l1 + l2)) // 2
    if orb == 0:
        return [(0, 0)] if (l1 == 0 and l2 == 0) else []
    if orb == 1:
        return [(0, 0)] if l2 == 0 else []
    return [(j, k) for j in range(dt + 1) for k in weven(l1, l2) if l1 + l2 + 2 * j <= d2]


def zonal_row_index(d2: int, l1: int, l2: int, orb: int, tup: Tuple[int, int]) -> int:
    a0 = adm_tuples(d2, l1, l2, 0)
    a1 = adm_tuples(d2, l1, l2, 1)
    a2 = adm_tuples(d2, l1, l2, 2)
    if orb == 0:
        return a0.index(tup)
    if orb == 1:
        return len(a0) + a1.index(tup)
    return len(a0) + len(a1) + a2.index(tup)


# --- Exact Zonal Evaluators (matching ZonalEvalBridge.lean & ZonalContract.lean) ---

def _mul_lin1(p: Dict[int, int], a: int, b: int) -> Dict[int, int]:
    out: Dict[int, int] = {}
    for e, c in p.items():
        if a:
            nv = out.get(e, 0) + a * c
            if nv:
                out[e] = nv
            else:
                out.pop(e, None)
        if b:
            nv2 = out.get(e + 1, 0) + b * c
            if nv2:
                out[e + 1] = nv2
            else:
                out.pop(e + 1, None)
    return out


def _apply_pow_lin1(p: Dict[int, int], a: int, b: int, k: int) -> Dict[int, int]:
    cur = dict(p)
    for _ in range(k):
        cur = _mul_lin1(cur, a, b)
    return cur


def _mul_lin2(p: Dict[Tuple[int, int], int], var: int, a: int, b: int) -> Dict[Tuple[int, int], int]:
    out: Dict[Tuple[int, int], int] = {}
    for (e0, e5), c in p.items():
        if a:
            nv = out.get((e0, e5), 0) + a * c
            if nv:
                out[(e0, e5)] = nv
            else:
                out.pop((e0, e5), None)
        if b:
            k2 = (e0 + 1, e5) if var == 0 else (e0, e5 + 1)
            nv2 = out.get(k2, 0) + b * c
            if nv2:
                out[k2] = nv2
            else:
                out.pop(k2, None)
    return out


def apply_p_factors_2var(p: Dict[Tuple[int, int], int], f0: int, f1: int, f2: int, f3: int) -> Dict[Tuple[int, int], int]:
    cur = dict(p)
    for _ in range(f0):
        cur = _mul_lin2(cur, 0, 2, 2)
    for _ in range(f1):
        cur = _mul_lin2(cur, 0, 2, -2)
    for _ in range(f2):
        cur = _mul_lin2(cur, 1, 2, 2)
    for _ in range(f3):
        cur = _mul_lin2(cur, 1, 2, -2)
    return cur


def _zfile(table: Dict[Tuple[int, int, int, int], List[Tuple[Tuple[int, int, int, int], int, int]]],
           l1: int, l2: int, k1: int, k2: int) -> List[Tuple[Tuple[int, int, int, int], int, int]]:
    ii, jj = (k1, k2) if k1 >= k2 else (k2, k1)
    return table.get((l1, l2, ii, jj), [])


def compute_zonal_c1_int(
    table: Dict[Tuple[int, int, int, int], List[Tuple[Tuple[int, int, int, int], int, int]]],
    delta: int, l1: int, l2: int, M: Sequence[Sequence[int]],
) -> int:
    """Exact match of `zonalBlockC1Int` in `ZonalEvalBridge.lean`."""
    if l2 != 0:
        return 0
    total = 0
    a0 = adm_tuples(20, l1, l2, 0)
    a1 = adm_tuples(20, l1, l2, 1)
    # 2 * pairVal [] [u] + pairVal [u] [u]
    def eval_const(sc: int, k1: int, k2: int) -> int:
        acc = 0
        for ev4, num, den in _zfile(table, l1, l2, k1, k2):
            e0, e1, e2, e3 = ev4
            a, b = (k1, k2) if k1 >= k2 else (k2, k1)
            f0 = (l1 - a - (e0 + e2)) // 2
            f1 = (l2 + a - (e1 + e3)) // 2
            f2 = (l1 - b - (e0 + e1)) // 2
            f3 = (l2 + b - (e2 + e3)) // 2
            if e1 == 0 and e2 == 0 and e3 == 0 and f1 == 0 and f3 == 0:
                val = sc * num
                assert val % den == 0
                acc += (val // den) * (4 ** (e0 + f0 + f2))
        return acc

    if a0:
        i0 = zonal_row_index(20, l1, l2, 0, (0, 0))
        i1 = zonal_row_index(20, l1, l2, 1, (0, 0))
        total += eval_const(2 * delta * M[i0][i1], 0, 0)
    if a1:
        i1 = zonal_row_index(20, l1, l2, 1, (0, 0))
        total += eval_const(delta * M[i1][i1], 0, 0)
    return total


def compute_zonal_c2_poly(
    table: Dict[Tuple[int, int, int, int], List[Tuple[Tuple[int, int, int, int], int, int]]],
    delta: int, l1: int, l2: int, M: Sequence[Sequence[int]],
) -> Dict[int, int]:
    """Exact match of `zonalBlockC2Poly` in `ZonalEvalBridge.lean` (1-var poly in t = <u,v>)."""
    out: Dict[int, int] = {}

    def add_poly(p: Dict[int, int]) -> None:
        for e, c in p.items():
            nv = out.get(e, 0) + c
            if nv:
                out[e] = nv
            else:
                out.pop(e, None)

    def eval_1var_term(mode: int, sc: int, a: int, b: int, jpow: int,
                       ev4: Tuple[int, int, int, int], num: int, den: int) -> Dict[int, int]:
        e0, e1, e2, e3 = ev4
        f0 = (l1 - a - (e0 + e2)) // 2
        f1 = (l2 + a - (e1 + e3)) // 2
        f2 = (l1 - b - (e0 + e1)) // 2
        f3 = (l2 + b - (e2 + e3)) // 2
        val = sc * num
        assert val % den == 0
        c0 = val // den
        if c0 == 0:
            return {}
        if mode == 0:  # u = ![1,1,t,t,t,t]
            if e1 != 0 or e2 != 0 or e3 != 0 or f1 != 0 or f3 != 0:
                return {}
            return {jpow + e0: c0 * (4 ** (e0 + f0 + f2))}
        if mode == 1:  # u = ![t,1,1,1,t,t]
            if e2 != 0 or e3 != 0 or f3 != 0:
                return {}
            p = {jpow: c0 * (4 ** f2)}
            p = _apply_pow_lin1(p, 2, 2, e0 + f0)
            p = _apply_pow_lin1(p, 2, -2, e1 + f1)
            return p
        if mode == 2:  # u = ![1,t,1,t,1,t]
            if e1 != 0 or e3 != 0 or f1 != 0:
                return {}
            p = {jpow: c0 * (4 ** f0)}
            p = _apply_pow_lin1(p, 2, 2, e0 + f2)
            p = _apply_pow_lin1(p, 2, -2, e2 + f3)
            return p
        # mode == 3: u = ![t,t,1,t,t,1]
        if e1 != 0 or e2 != 0:
            return {}
        p = {jpow: c0}
        p = _apply_pow_lin1(p, 2, 2, e0 + f0 + f2)
        p = _apply_pow_lin1(p, 2, -2, e3 + f1 + f3)
        return p

    a0 = adm_tuples(20, l1, l2, 0)
    a1 = adm_tuples(20, l1, l2, 1)
    a2 = adm_tuples(20, l1, l2, 2)
    # 1. 2 * pairVal [] [u,v] (only when l=(0,0))
    if a0:
        i0 = zonal_row_index(20, l1, l2, 0, (0, 0))
        for j2, k2 in a2:
            i2 = zonal_row_index(20, l1, l2, 2, (j2, k2))
            sc = 2 * delta * M[i0][i2]
            if k2 == 0:
                for ev4, num, den in _zfile(table, l1, l2, 0, 0):
                    add_poly(eval_1var_term(2, sc, 0, 0, j2, ev4, num, den))
            else:
                for ev4, num, den in _zfile(table, l1, l2, k2, 0):
                    add_poly(eval_1var_term(1, sc, k2, 0, j2, ev4, num, den))
    # 2. 2 * pairVal [u] [v] (only when l2 == 0)
    if a1:
        i1 = zonal_row_index(20, l1, l2, 1, (0, 0))
        sc = 2 * delta * M[i1][i1]
        for ev4, num, den in _zfile(table, l1, l2, 0, 0):
            add_poly(eval_1var_term(0, sc, 0, 0, 0, ev4, num, den))
        # 3. 4 * pairVal [u] [u,v]
        for j2, k2 in a2:
            i2 = zonal_row_index(20, l1, l2, 2, (j2, k2))
            sc2 = 4 * delta * M[i1][i2]
            if k2 == 0:
                for ev4, num, den in _zfile(table, l1, l2, 0, 0):
                    add_poly(eval_1var_term(2, sc2, 0, 0, j2, ev4, num, den))
            else:
                for ev4, num, den in _zfile(table, l1, l2, k2, 0):
                    add_poly(eval_1var_term(1, sc2, k2, 0, j2, ev4, num, den))
    # 4. pairVal [u,v] [u,v]
    for j1, k1 in a2:
        i1 = zonal_row_index(20, l1, l2, 2, (j1, k1))
        for j2, k2 in a2:
            i2 = zonal_row_index(20, l1, l2, 2, (j2, k2))
            sc = delta * M[i1][i2]
            a, b = (k1, k2) if k1 >= k2 else (k2, k1)
            for ev4, num, den in _zfile(table, l1, l2, k1, k2):
                add_poly(eval_1var_term(3, sc, a, b, j1 + j2, ev4, num, den))
    return out


def compute_zonal_22_targets(
    table: Dict[Tuple[int, int, int, int], List[Tuple[Tuple[int, int, int, int], int, int]]],
    delta: int, l1: int, l2: int, M: Sequence[Sequence[int]],
) -> Dict[Tuple[int, int, int, int], Dict[Tuple[int, int], int]]:
    """Exact match of `checkZonalBlock22Targets` at `delta` (uses `2 * delta` inside!)."""
    a2 = adm_tuples(20, l1, l2, 2)
    by_ev4: Dict[Tuple[int, int, int, int], Dict[Tuple[int, int], int]] = {}
    for j1, k1 in a2:
        i1 = zonal_row_index(20, l1, l2, 2, (j1, k1))
        for j2, k2 in a2:
            i2 = zonal_row_index(20, l1, l2, 2, (j2, k2))
            mval = M[i1][i2]
            if mval == 0:
                continue
            sc = 2 * delta * mval
            swapped = k1 < k2
            a, b = (k2, k1) if swapped else (k1, k2)
            for ev4, num, den in _zfile(table, l1, l2, k1, k2):
                val = sc * num
                assert val % den == 0
                c = val // den
                if c == 0:
                    continue
                e0, e1, e2, e3 = ev4
                f0 = (l1 - a - (e0 + e2)) // 2
                f1 = (l2 + a - (e1 + e3)) // 2
                f2 = (l1 - b - (e0 + e1)) // 2
                f3 = (l2 + b - (e2 + e3)) // 2
                if swapped:
                    ev4_out = (e0, e2, e1, e3)
                    pf = apply_p_factors_2var({(j1, j2): c}, f2, f3, f0, f1)
                else:
                    ev4_out = (e0, e1, e2, e3)
                    pf = apply_p_factors_2var({(j1, j2): c}, f0, f1, f2, f3)
                d = by_ev4.setdefault(ev4_out, {})
                for k, v in pf.items():
                    nv = d.get(k, 0) + v
                    if nv:
                        d[k] = nv
                    else:
                        d.pop(k, None)
    return {ev4: p for ev4, p in by_ev4.items() if p}


def compute_zonal_c3a_targets(
    table: Dict[Tuple[int, int, int, int], List[Tuple[Tuple[int, int, int, int], int, int]]],
    delta: int, l1: int, l2: int, M: Sequence[Sequence[int]],
) -> Dict[Tuple[int, int], Dict[int, int]]:
    """Exact match of `checkC3ATargets` in `ZonalContract.lean` (`l2 = 0` only, keys `(ep, em)`)."""
    if l2 != 0:
        return {}
    i1 = zonal_row_index(20, l1, l2, 1, (0, 0))
    a2 = adm_tuples(20, l1, l2, 2)
    by_epm: Dict[Tuple[int, int], Dict[int, int]] = {}
    for j2, k2 in a2:
        i2 = zonal_row_index(20, l1, l2, 2, (j2, k2))
        mval = M[i1][i2]
        if mval == 0:
            continue
        sc = 2 * delta * mval
        for ev4, num, den in _zfile(table, l1, l2, 0, k2):
            val = sc * num
            assert val % den == 0
            c = val // den
            if c == 0:
                continue
            e0, e1, e2, e3 = ev4
            if k2 == 0:
                f0 = (l1 - (e0 + e2)) // 2
                f1 = (0 - (e1 + e3)) // 2
                f2 = (l1 - (e0 + e1)) // 2
                f3 = (0 - (e2 + e3)) // 2
                if e1 != 0 or e3 != 0 or f1 != 0:
                    continue
                ep, em = e0, e2
                p = _apply_pow_lin1(_apply_pow_lin1({j2: c * (4 ** f0)}, 2, 2, f2), 2, -2, f3)
            else:
                f0 = (l1 - k2 - (e0 + e2)) // 2
                f1 = (k2 - (e1 + e3)) // 2
                f2 = (l1 - (e0 + e1)) // 2
                f3 = (0 - (e2 + e3)) // 2
                if e2 != 0 or e3 != 0 or f3 != 0:
                    continue
                ep, em = e0, e1
                p = _apply_pow_lin1(_apply_pow_lin1({j2: c * (4 ** f2)}, 2, 2, f0), 2, -2, f1)
            d = by_epm.setdefault((ep, em), {})
            for e, v in p.items():
                nv = d.get(e, 0) + v
                if nv:
                    d[e] = nv
                else:
                    d.pop(e, None)
    return {epm: p for epm, p in by_epm.items() if p}


# --- S_4 Orbits & Canonical Weights ---

PAIRS_K4 = [(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
PAIR2IDX = {p: i for i, p in enumerate(PAIRS_K4)}


def perm_vars_from_sigma(sigma: Dict[int, int]) -> Tuple[int, ...]:
    out = []
    for a, b in PAIRS_K4:
        na, nb = sigma[a], sigma[b]
        if na > nb:
            na, nb = nb, na
        out.append(PAIR2IDX[(na, nb)])
    return tuple(out)


S4_VAR_PERMS: List[Tuple[int, ...]] = [
    perm_vars_from_sigma({i + 1: p[i] for i in range(4)}) for p in permutations([1, 2, 3, 4])
]
GEN_S12 = perm_vars_from_sigma({1: 2, 2: 1, 3: 3, 4: 4})
GEN_C1234 = perm_vars_from_sigma({1: 2, 2: 3, 3: 4, 4: 1})


def build_s4_orbits() -> Tuple[
    Dict[Tuple[int, ...], Tuple[Tuple[int, ...], int]],
    Dict[Tuple[int, ...], Set[Tuple[int, int]]],
    List[int],
]:
    orbit_members: Dict[Tuple[int, ...], Set[Tuple[int, ...]]] = {}
    ev_to_rep: Dict[Tuple[int, ...], Tuple[int, ...]] = {}
    canon_by_g4: Dict[Tuple[int, ...], Set[Tuple[int, int]]] = {}
    for e0 in range(21):
        for e1 in range(21 - e0):
            for e2 in range(21 - e0 - e1):
                for e3 in range(21 - e0 - e1 - e2):
                    for e4 in range(21 - e0 - e1 - e2 - e3):
                        for e5 in range(21 - e0 - e1 - e2 - e3 - e4):
                            ev = (e0, e1, e2, e3, e4, e5)
                            _, rep = min(
                                (pack_ev_key((ev[vp[0]], ev[vp[1]], ev[vp[2]], ev[vp[3]], ev[vp[4]], ev[vp[5]])),
                                 (ev[vp[0]], ev[vp[1]], ev[vp[2]], ev[vp[3]], ev[vp[4]], ev[vp[5]]))
                                for vp in S4_VAR_PERMS
                            )
                            ev_to_rep[ev] = rep
                            orbit_members.setdefault(rep, set()).add(ev)
                            canon_by_g4.setdefault(rep[2:], set()).add((rep[0], rep[1]))
    rep_map = {ev: (rep, len(orbit_members[rep])) for ev, rep in ev_to_rep.items()}
    canon_keys_sorted = sorted(pack_ev_key(rep) for rep in orbit_members.keys())
    return rep_map, canon_by_g4, canon_keys_sorted


def poly_mul_dict(a: Dict[int, int], b: Dict[int, int]) -> Dict[int, int]:
    out: Dict[int, int] = {}
    for ka, va in a.items():
        for kb, vb in b.items():
            k = ka + kb
            nv = out.get(k, 0) + va * vb
            if nv:
                out[k] = nv
            else:
                out.pop(k, None)
    return out


def poly_add_dict(a: Dict[int, int], b: Dict[int, int], scale: int = 1) -> Dict[int, int]:
    out = dict(a)
    for k, v in b.items():
        nv = out.get(k, 0) + scale * v
        if nv:
            out[k] = nv
        else:
            out.pop(k, None)
    return out


def elem_sym_dict(k: int, polys: List[Dict[int, int]]) -> Dict[int, int]:
    if k == 0:
        return {0: 1}
    if not polys:
        return {}
    return poly_add_dict(poly_mul_dict(polys[0], elem_sym_dict(k - 1, polys[1:])), elem_sym_dict(k, polys[1:]))


def weight_box_dict(r: int) -> Dict[int, int]:
    return {0: 1, 1 << (8 * r): -2, 2 << (8 * r): -3}


def weight_det3_dict(ra: int, rb: int, rc: int) -> Dict[int, int]:
    xa, xb, xc = 1 << (8 * ra), 1 << (8 * rb), 1 << (8 * rc)
    return {0: 1, xa + xb + xc: 2, 2 * xa: -1, 2 * xb: -1, 2 * xc: -1}


def weight_det4_dict() -> Dict[int, int]:
    x = [1 << (8 * i) for i in range(6)]
    return {
        0: 1,
        2 * x[0]: -1, 2 * x[1]: -1, 2 * x[2]: -1, 2 * x[3]: -1, 2 * x[4]: -1, 2 * x[5]: -1,
        x[0] + x[1] + x[3]: 2, x[0] + x[2] + x[4]: 2, x[1] + x[2] + x[5]: 2, x[3] + x[4] + x[5]: 2,
        2 * x[0] + 2 * x[5]: 1, 2 * x[1] + 2 * x[4]: 1, 2 * x[2] + 2 * x[3]: 1,
        x[0] + x[1] + x[4] + x[5]: -2, x[0] + x[2] + x[3] + x[5]: -2, x[1] + x[2] + x[3] + x[4]: -2,
    }


def canonical_weights_for_k(k: int) -> List[Dict[int, int]]:
    if k == 1:
        return [{0: 1}]
    if k == 2:
        return [{0: 1}, weight_box_dict(0)]
    if k == 3:
        boxes = [weight_box_dict(r) for r in range(3)]
        return [{0: 1}, weight_det3_dict(0, 1, 2)] + [elem_sym_dict(j, boxes) for j in range(1, 4)]
    if k == 4:
        boxes = [weight_box_dict(r) for r in range(6)]
        det3s = [weight_det3_dict(0, 1, 3), weight_det3_dict(0, 2, 4), weight_det3_dict(1, 2, 5), weight_det3_dict(3, 4, 5)]
        return [{0: 1}, weight_det4_dict()] + [elem_sym_dict(j, boxes) for j in range(1, 7)] + [elem_sym_dict(j, det3s) for j in range(1, 5)]
    raise ValueError(k)


def match_canonical_weight(pre_int: Dict[int, int], k: int) -> Tuple[int, int, int]:
    weights = canonical_weights_for_k(k)
    pre_keys = set(pre_int.keys())
    k0 = min(pre_keys)
    for widx, w in enumerate(weights):
        if set(w.keys()) != pre_keys:
            continue
        ratio = Fraction(pre_int[k0], w[k0])
        if ratio < 0:
            continue
        if all(Fraction(pre_int[mk], w[mk]) == ratio for mk in pre_keys):
            return widx, ratio.numerator, ratio.denominator
    raise ValueError(f"Prefactor does not match any canonical SOS weight for k={k}")


def solve_s4_rho(
    vecs_int: List[List[Dict[int, int]]],
    alphas: List[int],
    vp: Tuple[int, ...],
) -> Tuple[int, List[List[int]]]:
    npre = len(vecs_int)
    nvec = len(vecs_int[0])

    def apply_perm(poly: Dict[int, int]) -> Dict[int, int]:
        out: Dict[int, int] = {}
        for k, v in poly.items():
            ev = unpack_ev_key(k, 6)
            nev = [0] * 6
            for r in range(6):
                nev[vp[r]] = ev[r]
            nk = pack_ev_key(nev)
            out[nk] = out.get(nk, 0) + v
        return {k: v for k, v in out.items() if v != 0}

    rows_eq: List[Tuple[List[Fraction], List[Fraction]]] = []
    for i in range(min(nvec, 40)):
        mons = sorted(set().union(*(vecs_int[q][i].keys() for q in range(npre))))
        gvs = [apply_perm(vecs_int[p][i]) for p in range(npre)]
        for m in mons:
            row = [Fraction(vecs_int[q][i].get(m, 0)) for q in range(npre)]
            if any(row):
                rhs = [Fraction(gvs[p].get(m, 0)) for p in range(npre)]
                rows_eq.append((row, rhs))
    mat: List[List[Fraction]] = []
    rhss: List[List[Fraction]] = []
    for row, rhs in rows_eq:
        r = list(row)
        y = list(rhs)
        for mr, my in zip(mat, rhss):
            pc = next(j for j, x in enumerate(mr) if x != 0)
            if r[pc] != 0:
                fac = r[pc] / mr[pc]
                r = [a - fac * b for a, b in zip(r, mr)]
                y = [a - fac * b for a, b in zip(y, my)]
        if any(r):
            mat.append(r)
            rhss.append(y)
            if len(mat) == npre:
                break
    if len(mat) != npre:
        raise RuntimeError("Rank deficiency solving S4 rho!")
    R_q: List[List[Fraction]] = [[Fraction(0)] * npre for _ in range(npre)]
    for p in range(npre):
        A = [list(mr) + [my[p]] for mr, my in zip(mat, rhss)]
        for col in range(npre):
            piv = next(r for r in range(col, npre) if A[r][col] != 0)
            A[col], A[piv] = A[piv], A[col]
            pv = A[col][col]
            A[col] = [x / pv for x in A[col]]
            for r in range(npre):
                if r != col and A[r][col] != 0:
                    fac = A[r][col]
                    A[r] = [a - fac * b for a, b in zip(A[r], A[col])]
        for q in range(npre):
            R_q[p][q] = A[q][npre]
    d = 1
    for p in range(npre):
        for q in range(npre):
            d = lcm(d, R_q[p][q].denominator)
    rho = [[int(R_q[p][q] * d) for q in range(npre)] for p in range(npre)]
    for q1 in range(npre):
        for q2 in range(npre):
            s = sum(alphas[p] * rho[p][q1] * rho[p][q2] for p in range(npre))
            exp = d * d * alphas[q1] if q1 == q2 else 0
            if s != exp:
                raise RuntimeError(f"S4 orthogonality mismatch: {s} vs {exp}")
    for i in range(nvec):
        for p in range(npre):
            gv = apply_perm(vecs_int[p][i])
            comb: Dict[int, int] = {}
            for q in range(npre):
                rq = rho[p][q]
                if rq == 0:
                    continue
                for k, v in vecs_int[q][i].items():
                    comb[k] = comb.get(k, 0) + rq * v
            comb = {k: v for k, v in comb.items() if v != 0}
            lhs = {k: d * v for k, v in gv.items()}
            if lhs != comb:
                raise RuntimeError(f"S4 equivariance mismatch at row {i} part {p}")
    return d, rho


# --- Compact Lean 4 Emitters ---

def write_lean_checked(path: Path, lines: List[str]) -> int:
    text = "\n".join(lines) + "\n"
    phys = text.splitlines()
    assert phys and phys[0] == "module", f"{path.name} missing leading `module` header!"
    if len(phys) > MAX_LINES_PER_FILE:
        raise RuntimeError(f"Line limit exceeded: {path.name} has {len(phys)} > {MAX_LINES_PER_FILE} lines!")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    return len(phys)


def fmt_int_compact(c: int) -> str:
    """Compact signed integer literal (parens only when negative — saves 70+ MiB over `(c : Int)`!)."""
    return str(c) if c >= 0 else f"({c})"


def fmt_poly_compact(terms: Sequence[Tuple[int, int]]) -> str:
    if not terms:
        return "[]"
    return "[" + ",".join(f"({k},{fmt_int_compact(c)})" for k, c in terms) + "]"


def emit_chunked_list_def(
    lines: List[str],
    name: str,
    elem_ty: str,
    formatted_items: Sequence[str],
    chunk_size: int = 128,
    per_line: int = 16,
    is_private: bool = False,
) -> None:
    vis = "private " if is_private else ""
    if len(formatted_items) <= chunk_size:
        if not formatted_items:
            lines.append(f"{vis}def {name} : List ({elem_ty}) := []")
            return
        lines.append(f"{vis}def {name} : List ({elem_ty}) := [")
        for i in range(0, len(formatted_items), per_line):
            grp = formatted_items[i : i + per_line]
            comma = "," if i + per_line < len(formatted_items) else ""
            lines.append(" " + ",".join(grp) + comma)
        lines.append("]")
        return
    sub_names = []
    for c_start in range(0, len(formatted_items), chunk_size):
        cid = c_start // chunk_size
        sname = f"{name}_c{cid}"
        chunk = formatted_items[c_start : c_start + chunk_size]
        lines.append(f"{vis}def {sname} : List ({elem_ty}) := [")
        for i in range(0, len(chunk), per_line):
            grp = chunk[i : i + per_line]
            comma = "," if i + per_line < len(chunk) else ""
            lines.append(" " + ",".join(grp) + comma)
        lines.append("]")
        sub_names.append(sname)
    lines.append(f"{vis}def {name} : List ({elem_ty}) := [{','.join(sub_names)}].flatten")


def emit_nat_tree_defs(chunks: Sequence[int], prefix: str, max_leaf_block: int = 128) -> Tuple[List[str], str]:
    defs: List[str] = []
    sub_idx = 0

    def rec(lo: int, hi: int, top: bool = False) -> str:
        nonlocal sub_idx
        if hi - lo == 1:
            return f"NatTree.leaf 0x{chunks[lo]:x}"
        mid = lo + (hi - lo) // 2
        if not top and (hi - lo) <= max_leaf_block:
            def inline(a: int, b: int) -> str:
                if b - a == 1:
                    return f"NatTree.leaf 0x{chunks[a]:x}"
                m = a + (b - a) // 2
                return f"NatTree.node ({inline(a, m)}) ({inline(m, b)})"
            name = f"{prefix}_sub_{sub_idx}"
            sub_idx += 1
            defs.append(f"def {name} : NatTree := {inline(lo, hi)}")
            return name
        return f"NatTree.node ({rec(lo, mid, False)}) ({rec(mid, hi, False)})"

    return defs, rec(0, len(chunks), top=True)


def emit_chunked_btree(
    lines: List[str],
    def_name: str,
    elem_ty: str,
    leaf_exprs: Sequence[str],
    leaf_group: int = 16,
) -> None:
    n = len(leaf_exprs)

    def build_expr(lo: int, cnt: int) -> str:
        if cnt <= 1:
            return f"BTree.leaf ({leaf_exprs[lo]})"
        h = cnt // 2
        return f"BTree.node ({build_expr(lo, h)}) ({build_expr(lo + h, cnt - h)})"

    sub_counter = [0]

    def build_chunked(lo: int, cnt: int) -> str:
        if cnt <= leaf_group:
            idx = sub_counter[0]
            sub_counter[0] += 1
            sname = f"{def_name}_sub_{idx}"
            lines.append(f"def {sname} : BTree {elem_ty} :=")
            lines.append(f"  {build_expr(lo, cnt)}")
            return sname
        h = cnt // 2
        left = build_chunked(lo, h)
        right = build_chunked(lo + h, cnt - h)
        return f"BTree.node ({left}) ({right})"

    top = build_chunked(0, n)
    lines.append(f"def {def_name} : BTree {elem_ty} :=")
    lines.append(f"  {top}")


def pack_band(vals: Sequence[int], W: int) -> Tuple[int, int]:
    pos = 0
    neg = 0
    for i, v in enumerate(vals):
        if v > 0:
            pos |= v << (i * W)
        elif v < 0:
            neg |= (-v) << (i * W)
    return pos, neg


def fmt_band(p: int, n: int) -> str:
    ps = f"0x{p:x}" if p else "0"
    ns = f"0x{n:x}" if n else "0"
    return f"({ps},{ns})"


def pack_band_sm160(vals: Sequence[int]) -> int:
    x = 0
    for i, v in enumerate(vals):
        if v > 0:
            assert v < (1 << 159), f"smBand160 overflow: {v.bit_length()} bits"
            x |= v << (i * 160)
        elif v < 0:
            av = -v
            assert av < (1 << 159), f"smBand160 overflow: {av.bit_length()} bits"
            x |= (av | (1 << 159)) << (i * 160)
    return x


def pack_col5(col_vals: Sequence[int], dim: int, W: int = W_M5) -> str:
    bands = []
    for b in range(5):
        lo = b * 256
        if lo < dim:
            hi = min(lo + 256, dim)
            if W == 160:
                x = pack_band_sm160(col_vals[lo:hi])
                bands.append(f"smBand160 0x{x:x}" if x else "(0,0)")
            else:
                p, n = pack_band(col_vals[lo:hi], W)
                bands.append(fmt_band(p, n))
        else:
            bands.append("(0,0)")
    return f"⟨{','.join(bands)}⟩"
