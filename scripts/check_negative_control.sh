#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Kristoffer Selberg / ProofRun Contributors
#
# Perturbed-witness negative control:
#   1. Positive control: verifies unmodified `W_zonal_14_0.lean` passes `lake env lean` (exit 0).
#   2. Negative control: sets `maxR := 0` in a temporary copy and requires `lake env lean` to
#      exit with code 1 AND report the exact `checkFactorMaxR F maxR = true ... is false`
#      diagnostic (so missing tools / exit 127 or OOM / exit 137 can never false-pass).
# Exits 0 on PASS, non-zero on FAIL. Never modifies tracked files.

set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
SRC="$REPO_ROOT/ProofrunSdpV2/A6Cos13/Witness/W_zonal_14_0.lean"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/neg_ctrl_w_zonal_14_0.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

ORIG_COPY="$TMP_DIR/orig_w_zonal_14_0.lean"
MUT_COPY="$TMP_DIR/mut_w_zonal_14_0.lean"
MUT_LOG="$TMP_DIR/mut_lean.log"

python3 - "$SRC" "$ORIG_COPY" "$MUT_COPY" <<'PY'
import re, sys
from pathlib import Path

src_text = Path(sys.argv[1]).read_text()
Path(sys.argv[2]).write_text(src_text)
perturbed, count = re.subn(r"^def maxR : Nat := \d+$", "def maxR : Nat := 0", src_text, count=1, flags=re.M)
if count != 1:
    raise SystemExit(f"Expected exactly 1 maxR definition in {sys.argv[1]}, found {count}")
Path(sys.argv[3]).write_text(perturbed)
PY

cd "$REPO_ROOT"

# 1. Positive control: unmodified witness MUST compile cleanly (exit 0)
if ! lake env lean "$ORIG_COPY"; then
  echo "FAIL: Unmodified positive-control witness failed to compile (check Lean/Lake setup)." >&2
  exit 1
fi

# 2. Negative control: mutated witness MUST fail with exact exit code 1 + expected kernel diagnostic
set +e
lake env lean "$MUT_COPY" >"$MUT_LOG" 2>&1
MUT_RC=$?
set -e

cat "$MUT_LOG"

if [ "$MUT_RC" -ne 1 ]; then
  echo "FAIL: Expected Lean exit code 1 for mutated witness, got $MUT_RC." >&2
  exit 1
fi

if ! grep -Fq "checkFactorMaxR F maxR = true" "$MUT_LOG" || ! grep -Fq "is false" "$MUT_LOG"; then
  echo "FAIL: Mutated witness exited 1 without the expected checkFactorMaxR kernel rejection diagnostic." >&2
  exit 1
fi

echo "PASS: Positive control passed (exit 0) and Lean 4 kernel rejected mutated witness (maxR := 0, exit 1) with expected diagnostic."
