# `proofrun-sdp-v2`

Conditional Lean 4 + Mathlib (`v4.36.0`) kernel-checked Lasserre level-2 (four-point) rounded-factor SDP certificate framework for spherical-code upper bounds, including the 138-block certificate for `A(6, arccos 1/3) <= 33` (conditional on `ZonalPSD 6 cfg6_cos13`) and the unconditional sharp octahedron bound `A(3, pi/2) <= 6`.

## Toolchain, Layout & Verified Build

- **Release Version:** `v2.0.0` (matches `version = "2.0.0"` in [`lakefile.toml`](lakefile.toml), denoting the v2 chunked 80-bit lower-triangular factor encoding).
- **Lean Toolchain:** `leanprover/lean4:v4.36.0` (exact pinned release in [`lean-toolchain`](lean-toolchain)).
- **Mathlib:** `v4.36.0` (pinned commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in [`lake-manifest.json`](lake-manifest.json); fetch prebuilt `.olean` cache via `lake exe cache get`).
- **Foundations:** Pure kernel reduction (`decide +kernel`) over standard Lean 4 foundations (`[propext, Classical.choice, Quot.sound]`) only — no `sorry`, no `native_decide`, no `Lean.ofReduceBool`, no `Lean.trustCompiler`, no custom axioms, and no `@[extern]` escapes.
- **Repository Structure:** Leading `module` header on all `2,796` library Lean modules (`2,795` modules in the `Solution` import closure plus the standalone leaf module `ProofrunSdpV2.HoulbergBridge`; plus optional helper scripts `scripts/verify_axioms.lean` and `examples/TomarV3Adapter.lean` outside `lakefile.toml` roots), every file `<= 10,000` lines (max `6,346` lines), total unpacked tracked source `~431.2 MiB` (`< 500 MiB`), and compact 80-bit lower-triangular `ChunkedTriFactor` witness encoding.
- **Build Targets:** Default `lake build` (`defaultTargets = ["Solution"]`) compiles `2,795` project modules (`Solution` and its full dependency closure). To verify every module including the standalone Tomar/Houlberg bridge, run `lake build Solution ProofrunSdpV2.HoulbergBridge`.
- **Verified Clean From-Scratch Build:** All `2,795` modules of `Solution` plus standalone `ProofrunSdpV2.HoulbergBridge` were compiled cleanly from source on a `2× AMD EPYC 7662` Linux host (`122.4` effective vCPUs, `1,360.25 GiB` cgroup RAM, observed peak `1,261.89 GiB`, pristine Mathlib `v4.36.0` commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) from commit `0940c2e27e6c28a29bb541ec1759cdf1aea685af` (`git archive` SHA-256 `b566c5f0a5f881d3b0d9a3056bdf02dd21ff851fff797911f4c9317f667e250a`; all `2,795` `.lean` files in `Solution`, `lakefile.toml`, `lake-manifest.json`, and `lean-toolchain` are byte-identical in `v2.0.0`, while `ProofrunSdpV2/HoulbergBridge.lean` received a license-header comment update and was independently rebuilt and axiom-checked). Total wall clock across staged scheduler resumes/retries through final replay was `5h 48m 02s`, followed by an unconditional `lake build` (`11,094` jobs, `exit 0` in `9.4s`), `#print axioms` verification (`[propext, Classical.choice, Quot.sound]` only across all headline theorems and bridge theorems), and a perturbed-witness negative control (`W_zonal_14_0` with `maxR := 0`, rejected with `exit 1` in `3.54s`).
- **Companion Paper & Exact Rational Certificate:** [`krisselberg/spherical-code-a6-cert` `v1.0.0`](https://github.com/krisselberg/spherical-code-a6-cert/releases/tag/v1.0.0) and [companion manuscript PDF](https://github.com/krisselberg/spherical-code-a6-cert/blob/v1.0.0/paper/manuscript.pdf) (also deposited on HAL as `hal-05913130`, currently awaiting moderation). The companion release verifies the exact rational `3399/100` dual certificate in Julia/Arb; this Lean 4 repository checks rounded lower-triangular factors with kernel-certified residual bounds closing `A(6, arccos 1/3) <= 33`.

## Release Scope & Honesty

This repository is a **conditional Lean 4 GitHub release** (not a standalone unconditional submission).

- **Unconditionally proved in Lean 4 + Mathlib (`v4.36.0`):**
  1. Complete real geometric Lasserre level-2 weak-duality bridge over `EuclideanSpace ℝ (Fin n)` (`ProofrunSdpV2/RealLasserre.lean` and `ProofrunSdpV2/LasserreBridge.lean`), with all 24 fields of `VerifiedLasserreCert` (14 data/function fields and 10 proof-obligation fields) consumed by `spherical_code_bound_of_verified_cert`.
  2. Complete soundness and carry-freedom theorems for all Boolean checkers (`PackedBand`, `SparseKernel`, `SparseKernel5`, `PolyAndS4`, `S4Invariance`, `ZonalEvalBridge`, `ZonalContract`, `AssemblyBridge`, and `Fast*`).
  3. Sharp dim-3 octahedron bound `A(3, pi/2) <= 6` (`Solution.a3_cos90_le_6` conditional on `ZonalPSD 3 cfg3_0`, unconditional `Solution.a3_cos90_le_6_unconditional`, and tightness witness `Solution.a3_octahedron_sharp`).
  4. Dim-6 non-vacuity witness (`Solution.a6_cross_polytope_witness`: 12-point cross-polytope on `S^5`).
- **Conditionally proved in Lean 4 + Mathlib (`v4.36.0`):**
  - `Solution.a6_cos13_le_33 : ZonalPSD 6 cfg6_cos13 → ∀ C : Finset (EuclideanSpace ℝ (Fin 6)), IsSphericalCode 6 (1 / 3 : ℝ) C → C.card ≤ 33`.
  - **Explicit harmonic-analysis hypothesis & upstream interface boundary:**
    - Houlberg et al.'s published Lean theorem ([`joangorting/zonal-psd-kissing-numbers`, `src/Cos13/B6AllTwoRow.lean:357`](https://github.com/joangorting/zonal-psd-kissing-numbers/blob/main/src/Cos13/B6AllTwoRow.lean#L357)) proves the 5D case `Cos13.ZonalPSD 5 cfg543` (Lean `v4.33.1`). Their repository README reports that the 6D proof (`Cos13.ZonalPSD 6 cfg676`) is complete on Lean `v4.35.0-rc3` and pending v2.0.0 publication; because no public 6D Lean proof is published yet, `ZonalPSD 6 cfg6_cos13` remains an explicit hypothesis in `Challenge.lean` and `Solution.lean`.
    - `ProofrunSdpV2.ZonalPSD` differs slightly at the syntactic level from Tomar v3's `Cos13.ZonalPSD` (mixed inner-product slots default to `0` rather than `1` when either list is empty, odd diagonal partitions are retained in the irrep list with empty admissible row sets, and 121 diagonal `i = j` term lists in `cfg6_cos13` are reordered into multiset-equivalent order).
    - `ProofrunSdpV2.HoulbergBridge.transport676` bridges the local compatibility copy `TomarCompat.ZonalPSD 6 TomarCompat.cfg676` to `ProofrunSdpV2.ZonalPSD 6 ProofrunSdpV2.A6Cos13.cfg6_cos13`.
    - Connecting directly from Tomar v3's upstream constant `Cos13.ZonalPSD 6 Cos13.cfg676` requires one short glue adapter — provided in [`examples/TomarV3Adapter.lean`](examples/TomarV3Adapter.lean) (outside default `lake build` so this repository remains standalone without external Lake dependencies; independently kernel-checked on Lean `v4.36.0` against Tomar v3's unmodified `Cos13` modules using only `[propext, Classical.choice, Quot.sound]`) — plus toolchain alignment once Houlberg's Lean `v4.35.0-rc3` 6D proof is published.

## Building & Verifying

```bash
# 1. Raise open-file and stack limits (required for deep kernel terms and full Mathlib cache):
ulimit -n 1048576 && ulimit -s unlimited

# 2. Fetch the prebuilt Mathlib v4.36.0 .olean cache (do NOT use `lake update`):
lake exe cache get

# 3. Quick local check of the foundational library, dim-3 unconditional proof, statements, and bridge (~minutes, < 2 GiB RSS):
lake build ProofrunSdpV2 ProofrunSdpV2.A3Cos90.Proof Challenge ProofrunSdpV2.HoulbergBridge

# 4. Full build of all 2,796 modules (2,795 in Solution + standalone HoulbergBridge):
lake build Solution ProofrunSdpV2.HoulbergBridge

# 5. Print axioms for all headline theorems and bridge theorems:
lake env lean scripts/verify_axioms.lean

# 6. Run perturbed-witness negative control (Lean rejects mutated file with exit 1; wrapper exits 0):
./scripts/check_negative_control.sh
```

Note: Building the full 2,795-module `Solution` target from scratch is compute- and memory-intensive (peak `~1.26 TiB` under high-concurrency Linux scheduling; `~5h 48m` on 122 vCPUs) and should be run on a high-memory workstation or cloud server with `ulimit -n 1048576 && ulimit -s unlimited`. The Python scripts in `cli/` are standalone regeneration and Linux cgroup wave-scheduling helpers (not part of the Lean kernel trust boundary); any staged build must always conclude with an unconditional `lake build Solution ProofrunSdpV2.HoulbergBridge`.

## Licensing & Third-Party Attribution

Original Lean 4 code, generators, verification scripts, and documentation in this repository are Copyright (c) 2026 Kristoffer Selberg / ProofRun Contributors and licensed under the [Apache License, Version 2.0](LICENSE), **except** for the third-party adapted material documented in [`NOTICE`](NOTICE):

- Namespace `TomarCompat` in [`ProofrunSdpV2/HoulbergBridge.lean`](ProofrunSdpV2/HoulbergBridge.lean) and the 490-key, 22,533-term 6D zonal polynomial table in `ProofrunSdpV2/HoulbergBridge.lean` and [`ProofrunSdpV2/A6Cos13/ZonalCfg.lean`](ProofrunSdpV2/A6Cos13/ZonalCfg.lean) are adapted from [`tejasvi/kissing-numbers-lasserre` (v3)](https://github.com/tejasvi/kissing-numbers-lasserre/releases/tag/v3), Copyright (c) 2026 Tejasvi S. Tomar, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode.en). See [`NOTICE`](NOTICE) for the exact scope and list of modifications.
