# Verification Record and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proof entry point](../Solution.lean) · [Proof guide](Proof.md) ·
[Clean build & comparator log](verification/clean-build-comparator.log) ·
[Palomar static log](verification/registry.log) ·
[Input manifest](verification/sources.sha256)

This document records the clean x86-64 Linux verification run
([`docs/verification/clean-build-comparator.log`](verification/clean-build-comparator.log),
executed on 2026-12-26 UTC from `10:29:27` to `11:45:33` UTC inside a 16-vCPU,
32-GiB cgroup container from an empty `.lake/build` directory) together with
the offline static contract, manifest, and `PalomarSubmission` checks executed
on this standalone repository.

All 1,789 Lean source files (`Challenge.lean`, `Solution.lean`, `Axioms.lean`,
`scripts/Interface.lean`, and all 1,785 modules in `Kondo/`), all three
toolchain/manifest pins (`lean-toolchain`, `lakefile.toml`,
`lake-manifest.json`), and [`comparator.json`](../comparator.json) are
preserved **byte-for-byte identically** from the verified Linux snapshot.

## Observed timings and resource usage

The clean run timed `scripts/check.sh` followed immediately by
`scripts/compare.sh` with GNU `/usr/bin/time -v` and Linux cgroup accounting
(`cpu.max = 1600000 100000`, `MemoryMax = 34,359,738,368` bytes = 32 GiB),
excluding one-time Mathlib cache retrieval.

| Stage | Outcome |
| --- | --- |
| Module import graph ([`scripts/deps.py`](../scripts/deps.py)) | 1,785 `Kondo/` modules, acyclic, 0 unreachable from `Solution`; `Challenge` imports only `Mathlib` |
| Independent `Challenge` build | Built in 6.2 s; expected `sorry` warnings exclusively at the 114 statement slots |
| `Solution` and all 1,785 `Kondo/` modules | 1,786 modules built with 0 warnings |
| Axiom check ([`Axioms.lean`](../Axioms.lean)) | All 114 public theorems (and 168 named declarations) depend solely on `[propext, Classical.choice, Quot.sound]` |
| Full local declaration & interface audit ([`scripts/Interface.lean`](../scripts/Interface.lean)) | 1,786 `Solution` modules; **15,501 kernel declarations** audited (12,701 theorems, 2,479 definitions); exact theorem types match all 114 statement slots; **195 `Challenge` model declarations** audited (13 theorems, 182 definitions); all **181 named model declarations** agree |
| Dual-kernel `lake comparator` ([`scripts/compare.sh`](../scripts/compare.sh)) | Pinned `con-ron --jobs=2 --verified` (SHA-256 `ef724495...`) accepted **79,244 exported declarations**; Lean 4.36.0 default kernel independently accepted `Solution` (`Your solution is okay!`) |
| Combined clean run (`check.sh` + `compare.sh`) | Exit status `0`; elapsed wall time `4,566 s` (`1:16:05` reported by GNU `time`); user `3,515.56 s`, system `539.30 s`; single-process peak RSS `8,008,536 KiB` (`7.64 GiB`); cgroup peak RAM `26,135,343,104` bytes (`24.34 GiB`) |

## Pinned environment and SHA-256 fingerprints

| Item | Checked value |
| --- | --- |
| Verification platform | x86-64 Linux, 16 vCPU, 32 GiB cgroup limit (`MemoryMax = 34359738368`) |
| Lean | `4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Lake | `5.0.0-src+611c117` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| `con-ron` binary SHA-256 | `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` |
| `LICENSE` SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` (verbatim Apache-2.0, 11,358 bytes) |
| `lean-toolchain` SHA-256 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lakefile.toml` SHA-256 | `1b5b25eb0c04df14fa086430111ff421bfa7cdc0d3fc6ce930187fccc9762535` |
| `lake-manifest.json` SHA-256 | `8e5f922695bd53cf1e1caba35c8f6bc3afa0506046926354d0e56fec93dac6e2` |
| `Challenge.lean` SHA-256 | `e1ef5df4d9baa52bbfcea6f893f9d3405ecc9a335f52ddb7ca16723e0932da4c` |
| `Solution.lean` SHA-256 | `55fe6c223a565790af9f6d42164315bf38b39eac794708c27f6654404a1bf387` |
| `comparator.json` SHA-256 | `b3aee68d3939ec9a4adc7ad739d449c502e261d4f3c465f27ed8c8d7c34b67ab` |
| `Kondo/*.lean` sorted list SHA-256 | `8f7d583c6c5faaf23aeaea94f8c4c21f802c37d0fca838b0d5560acec6bd2edf` |
| `Lean SHA256` (all 1,789 `.lean` files) | `1c6878d7641d995a73502231fcb2da15e07f1a6838f0720330b13c91f4537acf` |
| `Inputs SHA256` (1,802 verification inputs) | `dbc965fbda525393e322f44f93763b77d90a33021090cf48b8e5f2f8bb6676d0` |
| Lean source inventory | 1,789 files, 116,900 physical lines, 4,018,303 bytes; every file starts with `module`; longest file `Challenge.lean` at 990 lines |
| `Challenge.lean` | 990 physical lines, 73,050 bytes; sole import `public import Mathlib`; 114 `by sorry` slots |

Every file SHA-256 in the middle block above matches the pre-build digest header
recorded at lines 8–16 of
[`docs/verification/clean-build-comparator.log`](verification/clean-build-comparator.log).
The manifest [`docs/verification/sources.sha256`](verification/sources.sha256)
lists all 1,802 verification inputs in path order: all 1,789 `.lean` files plus
the 13 support files (`.github/workflows/palomar-preflight.yml`,
`CITATION.cff`, `LICENSE`, `comparator.json`, `formalization.yaml`,
`lake-manifest.json`, `lakefile.toml`, `lean-toolchain`, `scripts/check.py`,
`scripts/check.sh`, `scripts/compare.sh`, `scripts/deps.py`, and
`scripts/honey_grid.py`). Documentation, logs, and `.gitignore` are excluded
from `Inputs SHA256`.

## PalomarSubmission static checks

Using a clean checkout of
[`PalomarRegistry/PalomarSubmission`](https://github.com/PalomarRegistry/PalomarSubmission/tree/063828e4d5a13cb3a5f7a5f853b3c320e2d980dc)
at commit `063828e4d5a13cb3a5f7a5f853b3c320e2d980dc`, we ran its metadata
validator (`submission_contract.py`), source inspector
(`source_requirements.py`), comparator and license checks, and live ORCID
validation (`orcid_validation.py`, verified `2026-12-26T17:34:54Z`). As
recorded in [`docs/verification/registry.log`](verification/registry.log), all
static checks passed: `v0.4` metadata (`original`, `substantive-development`),
ORCID `0009-0002-7439-7066`, arXiv (`math-ph`, `cond-mat.str-el`) and MSC2020
(`82B10`, `82B20`) classifications, 114 targets and 173 definitions with 3
standard axioms and no `external_kernels` in `comparator.json`, verbatim
official Apache-2.0 `LICENSE` (`cfc7749b96...`), 9 pinned Mathlib packages,
and 1,789 `module` Lean files with `Challenge.lean` (990 lines, 73,050 bytes,
sole import `Mathlib`) within Palomar's 1,000-line / 100-KiB hard cap.

## Reproducing from a fresh checkout

```sh
python3 -B scripts/check.py --manifest
lake exe cache get
bash scripts/check.sh
CON_RON=/absolute/path/to/pinned/con-ron bash scripts/compare.sh
```

`scripts/compare.sh` requires Linux, `bubblewrap`, and the pinned `con-ron`
binary (`v4.37.0-rc2`, SHA-256 `ef724495...`) from Palomar's checker manifest;
it writes a temporary comparator configuration enabling
`con-ron --jobs=2 --verified` while leaving the committed `comparator.json`
free of `external_kernels`.

On GitHub Actions,
[`.github/workflows/palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml)
invokes the official `PalomarRegistry/PalomarSubmission` workflow pinned at
`063828e4d5a13cb3a5f7a5f853b3c320e2d980dc`. Because the 16-vCPU clean build
reached `24.34 GiB` cgroup peak memory (while single-process peak RSS was
`7.64 GiB`), full mechanical replay is tuned for 32-GiB runners such as
Palomar's `palomar-namespace-16x32-v1`, whereas `mode=preflight` validates
metadata and sources on `palomar-standard-v1`. Hosted Palomar Registry
acceptance, Verso HTML rendering, advisory `nanoda` replay, and independent
peer review are outside the scope of this local verification record.
