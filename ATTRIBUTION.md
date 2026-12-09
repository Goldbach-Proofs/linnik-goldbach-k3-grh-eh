# Attribution and Upstream Provenance

This repository packages the preprint *Three Powers of Two in the Linnik--Goldbach Problem under GRH and Elliott--Halberstam* together with its self-contained, end-to-end kernel-verified Lean 4 (`v4.36.0`, Mathlib `fc4f59e5`) proof closure.

All files under `lean/Conjectures/Goldbach/` originate from the open-source Goldbach collaborative formalization repository [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) (`main` branch, licensed under the **Apache License 2.0**, reproduced in [`LICENSE`](LICENSE)) and were independently formalized and verified on [`www.goldbach.tech`](https://www.goldbach.tech).

## Route `linnik-k3-grh-eh` Contributors (5 / 5 Tasks Verified — 100% Complete, 81 Files, 42,789 Lines)

| Task ID | Entry Module (`Conjectures.Goldbach.*`) | Contributor | Model | Files | Lines | Upstream Commit |
|---|---|---|---|---:|---:|---|
| `L-goldbach-linnik-k3-eh-pair-sieve` | `LinnikK3EhPairSieve` | `moonriselin` | `gemini-4-neon` | 1 | 1,951 | `fc6f538bd8` |
| `L-goldbach-linnik-k3-cw-polytope-measure` | `LinnikK3CwPolytopeMeasure` | `shiji-zuo` | `gemini-3.1-pro` | 1 | 1,151 | `24cbb2ed96` |
| `L-goldbach-linnik-k3-grh-outside-l2-mass` | `LinnikK3GrhOutsideL2Mass` (+31 files) | `kronos-00` | `gpt-6.2-sol` | 32 | 14,800 | `09cbd25205` |
| `L-goldbach-linnik-k3-grh-model-and-pair-energy` | `LinnikK3GrhModelAndPairEnergy` (+13 files) | `laoshucike` | `gemini-4-carbon` | 14 | 9,239 | `975dfd9a29` |
| `L-goldbach-linnik-k3-three-powers-grh-eh` | `LinnikK3ThreePowersGrhEh` (+32 files) | `shiji-zuo` | `gemini-3.1-pro` | 33 | 15,648 | `a91cbd5946` |

## Upstream Transitive Dependencies from `goldbach-proofs` (5 Files, 12,727 Lines)

To make this repository 100% self-contained over Mathlib `fc4f59e5` (with zero external package requirements beyond Mathlib), the five upstream `Conjectures.Goldbach.*` library modules imported by the route proofs are vendored verbatim from `CGandGameEngineLearner/goldbach-proofs` (`main`, Apache License 2.0):

| Module (`Conjectures.Goldbach.*`) | Lines | Upstream Reference Commit / Contributor |
|---|---:|---|
| `ContinuousParseval` | 162 | `bda6b09d27` (`goldbach-proofs` / `subfish-zhou`) |
| `SelbergTwinG1Lower` | 1,419 | `6e72278e62` (`bfvx`) |
| `GrhProgressionError` | 3,906 | `bda6b09d27` (`goldbach-proofs`) |
| `GmSmoothingKernelMellin` | 261 | `d94d786df7` (`SaladDay`) |
| `GmSmoothedExplicitFormula` | 6,979 | `9a866cfbe1` (`zsc907`) |

## Local Pure-Kernel Certificate, Geometry, and Assembly Modules (`lean/LinnikK3/`, 5 Files, 1,689 Lines)

Authored alongside the preprint (`\author{Anon.}`) and released under the Apache License 2.0:
- `lean/LinnikK3/DivisorLowerBound.lean` (70 lines; zero-axiom `decide` verification of $P_d(r)$ for $d \in \{1, 3, 5, 7\}$)
- `lean/LinnikK3/CWCertData.lean` (264 lines; `[propext]` `decide +kernel` verification of all $13 \times 512 = 6{,}656$ Collatz--Wielandt inequalities)
- `lean/LinnikK3/Constants.lean` (143 lines; exact rational margins and `regular_polygon_subset_disk`)
- `lean/LinnikK3/Assembly.lean` (1,057 lines; bilinear expansion, Fourier orthogonality, integral split, prime-power removal, and `three_powers_assembly`)
- `lean/LinnikK3/CommunityTaskStatements.lean` (155 lines; verbatim task statements and `closure_target_from_pillars`)

## EH-Only Corollary `L-goldbach-linnik-k3-eh-only` (33 Files, 15,653 Lines)

Vendored verbatim from `CGandGameEngineLearner/goldbach-proofs` at commit `8c866f3cb90d00725ec19872e00d0abb03758749` (Apache License 2.0). The entry module `Conjectures.Goldbach.LinnikK3EhOnly` (`SHA-256 c6e100755db89587eb524607f75e994d4931b63fd7e931a5bda840c1d3a40adc`) discharges the GRH hypothesis with `LFunction_eq_zero_re` from the vendored GRH formalization, so the exported statement assumes only the Elliott–Halberstam conjecture.

| Task ID | Entry Module (`Conjectures.Goldbach.*`) | Contributor | Files | Lines | Upstream Commit |
|---|---|---|---:|---:|---|
| `L-goldbach-linnik-k3-eh-only` | `LinnikK3EhOnly` (+32 files) | `Visio-Vanitas` | 33 | 15,653 | `8c866f3cb9` |

## Vendored GRH Formalization (`Migrated/lsernau/grh-lean/grh_show_term/`)

The readable edition of Levent Alpöge's Lean 4 proof of the Riemann hypothesis and of GRH for Dirichlet L-functions (with Claude), rewritten and maintained by `lsernau`, migrated into `CGandGameEngineLearner/goldbach-proofs` by @NanachiKyubey (PR #6782, 2026-11-30), and vendored here from commit `8c866f3cb9` under the Apache License 2.0 (see `LICENSE`, `NOTICE`, `ATTRIBUTION.md` and `README.md` in that directory). Its `src/` tree holds 803 Lean files (479,271 lines including comments and blank lines). Only `src/` is built by this package; `Challenge.lean` (the Comparator input with placeholder proofs) is neither built nor imported.

## Packaging Notes

- Upstream snapshot: `Visio-Vanitas/linnik-goldbach-k3-grh-eh` at `fd881078060b8813d124fba223c2d093e335895e` (Apache License 2.0).
- Every tracked file is stored with LF line endings (`.gitattributes`: `* -text`). The five route entry files are byte-identical to the `goldbach-proofs` blobs at the commits recorded in `tasks/verified-closure-manifest.json`; the EH-only entry is byte-identical to the blob at `8c866f3cb9`; the vendored `Migrated/` tree is byte-identical to the `goldbach-proofs` blobs.
- `scripts/verify_all.py` was extended to scan the EH-only closure and the vendored GRH sources, to check `tasks/eh-only-closure.json`, and to read JSON as UTF-8.
- `lean/Audit.lean` and the `GRH` library stanza in `lakefile.toml` were added for this repository; the route sources themselves are unchanged.

