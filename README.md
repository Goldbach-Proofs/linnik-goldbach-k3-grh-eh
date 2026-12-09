# Three Powers of Two in the Linnik–Goldbach Problem (K = 3) — Lean 4 Formalization

Under Dirichlet GRH and the Elliott–Halberstam conjecture, every sufficiently large even integer is a sum of two primes and three powers of two, with the quantitative bound $r_3(N,\ell(N)) \ge \frac{3}{100}N\ell(N)^3$. This repository contains the preprint, the exact rational Collatz–Wielandt certificate, and the end-to-end Lean 4 (`v4.36.0`, Mathlib `fc4f59e5`) formalization: the five route tasks (`92` files, `57,246` lines, `0` `sorry`, `0` custom axioms), the EH-only corollary (`33` files, `15,653` lines) obtained by discharging GRH with a vendored Dirichlet GRH formalization, and that vendored GRH tree.

[Preprint](paper/linnik_goldbach_k3_grh_eh.pdf) · [Route audit](lean/VerifyAll.lean) · [Extended audit](lean/Audit.lean) · [Main theorem task](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-linnik-k3-three-powers-grh-eh) · [EH-only task](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-linnik-k3-eh-only) · [Upstream snapshot `fd88107`](https://github.com/Visio-Vanitas/linnik-goldbach-k3-grh-eh/tree/fd881078060b8813d124fba223c2d093e335895e)

Alternative spellings and names: **Linnik-Goldbach problem**, **Linnik's approximation to Goldbach's conjecture**, **Goldbach–Linnik problem**.

在 Dirichlet GRH 与 Elliott–Halberstam 猜想下，每个充分大的偶数都可写成两个素数与三个 2 的幂之和，并有一致定量下界 $r_3(N,\ell(N)) \ge \frac{3}{100}N\ell(N)^3$。本仓库收录预印本、精确有理数 Collatz–Wielandt 证书与端到端 Lean 4（`v4.36.0`，Mathlib `fc4f59e5`）形式化：路线 5/5 任务（`92` 文件 / `57,246` 行，`0` `sorry`、`0` 自定义公理）、用随附 Dirichlet GRH 形式化消去 GRH 的"仅 EH"推论（`33` 文件 / `15,653` 行），以及该随附 GRH 源码树。

## Results at a glance / 主要结果

| Result | Hypothesis | Lean source |
| --- | --- | --- |
| $r_3(N,\ell(N)) \ge \frac{3}{100}N\ell(N)^3$ and $N = p_1+p_2+2^{\nu_1}+2^{\nu_2}+2^{\nu_3}$ for every sufficiently large even $N$ | Dirichlet GRH + Elliott–Halberstam | [`Conjectures.Goldbach.LinnikK3ThreePowersGrhEh`](lean/Conjectures/Goldbach/LinnikK3ThreePowersGrhEh.lean) |
| The same conclusion | Elliott–Halberstam only (GRH discharged by `LFunction_eq_zero_re` from the vendored GRH formalization) | [`Conjectures.Goldbach.LinnikK3EhOnly`](lean/Conjectures/Goldbach/LinnikK3EhOnly.lean) |
| EH $\Rightarrow C_1 = 4+\varepsilon$ Selberg prime-pair sieve | Elliott–Halberstam | [`LinnikK3EhPairSieve`](lean/Conjectures/Goldbach/LinnikK3EhPairSieve.lean) |
| Unconditional 13-angle regular 24-gon measure bound at decay rate $a = 67/200$ | none | [`LinnikK3CwPolytopeMeasure`](lean/Conjectures/Goldbach/LinnikK3CwPolytopeMeasure.lean) |
| GRH outside-$L^2$ mass on $\{\lvert z(\alpha)\rvert > 5901/10000\}$ | Dirichlet GRH | [`LinnikK3GrhOutsideL2Mass`](lean/Conjectures/Goldbach/LinnikK3GrhOutsideL2Mass.lean) |
| GRH + EH four-divisor floor, cross term and centered pair energy | Dirichlet GRH + Elliott–Halberstam | [`LinnikK3GrhModelAndPairEnergy`](lean/Conjectures/Goldbach/LinnikK3GrhModelAndPairEnergy.lean) |
| Exact rational Collatz–Wielandt certificate (13 angles × 512 cells) and four-divisor congruence floors | none (pure kernel `decide`) | [`LinnikK3.CWCertData`](lean/LinnikK3/CWCertData.lean) · [`LinnikK3.DivisorLowerBound`](lean/LinnikK3/DivisorLowerBound.lean) |

## What is proved / 证明了什么

Let
$$
\ell(N) := \left\lfloor \frac{\log\bigl(N/(16\log^2 N)\bigr)}{\log 2} \right\rfloor,
\qquad
r_3(N,\ell) := \sum_{\nu_1,\nu_2,\nu_3=1}^{\ell}
\sum_{\substack{p_1+p_2 = N-2^{\nu_1}-2^{\nu_2}-2^{\nu_3}\\ p_1,p_2\ \mathrm{prime}}}
(\log p_1)(\log p_2).
$$

**Main theorem.** Assuming Dirichlet GRH and the Elliott–Halberstam conjecture, there is $N_0$ such that for every even $N \ge N_0$,
$$
r_3\bigl(N,\ell(N)\bigr) \ge \frac{3}{100}\,N\,\ell(N)^3.
$$
In particular every sufficiently large even integer admits a representation
$$
N = p_1 + p_2 + 2^{\nu_1} + 2^{\nu_2} + 2^{\nu_3},
\qquad p_1,p_2\ \text{prime},\quad \nu_1,\nu_2,\nu_3 \ge 1.
$$

**EH-only corollary.** The same conclusion follows from the Elliott–Halberstam conjecture alone: the proof instantiates the GRH hypothesis with `LFunction_eq_zero_re` from the vendored GRH formalization.

Both hypotheses are passed as explicit Mathlib `Prop` statements (`DirichletCharacter.LFunction`, `Nat.Prime`), never as global `axiom`s. The exported theorems are therefore logical implications whose axiom footprint is a subset of `[propext, Classical.choice, Quot.sound]`.

## Why it matters / 为什么重要

The Linnik–Goldbach problem asks for the smallest $K$ such that every sufficiently large even integer is a sum of two primes and $K$ powers of two; $K=0$ is the binary Goldbach conjecture. The best values known as of 2026-12-09:

| Hypothesis | Best $K$ | Source |
| --- | --- | --- |
| none | 6 | Li–Liu, [arXiv:2610.15784](https://arxiv.org/abs/2610.15784) (2026-10); previously 8 (Pintz–Ruzsa 2020), 13 (Heath-Brown–Puchta 2002), 12 (Liu–Lü 2011) |
| Dirichlet GRH | 5 | Li–Liu, [arXiv:2610.15784](https://arxiv.org/abs/2610.15784); previously 6 (Johnston–Trudgian 2026), 7 (Heath-Brown–Puchta 2002; Pintz–Ruzsa 2003) |
| Elliott–Halberstam | **3** | this repository; previously 4 (Johnston–Trudgian, [arXiv:2605.17825](https://arxiv.org/abs/2605.17825), Theorem 3) |
| GRH + Elliott–Halberstam | **3** | this repository |

Unrefereed claims listed for completeness: Droll ([Zenodo 24658988](https://doi.org/10.5281/zenodo.24658988), 2026-11-29) and Aquila ([Hexagon 2612.00021](https://hexagonmath.org/2612.00021), 2026-12-01) state $K=4$ under GRH.

In the Pintz–Ruzsa framework the value of $K$ is governed by the constant $C_1$ in the upper bound for Goldbach representations; Johnston–Trudgian's Table 1 requires $C_1 \le 3.613$ for $K=3$, which the Elliott–Halberstam value $C_1 = 4+\varepsilon$ cannot reach. The architecture below removes that obstruction. Unconditional $K=3$ and the binary Goldbach conjecture remain open.

在 Pintz–Ruzsa 框架中，$K$ 的大小由素数对表示数上界中的常数 $C_1$ 决定；Johnston–Trudgian 的 Table 1 要求 $K=3$ 时 $C_1 \le 3.613$，而 Elliott–Halberstam 只给出 $C_1 = 4+\varepsilon$。下面的架构简化消除了这一障碍。无条件的 $K=3$ 与强哥德巴赫猜想仍然开放。

## Key architectural simplifications / 五项架构简化

- **Zero subtractions / 零减项.** Directly counts $R_3(N,\ell)$ (single monomial $z(\alpha)^3$), with no subtracted $r_2$ or $r_1$ terms.
- **Four-divisor positivity floor / 四除数纯正性下界.** Keeping only $d \in \{1,3,5,7\}$ in $\mathfrak{S}(M) = 2C_0\sum'_{d\mid M} h(d)$ yields the uniform lower bound $\frac{961}{720}C_0 > 0.88105$ across all even $N$ (no $A(2)$ fourth-moment constant, no $N \bmod 3$ case split).
- **Unweighted primes and a 13-angle 1D certificate / 无加权素数与 13 角度一维证书.** No modulo-3 prime weights, no exponent parity splitting, and only 13 non-conjugate period-1 doubling Collatz–Wielandt witnesses on $N=512$ cells certifying the regular 24-gon of circumradius $H_0 = 59/100$ at decay rate $a = 67/200 = 0.335 > 1/3$ (worst-angle proven rate $\gamma \ge 0.341343$).
- **No external fourth-moment dependency / 零外部四阶矩依赖.** The truncation $R_2 = \lfloor (N/2)^{4999/10000}\rfloor$ is closed directly from GRH + EH.
- **Relaxed level of distribution / 可松弛的分布水平.** The bare unsubtracted proof clears any $C_1 < 4.075$ ($\theta > 0.982$); the shifted variant $D^{(3)}(\alpha) = z(\alpha) - \frac{1}{10}$ with 10 explicit odd squarefree atoms clears any $C_1 < 4.282$ ($\theta > 0.934$).

## Formalization scope / 形式化范围

Route `linnik-k3-grh-eh`, 5 / 5 tasks proved on the [Goldbach platform](https://www.goldbach.tech) and merged into `CGandGameEngineLearner/goldbach-proofs`:

| # | Task ID | Paper result | Contributor / commit | Files / lines |
| --- | --- | --- | --- | ---: |
| 1 | [`L-goldbach-linnik-k3-eh-pair-sieve`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-linnik-k3-eh-pair-sieve) | Prop. 3.1 (EH $\Rightarrow C_1 = 4+\varepsilon$ Selberg sieve) | `moonriselin` (`fc6f538bd8`) | 1 / 1,951 |
| 2 | [`L-goldbach-linnik-k3-cw-polytope-measure`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-linnik-k3-cw-polytope-measure) | Prop. 4.1 (13-angle 24-gon measure bound, $a = 67/200$) | `shiji-zuo` (`24cbb2ed96`) | 1 / 1,151 |
| 3 | [`L-goldbach-linnik-k3-grh-outside-l2-mass`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-linnik-k3-grh-outside-l2-mass) | Prop. 4.2 (GRH outside-$L^2$ mass) | `kronos-00` (`09cbd25205`) | 32 / 14,800 |
| 4 | [`L-goldbach-linnik-k3-grh-model-and-pair-energy`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-linnik-k3-grh-model-and-pair-energy) | Prop. 3.2 (four-divisor floor, cross term, pair energy) | `laoshucike` (`975dfd9a29`) | 14 / 9,239 |
| 5 | [`L-goldbach-linnik-k3-three-powers-grh-eh`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-linnik-k3-three-powers-grh-eh) | **Theorem 1.1** (quantitative and existential $K=3$) | `shiji-zuo` (`a91cbd5946`) | 33 / 15,648 |
| corollary | [`L-goldbach-linnik-k3-eh-only`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-linnik-k3-eh-only) | EH-only $K=3$ (GRH discharged by `grh-lean`) | `Visio-Vanitas` (`8c866f3cb9`) | 33 / 15,653 |

The five route entry files are byte-identical to the `goldbach-proofs` blobs at the recorded commits (`tasks/verified-closure-manifest.json`); the EH-only entry is byte-identical to the blob at `8c866f3cb9` (`tasks/eh-only-closure.json`).

## Repository layout / 仓库结构

```text
.
├── paper/
│   ├── linnik_goldbach_k3_grh_eh.tex          # Manuscript source (\author{Anon.})
│   └── linnik_goldbach_k3_grh_eh.pdf          # Compiled 13-page PDF
├── arxiv-bundle/
│   └── linnik_goldbach_k3_grh_eh_arxiv.tar.gz # Isolated-compile-tested arXiv source bundle
├── lean/
│   ├── Conjectures/Goldbach/                  # 81 route files + 5 upstream deps + 33 EH-only files
│   ├── LinnikK3/                              # 5 local pure-kernel certificate, geometry and assembly modules
│   ├── VerifyAll.lean                         # Route audit: imports the route closure, prints #print axioms
│   └── Audit.lean                             # Extended audit: route + EH-only corollary + vendored GRH
├── Migrated/lsernau/grh-lean/grh_show_term/   # Vendored GRH formalization (src/ is built; Challenge.lean is not)
├── scripts/
│   ├── generate_cw_certificate.py             # Exact Fraction Collatz–Wielandt certificate generator
│   ├── cw_certificate.json                    # 13-angle × 512-cell rational witness data
│   └── verify_all.py                          # Rational certificate, TCB, import closure and SHA-256 auditor
├── tasks/
│   ├── linnik-k3-grh-eh.json                  # Published task specifications (5/5 proved)
│   ├── verified-closure-manifest.json         # SHA-256 and commit provenance for the 5 route tasks
│   └── eh-only-closure.json                   # SHA-256 and commit provenance for the EH-only corollary
├── lakefile.toml                              # Lean 4.36.0 + Mathlib fc4f59e5 configuration
├── lake-manifest.json                         # Pinned Mathlib and transitive dependency commits
├── lean-toolchain                             # leanprover/lean4:v4.36.0
├── ATTRIBUTION.md                             # Contributor and upstream license provenance
├── REPRODUCTION.md                            # Local reproduction report (build, timings, axiom audit)
├── CITATION.cff
└── LICENSE                                    # Apache License 2.0
```

## Verification & reproduction / 核验与复现

### 1. Static certificate, TCB and provenance check (seconds)

```bash
python3 scripts/verify_all.py
```

Verifies:

- all exact rational margins and the $d \in \{1,3,5,7\}$ congruence floors;
- all $13 \times 512 = 6{,}656$ Collatz–Wielandt row inequalities and degree-8 Taylor pressures in pure `fractions.Fraction`;
- `0` forbidden TCB tokens (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `@[extern]`) across all `929` `.lean` files under `lean/` and `Migrated/lsernau/grh-lean/grh_show_term/src/` (`552,241` lines);
- `0` unresolved or external non-Mathlib imports (complete self-contained closure over Mathlib `fc4f59e5`);
- exact SHA-256 digests of the 5 route entry files, the EH-only entry and the vendored GRH entry.

### 2. Lean kernel build and axiom audit

Requires [`elan`](https://github.com/leanprover/elan) (selects `leanprover/lean4:v4.36.0` from `lean-toolchain`):

```bash
lake exe cache get
lake build VerifyAll   # route closure only (92 files; GRH and EH are explicit hypotheses)
lake build Audit       # adds the EH-only corollary and the vendored GRH theorems
```

`Audit` also builds the vendored GRH tree; its README records a build time of one to two hours on 12 cores with about 24 GB of memory.

Lake has no `-j` flag: bound the number of parallel build jobs with `LEAN_NUM_THREADS` on machines with limited memory. A full local reproduction of both targets, including the axiom audit, is recorded in [`REPRODUCTION.md`](REPRODUCTION.md) (Windows 11, 32 logical cores, 31 GB: `VerifyAll` in 18 minutes at `LEAN_NUM_THREADS=1`; `Audit` in 3 h 23 min at `LEAN_NUM_THREADS=1`).

### Route axiom audit log (recorded upstream on Lean `v4.36.0`, Mathlib `fc4f59e5`, and reproduced locally)

```text
'Conjectures.Goldbach.LinnikK3EhPairSieve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.LinnikK3CwPolytopeMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.LinnikK3ThreePowersGrhEh' depends on axioms: [propext, Classical.choice, Quot.sound]
'LinnikK3.DivisorLowerBound.hit_lower_d1' does not depend on any axioms
'LinnikK3.DivisorLowerBound.hit_lower_d3' does not depend on any axioms
'LinnikK3.DivisorLowerBound.hit_lower_d5' does not depend on any axioms
'LinnikK3.DivisorLowerBound.hit_lower_d7' does not depend on any axioms
'LinnikK3.CWCertData.allWitnesses_valid' depends on axioms: [propext]
'LinnikK3.Constants.main_floor_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LinnikK3.Constants.pair_energy_ceil_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LinnikK3.Constants.net_margin_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LinnikK3.Constants.regular_polygon_subset_disk' depends on axioms: [propext, Classical.choice, Quot.sound]
'LinnikK3.three_powers_assembly' depends on axioms: [propext, Classical.choice, Quot.sound]
'LinnikK3.CommunityTasks.closure_target_from_pillars' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`lean/Audit.lean` extends this list with `Conjectures.Goldbach.LinnikK3EhOnly`, the five theorems of the vendored GRH formalization (`riemannHypothesis`, `riemannZeta_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re`, `LFunction_eq_zero_re`, `LFunction_eq_zero_re_of_isPrimitive`) and `New.grh`; the vendored GRH README records that its five theorems depend only on `[propext, Classical.choice, Quot.sound]` and were accepted by the independent checkers nanoda, con-leche and con-ron. The local reproduction in [`REPRODUCTION.md`](REPRODUCTION.md) matches every recorded line.

## Dependency boundary / 依赖边界

- The five route theorems take Dirichlet GRH and the Elliott–Halberstam conjecture as explicit hypotheses. The Lean statements are logical implications; neither conjecture is proved here.
- The EH-only corollary additionally depends on the vendored GRH formalization (Levent Alpöge with Claude; readable edition by `lsernau`; migrated into `goldbach-proofs` by @NanachiKyubey). That formalization has passed independent formal checks as recorded in its README; mathematical review is ongoing.
- `Challenge.lean` in the vendored GRH directory states the five GRH theorems with placeholders for Comparator. It is not built and nothing imports it.

## Chronology / 时间线

- **2026-12-07** — the five route tasks merged into `CGandGameEngineLearner/goldbach-proofs` `main` (`fc6f538bd8`, `24cbb2ed96`, `09cbd25205`, `975dfd9a29`, `a91cbd5946`); the checkpoint was recorded in PR #8571.
- **2026-12-07** — the EH-only corollary merged (`8c866f3cb9`).
- **2026-12-07** — upstream snapshot `fd881078060b8813d124fba223c2d093e335895e` released with the preprint, the arXiv bundle and the locally verified 92-file closure.
- **2026-12-09** — this standalone repository assembled from the pinned snapshots with the EH-only corollary and the vendored GRH tree added.

## Credits / 署名

Route contributors: `moonriselin` (`LinnikK3EhPairSieve`), `shiji-zuo` (`LinnikK3CwPolytopeMeasure`, `LinnikK3ThreePowersGrhEh`), `kronos-00` (`LinnikK3GrhOutsideL2Mass`), `laoshucike` (`LinnikK3GrhModelAndPairEnergy`); EH-only corollary: `Visio-Vanitas`; upstream dependency modules: `subfish-zhou`, `bfvx`, `SaladDay`, `zsc907`; GRH formalization: Levent Alpöge with Claude, readable edition by `lsernau`, migration by @NanachiKyubey. Complete commit-level provenance is in [`ATTRIBUTION.md`](ATTRIBUTION.md). The preprint is circulated with `\author{Anon.}`.

## References / 文献

- Yu. V. Linnik, *Prime numbers and powers of two*, Trudy Mat. Inst. Steklov. 38 (1951), 152–169; *Addition of prime numbers with powers of one and the same number*, Mat. Sb. 32(74) (1953), 3–60.
- P. X. Gallagher, *Primes and powers of 2*, Invent. Math. 29 (1975), 125–142.
- J. Y. Liu, M.-C. Liu, T. Wang, *On the almost Goldbach problem of Linnik*, J. Théor. Nombres Bordeaux 11 (1999), 133–147.
- D. R. Heath-Brown, J.-C. Puchta, *Integers represented as a sum of primes and powers of two*, Asian J. Math. 6 (2002), 535–566.
- J. Pintz, I. Z. Ruzsa, *On Linnik's approximation to Goldbach's problem, I*, Acta Arith. 109 (2003), 169–194; *II*, Acta Math. Hungar. 161 (2020), 569–582.
- J. D. Lichtman, *Primes in arithmetic progressions to large moduli, and Goldbach beyond the square-root barrier*, [arXiv:2309.08522](https://arxiv.org/abs/2309.08522).
- D. R. Johnston, T. S. Trudgian, *An update on the Linnik–Goldbach problem*, [arXiv:2605.17825](https://arxiv.org/abs/2605.17825).
- H. Li, Z. Liu, *6 powers of 2 in the Linnik–Goldbach problem*, [arXiv:2610.15784](https://arxiv.org/abs/2610.15784).

## License / 许可证

Apache License 2.0 — see [`LICENSE`](LICENSE). The vendored GRH tree keeps its own `LICENSE` and `NOTICE` under `Migrated/lsernau/grh-lean/grh_show_term/`.
