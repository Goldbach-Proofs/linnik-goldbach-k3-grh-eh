# Three Powers of Two in the Linnik--Goldbach Problem under GRH and Elliott--Halberstam

**Preprint, arXiv release bundle, exact rational Collatz--Wielandt certificate, and self-contained Lean 4 (`v4.36.0`, Mathlib `fc4f59e5`) formalization.**

This repository contains the manuscript *Three Powers of Two in the Linnik--Goldbach Problem under GRH and Elliott--Halberstam* (`\author{Anon.}`) together with the **100% end-to-end** transitive Lean 4.36.0 dependency closure (`92` Lean files, `57,246` lines, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms) built directly over Mathlib `fc4f59e5`.

---

## Main Result

Assuming Dirichlet GRH and the Elliott--Halberstam conjecture, every sufficiently large even integer $N$ satisfies
$$r_3\bigl(N, \ell(N)\bigr) \ge \frac{3}{100}\, N \ell(N)^3, \qquad \ell(N) := \left\lfloor \frac{\log\bigl(N / (16\log^2 N)\bigr)}{\log 2} \right\rfloor,$$
and in particular admits a representation
$$N = p_1 + p_2 + 2^{\nu_1} + 2^{\nu_2} + 2^{\nu_3}$$
with primes $p_1, p_2$ and positive integers $\nu_1, \nu_2, \nu_3 \ge 1$.

This improves the conditional record $K = 4$ under Elliott--Halberstam of Johnston and Trudgian (`arXiv:2605.17825v2`, Theorem 3 and Table 1), whose framework required a prime-difference sieve constant $C_1 \le 3.613$ for $K = 3$ even when assuming GRH.

### Key Architectural Simplifications
- **Zero subtractions**: directly counts $R_3(N, \ell)$ (single monomial $z(\alpha)^3$), with no subtracted $r_2$ or $r_1$ terms.
- **Four-divisor positivity floor**: keeping only $d \in \{1, 3, 5, 7\}$ in $\mathfrak{S}(M) = 2C_0 \sum'_{d \mid M} h(d)$ yields the uniform lower bound $\frac{961}{720} C_0 > 0.88105$ across all even $N$ (no $A(2)$ fourth-moment constant, no $N \bmod 3$ case split).
- **Unweighted primes & 13-angle 1D certificate**: no modulo-$3$ prime weights, no exponent parity splitting, and only $13$ non-conjugate period-$1$ doubling Collatz--Wielandt witnesses on $N = 512$ cells certifying the regular $24$-gon of circumradius $H_0 = 59/100$ at decay rate $a = 67/200 = 0.335 > 1/3$ (worst-angle proven rate $\gamma \ge 0.341343$).
- **Relaxed level of distribution**: the bare unsubtracted proof clears any $C_1 < 4.075$ ($\theta > 0.982$), and the shifted variant $D^{(3)}(\alpha) = z(\alpha) - \frac{1}{10}$ with $10$ explicit odd squarefree atoms clears any $C_1 < 4.282$ ($\theta > 0.934$).

---

## End-to-End Formalization Scope (`route_id: linnik-k3-grh-eh`, 5 / 5 Proved)

Both Dirichlet GRH and the Elliott--Halberstam conjecture are passed purely as explicit Mathlib `Prop` hypotheses (`DirichletCharacter.LFunction` and `Nat.Prime`) — never declared as global `axiom`s. All kernel-verified theorems below are therefore unconditional Lean 4 logical implications whose axiom footprint is strictly a subset of `[propext, Classical.choice, Quot.sound]`.

| # | Task ID | Paper Result | Status | Contributor / Commit | Files / Lines |
|---|---|---|---|---|---:|
| 1 | [`L-goldbach-linnik-k3-eh-pair-sieve`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-linnik-k3-eh-pair-sieve) | Prop. 3.1 (EH $\implies C_1 = 4 + \varepsilon$ Selberg sieve) | **End-to-End Lean 4 Verified** | `moonriselin` (`fc6f538bd8`) | 1 / 1,951 |
| 2 | [`L-goldbach-linnik-k3-cw-polytope-measure`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-linnik-k3-cw-polytope-measure) | Prop. 4.1 (unconditional $13$-angle $24$-gon measure bound, $a = 67/200$) | **End-to-End Lean 4 Verified** | `shiji-zuo` (`24cbb2ed96`) | 1 / 1,151 |
| 3 | [`L-goldbach-linnik-k3-grh-outside-l2-mass`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-linnik-k3-grh-outside-l2-mass) | Prop. 4.2 (GRH outside-$L^2$ mass on $\{\|z(\alpha)\| > 5901/10000\}$) | **End-to-End Lean 4 Verified** | `kronos-00` (`09cbd25205`) | 32 / 14,800 |
| 4 | [`L-goldbach-linnik-k3-grh-model-and-pair-energy`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-linnik-k3-grh-model-and-pair-energy) | Prop. 3.2 (GRH+EH four-divisor floor, cross term, centered pair energy) | **End-to-End Lean 4 Verified** | `laoshucike` (`975dfd9a29`) | 14 / 9,239 |
| 5 | [`L-goldbach-linnik-k3-three-powers-grh-eh`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-linnik-k3-three-powers-grh-eh) | **Theorem 1.1** (quantitative & existential $K = 3$ under GRH + EH) | **End-to-End Lean 4 Verified** | `shiji-zuo` (`a91cbd5946`) | 33 / 15,648 |

---

## Repository Layout

```text
.
├── paper/
│   ├── linnik_goldbach_k3_grh_eh.tex         # Complete manuscript (\author{Anon.})
│   └── linnik_goldbach_k3_grh_eh.pdf         # Compiled 13-page PDF (0 errors, 0 warnings)
├── arxiv-bundle/
│   └── linnik_goldbach_k3_grh_eh_arxiv.tar.gz # Isolated-compile-tested arXiv source bundle
├── lean/
│   ├── Conjectures/Goldbach/                 # 86 files: 81 route files + 5 upstream goldbach-proofs deps
│   ├── LinnikK3/                             # 5 local pure-kernel certificate, geometry & assembly modules
│   └── VerifyAll.lean                        # Imports all main theorems and runs #print axioms
├── scripts/
│   ├── generate_cw_certificate.py            # Exact Fraction Collatz--Wielandt certificate generator
│   ├── cw_certificate.json                   # 13-angle x 512-cell rational witness data
│   └── verify_all.py                         # Full rational cert, TCB, import closure & SHA-256 auditor
├── tasks/
│   ├── linnik-k3-grh-eh.json                 # Published task specifications (5/5 proved)
│   └── verified-closure-manifest.json        # Exact SHA-256 & commit provenance for all 5 tasks
├── lakefile.toml                             # Lean 4.36.0 + Mathlib fc4f59e5 configuration
├── lake-manifest.json                        # Pinned Mathlib & transitive dependency commits
├── lean-toolchain                            # leanprover/lean4:v4.36.0
├── ATTRIBUTION.md                            # Complete contributor & upstream license provenance
└── LICENSE                                   # Apache License 2.0
```

---

## Verification & Reproduction

### 1. Fast Static Certificate, TCB & Provenance Check

```bash
python3 scripts/verify_all.py
```

Verifies:
- All exact rational margins and $d \in \{1, 3, 5, 7\}$ congruence floors;
- All $13 \times 512 = 6{,}656$ Collatz--Wielandt row inequalities and degree-$8$ Taylor pressures in pure `fractions.Fraction`;
- `0` forbidden TCB tokens (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `@[extern]`) across all 92 `.lean` files (`57,246` lines);
- `0` unresolved or external non-Mathlib imports (complete self-contained closure over Mathlib `fc4f59e5`);
- Exact SHA-256 digest match for all 5 route entry files against `tasks/verified-closure-manifest.json`.

### 2. Full Lean 4.36.0 Kernel Build & Axiom Audit

Requires [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`):

```bash
lake exe cache get
lake build VerifyAll
```

### Local Kernel `#print axioms` Audit Log

Verified locally on Lean `v4.36.0` (Mathlib `fc4f59e5`, all 91 library modules + `VerifyAll.lean` compiled locally with exit code 0; 16/16 theorems strictly standard or zero axioms):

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

---

## Acknowledgments & License

We warmly thank the Goldbach collaborative formalization platform ([`www.goldbach.tech`](https://www.goldbach.tech) / [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs)) and community contributors **`moonriselin`** (`LinnikK3EhPairSieve`), **`shiji-zuo`** (`LinnikK3CwPolytopeMeasure`, `LinnikK3ThreePowersGrhEh`), **`kronos-00`** (`LinnikK3GrhOutsideL2Mass`), and **`laoshucike`** (`LinnikK3GrhModelAndPairEnergy`) for independently formalizing and kernel-verifying all five tasks (`5/5`, `42,789` lines across `81` modules) of route `linnik-k3-grh-eh` in Lean 4.36.0, as well as **`subfish-zhou`**, **`bfvx`**, **`SaladDay`**, **`zsc907`**, and the contributors of `GrhProgressionError` for the five upstream `goldbach-proofs` modules vendored here under the Apache License 2.0. See [`ATTRIBUTION.md`](ATTRIBUTION.md) for complete commit-level provenance.
