# 复现报告 / Reproduction Report

**仓库 / Repository:** [Goldbach-Proofs/linnik-goldbach-k3-grh-eh](https://github.com/Goldbach-Proofs/linnik-goldbach-k3-grh-eh)
**日期 / Date:** 2026-12-09（北京时间）
**复现者 / Reproducer:** CGandGameEngineLearner（DeepSeek Harness 会话，Windows 本机）
**源码树 / Source tree:** `main` 的 `04513a4`；本次复现期间只改了 `lean/Audit.lean`（多审计三条 GRH 定理）与 `scripts/verify_all.py`（`--lean` 模式），两者随本报告一并提交。路线与"仅 EH"推论的 Lean 源码未改动。

结论：**`lake build VerifyAll` 与 `lake build Audit` 均构建成功**；`#print axioms` 输出的 39 条声明全部只依赖 `[propext, Classical.choice, Quot.sound]`（或零公理），与上游记录逐条一致。

## 1. 复现范围 / Scope

| 步骤 | 目标 | 规模 |
| --- | --- | --- |
| `lake build VerifyAll` | 路线闭包 `linnik-k3-grh-eh`（5/5 任务） | 92 个 Lean 文件（81 路线 + 5 上游依赖 + 5 本地证书/总装 + `VerifyAll`） |
| `lake env lean lean/VerifyAll.lean` | 重放 `#print axioms` | 16 条声明 |
| `lake build Audit` | 加入"仅 EH"推论（33 文件）与随附 GRH（`src/` 803 文件） | 共 20,106 个构建目标（含 Mathlib 缓存） |
| `lake env lean lean/Audit.lean` | 重放 `#print axioms` | 23 条声明 |
| `python3 scripts/verify_all.py` | 静态核验：有理数证书、TCB 记号、导入闭包、SHA-256 | 929 个 `.lean` 文件 |
| `python3 scripts/verify_all.py --lean` | 上述静态核验 + 构建 + 公理审计 | 39 条声明 |

## 2. 环境 / Environment

| 项目 | 值 |
| --- | --- |
| 操作系统 | Microsoft Windows 11 专业版 10.0.22631 (x64) |
| CPU / 内存 | 32 逻辑核 / 31.1 GB |
| Lean | v4.36.0（commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`） |
| Lake | 5.0.0-src+611c117（**没有 `-j` 选项**，并行作业数由 `LEAN_NUM_THREADS` 决定） |
| 工具链来源 | elan `leanprover/lean4:v4.36.0`，本机是指向 `C:\Users\Administrator\AppData\Local\pnp-lean-toolchains\lean-4.36.0-windows` 的 junction |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`（`lake exe cache get`） |
| 并行度 | VerifyAll `LEAN_NUM_THREADS=1`；Audit 先试 `4`（失败），再 `1`（成功） |

## 3. 命令与结果 / Commands and results

```bash
lake exe cache get
lake build VerifyAll                  # LEAN_NUM_THREADS=1
lake env lean lean/VerifyAll.lean     # LEAN_NUM_THREADS=2
lake build Audit                      # LEAN_NUM_THREADS=1
lake env lean lean/Audit.lean         # LEAN_NUM_THREADS=2
python3 scripts/verify_all.py
python3 scripts/verify_all.py --lean --lean-threads 2
```

| 步骤 | `LEAN_NUM_THREADS` | 退出码 | 耗时 | 备注 |
| --- | --- | --- | --- | --- |
| `lake build VerifyAll` | 1 | 0 | 1,107.4 s（17:43:35 → 18:02:02） | 本次新编 67 个目标；工作区进度 18249/18255 → 18430/18434 |
| `lake env lean lean/VerifyAll.lean` | 2 | 0 | 11.4 s | 16 条声明 |
| `lake build Audit`（第一次） | 4 | 1 | 327.8 s（18:27:46 → 18:33:14） | 4 处 `failed to read file`（内存不足） |
| `lake build Audit`（重试） | 1 | 0 | 12,207.0 s（18:33:14 → 21:56:41） | 新编 592 个目标；进度 18421/20039 → 20102/20106 |
| `lake env lean lean/Audit.lean` | 2 | 0 | 12.7 s | 23 条声明 |
| `lake build Audit`（扩充 `Audit.lean` 后增量重建） | 2 | 0 | 增量 | 多审计三条 GRH 定理 |
| `python3 scripts/verify_all.py` | — | 0 | — | 929 个文件、552,241 行、0 禁用记号、0 外部导入、SHA-256 全部匹配 |
| `python3 scripts/verify_all.py --lean --lean-threads 2` | 2 | 0 | — | `all 39 printed theorems depend strictly on standard axioms` |

说明：本次运行不是从零开始——此前一次默认并行度的尝试已经编过 49 个路线目标（随后因内存不足中断），所以 `VerifyAll` 这一步只新编了剩下的 67 个目标；结束时 18,434 个目标全部是最新的，两个审计文件都从源码重新精化并打印了公理足迹。随附 GRH 树同理（4 作业那次编过一部分，1 作业重试补齐）。

## 4. 公理审计输出 / `#print axioms` output

### `lean/VerifyAll.lean`（16 条，与上游记录逐条一致）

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

### `lean/Audit.lean`（共 23 条；下面是路线 16 条之外新增的 7 条）

```text
'Conjectures.Goldbach.LinnikK3EhOnly' depends on axioms: [propext, Classical.choice, Quot.sound]
'riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
'riemannZeta_eq_zero_re' depends on axioms: [propext, Classical.choice, Quot.sound]
'LFunction_ne_zero_of_half_lt_re' depends on axioms: [propext, Classical.choice, Quot.sound]
'LFunction_eq_zero_re' depends on axioms: [propext, Classical.choice, Quot.sound]
'LFunction_eq_zero_re_of_isPrimitive' depends on axioms: [propext, Classical.choice, Quot.sound]
'New.grh' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`Audit.lean` 同时用 `#check` 打印了类型。"仅 EH"推论的 `#check` 输出（原文）：

```text
Conjectures.Goldbach.LinnikK3EhOnly : (∀ (θ A : ℝ),
    0 < θ →
      θ < 1 →
        0 < A →
          ∃ C,
            0 < C ∧
              ∀ (X : ℕ),
                3 ≤ X →
                  ∀ (a : ℕ → ℕ),
                    (∀ (d : ℕ), 1 ≤ d → (a d).Coprime d) →
                      ∑ d ∈ Finset.Icc 1 ⌊↑X ^ θ⌋₊,
                          |↑{p ∈ Finset.Icc 1 X | Nat.Prime p ∧ p % d = a d % d}.card -
                              ↑(Finset.filter Nat.Prime (Finset.Icc 1 X)).card / ↑d.totient| ≤
                        C * ↑X / Real.log ↑X ^ A) →
  ∃ N₀,
    64 ≤ N₀ ∧
      ∀ (N : ℕ),
        N₀ ≤ N →
          Even N →
            have ℓ := ⌊Real.log (↑N / (16 * Real.log ↑N ^ 2)) / Real.log 2⌋₊;
            (3 / 100 * ↑N * ↑ℓ ^ 3 ≤
                ∑ ν₁ ∈ Finset.Icc 1 ℓ,
                  ∑ ν₂ ∈ Finset.Icc 1 ℓ,
                    ∑ ν₃ ∈ Finset.Icc 1 ℓ,
                      have M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃;
                      ∑ p ∈ Finset.Icc 1 (M - 1) with Nat.Prime p ∧ Nat.Prime (M - p),
                        Real.log ↑p * Real.log ↑(M - p)) ∧
              ∃ p₁ p₂ ν₁ ν₂ ν₃,
                Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ 1 ≤ ν₁ ∧ 1 ≤ ν₂ ∧ 1 ≤ ν₃ ∧
                  p₁ + p₂ + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ = N
```

即只假设 Elliott–Halberstam，GRH 已由随附形式化的 `LFunction_eq_zero_re` 消去。

## 5. 与上游记录对照 / Comparison with upstream records

| 记录来源 | 声明数 | 对照结果 |
| --- | --- | --- |
| 上游 README 的路线审计日志 | 16 | 逐条一致（含 4 条零公理与 `[propext]` 的 `allWitnesses_valid`） |
| 随附 GRH README（5 条定理只依赖三条标准公理） | 5 + `New.grh` | 一致 |
| 主仓 CI 验收的"仅 EH"推论（`8c866f3cb9`） | 1 | 本次复现得到 `[propext, Classical.choice, Quot.sound]` |

非标准公理：**无**。

## 6. 注意事项与限制 / Notes and limitations

- **并行度。** Lake 没有 `-j`；并行作业数由 `LEAN_NUM_THREADS` 决定。默认（32 作业）在本机会因内存耗尽而失败：Lean 读 `.olean` 时报 `failed to read file`（mmap 失败）。`Audit`（含 GRH 树）用 4 作业同样失败，降到 1 作业后成功，耗时 3 小时 23 分。
- **工具链。** 本机 `leanprover/lean4:v4.36.0` 是指向本地 pnp 构建的 junction，不是官方发行版二进制。
- **随附 GRH。** `Challenge.lean`（Comparator 输入，含占位证明）不参与构建，也没有任何文件导入它。
- **`native_decide`。** 静态扫描 929 个文件为 0 处。
- **边界。** 本报告只覆盖内核构建与公理审计。定理本身仍以 GRH 与 Elliott–Halberstam 为前提（"仅 EH"版本用随附 GRH 形式化消去 GRH）；这两个前提都不是本仓库证明的。

## 7. 本次改动 / Changes made during the reproduction

- `lean/Audit.lean`：把随附 GRH 的五条定理全部纳入审计（原先只审计 `riemannHypothesis`、`LFunction_eq_zero_re`、`New.grh`）。
- `scripts/verify_all.py`：`--lean` 模式原先依赖 `lake build` 的标准输出里出现 `#print axioms`，但 Lake 对已是最新的目标不会重放输出；现改为先 `lake build VerifyAll Audit`，再用 `lake env lean` 重新精化两个审计文件并解析输出。新增 `--lean-threads`（设置 `LEAN_NUM_THREADS`）。
