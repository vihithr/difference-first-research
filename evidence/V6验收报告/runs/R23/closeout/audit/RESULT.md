# V6R23Close 独立复查结论（主代理执行，非承研组自查）

对象：`plan_v6\runs\R23\closeout\Audit.lean`（只 import 收尾总入口 `MathlibEnv.V6R23Close`）。
命令（在 `lean`）：

```powershell
lake build MathlibEnv.V6R23Close
lake env lean ..\plan_v6\runs\R23\closeout\Audit.lean
```

结果：**均 exit 0**。日志 `logs/audit_final5.log`（审计，375 行 / 50 条 `#print axioms`）、
`logs/build_entry_budget.log`（整包构建，18349 jobs）。

## 1. 复查方法

1. 每条主结论除 `#check` 外，另写**显式目标类型**的 `example`，把实际定理作为该类型的项交出去。
   这不是比对文本，而是让内核重新检查：量词顺序、假设、常数只要有一处被改，`example` 就无法通过。
2. 29 个 `example`（附件 7 + E 增量 5 + A 组 8 + E 分析 3 + B/C/D/E 回归），50 条 `#print axioms`。
3. 49 条打印 `depends on axioms: [propext, Classical.choice, Quot.sound]`；
   1 条（`SyncCapacityTarget`）是 `def`，无公理输出。未见 `sorryAx` 或其它公理。
4. 谓词展开核对：`ReadheadR` / `FamilyReadheadR` / `SyncMachineLower` / `SyncBlockFamily` /
   `SyncCapacityTarget` 逐条展开到定义体，确认**额外假设没有藏在定义里**——
   `ReadheadR` 只含 `∃ c : Finset → Finset → ℝ` 与双层 Walsh 展开等式；
   `EnergyGeneric.stepLoss_zero/stepLoss_two` 的前提是显式的 `QIsStationary` 与
   `QU`/`QAdvance` 递推等式，不是包在定义里的隐藏条件。

## 2. 逐条核对结论

| 对象 | 细分 | 结论 |
|---|---|---|
| `ExtraReview.sharpA` | 任意 `Φ`、二阶 `< 202 − 1/40`、无 hdist 假设 | PASS |
| `ExtraReview.bound_alg` | 中间代数界 `H ≥ 17799/52355`（有理参数版） | PASS |
| `ExtraReview.missedMI` | 同一估计器、同一固定任务、`∀k≥1`（`[NeZero k]`） | PASS |
| `PathWeights.signed_and_mass` | 末态分组的符号联合质量与边缘质量 | PASS |
| `PathWeights.wordScore_eq` | 任意 **实值** 状态读头的得分展开 | PASS |
| `Energy.total_loss` / `lower_of_loss` | 逐步损失 → 带旗标全窗口下界 | PASS（逐步界是显式假设参数） |
| `EnergyGeneric.half_preMass_sq` | 平稳链上的双字母平方项恒等式 | PASS |
| `EnergyGeneric.stepLoss_zero` | 首步 `QU` 版能量恒等式 | PASS |
| `EnergyGeneric.stepLoss_two` | 后续 `QAdvance` 版能量恒等式 | PASS |
| `EnergyGeneric.energy_telescope` | `E M = E 0 − ∑_{t<M} L t` | PASS |
| `EnergyBudget.sealBudget` | `∑_{t<n} 封块损失 = n − W` | PASS |
| `EnergyBudget.sealLoss_nonneg/_le_one` | 封块损失界 | PASS |
| `EnergyBudget.Davg_mul_syncPi_fresh/_wait/_run` | 静止律质量常数 | PASS |
| `EnergyBudget.sum_prefix_weight` | `∑_{Prefix n} 2^{-(|w|+1)} = n/2` | PASS |
| `EnergyBudget.Davg_sum_run` | `∑_{run} D·π = n` | PASS |
| `RealReadout.phaseScoreR_le_phaseSup` | 任意**实系数**读头 ≤ 显式相位上确界 | PASS |
| `RealReadout.scoreLagR_le_layers` | 逐滞后、独立选读头 | PASS |
| `RealReadout.real_bridge_sum_le_JdPhi` | 269 滞后求和 ≤ `JdPhi` 实数像 | PASS |
| `RealReadout.real_bridge_sum_eq_JdPhi` | 上界 **∧ 达到**（同一 `JdPhi`） | PASS |
| `RealReadout.path_sup_sum_eq_JdPhi` | 左侧**直接**是 `PathWeights.wordScore`（真实路径） | PASS |
| `RealConsequences.JdPhi_two_lt` | 任意 `Φ` 二阶 `< 202 − 1/40` | PASS |
| `RealConsequences.JdPhi_jointCodePhi_three` | 三阶 `= 12943/64` | PASS |
| `RealConsequences.JdPhi_jointCodePhi_three_eq_real_total` | 等于真实机器 269 项总分 | PASS |
| `SyncEfficiency.exists_efficient_block_strict` | **无** `SyncBlockFamily` 假设的静态存在性 | PASS |
| `SyncEfficiency.good_blocks_of_all_family` | 全称块族 → `hgood` | PASS |
| `SyncLimit.syncRateC_div_log_tendsto_of_all_lower` | `hlow` → 极限，靶型字面一致（`Iff.rfl` 闭合） | PASS（**条件**根） |
| `SyncLimit.syncRateC_div_log_tendsto` | 同上，根命名空间别名 | PASS（**条件**根） |
| R23 冻结基线回归（B/C/D/E 入口可用性） | `rotLaw_eq`、`rateC_div_log_tendsto`、`syncLam_hasSum_exact`、`syncMachine_isSyncWord` 等 | PASS |

## 3. 本轮**没有**检查的部分（如实列明）

1. **`SyncMachineLower` 不存在**：无条件 `syncRateC r / ln r → 2` **未证**，审计不接受把它写成无条件结论。
   本轮新增的 `EnergyGeneric` + `EnergyBudget` 只把该证明的**代数部分与质量常数部分**做成机检，
   组合部分（定位读头 `g` 的 `h1`/`hstep` 与逐步损失计数）仍未完成。
2. **`SyncHead.lean` 未交付**：`e-machine` 进程异常结束，落盘的 `SyncHead.lean` **无法编译**
   （`lake env lean` exit 1，日志 `e_machine/synchead_check.log`），且不含 `h1/hstep/hval`。
   已移出交付树到 `e_machine/SyncHead_WIP_notcompiling.lean`，**不参与**入口、清单与验收。
3. 实系数桥的**逐行证明**（`RealReadout` 37 条辅助引理）只做类型级与公理级复核，
   没有人工逐条推敲每一步 `linarith`/`field_simp` 参数（承研组自检 exit 0，主代理复跑 exit 0）。
4. `EnergyGeneric`/`EnergyBudget` 的 19 条引理是本轮主代理新写并复核的，
   但只覆盖**代数与质量常数**，不含同步机损失事件计数。
5. B 的 `rotJoint`–R22 相位边缘律一般联系、B.2.5 论文估计器不可能性、k≥3 非枚举；
   C.5/D 的内部引理仍未逐行；R22 旧文本差异以 `R22_ERRATA.md` 为准（本轮未重写历史报告）。
6. 只审 Lean 侧；未做文献优先权核查，未做外部数值复算。

## 4. 工程级检查

- `verify_r23close.py --all`：**9 模块 / 81 条** theorem+lemma，全部 PASS，零公理违规（`logs/verify_close_final4.log`）。
- `verify_r23close.py --keys`：**34 条**关键声明存在且类型含预期片段（`logs/keys_close_final5.log`）。
- `detect_collisions_r23.py`：`modules=78 declarations=5618 duplicates=0`（新模块并入后仍无重名）。
- 禁用词：本轮所有新文件（含注释）0 命中 `sorry/admit/axiom/native_decide/unsafe/implemented_by/extern`。
- `lake build MathlibEnv.V6R23Close`：18349 jobs，exit 0。旧工程与工具链未改动。
