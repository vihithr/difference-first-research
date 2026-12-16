# V6R23 终审收尾｜FINAL

执行单：`plan_v6\R23\Closeout\PLAN.md`。工作目录 `<build-workspace>`，工程 `lean`
（Lean 4.36.0 + Mathlib v4.36.0）。所有数字取自本目录 `logs/` 真实输出，不以定理数量替代验收。

## 首屏：五行最终状态

| # | 交付线 | 题书目标 | **最终状态** | 真实声明（文件） | 约束/假设 |
|---|---|---|---|---|---|
| 1 | 加强项 | 任意联合双射 `J₂ < 202 − 1/40`；边缘律估计器至少一侧互信息误差 `≥ k/2` | **闭合** | `ExtraReview.sharpA`、`missedMI`、`bound_alg`（`EnergyBound/../ExtraReview.lean`） | `missedMI` 需 `[NeZero k]`；**不涵盖**能读任务间联合分布的估计器（题书允许范围）。`sharpA` 无额外假设 |
| 2 | A 路径 | 真实输入路径（`wordScore`）的读头得分进入桥 | **闭合** | `RealReadout.wordScore_eq_scoreLagR`、`path_sup_sum_eq_JdPhi`；底层 `PathWeights.signed_and_mass`、`wordScore_eq` | 无额外假设；左侧字面就是 `PathWeights.wordScore 269 ⟨268-m,_⟩` |
| 3 | A 实系数 | 实系数读头族逐滞后上确界之和 `= J_d(Φ)` | **闭合** | `RealReadout.phaseScoreR_le_phaseSup`、`scoreLagR_le_layers`、`real_bridge_sum_le_JdPhi`、`real_bridge_sum_eq_JdPhi`（上界∧达到）；后果 `RealConsequences.JdPhi_two_lt`、`JdPhi_jointCodePhi_three`、`JdPhi_jointCodePhi_three_eq_real_total` | 实系数任意实值，无有理限制；只需题面 `1 ≤ d` |
| 4 | E 机器 | 同一台 `syncMachine` 上 `∀1≤m≤KL, Λ(m) ≥ W/D`（`SyncMachineLower`） | **未证**（本轮已把其代数与质量常数两半机检） | 新增 `EnergyGeneric.stepLoss_zero/stepLoss_two/half_preMass_sq/energy_telescope`、`EnergyBudget.*`（8 条） | 缺口：组合部分——定位读头 `g` 的 `h1`/`hstep` 与逐步损失事件计数 |
| 5 | E 极限 | `syncRateC r / ln r → 2` | **条件闭合 / 无条件未证** | 条件根 `SyncLimit.syncRateC_div_log_tendsto_of_all_lower`；静态存在性 `SyncEfficiency.exists_efficient_block_strict`（**无条件**） | 条件根唯一前提是第 4 行 `SyncMachineLower` 的全称版；`hgood` 已机检消去（不是换名） |

一句话：**A 全闭合（含实系数与真实路径）；E 的“代数恒等式 + 静止律质量常数 + 封块预算”三块已机检，
hgood 已消去，只剩同步机损失事件的组合计数（`h1`/`hstep`）未闭合，故无条件同步容量极限未证。**

## 一、工程复现

```powershell
cd lean
..\lean-4.36.0-windows\bin\lake.exe build MathlibEnv.V6R23Close
..\lean-4.36.0-windows\bin\lake.exe env lean ..\plan_v6\runs\R23\closeout\Audit.lean

cd <build-workspace>
python -B plan_v6\verify_r23close.py --all
python -B plan_v6\verify_r23close.py --keys
python -B plan_v6\detect_collisions_r23.py
```

| 步骤 | 结果 | 日志 |
|---|---|---|
| `lake build MathlibEnv.V6R23Close` | **exit 0**，`Build completed successfully (18349 jobs)` | `logs/build_entry_budget.log` |
| `lake env lean ..\closeout\Audit.lean` | **exit 0**，0 error（375 行 / 29 example / 50 `#print axioms`） | `logs/audit_final5.log` |
| `verify_r23close.py --all` | **exit 0**，**9 模块 / 81 条** theorem+lemma 全部 PASS，零公理违规 | `logs/verify_close_final4.log` |
| `verify_r23close.py --keys` | **exit 0**，**34 条**关键声明存在且类型含预期片段 | `logs/keys_close_final5.log` |
| `detect_collisions_r23.py` | **exit 0**，`modules=78 declarations=5618 duplicates=0` | `logs/collisions_final4.log` |

## 二、交付模块与声明清单

入口 `mathlib_env\MathlibEnv\V6R23Close.lean`（10 条 import：冻结基线 + 9 个交付模块）。
清单 `plan_v6\expected_modules_v6r23close.txt`（9 行，与入口一致）。

| 模块 | 定理数 | 主声明 |
|---|---:|---|
| `ExtraReview` | 3 | `bound_alg`、`sharpA`、`missedMI` |
| `PathWeights` | 3 | `iterVec_at_state`、`signed_and_mass`、`wordScore_eq` |
| `EnergyBound` | 2 | `total_loss`、`lower_of_loss` |
| `EnergyGeneric` | 11 | `preMass`、`preMassV`、`sum_preMassV_mul`、`preMass_eq`、`preMass_stationary`、`sum_half_preMass_sq`、`half_preMass_sq`、`sum_pre_mul_eq`、`stepLoss_zero`、`stepLoss_two`、`energy_telescope` |
| `EnergyBudget` | 8 | `sealBudget`、`sealLoss_nonneg`、`sealLoss_le_one`、`Davg_mul_syncPi_fresh/_wait/_run`、`sum_prefix_weight`、`Davg_sum_run` |
| `RealReadout` | 37 | `ReadheadR`、`FamilyReadheadR`、`evalFamilyR`、`scoreLagR`、`phaseScoreR`、`phaseScoreR_le_phaseSup`、`scoreLagR_le_layers`、`real_bridge_sum_le_JdPhi`、`real_bridge_sum_eq_JdPhi`、`wordScore_eq_scoreLagR`、`path_sup_sum_eq_JdPhi` |
| `RealConsequences` | 9 | `JdPhi_two_eq_J2Joint`、`JdPhi_two_lt(_real)`、`JdPhi_jointCodePhi_three(_real)`、`JdPhi_jointCodePhi_two`、`JdPhi_jointCodePhi_two_lt_three`、`JdPhi_jointCodePhi_three_eq_real_total(_real)` |
| `SyncEfficiency` | 3 | `exists_efficient_block_strict`（**无条件**静态存在性）、`good_blocks_of_all_family`、`exists_efficient_block_strict_aux` |
| `SyncLimit` | 5 | `SyncCapacityTarget`（def）、`syncRateC_div_log_tendsto_of_all_lower`、`_of_all_family`、`syncRateC_div_log_tendsto`、`_is_target` |

三份随包附件按原名接入、未改名、未重写、未重复声明（`ExtraReview.lean` 2303 B、`PathWeights.lean` 2306 B、
`EnergyBound.lean` 2211 B，均为原始 00:21 时间戳）。

### 关键点核实（不是只搬名字）

- **`sharpA`** 对任意 `Φ` 给出 `J2Joint 187 255 (jointBit Φ) < 202 − 1/40`，无 `hdist`/packing 前提。
- **`missedMI`** 保留"同一估计器、同一固定任务、任意 `k ≥ 1`"的全称形式，未改成单估计器或特定 `k`。
- **`real_bridge_sum_eq_JdPhi`** 是**合取**：上界对任意合法实读头族成立 **且** 存在族取等。
  `ReadheadR` 展开后只含 `∃ c : Finset → Finset → ℝ` 与双层 Walsh 展开等式，**没有**把系数有界等假设藏进谓词。
- **`path_sup_sum_eq_JdPhi`** 左侧字面是 `PathWeights.wordScore 269 ⟨268 − m, _⟩ (evalFamilyR Φ (hh (m+1)))`，
  `m ∈ range 269` ⇒ `m+1 = 1..269` 对应 `i.val = 268 − m`，与题书 `m=1↔i=268`、`m=269↔i=0` 一致。
- **`exists_efficient_block_strict`** 无 `SyncBlockFamily` 假设，且给 `0 < W`（供下游 `hW`）。
- **`syncRateC_div_log_tendsto_of_all_lower`** 结论类型与 PLAN §4 审计靶型**字面一致**（`Iff.rfl` 机检）。
- **`EnergyGeneric.stepLoss_two`** 不是"某个机器的特例"：对任意有限状态两字母链 `(s0,s1,π)`
  只要 `QIsStationary` 与 `π·g = QAdvance (π·f)`，恒等式即成立；`stepLoss_zero` 同理（`QU` 版）。
- **`EnergyBudget.*`** 的 `Davg_sum_run = n` 是本轮**修正**过的常数（初版误写 `n/2`，被 `ring` 推翻后改正）：
  `run` 态总质量为 `n/D`，两个相位各 `n/(2D)`。

## 三、独立审计摘要

- 审计文件 `closeout\Audit.lean`（375 行）：只 `import MathlibEnv.V6R23Close`，
  29 个**显式目标类型**的 `example` + 50 条 `#print axioms`。
- 49 条打印 `[propext, Classical.choice, Quot.sound]`；第 50 条是 `SyncCapacityTarget`（`def`，无公理输出）。
  未见 `sorryAx` 或其它公理。禁止词在两遍扫描（原始含注释 / 剥注释）下均 0 命中。
- 复核报告：`closeout\audit\RESULT.md`。结论：**表内第 1、2、3 行 PASS；第 5 行为 PASS（条件根，
  声明带显式前提）；第 4 行不存在，如实登记为未证**。
- 审计**未**覆盖的部分已在 `audit\RESULT.md §3` 逐条列明。

## 四、未闭合项

### 4.1 第一条缺失引理（唯一阻塞项）

```lean
-- MathlibEnv.V6R23.SyncLower.SyncMachineLower (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) : Prop
∀ (K : ℕ) (hK : 1 ≤ K) (m : ℕ), 1 ≤ m → m ≤ K * (n + 1) →
  (blockW f : ℝ) / ((n : ℝ) + 3 / 2) ≤
    ((syncMachine hn hK f).lamM (syncMachinePi hn hK f) m : ℝ)
```

经 `SyncLower.syncMachineLower_of_readhead` 已等价归约为：构造定位读头 `g` 并证
`h1`（`QU π = π·g 1`）、`hstep`（`m < K(n+1)` 的递推）、`hval`（`W/D ≤ ∑ π (g m)²`）。

**本轮把 `hval` 这条路所需的两块前置工作做成了机检定理**：
1. `EnergyGeneric`（11 条）：把 "只算哪一步损失了平方" 变成恒等式——
   `E_t − E_{t+1} = ∑_p (π_p/2)[(z_t p − g_{t+1}(s0 p))² + (z_t p − g_{t+1}(s1 p))²]`，
   首步用 `QU` 版、后续用 `QAdvance` 版，另有望远镜 `E M = E 0 − ∑ L_t`。
2. `EnergyBudget`（8 条）：静止律质量常数 `D·π(fresh)=qWeight`、`D·π(wait)=qWeight`、
   `D·π(run)=2^{-(|w|+1)}·qWeight`、`∑_{run} D·π = n`、前缀权重和 `= n/2`；
   封块损失在 `[0,1]` 且 `∑_{t<n} = n − W`。

**仍缺**：把上述恒等式右侧的**同步机损失事件计数**做完（哪些边损失、事件质量如何与 `1/(2D)`、`1/D`
对上），以及 `h1`/`hstep` 的逐构造子展开。此即 `SyncMachineLower` 未成立的原因。

**直接影响**：它是 `SyncBlockFamily` 唯一未成立字段 ⇒ `syncRateC_div_log_tendsto` 只能以 `hlow`
为显式前提交付，**无条件** `syncRateC r / ln r → 2` 未证，不得声称常数 2。

### 4.2 本轮移出交付树的中途产物

`e-machine` 子代理进程异常结束，落盘 `SyncHead.lean` **无法编译**（`lake env lean` exit 1）且不含
`h1/hstep/hval`；已整体移出到 `closeout\e_machine\SyncHead_WIP_notcompiling.lean`（附失败日志），
**不参与**入口、清单、验收与结论。其中 `scanK`/`gRead`/`g` 的结构设计与 `scanK_shift` 屏幕平移引理
可作为接手起点，但不是可交付证明。

### 4.3 其余按题书允许保留的项

- `Energy.lower_of_loss` 的逐步损失界（`loss` 参数）是**显式假设**；题书本身把它定位为
  "给定逐步损失界，推出全窗口下界"，机器端实例化随 §4.1 一并未完成。
- 本轮**未**新增研究支线，**未**修改冻结源码（`V6R22\*`、`V6R23\*` 与三份附件时间戳均未变），
  **未**改工具链、**未**推送。

## 五、与题书的差异（逐条显式列出）

1. **§2 E 机器**：题书要求交出 `SyncMachineLower hn f`（不得只交读头定义）。本轮**未达成**；
   交付树内没有留下无法编译的文件（已移出），并把该证明所需的两块前置（能量恒等式、质量常数、
   封块预算）做成机检定理——但不把"部分前置完成"记作该行完成。→ 记为未证。
2. **§2.4 E 分析**：题书要求"最终消去 `hgood`，得到无条件极限"。已**消去 `hgood`**
   （静态存在性机检；`good_blocks_of_all_family` 把全称块族变成 `hgood` 的替代前提），
   但因 §2 未闭合，最终极限仍是**带 `hlow` 前提的条件结论**。→ 条件闭合，如实标注。
3. **§3 A 实系数**：题书允许"若仅完成有理路径结论，实系数版仍标未证"。
   本轮**实系数版已闭合**（无需降级），并额外把真实 `wordScore` 路径接上。
4. **§1 附件**：三份文件按原名接入；实际命名空间与计划书文字有一处偏差——
   `EnergyBound` 实际依赖 `MathlibEnv.V6R23.SyncBlock`（拿到 `wCoord`/`blockW`/`Davg`），
   签名里 `blockW`/`Davg` 走 `V6R22.RateBlock`/`V6R23.SyncBlock` 的别名。以 `#check` 原文为准。
5. **§4 验收**：旧 `verify_r23.py` 不能给新模块背书，已另建 `verify_r23close.py`；
   旧版与旧报告均未改动。

## 六、文件索引

| 类别 | 路径 |
|---|---|
| 总入口 | `mathlib_env\MathlibEnv\V6R23Close.lean` |
| 交付模块（9） | `mathlib_env\MathlibEnv\V6R23Close\*.lean` |
| 模块清单 | `plan_v6\expected_modules_v6r23close.txt` |
| 验收器 | `plan_v6\verify_r23close.py` |
| 独立审计 | `plan_v6\runs\R23\closeout\Audit.lean`、`closeout\audit\RESULT.md` |
| 日志 | `plan_v6\runs\R23\closeout\logs\{build_entry_budget, audit_final5, verify_close_final4, keys_close_final5, collisions_final4}.log` |
| 逐模块类型/公理原文 | `plan_v6\reports\verify_r23close_logs\*.log` |
| 组报告 | `closeout\a\RESULT.md`、`closeout\e_eff\RESULT.md`、`closeout\e_machine\`（WIP，不参与验收） |
| 接手现场 | `closeout\HANDOFF_THINKING.md` |
