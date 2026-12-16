# V6R22 进度（主代理维护；2026-12-15）

**最终状态快照 23:05（会话开始 16:01；首轮 + 第二/三轮硬骨头）。** 入口 **28 模块 / 2034 条 theorem/lemma**、`verify_r22.py --all` **28/28 PASS**、`--keys` **75 条 PASS**、碰撞 `modules=58 declarations=4670 duplicates=0`；build 18311 jobs EXIT 0。红队 `audit/RESULT.md`（§1.11 第二轮 + §1.12 第三轮）：无 FAIL、无未修正数值/量词错误。
首轮约 3.5 小时；硬骨头第二轮（19:50–21:10）继续攻剩余硬问题，关闭 Rate 无假设下界、Tier 精确值 + A=59392、ReadoutJoint 187 位抽象/码级上界、k 份强连通、Sync 尾项精确 M₁；开放项已更新到 §3/§7。
验收口径：原题有限越界必须接旧 `MathlibEnv.V6R21.Basic` 的 `Machine.lamM`；允许推翻原猜想，禁止弱化量词。

## 0｜一页结论（随进度更新）

| 主线 | 状态 | 关键声明/文件 |
|---|---|---|
| P0 202 位固定块反例（主验收） | **完成**：`r7plus_finite_counterexample/exact_value(_expanded)/tsum_counterexample/refutes_original_conjecture/min_prefix_267` 全部机检 | `Code15.LagBridge.Queue.Profile.Witness` |
| 精确值 `R=2^187·32767`, `12943/64` | **完成**：`r7plus_exact_value(_expanded)`；269 后尾项 0；无限和 `Summable`+`tsum=12943/64` | `WitnessCore.lean`,`Witness.lean` |
| 原无穷和命题否定 | **完成**：`r7plus_refutes_original_conjecture`（同一台机、同一平稳律，`tsum>202`） | `Witness.lean` |
| 读出支线 | **完成**：系统/三元 J_d、逐块 `J_2≤9499/48<202`、码字集相等、联合算术；187 位联合加试仍开放（差 276/9065） | `Readout.lean` |
| 同步等待机 | **完成**：`SyncControl`（704 词/控制投影像）+ `Sync.sync_stationary/sync_loc_mean/sync_reset/sync_stronglyConnected` + `SyncScore.sync_score_lower : 202+17/1984 ≤ ∑_{i<286} lamM`（下界语义） | `SyncControl.lean`,`Sync.lean`,`SyncScore.lean` |
| 126 位缩小反例 | **完成**：`tier126_counterexample` 无条件机检（甲 `R=2^126`，`3787/30=126+7/30`）；搜索证书：乙 `R=3·2^124`、`F=251/2`、`score=20083/160`；A=59392 `R=29·2^121<2^126`、`30247/240=126+7/240`（证书+独立全枚举） | `Tier.lean`,`TierStat.lean`,`TierSC.lean`,`TierRead.lean`,`TierFinal.lean` |
| 极限曲线 | 解析引理+有限熵上界+无条件机器桥+`rate_window_upper/rate_window_sum_le/rateC_le_two_log` 机检；`rate_block_lower_cond` 条件版；下界/取极限纸面/条件 | `Rate.lean` |
| Spectrum 40 态 | **完成**：40 态/后继/同步/强连通/平稳/任意非空 A parity law/固定任务/Gram/组合任务全机检；`SpecBridge` 证 `zVal=E[χ_A|Q]`（任意 mask/任意非空 A）；`SpecSmall` N=32/17 Gram 更小反例；N=40 固定任务最小性=穷举+纸面 | `Spec40.lean`,`SpecGram.lean`,`SpecBridge.lean`,`SpecSmall.lean` |
| k 份交错信息差放大 | **完成（信息层）**：`SpecCopies.lean` 机检条件熵 0 vs k、互信息 k vs 0（∀k≥1，同状态数 `40^k·k`、平稳）；`macroStronglyConnected` 未做（如实记录） | `SpecCopies.lean` |
| 更小反例搜索 | 完成：L=4,t=3 固定任务 gap 最小 N=40（无更小）；Gram-only 最小 N=32（全非空）/17（允许空掩码）；L≤3 无固定任务 gap | `runs/R22/spectrum/search/REPORT.md` |
| 独立红队 | **完成**：8 个 `audit_*.py` + `lean_check.lean` 全重放通过；P0/Spectrum/搜索/Readout/Tier 数值全独立复现；发现 located g 语义、j=0 前驱计数、hstep m=0 等；最终快照见 RESULT | `runs/R22/audit/RESULT.md` |

## 1｜环境与周期

- 工程 `lean`，Lean 4.36.0 + Mathlib v4.36.0；入口 `MathlibEnv/V6R22.lean`（待写）。
- 模块清单 `plan_v6/expected_modules_v6r22.txt`；验收器 `plan_v6/verify_r22.py`；重名检测 `plan_v6/detect_collisions_r22.py`。
- 运行纪律：各组单进程；主代理串行 `lake build`；所有组结果落 `runs/R22/<组>/RESULT.md`。

## 2｜接口冻结（摘要，详见 `runs/R22/INTERFACES.md`）

- 旧接口 `V6R21.Basic` 不改：`Machine/Tmat/Pmat/Dmat/Succ/StronglyConnected/IsStationary/uVec/wNormSq/lamM`（行向量约定）。
- 新桥 `V6R22.LagBridge`：`QAdvance/QU/QIsStationary/QStronglyConnected/toMachine/pushPi/pushF` + 读头准则
  `lamM_eq_of_readhead(Q)`（`hstep` 量词 `∀ m, 1 ≤ m →`）+ 有限支撑 `tsum` 引理。
- 202 位：`Code15`（15 位汉明码、`labelOf/decode/errApply/sum_fiber*`）→ `Queue`（17 标签 × 前缀 15 相位，
  `Q_stat/Q_sc/eQ`）→ `Profile`（读头、`h1/hstep`、求和）→ `WitnessCore/Witness`（收口到旧接口）。
- 题书 22 §4 同步等待机：`SyncControl`（控制/704 词）+ `Sync`（等待机、下界 `202+17/1984`）。
- Tier：`Tier.lean` 定义/基数/组装；`TierStat`（平稳）/`TierRead`（读头/得分）/`TierSC`（强连通）分文件并行。
- Spectrum：`Spec40`（40 态核心）+ `SpecGram`（Gram/组合）+ `SpecCopies`（k 份放大）。

## 3｜已机检的具体内容（截至 17:25）

- `Code15.lean`（44 KB, 1101 行）：15 位字、校验/纠错、`decode/labelOf/errApply`、任意标签 16 纤维、
  `sum_fiber/sum_fiber_one/sum_fiber_sign/sum_sign_decode`、全 1 字/首坐标桥、`labelBit/dataCoord/parityCoord`。
- `LagBridge.lean` + `WitnessCore.lean`：读头准则、抽象 `Q` 搬运、有限支撑 tsum；收口三定理。
- `Queue.lean`（~50 KB, 1154 行）：`Q`、`step/step0/step1`、`pi`、`R22`、`card_Q/R22_eq/R22_le/pi_pos/pi_sum`、
  **`Q_stat`**、**`Q_sc`**、`eQ`，以及 `step_normal_eq/step_seal_14/QAdvance_pos_apply/QAdvance_seal_apply/`
  `sum_step_seal_*/sum_step_preimage_pos/feed_*` 系列。
- `Profile.lean`：`g`、`h1`、`hstep` 已 EXIT 0（求和/尾项在追加，见下）。
- `SyncControl.lean`：`Control`、`ctrlStep`、`clean`、`ctlFeed`、`warm_clean`、`macroA/macroB`、`route_clean`、
  `beforeFlush_clean`、`syncWord_length=704` 等。
- `Readout.lean`：系统/三元 `J_d`、逐块 `J_2≤9499/48<202`、影响度下界；公理白名单内。
- `Rate.lean`：`d/g` 解析引理、`g_convexOn`、`g_ge_half`、有限熵上界 `finite_window_entropy_bound`。
- `Spec40.lean`：40 态、80 后继、128 词同步、强连通、平稳 `spec40_stationary_A/B`、任意非空 A 的
  `spec40_parity_law/spec40_all_parity_laws`、固定任务 `spec40_taskA_determined/B_fair`、1 vs 1/2、熵/MI。
- `Tier.lean`：`St`、`stepT`、`piT`、`card_St=2^126`、`piT_sum`、`eSt`、组装定理 `tier126_of_components`。

## 4｜当前进行中/待办（按优先级）

1. P0：`Profile` 补 `sum_sq_per_state/sum_lam_eq/sum_lam_gt/g_zero` → `Witness.lean` → `lake build` 主定理。
2. Spectrum：`SpecGram` 修 Gram 1/8 vs 0、组合 3/2 vs 5/4；`SpecCopies` 修熵差=k 与温习。
3. Sync：`Sync.lean` 修编译；证 `sync_loc_mean/sync_score_lower/sync_reset/sync 平稳+强连通`。
4. Tier：`TierStat`（平稳）、`TierRead`（读头/得分）、`TierSC`（强连通）→ `TierFinal` 组装 126 位反例。
5. Rate：机器桥 + 窗口上界 + 分块下界/纸面极限。
6. 入口 `V6R22.lean`、manifest、`verify_r22.py --all`、`detect_collisions_r22.py`、报告/REPLAY。
7. 可选：N=32/17 更小 Gram 反例 Lean 化；最小越界前缀 267 的加强陈述。

## 5｜重放命令（主代理最终版）

```powershell
Set-Location lean
lake build MathlibEnv.V6R22
Set-Location <build-workspace>
python -B plan_v6\verify_r22.py --all
python -B plan_v6\verify_r22.py --keys
python -B plan_v6\detect_collisions_r22.py
```

完整分组重放见 `REPLAY.md`；第二轮新增命令见 `REPLAY.md §11`。

## 6｜诚实边界（当前）

- 计算类：Tier 搜索/更小反例/40 态附录复算均为「本移位一致掩码族/有限模型内」结论，不是全局所有有限状态机。
- 等待机 located g 只是下界；不得写成 `lamM m = ∑πg²`（见 INTERFACES 修订记录）。
- Spectrum 的 `∀A` 覆盖任意有限非空滞后集；Gram-only 更小例子不是固定任务 1 vs 1/2 反例。
- 未完成项在各组 `RESULT.md` 明确列出，不以通过数代替结论。

## 7｜硬骨头第二轮（Round 4）结果（2026-12-15 19:50–21:10）

详见 `HARDBONES.md`、`给人看的结果.md` §3/§4 与各组 `RESULT.md`。

- **Rate（H4，完成）**：`Rate.lean` 扩到 4355 行；`blockIsStationary`、`blockStronglyConnected`、`blockPhase_lower`、
  `blockHead_QU`、`blockHead_QAdvance` 全部机检，`rate_block_lower` **无条件**：
  `1≤n → 2≤k → 1≤K → h≤K*n → Surjective f → ∃ R=k^K(2^n−1), M, π, 强连通 ∧ 平稳 ∧ 正权 ∧ ∀1≤m≤h, W/n≤lamM`。
  `rate_block_lower_cond`/`rate_block_lower_of_readhead` 仅分层桥。读头 upTo 版只需 `m<K*n`；旧全 m 版本轮未 Lean 化
  （audit 独立穷举显示为真，非假）；`h≤K*n` 不可放宽（反例 `n=2,K=1,f=最新位`：`Λ(3)=0<1/2`）。
  仍纸面：随机码本存在性、取极限/`C(r)~2lnr`、同步加强（节点 4）。
- **Tier（H7，完成）**：`tier126_exact`（甲 `R=2^126`、`M₁=3787/30`、∀m>167 尾 0、`Λ(167)>0`）；
  `tier126_alt_exact` / `TierAlt.tier126_alt_counterexample`（A=59392：`R=29·2^121<2^126`、`M₁=30247/240`、
  ∀m>166 尾 0、`Λ(166)>0`）；甲最后非零 167、A=59392 为 166（audit 旧 165/164 已更正）。乙 `R=3·2^124`
  最优性仍搜索证书+独立全枚举（非 Lean）。
- **Readout（H1/H2）**：`ReadoutJoint.lean` 机检任意 187 位联合双射的抽象/码级上界
  `joint_bijection_highEnergy_ge : 51/185 ≤ ∑ highEnergy`、`joint_bijection_J2_le : J₂≤597989/2960`（任意 `Φ`），
  `joint_energy_ineq`（任意 n,m,d）、`joint_arithmetic`（差 `276/9065`）；**开放剩余**：`E_high≥15/49`（`J₂≤202`）或
  `J₂>202` 构造。数学攻击 `readout/joint/REPORT2.md`：未找到构造/更强界；纸面 `P(f)≥H(f)`（Harper）重证每块
  `P_s≥11`/`I_s≥33`；selector 族显示任何逐函数界 `Inf≤2(1−H)+cH` 需 `c≥181>166.6`，纯逐函数路线不可能到 15/49；
  `[7,4,3]` 退火/`deg≤2` 双射/`product lemma`/`P≥H` 随机检验记录在案。
- **Sync（H6，分层完成）**：Python 精确 + Hamming(7,4) 全状态 DP 得 `M₁=201103/992=202+719/992`、尾从
  `m=270` 起、`Mmax=∞`（`W=N/D` 非多项式论据；`w(15n)=2^{−n}` 仅 n=1..15，audit 改正）、真实前 286 项
  `105172565477/520093696≈202.2185`、`Λ_true(302)=25682713/4160749568`；`202+17/1984` 是 located-g 和。
  Lean `SyncTail`：`tail_family`、`sync_tail_witness_270`、`syncLam_270_pos`、`syncLam_270_gt_located`、
  `sync_score_lower_strict`（严格 `>`）、`sync_score_lower_strict_all`、`sync_tail_witness_exists/exists_strict/nonzero`。
  完整尾公式/`M₁`/`Mmax`/m=302 见证的 Lean 未做（缺口与障碍见 `sync/tail/RESULT.md` §5）。
- **k 份放大（H5，完成）**：`SpecCopies` 新增 `macroStronglyConnected_A/B`、`macroStronglyConnected_of_sync`
  （`∀ {k} [NeZero k]`，即任意 k≥1）；k 份交错机在同状态数 `40^k·k`、平稳、强连通、甲决定/乙条件均匀、
  条件熵差 k bit、互信息差 k bit 下全部形式化完成。
- **H3**：独立 `joint-attack` 因上下文耗尽未产出；187 位数学攻击由 `readout` 的 `readout/joint/` 覆盖。
- **红队第二轮**：`audit/RESULT.md §1.11`、`audit_round2.py`、`lean_check.lean`（24 模块）；复核/更正
  `w(15n)`、Rate `hstep` 口径、Tier 最后非零 167/166、`h≤K*n` 反例、ReadoutJoint/SyncTail/SpecCopies 全量
  `#check`/`#print axioms`；无 FAIL。

## 8｜硬骨头第三轮（Round 5）结果（2026-12-15 21:45–23:00）

详见 `HARDBONES.md`、`给人看的结果.md` §3 与各组 `RESULT.md`。入口扩到 **28 模块**（新增 `TierB`、`SyncTail2`、`RateC`、`SpecMin`）。

- **Tier（H8，完成）**：乙表 / A=49152 的机器与精确值已 Lean 机检：`tier_minR_counterexample`
  （`R=3·2^124`、`(251/2:ℚ) < ∑_{i<179} lamM`）、`tier_minR_exact`（`∑=20083/160=251/2+3/160`、
  `∀m>166 lamM=0`、`Λ(166)>0`）。甲 167、A=59392 166、乙 166；三台机器均 Lean 化。
  乙的「无更小 R」最优性仍是搜索证书+独立全枚举（非 Lean）。
- **Rate（H9，完成确定性桥）**：`RateC.lean` 机检任意静态满射码本的确定性下界
  `rateC(k^K(2^n−1)) ≥ K·blockW f`（及 `h` 版、任意 `r≥` 版）、沿 K `∀ᶠ` 下界、
  `log(k^K(2^n−1))/K→log k`、`∀ε>0, ∀ᶠK, blockW f ≤ rateC(...)/K ≤ 2ln k+ε` 夹逼。
  随机码本存在性、完整 `C(r)~2lnr` 取极限、节点 4 同步加强仍纸面/条件。
- **Sync（H10，item 1 完成）**：`SyncTail2` 机检 `R=286` 类的最早非零尾 **`m=301`**
  （`sync_tail_witness_301`、`syncLam_301_pos`、`sync_tail_exists_gt_286`、`sync_tail_witness_gt_286`）；
  更正 `R=286` 类内 `301` 而非 302（`301=286+15,w(15)=1/2`；`302` 为 `k=16,w(16)=−1/2` 下一个）；
  `Λ_true(301)=12846673/2080374784`、`Λ_true(302)=25682713/4160749568`。
  **更正（audit §1.12C）**：`301` 只是 `R=286` 类最早；**全局 `>286` 最早非零是 `m=287`**（R=272 类，如 `q=(Qz,empty)`：`z=7/16,g=0`；`m=287..300` 仅在 R=286 类内为 0），且 `Λ_true(m)>0` 对所有 `m≥287`。
  `m=287` 见证、`m=302`、`∀N∃m>N`、完整尾/M₁/Mmax 的 Lean 未做；Python 精确 `M₁=201103/992` 不变。
- **Readout（H11，仍未解决）**：`readout/joint/REPORT3.md`：无构造、无更强界；子集熵 LP 最优仍 33；
  `P≥H` 等式刚性（块取等可为深度 11 决策树，不推出 m_b=11）；`[7,4,3]` n=4,5 的 H=0 穷举排除；
  线性单块可做到 `H_b=2`；4 位次数≤2 双射预合成最小仍 2；窄充分条件 `m_b≤168 ⇒ E≥51/166>15/49`，
  卡点 `(P_b,H_b,m_b)=(11,3/185,187)`。`joint-block` 上下文耗尽无产出；lead `readout/k1_quick/`
  快速 k=1 探针：仿射随机最优 E=3、swap 退火自 identity 停在 4（readout 线性构造得 2）。
- **Spec-min（H12，完成）**：`spectrum/min/REPORT.md` 把 N<40 无 gap 对从 83,501 全表压到**解析归约 3 引理（含 28 行小表）+ 146 表/16 个 m_S 型/1,101 对 0 gap 的小证书**；`verify_min.py` 约 16 s ALL CHECKS PASSED、`certificate.json`；独立复核 83,501 计数、Hall 7/76/634、7/62/451、13/846/93663、N=40 恰 4 个有向 gap 对（`x=6,n2=4`）。归约引理纸面、小证书 Python 复核（非 Lean 全证）；`SpecMin.lean` 已交付（313 行独立 core），机检 `cand_length=146`、`cand_pairOK`、`certificate_no_gap`、`n40_gap_pairs`；只覆盖归约后的有限证书，归约引理纸面。
- **红队第三轮**：`audit/RESULT.md §1.12` 增量复核（TierB/SyncTail2/RateC/REPORT3 + 最终 hash）。
