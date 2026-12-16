# V6R23｜V6R22 勘误（`errata-r23`；2026-12-16）

**范围**：对照 R22 的旧摘要、末轮日志、实际 Lean 声明与审计证据，逐项勘误；**只读 R22，不倒改任何 R22 文件**。  
**证据原则**：一切以实际声明类型、`#check`/`#print axioms`、构建/验收日志、可复算脚本为准；时间差原样保留并注明；旧文、旧日志与最终状态冲突时，指明哪一份为准。  
**独立探针**（均写在 `plan_v6/runs/R23/errata/`，不改 R22）：
- `probe_check.lean` + `probe_check.log`：导入 R22 入口（28 模块）的 `#check`/`#print axioms`，`lake env lean` **EXIT=0**（2026-12-16 00:43 本机）。
- `probe_arith.py` + `probe_arith.log`：Tier 比值/位数/`F`、`J2` 常数、`w` 递推、三张表的 `units`/得分/最后非零滞后。
- `probe_tail.py` + `probe_tail.log`：`W_r`、`Λ_true(270/287/301/302/316)`。
- `probe_tier_enum.py` + `probe_tier_enum.log`：独立全枚举 7,726,160 个单调 `t`（70.4 s），核对 `A=49152/59392/65536`、`A=2^15`、并列表数等。
- 工作目录统一为 `<build-workspace>`；下文路径省略该前缀。行号均指 2026-12-16 00:15 时磁盘上的 R22 文件（未被本次修改）。

**总判断（先看这一句）**：**没有 R22 主定理或主数值被推翻**；R22 的 Lean 主声明经本次独立 `#check` 与审计日志一致。高影响问题集中在：**“少 5 个二进制位/分数更高”的误写**、**“最小”所指集合与“已 Lean 化”的边界**、**审计终版覆盖范围与“无未修正”的适用范围**、**Sync `301` 与全局 `287` 的旧文残留**、**快照/时间差与 `PROGRESS.md §0` 等旧摘要未同步**。以下按严重性先列高影响，再列已核一致项与仅表述/时间差项，最后给逐项明细、结论与复现。

---

## 0｜高影响勘误（按严重性）

**高影响速览**

| # | 问题 | 一句话更正 | 数学结论受影响？ |
|---|---|---|---|
| H1 | “alt 比甲少 5 个二进制位/分数更高” | alt 状态数是甲的 `29/32`（省 `3/32≈9.375%`），`log2 R≈125.858`，**定长仍 126 位**；`score=126.029 < 甲 126.233`；乙是 `3/4`（省 1/4），`log2≈125.585`。`tier/REPORT:16` 的 35% 应为 25% | 否（Lean 声明与 `>126` 均成立） |
| H2 | “最小”与“已 Lean”的边界 | `N=40`/Gram 32/17 仅 `L=4,t=3` 族内（Gram 全局更小 6/3 在 L=1）；三台 Tier 机器 Lean 但最优性非 Lean；`SpecMin` 只有限证书、归约纸面；`A=65536` 8 表并列 | 否（缩小/澄清主张范围） |
| H3 | 审计覆盖与“无未修正” | 未声称全 Lean；独立 Lean 检查是入口 import + 139 `#check`/78 axioms（非 2034 条逐条）；全 2034 由 `verify_r22.py --all`（28/28，hash 已核）；“无未修正”对全部文字不成立（5 位/35%/301 等残留）；§5 item 9/10 旧、`audit_tier*.log` 仍 165/164 | 否（覆盖/措辞） |
| H4 | `301` vs `287`；旧 165/164 | 301 仅 `R=286` 类最早；全局 `>286` 最早 287（R=272，`q=(Qz,empty)`，`z=7/16,g=0`），且 `m≥287` 全正；`sync/RESULT:12` 仍错；167/166 正确，旧日志未重跑 | 否 |
| H5 | 快照/时间差与 `PROGRESS §0` | 19:35 首轮、22:36/22:40 为 27 模块中间、23:05–23:15 最终 28 模块；21→24→27→28、1265→1724→2027→2034、41→61→71→75、51/3730→54/4278→57/4645→58/4670、18297→18303→18303→18311；`§0` 五行已被 `§7–8` 取代 | 否 |

### H1（最高）：`tier126_alt_exact` 的状态数并非“比甲少 5 个二进制位”，得分也不比甲高

**旧文（四处：三处文档 + 一处源码注释）**
- `runs/R22/给人看的结果.md:56`：“`tier126_alt_exact` 给 **`R=29·2^121<2^126`**……（A=59392 表；**比甲少 5 个二进制位**却仍 >126）”。
- `runs/R22/tier/read/RESULT.md:229`：“**比甲机 `2^126` 少 5 个二进制位，且分数更高**；同时严格超过 `126` 与 `F(R)`”。
- `runs/R22/tier/read/r2.md:66`：同上（中间稿）。
- `mathlib_env/MathlibEnv/V6R22/TierFinal.lean:65` 文档注释：“**A=59392 表（比甲少 5 个二进制位）**的精确值”。

**证据**
- 实际声明：`TierFinal.tier126_alt_exact`（`TierFinal.lean:68-80`；`probe_check.log:12-17`）：
  `∃ G π, Machine (29 * 2 ^ 121) ∧ … ∧ ∑_{i<179} lamM = 30247/240 ∧ (∀m>166, lamM m=0) ∧ 0<lamM 166`。
- `probe_arith.log`：`29·2^121 / 2^126 = 29/32 = 0.90625`，**省 `3/32 = 9.375%` 的状态**；`log2(2^126 / (29·2^121)) = 5 − log2 29 = 0.142019` 位；`⌈log2 R⌉ = 126`（状态编号仍要 126 位）。
- 甲：`tier126_exact` 的 `R=2^126`、`∑=3787/30=126.2333…`；A=59392：`∑=30247/240=126.029166…`。故 **30247/240 < 3787/30**；A=59392 的 gap `13/60 ≈ 0.2167` 也小于甲的 `7/30 ≈ 0.2333`。它只“高于 `126` 与 `F(R)=2013/16`”，不是“比甲分数更高”。
- `tier/REPORT.md:17` 自己也写“比 `2^126` 小约 **9.4%**”（正确）；`tier/REPORT.md:16` 对乙写“比 `2^126` 小约 **35%**”则是另一处错（见 §2.2，正确为 **25%**）。

**更正（可直接引用的说法）**
> `A=59392` 表：`R=29·2^121`，状态数是甲的 `29/32`，即**省 `3/32≈9.375%`**；`log2 R≈125.858`，**定长状态编号仍需 126 位**（不是省 5 位）。`F(R)=2013/16=125.8125`，`score=30247/240=126+7/240`，`gap=13/60`；最后非零滞后 166。它的得分**低于**甲 `3787/30`，但**高于 `126` 和 `F(R)`**。  
> 对照乙表：`R=3·2^124`，是 `2^126` 的 `3/4`（**省 `1/4=25%`**），`log2 R≈125.585`，定长编号仍需 126 位；`F=251/2=125.5`、`score=20083/160=125.51875`（**不超过 126**）。  
> 另：`29·2^121 > 24·2^121 = 3·2^124`，所以 alt 的状态数其实**大于乙**；甲、alt、乙三台机器中 **R 最小的是乙**，不是 alt。

**是否影响数学结论**：**否**。Lean 声明只断言 `R=29·2^121`、`>126`、精确和与尾零；这些全部成立且已 `#check`。错的只是“省几位/分数比较”的散文表述；`TierFinal.lean:65` 的文档注释也需改（本勘误不改 R22，只指出；R23 引用时按本节口径）。

> 处理建议（R23 引用时）：不要复述“5 位/少 5 个二进制位/分数更高”；用本节的 `29/32、3/32、0.142 位、126 位定长、126.029<126.233`。若 R23 需要写“省 5 位”，应改为“指数从 126 降到 121，但系数 29 占约 4.858 位，净省 0.142 位；按状态数是 `3/32`”。

---

### H2：“最小”所指集合与“已 Lean 化”的边界

**结论**：R22 的“最小性”大多是**指定族内**（Tier 的单调删位表族、Spectrum 的 `L=4,t=3` 掩码族），不是全机器/全局；`267` 最小越界前缀是固定 202 位机的前缀和最小（也不是“所有机器最小”）。三台 Tier 机器已 Lean 化，但**最优性/最小性本身不是 Lean 定理**；`SpecMin` 只是归约后的有限证书。R22 最终文档多数已限定，但旧摘要与个别句子未限定，引用时须补。

| 说法 | 实际所指集合 | 证据强度 | 正确表述（R23 应这样引） |
|---|---|---|---|
| `N=40` 是固定任务 gap 的最小状态数 | **仅 `L=4,t=3`** 的移位一致掩码机族：最近 `L=4` 位窗口 `w` + 更老 3 位（滞后 5–7）的掩码 `D(w)⊆{0,1,2}`，移位一致；状态 `(w,{已存更老位})`，`N=Σ_w 2^{\|D(w)\|}`；固定任务 `Y=X_{p(w)}`，`p(w)=5+min(D(w)\E(w))`；**不是** Tier/Hamming 机，也不是任意有限状态机 | 搜索穷举 `N≤40` 共 212,755 表、`N≤38` 83,501 表 + Hall/成对检查（`spectrum/search/REPORT.md:13,176,202,319`；`audit/RESULT.md:170-181` 独立全枚举）；`spectrum/min/REPORT.md:86,202-213` 解析归约 + 28 行小表 + 146 表/1,101 对；`SpecMin.lean` 机检有限证书 | “在 `L=4,t=3` 掩码族内、固定任务 gap 意义下，最小 `N=40`；**不是**任意有限状态机的全局最小”。`L≤3` 无固定任务 gap（Python 穷举，非 Lean）；`L≥5` 未搜索。 |
| `SpecMin` | 归约后候选集 `candData`：146 表 / 16 个 `m_S` 型 / 1,101 同多重集无序对 / 4 个 N=40 见证 | 机检：`cand_length=146`（无公理）、`cand_good/cand_mc/cand_pairOK/n40_*`（`[propext]`）、`certificate_no_gap`（白名单）——`SpecMin.lean:253-313`、`audit/logs/lean_check_round3_final2.log:520-545`、`probe_check.log:89-96`；`verify_min.py` 与审计独立复跑 212,755/146/1,101/4 | “`SpecMin` 机检的是**归约后的有限证书**；归约引理（`x≤7`、`N<40⇒n_7=0,n_2≤3`、计数不等式、`p_1∈{1,3}`）是**纸面**（`spectrum/min/REPORT.md:354-357,380-382`；`SpecMin.lean:1-25`；`audit/RESULT.md:560-561`）。它**不是**‘N=40 最小性’的无条件全 Lean 定理。” |
| `SpecMin` 的 4 个 N=40 见证 | 只证明这 4 对是 gap 对；不证明“恰有 4 对”或“N=40 为最小” | `n40_gap_pairs`/`n40_witnesses`（`SpecMin.lean:301-312`）；`spectrum/min/REPORT.md:357` 明说 Lean 不机检“恰有 4 对” | “4 个见证机检；‘恰 4 对’与‘无更小’由 `verify_min.py`/审计负责，不是 `SpecMin` 的 Lean 内容。” |
| Tier 甲 `R=2^126` | 甲表；A=65536 上 `U=86` 是最大可能 | 机器与精确值：`TierFinal.tier126_exact`（`probe_check.log:7-11`）；最优性/并列：搜索 + `audit_tier_search`（`audit/logs/audit_tier_search.out:14-26`）；本勘误全枚举 `probe_tier_enum.log` | “甲机、精确值 `3787/30`、最后非零 167 已 Lean；‘最小 2 的幂状态数反例’与‘A=65536 上最高分’是**搜索/族内**结论。A=65536 上有 **8 个**表并列 `U=86/3787/30`，甲是其中之一（非唯一表）。” |
| Tier alt `A=59392` | `R<2^126` 且 `score>126` 的族内最小 R；唯一 `U=82` 表 | 机器/精确值：`TierFinal.tier126_alt_exact`（`probe_check.log:12-17`）；最小性：`audit_tier_search` 全枚举（`audit_tier_search.out:8-10`；本勘误 `probe_tier_enum.log`：`minA[82]=59392`） | “alt 机、`R=29·2^121`、`score=30247/240`、最后非零 166 已 Lean；‘最小 R 且 `score>126`’是**族内搜索**结论，非 Lean 最小性定理。” |
| Tier 乙 `A=49152` | `score>F(R)` 的族内最小 R；`A=49152` 上 28 个反例表全 `U=72` | 机器/精确值：`TierFinal.tier_minR_counterexample/exact`（`probe_check.log:18-29`）；最小性：`audit_tier_search.out:6-7`；本勘误全枚举 `probe_tier_enum.log` | “乙机、`R=3·2^124`、`∑=20083/160`、最后非零 166 已 Lean；‘无更小 R’仍是**搜索证书 + 独立全枚举（非 Lean）**；乙 `score=125.51875<126`，**不能称超过 126**。” |
| `N=32/17` 是 Gram-only 最小 | **仅 `L=4,t=3` 族内**（与 40 态同窗口/同 `t`） | `SpecSmall.lean` 机检 32/17 的 Gram 与 law；最小值由搜索/解析下界（`spectrum/search/REPORT.md:243-257`；`audit/RESULT.md:160-162,181`）；`probe_tier_enum` 不涉及 | “`L=4,t=3` 的 Gram-only 最小为 32（全掩码非空）/17（允许空掩码）；**若跨 `L` 取最小**，`L=3` 为 16/9、`L=2` 为 8/5、`L=1` 为 6/3——所以 **32/17 不是全局最小**。且它们不是固定任务 gap 反例。” |
| “最小已验证见证” | 按不同判据不同：`score>F(R)` 最小 R 是乙；`R<2^126` 且 `score>126` 最小 R 是 alt；甲是 `2^126` 预算下的计划表 | 同上 | 不要笼统写“最小反例是 X”；按判据分别写：乙（`3·2^124`，超 `F(R)`）、alt（`29·2^121`，超 126）、甲（`2^126`）。三者中 **R 最小的是乙**。 |

**是否影响数学结论**：**不改变任何已证机器/精确值**；影响的是“最小性”的适用范围与 Lean 归属。把“最小”读成全局或“已 Lean 证明最小”都属于超出 R22 证据的过强主张，必须按上表限定。

**旧文需注意处**：`PROGRESS.md:16`、`给人看:20-22` 仍把乙/alt 的机器写成“搜索证书（非 Lean）”（是 Round 4 前状态；Round 5 已 `TierB`/`TierAlt`/`TierRead` 机检）；`tier/RESULT.md:37,90-93`、`tier/REPORT.md:220-225` 仍写“乙/A=59392 未 Lean 形式化”；`给人看:183` 仍写“N=40 最小性的 Lean 化（目前是 83,501 表穷举+纸面）”；`audit/RESULT.md:735-736` 仍写“N=40 最小性非 Lean”（未把 `SpecMin` 有限证书并入该句）；`给人看:26`、`PROGRESS.md:20`、`INTERFACES.md:342` 的“Gram-only 最小 32/17”未带 `L=4,t=3` 限定（`spectrum/search/REPORT.md:243-257` 给出 `L≤3` 的 16/9、8/5、6/3）。这些均为**旧文/时间差**，不是 Lean 声明问题。

---

### H3：审计终版覆盖范围与“无未修正”的适用范围（没有“全 Lean”声称）

**先回答“是否声称过全 Lean 定理”**：**没有**。R22 终稿对 `SpecMin`/N=40 最小性明确分层，未声称全 Lean；`audit/RESULT.md:560-561` 明确写“归约引理……未 Lean 化”“因此它**不是**‘N=40 最小性’的无条件全 Lean 定理”；`HARDBONES.md:65`、`给人看:106,207`、`PROGRESS.md:144`、`spectrum/min/REPORT.md:354-357,380-382` 同样声明“归约纸面、有限证书 Lean”。相反，`给人看:183` 还停留在“Lean 未做”的旧话。

但“审计覆盖范围”有三点必须精确读：

1. **审计的 Lean 独立核查是“入口全量 import + 主声明 `#check`/公理”，不是 2034 条逐条 `#check`。**  
   `audit/lean_check.lean` 262 行：**139 条 `#check` + 78 条 `#print axioms`**（本次逐行计数），覆盖三轮主声明与 `SpecMin` 有限证书；`import MathlibEnv.V6R22` 让 Lean 编译/加载全部 28 模块，但不等于逐条检查 2034 条的类型/公理。`audit/RESULT.md:19` 的“入口 28 模块全量”应读作**导入全量**；`audit/RESULT.md:487` 的“三轮全部主声明 + SpecMin 有限证书均 `#check`”是“主声明”抽样。  
   **2034 条 theorem/lemma 的全量 `#check` + 公理检查 + 禁词 + 计数**由主代理的 `plan_v6/verify_r22.py --all` 完成（28/28 PASS，`verify_final5.log`，hash `5F11AE288E2341C3`）；审计用自己的 `lean_check.lean`（EXIT=0）+ 最终日志 hash 核对（`audit/RESULT.md:38-40,571-588`）佐证，但**没有独立重跑 `--all`**。本次复核：`verify_final5.log` 28 个 `[PASS]` 的声明数求和 = **2034**；四个最终日志 hash 均与审计/给人看所写一致（`5F11AE28…`、`FC971561…`、`836D31F3…`、`21B5E3E2…`）。
2. **“无 FAIL、无未修正的数值/量词错误”只能按审计检查范围理解。**  
   对 Lean 主声明、主数值链（P0 202 位、Sync 下界/尾项、Tier 精确值/滞后、40 态、212,755 表、Readout 常数等）成立；但若扩到**全部 R22 文字**则不成立：`5 位/分数更高`（H1）、`35%`（§2.2）、`sync/RESULT.md:12` 的 301/287（H4）、`A=2^15=32768 只有全零表`（§2.3）等残留未被审计改掉。这些都不影响数学结论，但“无未修正”这句话不能当作“全部文档无错”的保证。
3. **审计自身 §5 与旧日志存在时间差。**  
   `audit/RESULT.md:711-748` 的 §5 是第二轮末（21:10）的“最终未覆盖项”，第三轮后仅补了 item 10；其中 item 9（21:10 快照、报告仍为旧文件、24 模块）与 item 10 末句（“28 模块的 `verify_final5`/最终 VERIFY hash 待 lead 补发”）**已被 §1.12H 与文件头取代**（`audit/RESULT.md:28-43,571-588` 给出 28/2034/75/58-4670/0/18311 与四个 hash）。item 5（`audit/RESULT.md:735-736`）也仍是 `SpecMin` 之前的“N=40 最小性非 Lean”。**以文件头 + §1.12H 为准**，引用 §5 时须注明其历史性。  
   另：`audit/RESULT.md:369` 称 `audit_tier.py`/`audit_tier_search.py`“已修正并重放”，但保存的日志仍是旧值 165/164（见 H4）；脚本 mtime 20:43，`.log` 日志 mtime 17:04/17:35（`.out` 17:53/17:54）。**脚本已改、日志未重跑**，引用旧日志会引到 165/164。

**审计未独立覆盖/仅抽样/仅 `#check` 的项目**（`audit/RESULT.md:711-748`、`audit_round3.out:60-80`、`audit/RESULT.md:530-541`）：
- **Readout 15/49**：开放；审计只证/复核 `E_high≥51/185`、`J2≤597989/2960`、差 `276/9065`，并重放 REPORT3 的一部分（LP=33、n=5 0 解、线性 `H_b=2`、4 位双射乘积）；未独立重放 `exp_hamming7_deg2.py`（n=4）、`exp_block_precompose_search.py`（7 个 S × 1,092,480 预合成）；`k1_quick` 未审计；`P≥H` 刚性、selector tradeoff、product lemma、`[7,4,3]` n≥6、linear `H_b≥2` 均为纸面/实验，不是证明。
- **Rate**：随机码本存在性、完整 `C(r)~2lnr` 的 `k,n` 优化/`a↓0` 极限、节点 4 同步加强仍为纸面；审计独立复核了旧全 m `hstep` 的穷举、`rate_block_lower`/`rateC_le_two_log`/`RateC` 的 `#check`，但未独立证明这些纸面部分。
- **Sync**：完整尾闭式、`M₁=201103/992`、`Mmax=∞`、`m=302`、`∀N∃m>N` 未 Lean；审计用 Python 精确独立复算 `W_r/w/S(1)/M₁/Λ_true(287,301,302)`（`audit_round2.out:21-45`、`audit_round3.out:12-37`、`audit_round3.py:128-156`），故数值有独立证据、但没有 Lean 定理。`m=287` 已有单态见证（`q=(Qz,empty)`，R=272，`z=7/16,g=0`），但该见证也不在 Lean。
- **Tier**：7,726,160 单调表/嵌套链的最优性由 Python 全枚举证书 + 审计独立枚举复核，非 Lean；Lean 只覆盖三台具体机器与精确值/尾；`A=65536` 的 8 表并列是枚举结论。
- **Spectrum/min**：解析归约（`x≤7`、`N<40⇒n_7=0,n_2≤3`、计数不等式、`p_1∈{1,3}`）纸面 + `verify_min.py` 有限核对；`SpecMin` 只机检有限证书；`N=40` 恰 4 对、`N=40` 最小性、`L≤3` 无 gap、Gram 最小性均为 Python/解析，非 Lean；`0∈A` 用 `χ_A:=0` 总化。
- **其他**：202 位图未做 2^202 状态 BFS（构造性 + 小 analog 整表）；`J_0=0` 仅在审计文字中（无 Lean 声明冲突）；`sync/tail` 的 `m=301` 是 ∃ 见证，不是“全部 >286 的最早”；`rateC` 与题书 `C(r)` 的桥是纸面（见 §1 第 6 项）。

**是否影响数学结论**：**否**。影响的是“独立复核/全 Lean/无错”的措辞强度：应说“主声明经 `#check` 与独立数值复核；全量 2034 条由主代理验收器检查；纸面/非 Lean 项见清单”。

---

### H4：Sync `m=301` 与全局 `m=287`；Tier 167/166 与旧审计日志 165/164

1. **`m=301` 只是 `R=286` 类（`qT`）的最早非零尾，不是全局 `>286` 最早。**  
   全局最早是 **`m=287`**：`q=(Qz,emptyPrefix)`（j=0、17 个 `labelFirst=0` ⇒ R=255+0+17=272），`k=287−272=15`，`z=(7/8)w(15)=7/16`，`g_287=0`；`Λ_true(287)=12840009/520093696≈0.0246879>0`。且对所有 `m≥287`，`Λ_true(m)>0`（`audit_round3.py:128-156`；`probe_tail.log` 复算 `Λ_true(287/301/302/316)` 与 `audit_round2.out/audit_round3.out` 一致）。一般论证（本勘误补，短）：`w` 不可能有 16 个连续零（若 `w(s)=…=w(s+15)=0`，由 `w(s+15)=0` 得 `w(s−1)=0`，再依次倒推 `w(s−2)=…=0` 直至与 `w(15),w(16)≠0` 冲突）；又 `W_r>0`（`r=0..31`），而 `m≥287` 时 `k=m−255−r` 遍历长度 32 的区间 `[m−286,m−255]`，必含非零 `w(k)`，故 `Λ_true(m)>0`。本勘误有限复算 `Λ_true(287..600)` 全正；`w` 支撑在 `15..4000` 最大间隙 14（16→30）。`301=286+15`（`w(15)=1/2`）只是 `R=286` 类内 `k=1..14` 全零后的首个非零；`302=286+16`（`w(16)=−1/2`）是下一个。
   - **已修正**：`给人看:76-77`、`HARDBONES.md:63,72`、`PROGRESS.md:137-138`、`REPLAY.md:206,233`、`sync/tail/RESULT.md:37,207`、`audit/RESULT.md:510-515,744`。
   - **仍残留错误**：`sync/RESULT.md:12` 仍写“**`m>286` 的最小非零尾：`m=301`**……`m=287..300` 全零 ⇒ 不是 302”——把“R=286 类内”限定丢了；全局 `m=287..300` 并不全零。应改为“`R=286` 类/qT 的最早非零尾是 301；全局 `>286` 最早是 287（R=272 类）”。
   - Lean：`SyncTail2` 只机检 `u 300 qT=π(qT)·7/16`、`g 301 qT=0`、`syncLam 301>0`、`∃m>286, 0<syncLam m` 等（`probe_check.log:55-58`）；`sync_tail_exists_gt_286` 等 ∃ 声明本身为真，**不受**“301 非全局最早”影响。`m=287` 见证、`m=302`、`∀N∃m>N`、完整尾、`M₁`、`Mmax=∞` 的 Lean 未做。
2. **Tier 最后非零滞后：甲 167、乙 166、A=59392 166、maxgap1 168、maxgap2 169。**  
   本次独立按 Hamming(15,11) 的 `readableAt` 重算（`probe_arith.log`）：甲 167、乙 166、A=59392 166；与 `audit_round2.out:1-10`、Lean `TierRead.tier_lamM_zero_after_168`/`tier_lamM_167_pos`、`TierAlt.tier_lamM_zero_after_167`/`tier_lamM_166_pos`、`TierB.tier_lamM_zero_after_167`/`tier_lamM_166_pos` 一致（`probe_check.log` 的 `tier126_exact` 等类型也可核）。
   - 旧 165/164 的来源：旧审计 `maxlag` 只取 `DATA[:t]`，漏了 `t=11` 时可读的校验坐标 `c=1`（`s=165`，`j=2` → 167，`j=1` → 166）；`audit/RESULT.md:134-137,365-369` 已更正。
   - **证据残留**：`audit/logs/audit_tier.log:39-40,48-49` 与 `audit/logs/audit_tier_search.log:44,47,50,53,56` 仍打印“最大非零滞后=165/164”；脚本 mtime 20:43，`.log` 日志 mtime 17:04/17:35、`.out` 17:53/17:54（**均未重跑**）。`audit/RESULT.md:369` 的“已修正并重放”与磁盘日志不符。**引用 167/166 时请用 `audit_round2.out`、`audit/RESULT.md §1.11B` 或本勘误 probe，不要引 `audit_tier*.log`。**
3. **`w(15n)=2^{-n}` 仅 `n=1..15`；`w(240)=−1/65536`、`w(255)=−27/131072`。**  
   `probe_arith.log` 独立递推：n=1..15 成立，n=16 起不成立（`first n = 16`）；`w(15n)≠0` 对 n=1..120。`Mmax=∞` 的正确论据是生成函数 `W(x)=½x^{15}(1−x)/(1−(x^{15}+x^{16})/2)` 为**非多项式有理函数** ⇒ 无穷多 `w(k)≠0`，每个给 `Λ_true(255+k)≥(49/64)W_0 w(k)^2>0`（`W_0=1/1015808`）。`sync/tail/RESULT.md:21,116,184`、`给人看:73`、`sync/RESULT.md:7`、`PROGRESS.md:108`、`audit/RESULT.md:385-390` 均已更正；未发现终稿仍用旧论据。
4. **`M₁` 与尾项数值**：`M₁=201103/992=202+719/992`、尾从 `m=270` 起（不是 286/287）、真实前 286 项和 `105172565477/520093696`、`Λ_true(302)=25682713/4160749568`、`Λ_true(301)=12846673/2080374784`、`Λ_true(287)=12840009/520093696`；`202+17/1984` 只是 located-g 平方和下界（`=400785/1984`），不是真实前 286 项和。`probe_tail.log` 复算后四项；`audit_round2.out:21-45` 独立复算全部；文档（`sync/tail/RESULT.md:17-37,120-130`、`给人看:72-77`）一致。
5. **旧全 m `hstep` 与窗口 `h≤K*n`**：已核一致（见 §1 第 5 项）；不是本节错误，仅在此说明它与 165/164 不同——旧全 m `hstep` 是“未 Lean 化但为真”，`h≤K*n` 放宽反例为真。`audit/RESULT.md:423-432` 对旧错（“旧 hstep 为假/撤回”）有完整更正记录。

**是否影响数学结论**：**否**。`Λ_true(287)>0`、`m=301` 见证、`∃m>286` 等结论不变；改正的是“全局最早/类内最早”的口径与旧日志。

---

### H5：快照、轮次与时间差；`PROGRESS.md §0` 等旧摘要与最终状态不一致

**准确时间线（可复核）**
| 时点 | 事件 | 证据 |
|---|---|---|
| 16:01 | 会话开始 | `PROGRESS.md:3` |
| 19:19:23 | 首轮入口 build `18297 jobs` | `audit/RESULT.md:298-299`（原 `_lead/build_entry.log` 已被最终 22:53 版覆盖） |
| 19:27:25 | `verify_final.log`：21/21 PASS，**1265** 条 | `_lead/verify_final.log` mtime；本勘误按 `[PASS]` 求和 1265 |
| 19:31 | 审计首轮 `lean_check`（21 模块）；keys **41**；碰撞 **51/3730/0** | `audit/RESULT.md:298-304` |
| 19:35 | 旧 `PROGRESS` 首轮快照标签（21 模块/1265/41 keys） | `_lead/patch_counts.py`；`audit/RESULT.md:442` 记“PROGRESS（19:35）未更新第二轮” |
| 19:50 | Round 4 启动 | `HARDBONES.md:3` |
| 20:40–21:10 | 审计 Round 4 增量复核窗口 | `audit/RESULT.md:340` |
| 20:59:48 | Round 4 入口 build `18303 jobs` | `audit/RESULT.md:346-350` |
| 21:09:19 | `verify_final3.log`：24/24 PASS，**1724** 条；keys **61**（21:00）；碰撞 **54/4278/0**（21:04） | `_lead/verify_final3.log`；`audit/RESULT.md:351-355` |
| 21:45 | Round 5 启动 | `HARDBONES.md:57`；`PROGRESS.md:121`；`REPLAY.md:203` |
| 22:28–23:00 | 审计 Round 5 增量复核窗口 | `audit/RESULT.md:469` |
| 22:36 / 22:37:59 | lead 27 模块快照；`verify_final4.log`：27/27 PASS，**2027** 条 | `audit/RESULT.md:474-476`；`_lead/verify_final4.log` |
| 22:40 | **中间版**文档标签：27 模块/2027/71 keys/57-4645/0（**后被 23:05 取代**） | `_lead/patch_final1.py`、`patch_report11.py`；`audit/RESULT.md:475-477` |
| 22:47–22:53 | `SpecMin` 并入；22:53:13 build `18311 jobs`；22:56 keys **75**；22:54 碰撞 **58/4670/0** | `audit/RESULT.md:33-40,478-482` |
| 23:05（标签） | 最终 28 模块快照标签 | `PROGRESS.md:3`；`给人看:189`；`audit/RESULT.md:483,571` |
| 23:07:30 | `verify_final5.log`：28/28 PASS，**2034** 条 | `reports/VERIFY_V6R22_FINAL.log` mtime；求和 2034 |
| 23:08:07 | `COLLISIONS_V6R22_FINAL.log`：58/4670/0 | `reports/COLLISIONS_V6R22_FINAL.log` mtime |
| 23:10:28 | 审计 `RESULT.md` 最终写盘 | mtime |
| 23:15:24 | `给人看/HARDBONES/PROGRESS/REPLAY` 最终补丁（w301 口径） | mtime；`_lead/patch_w301.py` |

**关键澄清**
- **19:35 不是第二轮起点**：它是首轮快照标签；Round 4 于 19:50 启动，21:10 收尾。审计 §1.11 的“20:40–21:10”是**审计复核窗口**，不是 Round 4 全程。
- **22:40 不是 Round 5 起点、也不是最终**：Round 5 于 21:45 启动；22:36 的 27 模块快照在 22:40 被写成文档标签；22:47–22:53 并入 `SpecMin` 后，最终为 23:05（实际 log 23:07:30）。任何仍写“22:40 最终/27 模块最终”的引用都应改为 23:05 的 28 模块终稿（`patch_final2/3/4.py` 记录了 22:40→23:05 的替换）。
- **23:05 是快照标签**，最终验证日志写盘 23:07:30、碰撞 23:08:07、审计 23:10、文档 23:15；不要把“23:05”当作所有制品的时间戳。

**快照数字（逐项可复核）**
| 快照 | 模块 | theorem/lemma | keys | 碰撞 `modules/declarations/duplicates` | build jobs | 证据 |
|---|---:|---:|---:|---|---:|---|
| 首轮（19:30/19:35） | 21 | 1265 | 41 | 51 / 3730 / 0 | 18297 | `_lead/verify_final.log`；`audit/RESULT.md:298-304` |
| Round 4（21:10） | 24 | 1724 | 61 | 54 / 4278 / 0 | 18303 | `_lead/verify_final3.log`；`audit/RESULT.md:346-355` |
| 27 模块中间（22:36/22:40） | 27 | 2027 | 71 | 57 / 4645 / 0 | 18303 | `_lead/verify_final4.log`；`audit/RESULT.md:474-477`；`patch_final1.py` |
| **最终（23:05）** | **28** | **2034** | **75** | **58 / 4670 / 0** | **18311** | `verify_final5.log`；`reports/*_FINAL.log`；hash 已复核 |

- **keys 序列 41→61→71→75 可重建**：当前 `verify_r22.py` 的 `KEY_DECLS` 恰 75 项；`_lead/patch_keys*.py` 新增数依次为 `+20`（`patch_keys` 7、`patch_keys2` 5、`patch_keys3` 5、`patch_keys4` 3）、`+10`（`patch_keys5` 2、`patch_keys6` 3、`patch_keys7` 5）、`+4`（`patch_keys8`，SpecMin）；`41+20+10+4=75`。历史 41/61/71 的独立日志已被当前 `verify_keys.log`（75 条，hash `836D31F3A5215AEB`）覆盖，历史值由 `audit/RESULT.md` 与 patch 脚本共同佐证。
- **碰撞/build 旧快照**：51/3730/0、54/4278/0、57/4645/0、18297、18303 均只存在于审计文字/补丁脚本/历史 verify 日志（build_entry 已被覆盖）；最终 58/4670/0 与 18311 jobs 有当前 `reports/` 日志与 hash 可核。

**`PROGRESS.md` 的层内冲突（必须按 §7–8 读 §0）**
- 文件头（L3-4）与 §7（L87-119）、§8（L121-145）是最终/后两轮状态；**§0 表（L11-21）、§1（L25 “入口……待写”）、§3（“截至 17:25”）、§4（待办清单）仍是首轮快照**。§0 与 §7–8、最终审计的冲突项：
  | 行 | §0 旧说 | 最终实际 | 证据 |
  |---|---|---|---|
  | L16 | alt `A=59392` “证书+独立全枚举”；乙“搜索证书” | 三台机器与精确值均已 Lean：`tier126_alt_exact`、`tier_minR_counterexample/exact`；仅最优性非 Lean | `probe_check.log:12-29`；`audit/RESULT.md:359-369,492-501`；`PROGRESS §8` L125-128 |
  | L17 | “`rate_block_lower_cond` 条件版；下界/取极限纸面/条件” | 无条件 `rate_block_lower` + `RateC` 已机检；随机码本/取极限仍纸面 | `probe_check.log:68-79`；`audit/RESULT.md:414-434,518-528`；`PROGRESS §7` L91-96 |
  | L19 | “`macroStronglyConnected` 未做（如实记录）” | 已机检（`∀k≥1`） | `audit/logs/lean_check_round3_final2.log:303-308`；`PROGRESS §7` L113-115 |
  | L21 | “8 个 `audit_*.py` + `lean_check.lean` 全重放通过” | 终版 11 个 `audit_*.py`（含 common；另有 `scratch_small.py`）+ round2/3；并非所有都“重放”（REPORT3 子集、n=4/7-S 未重放、k1_quick 未审计） | `audit/RESULT.md:8-21,530-541`；`audit/` 目录计数 |
  | L25 | “入口 `V6R22.lean`（待写）” | 28 模块入口，hash `B1B1775139FC63C3` | `verify_final5.log`；`V6R22.lean` |
  | L14 | 读出支线仅列 `Readout.lean`，未提 `ReadoutJoint` | `ReadoutJoint`（47 条）已入入口；联合仍开放 | `audit/RESULT.md:399-407`；`probe_check.log:33-40` |
  | L15 | 同步仅列 `SyncControl/Sync/SyncScore` | 另有 `SyncTail`、`SyncTail2`；真实 `M₁`、301 等见 §7/§8 | `verify_final5.log`；`audit/RESULT.md:372-397,503-516` |
  | L18 | Spectrum “N=40 固定任务最小性=穷举+纸面” | 第三轮改为解析归约 + 146 表小证书 + `SpecMin` 有限机检；归约纸面 | `PROGRESS §8` L144；`audit/RESULT.md:543-561` |
  | L20 | “L=4,t=3 固定任务 gap 最小 N=40（无更小）；Gram-only 最小 N=32/17” | 均在 `L=4,t=3` 族内；“无更小”/32/17 不是全局（Gram 在 `L≤3` 更小） | `spectrum/search/REPORT.md:243-257,319`；§0 本勘误 H2 |
- **结论**：`PROGRESS §0` 不能单独作为最终状态摘要；**§7–8 + 文件头 + `audit/RESULT.md` 终版 + `给人看 §4`** 才是一致口径。§0 的“完成”行与 §7/§8 的“开放/非 Lean”行不冲突时以 §8 为准。

**是否影响数学结论**：**否**；影响的是引用哪一份摘要、以及“22:40/19:35/23:05”“27 模块”等标签的准确性。

---

## 1｜已核一致项（逐项，含证据）

以下各项在**最终文档 + 实际声明/日志**层面一致；未发现需要改正的数学/Lean 问题。

1. **P0 202 位固定块反例**：`R=2^187·32767=2^202−2^186`、`∑_{1..269}λ=12943/64`、`F(R)=3309567/16384`、`M₁−F(R)=3841/16384`、269 后尾 0；最小越界前缀 **267**（`1..267=32333/160>202`，`1..266=64617/320<202`）。Lean：`r7plus_finite_counterexample`、`r7plus_exact_value(_expanded)`、`r7plus_tsum_counterexample`、`r7plus_refutes_original_conjecture`、`r7plus_min_prefix_267`；审计 `audit_core.py`/`audit_quantifiers.py` 独立复算；`audit/RESULT.md:57-74,690-707`。`给人看:9-14,53-55` 一致。
2. **Readout（逐块/系统/三元）**：系统 `J_1..6=9611/64`、`J_7=12943/64`；三元 `J_1=945/16`、`J_2=889/8`、`J_3=12943/64`；任意逐块双射 `J_2≤9499/48<202`。Lean `readout_systematic_J`、`readout_triple_J`、`readout_J2_bound`、`readout_joint_arithmetic`（`probe_check.log:33-40` 的 `joint_arithmetic`；审计 `audit_readout.py`）。`readout/RESULT.md:5-11,180,200-217`、`给人看:79-84` 一致。
3. **ReadoutJoint（187 位联合）**：**`E_high≥51/185` 是能量下界，因此 `J_2≤597989/2960=202+69/2960≈202.02331`；不是 `J_2≤202`**。要证 `J_2≤202` 需 `E_high≥15/49`，差 `276/9065`；联合加试**开放**，未找到 `E_high<15/49` 构造或 `J_2>202` 见证。Lean：`joint_bijection_highEnergy_ge`、`joint_bijection_J2_le`、`joint_arithmetic`（`probe_check.log:33-40`）；`audit_round2.py §3` 独立核对。`readout/RESULT.md:8-11,200-217,297-301`、`readout/jointlean/RESULT.md:15-31`、`给人看:82-84,104,172-179`、`HARDBONES.md:10-11,20-23,35-37` 均一致；**未发现**把 `J_2≤202` 写成已证的终稿。
4. **SyncScore（等待机）**：只写**下界** `Λ(m)≥∑πg²`；`sync_loc_mean` 只在 `Located` 上给等式；**没有** `lamM m=∑πg²` 等式。Lean：`sync_score_lower`、`sum_lamM_lower`、`pointwise_ge`（`probe_check.log:41-48`）；`SyncScore.lean:1-10` 文件头明说“不声称等式”。`sync/RESULT.md:57,95`、`INTERFACES.md:324-328`、`REPLAY.md:57`、`audit/RESULT.md:621-631` 一致。真实 `M₁`/完整尾不是 Lean（见 H3/H4）。
5. **Rate `hstep` 与窗口条件**：第二轮 Lean 采用 `hstep : 1≤m → m<K*n → …`（upTo 版），足以得 `1≤m≤K*n`；**旧全 m 版本轮未 Lean 化，但 audit 独立穷举 `n=2,3` 全部满射 f × `K=1,2`、`m=1..K*n+n+2` 失配 0，故为真、非假**；`n=2,K=1,f=最新位,m=2` 的“LHS 非零”旧例实为 `LHS=0=RHS`。`h≤K*n` 不可放宽到 `K*n+n−1`：反例 `n=2,K=1,f=最新位`，`Λ(3)=0<1/2`。Lean：`blockHead_QAdvance`（`m<K*n`）、`rate_block_lower`（`h≤K*n`）（`probe_check.log:68-88`）。`rate/RESULT.md:63,85-88`、`rate/REPORT.md:270,301,521`、`给人看:92-94,105,143-144`、`HARDBONES.md:13,33-34` 均已更正；旧错只在 `audit/RESULT.md:423-432` 作为“报告曾称……”的历史记录出现。
6. **Rate 上界与 `rateC` 的桥**：`rateC r` 是“`r'≤r`、强连通、平稳、`π>0` 的机器**所有有限窗口和**的上确界”（`Rate.lean:1801-1807`；`probe_check.log:59-66` 的 `#print rateC`）；`rateC_le_two_log : 1≤r → rateC r ≤ 2 ln r`（`Rate.lean:1822`；`probe_check.log:67`）。对非负 `Λ`，有限窗口上确界与题书无穷和 `C(r)` 一致（同一台机取 `h→∞`、再对机器取 sup；强连通限制不改变该上确界——非强连通机分解为闭类凸组合，不增大 sup）；这是**纸面桥**，不是 Lean 定理。`给人看:90-91`（“有限窗口上确界；对非负项等于题书 C(r)”）与 `rate/REPORT.md:45,137,252` 已注明；`rate/RESULT.md:14,39-41` 写法较简（L14 直接写 `C(r)≤2lnr`，L41 才定义 `rateC`）——引用时请写 `rateC r`，不要写成已 Lean 的 `C(r)` 等式/极限。`C(r)~2lnr`、随机码本、节点 4 仍纸面；`RateC` 只给确定性分块下界与沿 K ε-夹逼（`audit/RESULT.md:518-528,726-731`）。**未发现**终稿声称 `Tendsto C(r)/(2lnr)` 或“C(r)~2lnr 已机检”。
7. **Rate 无条件分块下界**：`rate_block_lower` 现无条件（仅 `h≤K*n`），`rate_block_lower_cond`/`of_readhead` 仅分层桥。`probe_check.log:68-79`（类型含 `h ≤ K*n`、`1≤m→m≤h`）；`audit/RESULT.md:404-422`；`rate/RESULT.md:46-64`；`rate/REPORT.md:270-309`；`给人看:92-94,141-144`。一致。
8. **Tier 三台机器与精确值**：甲 `R=2^126`、`∑=3787/30`、`∀m>167=0`、`0<Λ(167)`；alt `R=29·2^121`、`∑=30247/240`、`∀m>166=0`、`0<Λ(166)`；乙 `R=3·2^124`、`∑=20083/160`、`∀m>166=0`、`0<Λ(166)`。Lean：`tier126_exact`、`tier126_alt_exact`、`tier_minR_exact`/`tier_minR_counterexample`（`probe_check.log:7-29`；`TierFinal.lean:42-99`）。`probe_arith.log` 独立重算 units/得分/最后非零滞后一致；`audit_round2.out:1-10`、`audit_round3.out` 独立复算。**三台机器均已 Lean；最小性不 Lean**（H2）。
9. **40 态 Spectrum 主结论**：两台均 40 态、80 边、128 词同步、强连通、平稳；对**任意**非空 `A⊆ℕ` 的 `Z_A` law 相同（含 `A` 含 ≥8 的退化 law）；固定任务 `Y=X_{H(w)}` 甲 1/乙 1/2，`H(Y|Q)=0 vs 1`、`I=1 vs 0` bit；Gram `{5},{1,5}=1/8 vs 0`；组合 `3/2 vs 5/4`；`zVal=E[χ_A|Q]` 桥。Lean：`spec40_all_parity_laws`、`spec40_fixed_task`、`spec40_gram_summary`、`spec40_combined_task`、`spec40_same_scorecard`、`spec40_zVal_eq_condMean`（`probe_check.log:97-101`；`audit/logs/lean_check_round3_final2.log:118-158`）；审计从 A,B,H 自建 40 态机独立复核（`audit/RESULT.md:143-181`）；`给人看:23-28,110-123` 一致。
10. **k 份交错放大**：`40^k·k` 态、平稳、强连通（`∀k≥1`）、甲 `H(Y|Q)=0`/`I=k`、乙 `H=k`/`I=0`；`Copies.macroStronglyConnected_A/B`（`probe` 未含但 `audit/logs/lean_check_round3_final2.log:303-308`、`audit/RESULT.md:409-412`；`HARDBONES.md:14,24-25`；`给人看:29-31,134-135`）。`PROGRESS.md:19` 的“macroStronglyConnected 未做”是首轮旧文（H5）。
11. **Sync 恢复/强连通/下界**：704 词、449 前缀、强连通、`sync_loc_mean`、`sync_score_lower`（202+17/1984 下界）；`SyncTail` 严格 `>`（`sync_score_lower_strict`）、`m=270` 见证（`u 269 q0=π·7/16, g 270=0`）；`SyncTail2` `m=301` 见证；`Sync.sync_reset`、`sync_stronglyConnected`（`probe_check.log:49-58`；`audit/RESULT.md:309-314,372-397,503-516`；`给人看:67-78`）。一致。
12. **`w(15n)`、`M₁`、`301/287`**：见 H4；最终修正后的 `sync/tail/RESULT.md`、`给人看:72-77`、`PROGRESS.md:107-112,133-138`、`HARDBONES.md:15,26-29,63,72` 与 `audit/RESULT.md` 一致（残留 `sync/RESULT.md:12` 和旧审计日志除外）。
13. **`N=40`/Gram 32/17 的 SpecSmall**：`SpecSmall` 机检 `gram32=1/16 vs −1/16`、`gram17=−1/16 vs +1/16`、`all_laws_32/17`（`audit/logs/lean_check_round3_final2.log:141-146`；`audit_spectrum.py` 自建历史机复核）。它们不是固定任务 gap；`N=32/17` 最小性仅 `L=4,t=3` 族内（H2）。
14. **审计最终 hash/计数**：`plan_v6/reports/` 的 `VERIFY_V6R22_FINAL.log`、`BUILD_V6R22_FINAL.log`、`VERIFY_V6R22_KEYS_FINAL.log`、`COLLISIONS_V6R22_FINAL.log` 当前 hash 依次 `5F11AE288E2341C3`、`FC97156100D8CD4B`、`836D31F3A5215AEB`、`21B5E3E291979077`；`VERIFY` 28 个 `[PASS]` 求和 2034；`COLLISIONS` 58/4670/0；`BUILD` 尾 `Build completed successfully (18311 jobs)`。与 `audit/RESULT.md:38-40,571-588`、`给人看:191-202` 一致（本勘误独立计算/核对）。
15. **`PROGRESS.md §7–8` 与最终审计**：§7 的 Round 4 内容、§8 的 Round 5 内容（TierB/SyncTail2/RateC/SpecMin、开放项）与 `audit/RESULT.md §1.11/§1.12` 一致；仅 **§0/§1/§3/§4** 未随最终更新（H5）。
16. **`hstep` 的 `1≤m` 量词**：`LagBridge.lean:100-103,289-292` 实际为 `∀m, 1≤m → …`；`Profile.hstep`、`TierRead.hstep`、`LagBridge` 一致。`INTERFACES.md:52,74` 的摘录仍是旧 `∀m`（见 §2.9）。
17. **`ReadoutJoint` 的 `J_2` 公式与 `Readout` 的 `d=2` 边界**：`J2Joint=7+(49/64)(255−H)`、`E_high≥51/185`、`J_2≤597989/2960`；`J_0=0` 仅审计文字（无 Lean 声明冲突）；`readout_J2_bound` 只断言 `d=2`；`audit/RESULT.md:690-707,738`。一致。
18. **`SpecMin` 禁词/公理/规模**：文件 313 行 / 19,279 B / hash `72582CF5BE277C56`（本勘误核对）；不 import Mathlib；`cand_length` 无公理，`cand_good/cand_mc/cand_pairOK/n40_*` 仅 `[propext]`，`certificate_no_gap` 白名单（`audit/logs/lean_check_round3_final2.log:539-545`；`audit/RESULT.md:554-561`）；`probe_check.log:89-96` 一致。`spectrum/min/REPORT.md:327` 写“314 行”是笔误（应为 313；`audit/RESULT.md:33,479` 为 313）。
19. **`A=65536` 的 8 表并列 / `A=2^15`**：本勘误全枚举 `probe_tier_enum.log` 复核：A=65536 的 8 个 `U=86` 表（列出 8 个，含甲）；`minA[86]=65536`、`minA[87]=67584`；A=32767 仅全零表（`U=0`、`3899/32`），A=32768 仅 `t=(1,0,…,0)`（`U=1`、`117019/960`）；A=49152 28 表全 `U=72`；A=59392 唯一 `U=82` 表。`audit_tier_search.out:6-26` 独立一致。`给人看:63` 对 8 表并列一致；`tier/REPORT.md:19,97`、`tier/RESULT.md:37` 的“A=2^15 仅全零表”需改正（§2.3）。
20. **`ReadoutJoint` 的“51/185 只是（能量）下界”**：`51/185` 是 `E_high` 的下界、`J2` 的上界来源；不要把 `51/185` 说成“上界”，也不要把 `J2≤597989/2960` 说成 `J2≤202`（H2/§1.3）。文档整体正确。

---

## 2｜仅表述 / 时间差 / 无数学影响（含额外发现）

> 以下均**不改变 Lean 主声明或主数值**；按“旧文 → 证据 → 更正 → 影响”列出。按影响从大到小。

### 2.1 `PROGRESS.md §0`、§1、§4 与 §7–8 不一致（详见 H5）
- 已核：§7–8 与最终审计一致；§0/§1/§3/§4 是首轮快照（§3 明写“截至 17:25”）。
- 影响：若只看 §0，会以为 `rate_block_lower` 仍条件版、`macroStronglyConnected` 未做、alt/乙仅搜索证书、入口未写、红队只有 8 个脚本；这些均已被 §7–8 取代。**引用以 §7–8 + 文件头 + 审计终版为准**。
- `PROGRESS.md:85` “未完成项在各组 `RESULT.md` 明确列出”需打折扣：`tier/RESULT.md`、`tier/REPORT.md`、`sync/RESULT.md`、`spectrum/RESULT.md` 均有旧段（见下）。

### 2.2 `tier/REPORT.md:16` 乙“比 `2^126` 小约 35%”应为 **25%**
- 证据：`3·2^124 / 2^126 = 3/4`，省 `1/4=25%`（`probe_arith.log`）；同页 L17 的 alt“小约 9.4%”正确（9.375%）。
- 更正：“乙 `R=3·2^124` 是 `2^126` 的 `3/4`（少 1/4）；alt `29·2^121` 是 `29/32`（少 3/32≈9.375%）”。影响：仅表述/数值比喻；两处“最小”结论不变。

### 2.3 `A=2^15=32768` 的“仅全零表”写法错误（审计已指出，tier 文档未改）
- 旧文：`tier/REPORT.md:19`“`A=2^15=32768` 只有全 `t_j=0` 的表，`score=121.84375<125`”；`tier/REPORT.md:97`“`A=2^15` 仅全零表”；`tier/RESULT.md:37`“`A=2^15` 仅全零表 score=121.84375<125”。
- 证据（`probe_tier_enum.log`）：全零表的 `A=32767=2^15−1`，`score=3899/32=121.84375`；`A=32768=2^15` 的表是 `t=(1,0,…,0)`，`U=1`，`score=117019/960≈121.89479`。两者都 `<125`。
- 更正：“`A=2^15−1` 仅全零表（121.84375）；`A=2^15` 仅 `t=(1,0,…)`（121.89479）；都 `<125`；最小 2 的幂反例 `A=2^16` 的结论不变”。`audit/RESULT.md:678-680` 已指出；`audit_tier_search.out:24` 还指出“甲非唯一”。影响：仅表述；`A=2^16` 最小性不变。

### 2.4 `tier/RESULT.md`、`tier/REPORT.md` 的 Lean 进度仍是 17:15–17:20 快照
- 旧文：`tier/RESULT.md:40-101`“Lean 进度”、L90-93“乙/A=59392 未 Lean 形式化”；`tier/REPORT.md:220-225`“尚未完成：平稳/强连通/读头/得分……乙/A=59392 未 Lean 形式化”。
- 实际：Round 4 完成甲/alt（`TierRead`/`TierAlt`），Round 5 完成乙（`TierB`）；`tier/read/RESULT.md:167-298` 为最终 Tier 状态；`audit/RESULT.md:359-369,492-501`、`probe_check.log:7-29`。`tier/RESULT.md` 标题仍是“阶段 1 完成；Lean 进行中”。
- 影响：时间差/旧文；可能让读者误以为 Tier 未 Lean 化。以 `tier/read/RESULT.md`、`audit/RESULT.md §1.11/§1.12` 为准。

### 2.5 `sync/RESULT.md:12` 仍是旧 301 口径（H4）
- 旧文：`sync/RESULT.md:12`（“`m>286` 的最小非零尾：`m=301`……`m=287..300` 全零”）；`sync/RESULT.md:7` 已改正 `w(15n)`。
- 更正：见 H4；以 `sync/tail/RESULT.md:37,207`、`audit/RESULT.md:510-515`、`给人看:76-77` 为准。影响：仅表述；`∃m>286` 仍真。

### 2.6 `A=59392` 的“5 位/分数更高”残留（H1）与 `TierFinal.lean` 旧头注
- 旧文：H1 的三处文档（`给人看:56`、`tier/read/RESULT.md:229`、`tier/read/r2.md:66`）+ `TierFinal.lean:65`；`TierFinal.lean:10-12` 仍写“当前 `TierStat` 的 j>0 部分已机检、j=0 封块层在收尾；因此先交付条件组装”——最终 `tier126_counterexample` 已无条件（`TierFinal.lean:42-47`）；`TierFinal.lean:82-84` 已明确“搜索最优性仍为证书+全枚举，机器本身已 Lean”。
- 影响：注释/文档旧文；不影响声明。

### 2.7 `给人看的结果.md` 的若干旧句
- `给人看:20-22`：乙“（gap 3/160，搜索证书，非 Lean）”——Round 5 已 `TierB` 机检机器与精确值；仅最优性非 Lean（`给人看:57,64` 自己已写清）。应改为“乙机与精确值已 Lean；族内最小 R 的最优性仍搜索证书+全枚举”。
- `给人看:183`：“Spectrum N=40 固定任务最小性的 Lean 化（目前是 83,501 表穷举+纸面；N=32/17 Gram-only 已 Lean）”——与同文 `:106`、`:207` 矛盾；应改为“解析归约纸面 + `SpecMin` 机检有限证书；N=40 最小性非全 Lean”。
- `给人看:61`：“最小表……（已 Lean：`tier126_alt_exact`）”——Lean 的是该表机器/精确值；最小性仍是搜索/DP。建议写“该表机器已 Lean；最小性是族内搜索结论”。
- `给人看:204`：“9 个 Python 审计脚本”——终版 `audit/` 有 11 个 `audit_*.py`（其中 `audit_common.py` 为公共库，10 个可执行审计脚本），另有 `scratch_small.py`；`audit/RESULT.md` 表列 11 个 py 行 + `lean_check.lean`。
- `给人看:193`：第三轮新增模块只列 `TierB/SyncTail2/RateC`，漏 `SpecMin`（L207 有提）；补全为四项。
- `给人看:207`：“N=40 最小性从 83,501 全表**降级**为……”——证据强度未降级（同一命题、更小证明），宜写“归约为”；`83,501` 从主证明降为交叉核对。
- `给人看:191-202` 数字（28/2034/75/58-4670/0/18311 与 hash）已核一致。

### 2.8 `REPLAY.md` 的旧命令注释与 27 模块残留
- `REPLAY.md:209`：“`# 1) 入口/严格验收（同 §1/§2；27 模块）`”——§12 的最终快照是 28 模块（L205-206）；`_lead/patch_final4.py` 想改“入口与严格验收（同 §1/§2；27 模块）”但原文是“入口/严格验收”，替换未命中，故残留。
- `REPLAY.md:96`：“（以及若完成的 `C_le_two_log` / `rate_block_lower`）”；`:112`：“`spec40_zVal_eq_condMean`（若最终桥接完成）”——两项均已完成/已机检；旧条件句。
- `REPLAY.md:206`：`TierB`（乙表最小 R 反例）、`SyncTail2`（R=286 类 m=301 尾见证；全局 >286 最早 m=287）——`m=287` 不在 Lean（见 H4/PROGRESS §8 L137-138）；建议在 `SyncTail2` 后注“287 为 Python/审计见证，非 Lean”。`§12` 其余命令与声明一致。
- `REPLAY.md:145-148`（Round 4 快照）与 `:203-206`（Round 5）数字已核；`§11` 的 24/1724/61/54-4278/0/18303 正确。

### 2.9 `INTERFACES.md`（17:02 快照）未跟随后两轮
- `INTERFACES.md:52,74` 的 `lamM_eq_of_readhead`/`…Q` 摘录仍写 `hstep : ∀ m, …`，与 `LagBridge.lean:103,292` 的 `∀ m, 1 ≤ m → …` 不符；同文 `:320-323` 的修订记录已说明改为 `1≤m`，但摘录未同步。
- `INTERFACES.md:340`“Lean 仍优先甲；A=59392/乙 至少给计算证书”；`:341-342` 的最小性未逐项加 `L=4,t=3` 限定；`:318-344` 修订止于 17:00，未含 Round 4/5（RateC、TierAlt/TierB、SyncTail/SyncTail2、SpecMin）。
- 影响：旧接口文档；以实际源码与 `R23/INTERFACES.md` 为准。

### 2.10 `HARDBONES.md` 的旧句
- `HARDBONES.md:18`“第二轮结论摘要（截至 20:45）”——是 Round 4 中途摘要，不是收尾；Round 4 实际 20:59 最终 build、21:09 验收、21:10 审计收尾（`audit/RESULT.md:340-355`），`HARDBONES.md:70-73` 的 Round 5 摘要也不是最终（`audit/RESULT.md §1.12` 更晚）。`HARDBONES.md:3`“启动时间 19:50”与 `HARDBONES.md:57`“Round 5 21:45–”正确。
- `HARDBONES.md:74`“红队：第三轮增量复核待做（见最终 audit/RESULT.md）”——第三轮复核已完成（`audit/RESULT.md §1.12`）；旧句。
- `HARDBONES.md:45` 的“仍开放”清单是 Round 4 前快照；Round 5 H8/H12 已推进；`H10` 的“全局最早 m=287”是目标/口径，标“完成（item 1）”的只有 m=301 见证；`H12` 明写归约纸面。建议给 L45 加“历史（Round 4 前）”。

### 2.11 `audit/RESULT.md` 自身的时间差与旧日志
- 见 H3：§5 item 9/10（L741-748）与 §1.12H 冲突；§5 item 5（L735-736）未并入 `SpecMin`；`L741` 的 54/4278/0、`L743` 的“reports 仍为旧文件”均是 21:10 状态。
- `audit/RESULT.md:369` 的“已修正并重放”与 `audit_tier*.log` 的 165/164 不符（H4）。
- `audit/logs/audit_round3.out:81-94`（22:36–22:39/22:55 快照）仍写“`verify_final5.log` 尚未落盘/待 lead 最终验收”“`verify_keys.log` 0 B（`E3B0C442…`）”；而 `audit/RESULT.md:38-40,571-588` 已给出 23:07–23:08 的最终 hash。`audit_round3.log/.out` 的 mtime 14:55 UTC（22:55 本地）早于 `verify_final5.log`（23:07:30），故 **最终 hash 核对只在审计 RESULT 文字中（23:08），不在 round3 日志里**；本勘误 00:50 独立重算四个最终日志 hash，均与 RESULT/给人看一致。
- `audit/RESULT.md:19` 的“入口 28 模块全量”是 import 全量（139 个 `#check`/78 个 `#print axioms`），非 2034 条逐条；`L487` 也是“主声明”。（H3）
- `audit/RESULT.md:670-677` 的“甲不是唯一表、8 个并列”建议已部分落实：`给人看:63` 写了并列，`tier/REPORT.md:20,97-98`、`tier/RESULT.md:37-38` 未列并列；`audit_tier_search.out:24` 仍保留“tier RESULT 称甲是唯一……”的提醒（针对旧版文字）。当前 `tier/RESULT.md:37` 无“唯一”二字，但只写“甲是……反例”可能被读成唯一；建议后续明确“8 表并列，甲为其中之一”。
- 影响：引用风险，无数学影响。

### 2.12 `spectrum/min/REPORT.md` 的细节
- `:327` 写 `SpecMin.lean`“314 行”；实际 313 行（`wc -l`、`audit/RESULT.md:33,479`）。笔误。
- “3 个引理/3 条解析引理”（`:7-9`、`audit/RESULT.md:560`）与正文“引理 1–4”（`:88-213`）编号不一致；内容是 4 个引理（或把 3/4 合称），不影响证明。
- 引理 2 的 `w≥1` 分支：`w=15` 时 `r=7`、`r+8=15=w`，只有两个位置 `{7,15}`；需单列，`n_2+n_7≥2 ⇒ N≥40`（`spectrum/min/REPORT.md:160-168` 未改，`audit/RESULT.md:551-553,579-580` 已给修正；`N≥40` 不变）。
- `spectrum/RESULT.md:575-576` 仍说 N=40 最小性“未 Lean 化”——`SpecMin` 后应改为“归约纸面 + 有限证书 Lean；最小性整体非全 Lean”。旧组文档。
- 影响：仅纸面细节/旧文；N≥40 与 N=40 结论不变（审计已给 `w=15` 修正）。

### 2.13 其他旧文/名称
- `tier/RESULT.md:30`“`79·2^121? `79·2^11``”——表列应为 A=161792=79·2^11，R=79·2^121；`audit/RESULT.md:684` 记为笔误。无影响。
- `tier/RESULT.md` 的 `A=161792` 行与 F/score/gap 数值正确（`audit_tier_search.out:52-55` 给出 A=96256 与 A=161792 的 F/score/gap；本勘误全枚举未单独打印该行）。
- `PROGRESS.md:16` 的 `F=2013/16` 等数值正确；`:108` 的“真实前 286 项 105172565477/520093696”正确。
- `sync/RESULT.md:22-23` 已写 `m=302`/`∀N` 未机检；`:12` 是唯一 301 口径残留。
- `audit/RESULT.md:736`（§5 第 5 条）与 `:568` 的“N<40 归约引理纸面；`SpecMin` 仅有限证书”正确；仅第 5 条前半句“最小性仍……非 Lean”未区分“有限证书 Lean”。
- `_lead/patch_*.py` 是历史补丁脚本，不是报告；其中出现旧值（如 5 位、22:40、27 模块）属历史痕迹，不作为交付文本，但可用于重建时间线（本勘误已用）。

### 2.14 旧文 / 证据 / 更正 / 影响一览（仅表述、时间差、旧日志；均无数学影响）

| # | 旧文（文件:行） | 证据 | 更正 | 影响数学结论？ |
|---|---|---|---|---|
| 1 | `给人看:56`、`tier/read/RESULT.md:229`、`tier/read/r2.md:66`、`TierFinal.lean:65`：alt“比甲少 5 个二进制位/分数更高” | `probe_check.log:12-17`、`probe_arith.log`、`TierFinal.lean:68-80` | 见 H1/§3.4：`29/32`、省 `3/32≈9.375%`、`log2≈125.858`、仍 126 位；`126.029<126.233` | 否 |
| 2 | `tier/REPORT.md:16`：乙“比 `2^126` 小约 35%” | `probe_arith.log`：`3·2^124/2^126=3/4` | 25%（省 1/4）；`log2≈125.585`；仍 126 位 | 否 |
| 3 | `tier/REPORT.md:19,97`、`tier/RESULT.md:37`：“`A=2^15` 仅全零表（121.84375）” | `probe_tier_enum.log`：`A=32767` 全零表（3899/32）；`A=32768` 表 `t=(1,0,…)`（117019/960） | A=32767 才是全零表；两者都 <125；最小 2 的幂反例 A=2^16 不变 | 否 |
| 4 | `tier/RESULT.md:40-101`、`tier/REPORT.md:220-225`：Tier Lean 进行中、乙/alt 未形式化 | `probe_check.log:7-29`、`tier/read/RESULT.md:167-298`、`audit/RESULT.md:359-369,492-501` | 三台机器均已 Lean；仅最优性非 Lean（H2） | 否 |
| 5 | `sync/RESULT.md:12`：“`m>286` 的最小非零尾 `m=301`；`m=287..300` 全零” | `probe_tail.log`、`audit_round3.out:12-37`、`audit_round3.py:128-156` | 301 仅 R=286 类/qT 最早；全局最早 287（R=272，`q=(Qz,empty)`）；`m≥287` 全正；见 H4 | 否 |
| 6 | `给人看:20-22`：乙“（gap 3/160，搜索证书，非 Lean）” | `TierB.tier_minR_*`（`probe_check.log:18-29`）、`audit/RESULT.md:492-501` | 乙机器/精确值已 Lean；族内最小 R 的最优性仍搜索/非 Lean | 否 |
| 7 | `给人看:61`：“最小表……（已 Lean：`tier126_alt_exact`）” | `probe_check.log:12-17`；`probe_tier_enum.log` | Lean 的是该机器/精确值；最小性为族内搜索/DP | 否 |
| 8 | `给人看:183`：N=40 最小性 Lean 未做 | `SpecMin.lean:253-313`、`probe_check.log:89-96`、`audit/RESULT.md:543-561` | 解析归约纸面 + `SpecMin` 有限证书 Lean；整体非全 Lean；与 `:106,:207` 对齐 | 否 |
| 9 | `给人看:204`：“9 个 Python 审计脚本” | `audit/` 目录：11 个 `audit_*.py`（common + 10 可执行）+ `scratch_small.py` | 改为 10 个可执行审计脚本（+ `audit_common.py`） | 否 |
| 10 | `给人看:193`：第三轮新增模块漏 `SpecMin`；`:207`“降级” | `audit/RESULT.md:33-40`；`patch_final2.py` | 四项：TierB/SyncTail2/RateC/SpecMin；`83,501` 从主证明降为交叉核对（“归约”非“降级”） | 否 |
| 11 | `REPLAY.md:209`：“27 模块”；`:96,112`“若完成”；`:206` 287 口径 | `REPLAY.md:205-206`；`patch_final4.py` 未命中；`probe_check.log:55-58` | 28 模块；两处已完成；287 为 Python/审计见证、非 Lean（见 §2.8） | 否 |
| 12 | `INTERFACES.md:52,74`：hstep `∀m`；`:340` 旧 Lean 优先；`:341-342` 未加族限定 | `LagBridge.lean:103,292`；`probe_check.log:7-29` | `∀m, 1≤m →`；已修订为最终状态；最小性加 `L=4,t=3` | 否 |
| 13 | `HARDBONES.md:74`：红队第三轮待做 | `audit/RESULT.md:469-590`（§1.12 已完成） | 已完成（旧句） | 否 |
| 14 | `audit/RESULT.md:741-748`：item 9/10 旧快照/待补 hash；`:735-736` N=40 非 Lean；`audit_round3.out:81-94` 待 verify_final5；`audit_tier*.log` 165/164 | 本勘误 hash 核对（§1.14）；`audit/RESULT.md:38-40,510-515,554-561,571-588`；脚本/日志 mtime | 以文件头 + §1.12H 为准；N=40 有限证书 Lean、归约纸面；最终 hash 已核；167/166 以 `audit_round2.out` 为准 | 否 |
| 15 | `spectrum/min/REPORT.md:327`“314 行”；`:7-9`“3 引理” vs `:88-213` 引理 1–4；`:160-168` w=15 分支；`spectrum/RESULT.md:575-576` 旧“未 Lean” | `wc -l`=313；`audit/RESULT.md:551-553,579-580`；`audit/RESULT.md:543-561` | 313 行；4 个引理（或 3+1 合并）；w=15 单列（N≥40 不变）；`SpecMin` 后旧句应更新 | 否 |
| 16 | `tier/RESULT.md:30`“79·2^121?”；`tier/REPORT.md:20,97-98` 未列 8 表并列；`PROGRESS.md §0` 五行旧说；`_lead/patch_*` 旧值 | `audit/RESULT.md:684`；`probe_tier_enum.log`；H5；§2.13 | A=161792=79·2^11、R=79·2^121；A=65536 八表并列；§0 以 §7–8 为准；patch 仅作历史 | 否 |

---

## 3｜逐项明细（对应任务 1–5）

### 3.1 任务 1：`PROGRESS.md §0` 与 §7–8 的轮次/时间差；入口/定理/keys/碰撞/build；旧摘要与 `audit/RESULT.md` 终版覆盖

**时间差/轮次**
- 19:35 是**首轮快照标签**（`patch_counts.py`；`audit/RESULT.md:442`），不是第二轮；Round 4 为 19:50–21:10（`HARDBONES.md:3`、`PROGRESS.md:87`），审计复核窗口 20:40–21:10（`audit/RESULT.md:340`）。两者不矛盾。
- Round 5 为 21:45 起（`HARDBONES.md:57`、`PROGRESS.md:121`、`REPLAY.md:203`），审计复核 22:28–23:00（`audit/RESULT.md:469`）；**22:36/22:40 的 27 模块是中间快照**（`verify_final4` 22:37:59；`audit/RESULT.md:474-477`；`patch_final1.py` 曾写 22:40），不是最终；22:47–22:53 并入 `SpecMin`，最终 28 模块/23:05（log 23:07:30）。`patch_final2/3/4.py` 记录了 22:40→23:05、27→28、2027→2034、71→75、57-4645→58-4670 的替换。
- **入口模块 21→24→27→28**：`verify_final.log` 21；`verify_final3.log` 24；`verify_final4.log` 27；`verify_final5.log` 28（本勘误按 `[PASS]` 计数与求和）。
- **theorem/lemma 1265→1724→2027→2034**：同上；逐模块求和与日志一致（24→27 的增量为 TierB 257、SyncTail2 27、RateC 17、TierFinal +2；27→28 为 SpecMin +7）。
- **keys 41→61→71→75**：`audit/RESULT.md:303,354,476-481`；`patch_keys*.py` 增量 20/10/4；当前 `KEY_DECLS` 75；最终 `verify_keys.log` 75 条 PASS（hash `836D31F3A5215AEB`）。历史 41/61/71 无独立留存日志（当前 `verify_keys.log` 覆盖），由审计 + 补丁脚本重建。
- **碰撞**：51/3730/0（19:31）→54/4278/0（21:04）→57/4645/0（22:36）→58/4670/0（22:54/23:08）。最终 `COLLISIONS_V6R22_FINAL.log` 58/4670/0（hash `21B5E3E291979077`）。
- **build jobs**：18297（19:19）→18303（20:59）→18303（22:36）→18311（22:53:13）。最终 `BUILD_V6R22_FINAL.log` 18311 jobs（hash `FC97156100D8CD4B`）。
- **旧摘要与最终审计覆盖是否一致**：`PROGRESS §7–8` 与 `audit/RESULT.md` 终版基本一致；**`§0`/`§1`/`§3`/`§4` 不一致**（H5/§2.1），尤其 §0 的 Tier/Rate/k-copy/red-team/入口五行。`§0` 的“独立红队 8 个脚本全重放”与审计终版“11 个 py、部分实验未重放、k1_quick 未审”不一致。

### 3.2 任务 2：`audit/RESULT.md` 终版覆盖

| 领域 | 审计做了什么（独立/复核） | 仅 `#check`/沿用/未覆盖 |
|---|---|---|
| P0 202 位 | `audit_core.py`/`audit_quantifiers.py` 独立公式复算 15 位码、π/u/流恒等式、Λ 闭式、12943/64、267 前缀；`lean_check` `#check` 主声明（`audit/RESULT.md:57-74,224-235`） | 未对 2^202 图 BFS（构造 + 小 analog 整表）；Lean 证明体未逐行审（内核检查） |
| Readout 逐块/联合 | `audit_readout.py` 独立 Walsh/影响度/常数；`audit_round2.py` 独立核 `15/49−51/185`；`lean_check` 主声明（`:183-198,399-407`） | 15/49 开放；`[7,4,3]` n≥6、linear H_b≥2 等纸面/实验；REPORT3 仅部分重放（`:530-541`） |
| SyncControl/Sync/Score | `audit_sync.py` 独立 32768 控制表、BFS route、449/704、17 块、平稳/下界；`audit_core` 小 analog；`lean_check`（`:93-120,255-258,309-314`） | `Sync` 证明体未审；`lamM=Σπg²` 等式明确排除 |
| Sync tail | `audit_round2/3` 独立精确 `W_r/w/S(1)/M₁/extra/Λ_true(287,301,302)` + Hamming(7,4) 全状态 DP；m=287 单态见证（`audit_round3.py:128-156`） | 完整尾/M₁/Mmax/302/∀N 未 Lean；只 `#check` 270/301 见证与严格下界；`Mmax` 用 GF 纸面 |
| Tier | `audit_tier.py`/`audit_tier_search.py` 独立 W_t、全枚举 7,726,160、A=49152/59392/甲/并列、Λ/滞后；`audit_round2/3`；`lean_check` 三台机（`:122-137,359-370,492-501`） | 最小性/最优性非 Lean；旧 `audit_tier*.log` 仍 165/164（脚本已改未重跑）；`tier/RESULT.md` 旧 Lean 段未更新 |
| Spectrum 40/SpecSmall/Copies | `audit_spectrum.py` 自建 40 态、127 题、固定任务、Gram、组合、k=1,2,3、21 个 witness、32/17、4 个 N=40 对；`audit_spectrum_search.py` 独立 212,755/83,501/4 对/L≤3；`lean_check`（`:143-181,235-251`） | `zVal` 桥在审计中由 `spec40_zVal_eq_condMean` 机检 + 有限复核；`0∈A` 总化；`k≥4` 只结构/公式（k=1,2,3 实测） |
| spectrum/min + SpecMin | `audit_round3.py §5` 独立 212,755/146/1,101/4 对/266 小表；重放 `verify_min.py`；`lean_check` 7 条 SpecMin 声明（`:543-561`；`lean_check_round3_final2.log:520-545`） | 归约引理纸面；不机检“恰 4 对/N=40 最小”；`L=4,t=3` 外未处理 |
| Rate | `audit_round2.py §4` 独立穷举旧全 m `hstep`；`audit_round3.py §4` 重放 REPORT3 部分；`lean_check` 上界/分块下界/RateC（`:414-434,518-528`） | 随机码本、`C(r)~2lnr` 取极限、节点 4、`C_sync` 纸面；`rateC`↔`C(r)` 桥纸面；旧 `hstep` 全 m 未 Lean |
| 审计覆盖口径 | `lean_check.lean`：139 `#check` + 78 `#print axioms`（本勘误计数）；`import` 入口全量；`audit_*.py` 11 个（+`scratch_small.py`）；最终日志 hash 独立核对 | **不是** 2034 条逐条 `#check`/证明审计；`--all` 是 lead 的 `verify_r22.py`；REPORT3 的 n=4、7-S 预合成、k1_quick 未独立重放；§5 item 9/10 旧文 |

**结论**：审计终版**未声称全 Lean**，纸面/开放项清单（`audit/RESULT.md:37-43,711-748,563-569`）准确；需要修正的是“无未修正”的覆盖范围（H3）与审计内部 §5/旧日志（H4/H5）。

### 3.3 任务 3：“最小”所指集合（汇总；详见 H2/§0）
- **202 位**：`R=2^187·32767` 是固定构造的状态数；最小越界前缀 267 是 Lean 机检的**该机前缀和**最小 N（全局于该机；不是“所有机器最小反例”）。`r7plus_min_prefix_267` + `Profile.min_prefix_267`。
- **40 态**：`L=4,t=3` 掩码族固定任务 gap 最小；N≤40 全枚举 212,755、N≤38 共 83,501；N=40 恰 4 个有向对（同一多重集 `{1^6,2^4,3^3,4^2,5^1}`，`x=6,n2=4`）；**不是全机器最小**；`SpecMin` 只有限证书；归约纸面；`L≤3` 无 gap；`L≥5` 未搜。
- **Gram-only**：`L=4,t=3` 最小 32/17；`L≤3` 更小（16/9、8/5、6/3）；全局跨 L 最小 6/3 在 L=1；32/17 不是全局最小；不是固定任务 gap；`SpecSmall` 机检 32/17 的 Gram/law，最小值本身非 Lean。
- **Tier**：三台机器 Lean；最优性均非 Lean；甲是最小 2 的幂 A（A=2^16），A=65536 有 8 表并列；alt 是族内最小“R<2^126 且 score>126”；乙是族内最小“score>F(R)”，R 最小（3·2^124=24·2^121 < 29·2^121）；`A=2^15` 写法见 §2.3。
- **其他**：`179` 是宽上界，不是紧尾；实际最后非零 167/166；`A=65536` 上最高分是族内结论；`A=49152/59392/96256/161792` 都是“本族内”。

### 3.4 任务 4：`tier126_alt_exact` 的 `29·2^121` 与 `2^126`（H1 详表）
| 项 | 甲 | alt（A=59392） | 乙（A=49152） |
|---|---:|---:|---:|
| R | `2^126` | `29·2^121` | `3·2^124` |
| R / 2^126 | 1 | **29/32** | **3/4** |
| 省状态 | — | **3/32≈9.375%** | **1/4=25%** |
| `log2 R` | 126 | **125.85798** | **125.58496** |
| 定长状态编号 | 126 位 | **仍 126 位**（`⌈log2 R⌉=126`） | **仍 126 位** |
| `F(R)` | `126` | `2013/16=125.8125` | `251/2=125.5` |
| `score` | `3787/30=126.2333` | `30247/240=126.02917` | `20083/160=125.51875` |
| `score−F` | `7/30` | `13/60` | `3/160` |
| 最后非零 | 167 | 166 | 166 |
| Lean（机器/精确值） | `tier126_exact` | `tier126_alt_exact` | `tier_minR_exact`/`tier_minR_counterexample` |
| 最优性 | 搜索/族内 | 搜索/族内 | 搜索/族内 |

- 常见误写：`比甲少 5 个二进制位`（错：仅指数少 5，系数 29 补回 ~4.858 位）；`分数更高`（相对甲错：126.029<126.233；相对 126/F(R) 才对）；`乙比 2^126 小约 35%`（错：25%）。
- 正确口径：“`29·2^121` 比 `2^126` 少 `3/32` 的状态；`log2` 只少 0.142 位；定长仍是 126 位；它比乙 `3·2^124`（24·2^121）大 `5·2^121`，但 score 超过 126（乙不超过）”。

### 3.5 任务 5：其他口径逐项核对（“有则勘误，无则注已核一致”）

| 口径 | 最终实际 | 证据 | 状态 |
|---|---|---|---|
| `w(15n)=2^{-n}` | 仅 `n=1..15`；`w(240)=−1/65536`、`w(255)=−27/131072`；`Mmax=∞` 用 `W=N/D` 非多项式有理函数 + `r=0` 类 | `probe_arith.log`；`sync/tail/RESULT.md:21,116,184`；`audit/RESULT.md:385-390` | **终稿一致**；旧论据已删 |
| `m=301` 与 `287` | 301 仅 `R=286` 类/qT 最早；全局 `>286` 最早 287（`q=(Qz,empty)`，R=272，z=7/16，g=0）；`Λ_true(m)>0` 对全部 `m≥287` | `probe_tail.log`；`audit_round3.py:128-156`；`audit_round3.out:12-37`；`sync/tail/RESULT.md:37,207`、`给人看:76-77`、`HARDBONES.md:63,72`、`PROGRESS.md:137-138` | **终稿一致**；`sync/RESULT.md:12` 残留（H4） |
| Rate 旧全 m `hstep` | upTo `m<K*n` 是充分弱前提；旧全 m 未 Lean 化但独立穷举为真；`h≤K*n` 不可放宽（`n=2,K=1,f=最新位`，`Λ(3)=0<1/2`） | `rate/RESULT.md:63,85-88`；`rate/REPORT.md:270,301,521`；`audit/RESULT.md:423-432`；`给人看:143-144` | **已核一致**；旧错仅作历史引用 |
| 最后非零 167/166 | 甲 167；乙/alt 166；maxgap1 168、maxgap2 169；旧 165/164 是 `DATA[:t]` 漏校验坐标 c=1 | `probe_arith.log`；`audit_round2.out:1-10`；Lean 声明（H4） | **终稿一致**；`audit_tier*.log` 旧（H4） |
| A=59392 数值 | `R=29·2^121<2^126`；`F=2013/16`；`score=30247/240=126+7/240`；`gap=13/60`；`U=82` 唯一表；minA[82]=59392 | `probe_arith.log`、`probe_tier_enum.log`；`audit_tier_search.out:8-10`；`TierFinal.tier126_alt_exact` | **已核一致** |
| ReadoutJoint | `E_high≥51/185`（能量下界）⇒ `J2≤597989/2960=202+69/2960`（>202）；`J2≤202` 需 `E_high≥15/49`；差 `276/9065`；开放 | `probe_check.log:33-40`；`readout/RESULT.md:200-217,297-301`；`jointlean/RESULT.md:15-31`；`audit/RESULT.md:399-407` | **已核一致**；未声称 `J2≤202` |
| `SpecMin` 非全 Lean | 146 表/1,101 对/4 见证机检；归约引理纸面；不是无条件全 Lean 定理 | `SpecMin.lean:1-25,253-313`；`audit/RESULT.md:554-561`；`probe_check.log:89-96` | **已核一致**；`audit §5 item 5`、`给人看:183` 旧句（§2.11） |
| SyncScore 下界 | `Λ(m)≥∑πg²`；`sync_score_lower : 202+17/1984 ≤ ∑_{m<286} syncLam(m+1)`；无等式 | `SyncScore.lean:1-10,378,394,418`；`probe_check.log:41-48`；`audit/RESULT.md:309-314` | **已核一致** |
| `rateC_le_two_log` 与 `C(r)` 桥 | Lean 上界是 `rateC`（有限窗口 `sSup`）；`C(r)` 桥纸面（非负项；强连通不改变 sup）；`C(r)~2lnr`/随机码本/极限纸面 | `Rate.lean:1801-1807,1822`；`probe_check.log:59-67`；`rate/REPORT.md:45,137,252`；`给人看:90-91`；`audit/RESULT.md:288,328,525-528` | **已核一致**（`rate/RESULT.md:14,41` 写法宜补 `rateC` 限定） |
| 202 位数值 | `R=2^187·32767`；`Σ=12943/64`；`F=3309567/16384`；`M₁−F=3841/16384`；min prefix 267 | `audit/RESULT.md:57-74,226-233,294-296`；`给人看:9-19,53-58`；`probe` 未重复（审计独立） | **已核一致** |
| 40 态/127 题 | 40 态/80 边/128 词同步/强连通；任意非空 A law 同；固定任务 1 vs 1/2；Gram 1/8 vs 0；组合 3/2 vs 5/4 | `audit/RESULT.md:143-181`；`probe_check.log:97-101`；`给人看:110-123` | **已核一致**；N=40 最小性仅族内（H2） |
| Tier 乙不超 126 | `R=3·2^124`；`F=251/2=125.5`；`score=20083/160=125.51875<126`；gap 3/160 | `probe_arith.log`；`probe_check.log:18-29`；`audit/RESULT.md:128-129` | **已核一致** |
| `A=65536` 并列 | 8 表 `U=86/score=3787/30`；甲为其一；`minA[87]=67584` | `probe_tier_enum.log`；`audit_tier_search.out:14-26`；`给人看:63` | **已核一致**；tier/REPORT 未列并列（§2.11） |
| `A=2^15` | 全零表 A=32767（121.84375）；A=32768 是 `t=(1,0,…)`（117019/960≈121.8948）；都 <125；最小 2 的幂反例 A=2^16 | `probe_tier_enum.log`；`audit/RESULT.md:678-680` | **旧文需改**（§2.3） |
| `A=161792` 行 | A=161792=79·2^11、R=79·2^121、F=8143/64、score=24521/192、gap=23/48；tier/RESULT 的“79·2^121?”是笔误 | `audit/RESULT.md:684`；`audit_tier_search.out` 最大 gap | **数值一致**；笔误（§2.13） |
| `Readout` `d=0`/`J_0` | `J_0=0`，仅审计边界记录；无 Lean 冲突 | `audit/RESULT.md:659,738` | **已核一致** |
| `0∈A` 总化 | `χ_A:=0`；`A` 非空；对正滞后集无影响 | `audit/RESULT.md:274,568,736` | **已核一致** |
| 202 位图 BFS | 未做 2^202 BFS；构造 + 小 analog 整表 | `audit/RESULT.md:737` | **已如实记录** |

---

## 4｜结论与引用建议

1. **数学结论**：R22 主定理、主数值、主 Lean 声明（P0、Readout 逐块、ReadoutJoint 上界、Sync 复位/强连通/下界与 270/301 见证、Tier 三台机精确值、40 态/SpecSmall/∀k、Rate 上界/无条件分块下界/RateC、`SpecMin` 有限证书）**均未被本次勘误推翻**；本次独立 `probe_check.lean` 对 28 个模块入口做了 25 条 `#check` + 6 条 `#print axioms`，EXIT=0，与审计/验收日志一致。
2. **必须改写的表述**（按优先级）：
   - 任何“省 5 位/少 5 个二进制位”或“alt 分数比甲高”→ 用 H1 的 `29/32、3/32、0.142 位、126 位定长、126.029<126.233`；乙用 `3/4、省 1/4、125.585、仍 126 位`。`tier/REPORT.md:16` 的 35% → 25%。
   - 任何把 `N=40`/`32/17` 说成**全机器/全局**最小 → 加 `L=4,t=3` 族内；`SpecMin` 只有限证书；归约纸面；Tier 最优性非 Lean；A=65536 八表并列。
   - 任何“审计/全 Lean/无未修正”的绝对化 → 按 H3 限定；`lean_check` 是 139 `#check` 抽样 + 入口 import；全 2034 由 `verify_r22.py --all`；纸面/开放项照 `audit/RESULT.md:37-43,563-569` 列。
   - 任何“`m>286` 最早 301” → 改为“`R=286` 类/qT 最早 301；全局最早 287（R=272 类），且所有 `m≥287` 非零”；`m=287` 见证非 Lean。
   - 任何“甲/乙/alt 最优性已 Lean” → 三台机器 Lean，最优性搜索/非 Lean；`tier_minR_*` 是机器名，不是最小性定理。
   - 时间/快照：用 H5 的 19:35（首轮）/ 22:36–22:40（27 模块中间）/ 23:05–23:15（最终 28 模块）；不要写“22:40 最终”或“27 模块最终”；`REPLAY.md:209` 的 27 模块应改 28。
3. **不要引用为证据的旧物**：`audit/logs/audit_tier*.log`（165/164）；`PROGRESS.md §0` 单独；`tier/RESULT.md`/`tier/REPORT.md` 的 Lean 进度段；`sync/RESULT.md:12`；`给人看:183`；`audit/RESULT.md §5` item 9/10 与“21:10 最终”字样；`_lead/patch_*.py` 中的旧值（仅作时间线证据）。
4. **R22 文件未改动**：本次只读 R22；所有新文件在 `plan_v6/runs/R23/errata/` 与本文件。旧报告的时间差按原样保留；本勘误不“倒改”旧报告。

---

## 5｜复现与证据索引

**本勘误新增（均在 `plan_v6/runs/R23/errata/`）**
```powershell
cd <build-workspace>
python -B plan_v6\runs\R23\errata\probe_arith.py        # 比值/位数/F/J2/w/表 units/score/last lag
python -B plan_v6\runs\R23\errata\probe_tail.py         # W_r, Λ_true(270/287/301/302/316)
python -B plan_v6\runs\R23\errata\probe_tier_enum.py    # 7,726,160 表全枚举（~70 s）
# Lean #check / #print axioms（在 mathlib_env 下；EXIT=0）：
cd lean
..\lean-4.36.0-windows\bin\lake.exe env lean ..\plan_v6\runs\R23\errata\probe_check.lean
```
日志：`probe_arith.log`、`probe_tail.log`、`probe_tier_enum.log`、`probe_check.log`（均在 `runs/R23/errata/`）。

**R22 证据（只读）**
- 最终验收：`plan_v6/reports/VERIFY_V6R22_FINAL.log`、`BUILD_V6R22_FINAL.log`、`VERIFY_V6R22_KEYS_FINAL.log`、`COLLISIONS_V6R22_FINAL.log`（hash 见 §1.14；注意 keys 文件实际名为 `VERIFY_V6R22_KEYS_FINAL.log`）；`_lead/verify_final.log`、`verify_final3.log`、`verify_final4.log`、`verify_final5.log`（历史 21/24/27/28 模块）。
- 审计：`runs/R22/audit/RESULT.md`（最终 §1.12H；§5 旧文注意）；`audit/logs/lean_check_round3_final2.log`；`audit/logs/audit_round2.out`、`audit_round3.out`、`audit_tier_search.out`；`audit_round3.py:128-156`；`audit_tier.log:39-40,48-49`、`audit_tier_search.log:44-47,50-56`（旧 165/164）。
- 源码/声明：`TierFinal.lean:42-99`；`TierAlt.lean:3593-3616`；`TierB.lean:3590-3608`；`TierRead.lean:2061-2075`；`TierRead`/`TierAlt`/`TierB` 的 `readableAt_far`/`tier_lamM_*`；`ReadoutJoint.lean:777-790`；`SyncScore.lean:378-425`；`SyncTail2.lean:284-405`；`Rate.lean:1801-1822`；`SpecMin.lean:253-313`；`LagBridge.lean:100-103,289-292`。
- 摘要/组报告：`runs/R22/PROGRESS.md`（§0/§7/§8）；`给人看的结果.md`；`HARDBONES.md`；`REPLAY.md`；`INTERFACES.md`；`tier/REPORT.md`；`tier/RESULT.md`；`tier/read/RESULT.md`；`sync/RESULT.md`；`sync/tail/RESULT.md`；`rate/RESULT.md`；`rate/REPORT.md`；`readout/RESULT.md`；`readout/jointlean/RESULT.md`；`spectrum/min/REPORT.md`；`spectrum/search/REPORT.md`；`spectrum/RESULT.md`。
- 补丁/时间线：`_lead/patch_final{1,2,3,4}.py`、`patch_w301*.py`、`patch_progress*.py`、`patch_keys*.py`、`patch_report11.py`（历史 22:40、27 模块、5 位等的来源；只作证据）。

**一句话交接**：R23 引用 R22 时，主结果照 `audit/RESULT.md` 终版 + `probe_check.log`；涉及“最小/5 位/301/快照/无未修正”时，照本勘误 H1–H5 与 §2 改写；旧文件保持原样，不做倒改。
