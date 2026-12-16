# 红队独立复核报告 — Track8_TransformChain（Reviewer R8 / 零信任）

- **复核对象**：`lean/MathlibEnv\V3\Track8_TransformChain.lean`（1238 行；`verify_v3.py` 口径 66 条 public theorem；源码 `theorem` 声明共 68 条，差额为 2 条 `@[simp]` 桥接引理，见 §1.5）
- **题面**：`<build-workspace>/plan_v3\10_plan_v3_差异多维量化与跨学科结构探索.md` 第 77–88 行（试验场 8，V8.1 信息税累加 + 零税⇔充分统计量；V8.2 非交换性/顺序不可逆）
- **合约**：`<build-workspace>/plan_v3\V3_AGENT_CONTRACT.md` §6 Track8（第 225–241 行）；另核对 §4.3 第 118 行与 §6 第 231–232 行的"推荐路线"
- **复核方式**：独立 `lake build` + **绕过 olean 缓存的 fresh `lake env lean` 全量再精化** + 私有副本 `verify_v3.py` 公理审计 + 逐条签名/语义核对 + 数值重算探针（按 Lean 定义逐点重写 I/H/KL）+ 独立 Lean 边界探针 `<build-workspace>/scratch\review8_probe.lean`（exit 0，0 error）
- **写入纪律**：本次复核**未修改、未触碰任何 `.lean` 文件**（被审文件 61372 bytes，复核全程只读）。只新增了 scratch 探针/脚本与本报告 `<build-workspace>/plan_v3\review\REVIEW_Track8.md`。

---

## 结论：**PASS-with-concerns**

一句话：**数学本体干净，无假命题、无偷渡、无空真伪装，作者自报的两处 PARTIAL 均"诚实"；但 V8.1③ 的"税"在形式化上不等于题面的 δ_i（chain rule 缺失），V8.2④ 的 V-族取"满支撑全族"而非合约要求的"线性族"，导致 V-侧退化为香农侧的同义反复。** 因此给 PASS-with-concerns，不给纯 PASS。

判定依据：

1. 独立复跑 0 error（含 fresh elaboration）、禁用词 0、66/66 公理审计干净（5 条零公理，其余仅 `propext / Classical.choice / Quot.sound`）。
2. 题面 V8.1①② 与 V8.2①–④ 的 20 条题号对应定理，**量词范围、对象类型、结论方向全部与题面对应**，无"任意改特定""所有改部分""结论反向"。
3. 两处 PARTIAL 在文件头 51–66 行**主动、准确、不粉饰地披露**（我逐条核实其披露内容与源码事实一致）。
4. 作者声称的"合约两条推荐路线被证伪"**两条均经我独立核实为真**（见 §4）——这是诚实度的正证据。
5. 遗留问题集中在"口径/完整性"而非"正确性"：V8.1③ 字面目标差一条 chain rule；V8.2④ 的 V-族选择使该小节的独立信息量显著缩水（见 §5 重要 I1/I2）。

---

## 1. 复跑证据（全部为我自己执行，非引用作者报告）

### 1.1 lake build

```
cd /f/Leantest/mathlib_env
/f/Leantest/lean-4.36.0-windows/bin/lake.exe build MathlibEnv.V3.Track8_TransformChain
→ ⚠ [18257/18257] Ran MathlibEnv.V3.Track8_TransformChain
→ Build completed successfully (18257 jobs).   exit 0
```

注意：该次输出带 `[18256/18257] Replayed MathlibEnv.V3.Track8_TransformChain` —— **是缓存 replay，不能作为"当前源码可编译"的证据**。故补 §1.2。

### 1.2 绕过 olean 缓存的 fresh elaboration（关键项）

```
cd /f/Leantest/mathlib_env
/f/Leantest/lean-4.36.0-windows/bin/lake.exe env lean MathlibEnv/V3/Track8_TransformChain.lean
→ exit code 0（实测：命令尾接 && echo LEAN_EXIT_0 打印 LEAN_EXIT_0）
→ 仅 8 条 warning，全是风格类，无 error：
   487:5  Variable name `hinj` is not explicitly referenced.
   520:50 Variable name `hJ` is not explicitly referenced.
   730:43 `<;>` 可换成 `;`（unnecessarySeqFocus）
   991:8  simp 参数 `Track4a.logb_two_half` 未使用
   1024:40 不可达 tactic：`<;>`、`ring` never executed
```

结论：**不是缓存假通过**。当前源码本身可 0 error 精化（导入模块用现成 olean，属标准 fresh module check）。

### 1.3 官方验收脚本（私有副本，避免与其它 Track 抢临时文件）

```
python -c "…verify_v3.py → 把 _tmp_verify_v3_axioms.lean 改为 _tmp_verify_v3_review8.lean → 写 scratch/verify_v3_review8.py…"
python <build-workspace>/scratch/verify_v3_review8.py MathlibEnv.V3.Track8_TransformChain
→ === Building MathlibEnv.V3.Track8_TransformChain via lake build ===
→ [OK] Built MathlibEnv.V3.Track8_TransformChain (1238 lines, 66 public theorems, 0 forbidden words)
→ [PASS] All 66 theorems in MathlibEnv.V3.Track8_TransformChain passed axiom audit cleanly (zero-axiom: 5)!
```

### 1.4 禁用词 / `set_option` / 垃圾项自查

- `grep -nE 'sorry|admit|axiom |native_decide|unsafe|implemented_by|extern'` → **无输出**（0 命中）。
- `#check` / `#print` / `example` 垃圾 → **无**。
- `set_option` 仅 1 处：第 88 行 `set_option linter.unusedSectionVars false`。**没有** `maxHeartbeats` 放大、没有关闭 `autoImplicit`/`debug`/`pp` 之类掩盖；该 `set_option` 不影响任何证明正确性（只关"未使用 section 变量"提示），但见建议 S2。
- 公理审计：66 条全部落于允许集合；其中 5 条"does not depend on any axioms"（零公理），其余仅 `[propext, Classical.choice, Quot.sound]`。

### 1.5 计数口径（必须写进总账的细节）

- `verify_v3.py` 的 `extract_theorems` 正则只匹配行首 `theorem`，**不匹配 `@[simp] theorem`**。本文件因此被计为 **66**；实际 `theorem` 声明为 **68** 条（多出 `chain_zero`、`chain_succ`，见 432/434 行，均为 `rfl` 证明，无任何风险，但未进入公理审计）。
- 66 条中，与文件头"编号↔名字"表直接对应的题号/桥接定理 = **20 条**（V8.1 侧 7 条 + V8.2 侧 13 条）；其余 **46 条为纯辅助**（68 声明口径下辅助为 48 条）。

### 1.6 集成状态

`MathlibEnv/V3.lean:31` 已 `import MathlibEnv.V3.Track8_TransformChain`（并见 22 行说明），Lead 侧串联就位；`Common.lean` / `EntropyAlgebra.lean` 未被本报告复核过程触碰。

---

## 2. 逐条核对表

记号：`J : Y → S → ℝ`（`IsJointPMF J`），`T : Fin k → S → S`，`chain T 0 = id`、`chain T (i+1) = step T i ∘ chain T i`（424–435 行），`infoJ i = mutualInfo (pushJ J (chain T i))`（446–447 行），`taxJ i = infoJ i − infoJ (i+1)`（450–451 行）。

### V8.1① 精确逐层累加 + 每步非负

| 定理 | 源码行 | 精确陈述（转述自查） | 题面 | 判定 |
|---|---|---|---|---|
| `v8_1_1_telescope` | 455–466 | `infoJ J T 0 − infoJ J T k = ∑ i ∈ range k, taxJ J T i` | `I(Y;S₀) − I(Y;S_k) = Σ δ_i` | **PASS**（`Finset.sum_range_sub` 精确望远镜，无需 PMF 前提） |
| `v8_1_1_dpi` | 469–473 | `hJ : IsJointPMF J → infoJ J T (i+1) ≤ infoJ J T i`（**对一切 `i : ℕ`**） | 每步 `δ_i ≥ 0` | **PASS**（确定性推前 DPI；`i ≥ k` 时 `step = id` 退化为等号，命题仍真） |
| `v8_1_1_tax_nonneg` | 476–483 | `0 ≤ infoJ J T 0 − infoJ J T k` | 累加非负 | **PASS**（逐项 DPI 求和） |

**index 口径攻击（`i` 与 `i+1` 是否错位）**：无错位，且文件头 15–16 行明写换算式 `δ_i = taxJ (i−1)`。核查：`chain T i` = 依次施加 `T₀,…,T_{i−1}`（`step T i` 是 0-index 的 `T_{i+1}` 步），故 `infoJ i` = 题面 1-index 的 `I(Y;S_i)`，`taxJ i = δ_{i+1}`。定理 `v8_1_2_inj_zero_tax` 用 `T ⟨i, hi⟩`（i<k）恰是 `S_i → S_{i+1}` 那一步，与 `infoJ i = infoJ (i+1)` 的结论自洽。**未发现 off-by-one**。

**边界攻击**：`k = 0` 时望远镜退化为 `0 = 0`（真，非错误；文件未设 `k ≥ 1` 隐藏前提）。`S = Unit`、`Y = Unit` 时 DPI 前提可满足、结论成立。二者均由我写的独立探针 `review8_probe.lean`（A1/A2）以 `example` 实测通过（exit 0）。

### V8.1② 可逆步零税

| 定理 | 源码行 | 精确陈述 | 题面 | 判定 |
|---|---|---|---|---|
| `v8_1_2_relabel_invariant` | 520–543 | `IsJointPMF J → Function.Injective g → mutualInfo (pushJ J g) = mutualInfo J` | 重标号不改变 MI | **PASS**（有限型上单射⇒`Equiv`；`H(Y)` 不变、`H(gS)=H(S)` 经 `Equiv.sum_comp`、`H(Y,gS)=H(Y,S)` 经 `Y×S` 重排） |
| `v8_1_2_inj_zero_tax` | 547–552 | `i < k → Function.Injective (T ⟨i,hi⟩) → infoJ J T i = infoJ J T (i+1)` | 支撑上单射 ⇒ δ_i = 0 | **PASS（强版）**，题面弱版未形式化 → 见 PARTIAL(b) 裁定 |

机制核查：`pushJ_apply_of_injective`（507–510）证明单射推前逐点等于 `J y (e.symm s)`（纤维单点），再用 `pushJ_comp` + `v8_1_2_relabel_invariant` 得 `pushJ J (chain (i+1)) = pushJ (pushJ J (chain i)) (T i)` 的 MI 不变。**结论正确、无循环**。

### V8.1③ 零税 ⇔ 充分统计量

| 定理 | 源码行 | 精确陈述 | 题面 | 判定 |
|---|---|---|---|---|
| `v8_1_3_cmi_nonneg` | 947–949 | `0 ≤ cmiJ J T i` | 税非负 | **PASS**（逐纤维 Gibbs：`sum_klDiv_nonneg`，891–900） |
| `v8_1_3_tax_zero_iff_sufficient` | 954–961 | `cmiJ J T i = 0 ↔ ∀ s₁ s₂, 0<margY P s₁ → 0<margY P s₂ → step T i s₁ = step T i s₂ → SameRow P s₁ s₂`（`P = pushJ J (chain T i)`） | `δ_i=0 ⇔ 同纤维 Y-条件分布一致` | **对 `cmiJ` 成立（PASS）；对题面 `δ_i` 未桥接（PARTIAL(a)，见 §3）** |

**`SameRow` 是否等于题面的"对 Y 的条件分布完全一致"？** 是。`rowJ P s y = P y s / margY P s`（757 行），在 `margY P s > 0` 时恰为 `P(Y=y | S=s)`；`SameRow P s₁ s₂ := ∀ y, rowJ P s₁ y = rowJ P s₂ y`（760 行）即逐点条件分布相等。注意 Lean 中 `x/0 = 0`，零质量纤维的 `rowJ` 全零因而"平凡相等"，但**双向定理的两侧都把假设限制在 `0 < margY`**（`v8_1_3_tax_zero_iff_sufficient` 的 RHS 与 `sum_klDiv_eq_zero_iff` 的 `h1/h2`），故没有把零质量行"混进来"的漏洞。

**`klDiv_eq_zero_iff` 使用是否真用、`Real.logb 2 0 = 0` 是否污染？** 
- `⇒` 方向：`sum_klDiv_eq_zero_iff`（903–944）先由加权和为零 + 逐项非负得每条 `margY>0` 的 KL 为零（`mul_eq_zero`，权重正），再调 `row_eq_of_klDiv_zero`（860–863）→ 公共的 `klDiv_eq_zero_iff`（`Common.lean:224`）→ `pmf_eq_of_agree_on_support`（830–857，用总质量 1 补零处）。**真用了 `klDiv_eq_zero_iff`**，不是拿 `logb 0 = 0` 蒙混：该引理前提要求 `q` 在 `p` 支撑上严格正（`rowJ_pushJ_pos`，816–827 保证）。 
- `⇐` 方向：由纤维一致性证 `rowJ (pushJ P g) (g s) = rowJ P s`（`rowJ_pushJ_eq`，867–888），再 `klDiv_self_zero` 得每项 0。**精确给出了"同纤维条件分布一致"的含义**。 
- 结论：V8.1③ 在 `cmiJ` 口径下**双向完整、无 `logb 2 0` 垃圾**。但我用 `grep` 核查全文：**没有任何定理把 `cmiJ` 与 `taxJ`（或 `infoJ i − infoJ (i+1)`）联系起来**——`cmiJ` 只出现在 763 定义、948、956；`taxJ` 只出现在 450、456–483。数学上二者相等（我做了独立数值验证，见 §3），形式化上不连通。

### V8.2① 可逆升维重排

| 定理 | 源码行 | 陈述 | 判定 |
|---|---|---|---|
| `v8_2_1_tLift_involutive` | 577–579 | `∀ z, tLift (tLift z) = z`（Bool³ 上 `cases` 8 种全枚举） | **PASS** |
| `v8_2_1_tLift_bijective` | 582–588 | `Function.Bijective tLift` | **PASS**（对合⇒单射+满射） |

定义核查：`tLift (a,b,c) = (a, b, c != (a != b))`（557–558）与题面逐字一致；探针 A7 证明第三位 `= c ^^ (a ^^ b)`（对合性由此显然）。

### V8.2② 链 1（先重排后截断）= XOR 可读

| 定理 | 源码行 | 陈述 | 判定 |
|---|---|---|---|
| `v8_2_2_chainF1_eq` | 591–593 | `chainF1 (x₁,x₂) = (false,false, yxor x₁ x₂)` | **PASS**（4 输入 `cases` 全枚举） |
| `v8_2_2_chain1_third` | 596–597 | `(chainF1 (x₁,x₂)).2.2 = yxor x₁ x₂` | **PASS** |
| `v8_2_2_chain1_bit` | 733–736 | `mutualInfo (graphJoint chainF1) = 1` | **PASS**（见下"是否垃圾值"攻击） |

### V8.2③ 链 2（先截断后重排）= 永久坍缩

| 定理 | 源码行 | 陈述 | 判定 |
|---|---|---|---|
| `v8_2_3_chain2_const` | 600–601 | `chainF2 (x₁,x₂) = (false,false,false)` | **PASS** |
| `v8_2_3_chain2_zero` | 739–741 | `mutualInfo (graphJoint chainF2) = 0` | **PASS** |
| `v8_2_noncommutative` | 744–747 | 两链 MI `1 ≠ 0` | **PASS** |

**`graphJoint` 是否真对应题面"从 z₀ 出发的均匀 XOR 任务"联合分布？** 是。`graphJoint f x z = if f x = z then 1/4 else 0`（606–608）：`x : Bool×Bool` 均匀（每个 1/4），`z = f x` 为确定性输出，即 `(X, chain(X))` 的图联合律；`chainF1 = tDrop ∘ tLift ∘ z0`（571）、`chainF2 = tLift ∘ tDrop ∘ z0`（574）——复合顺序与题面"先重排后截断 / 先截断后重排"**完全一致，没写反**（探针 A5 枚举 4 输入逐一核对）。

**攻击：MI = 1 是否靠 `Real.logb 2 0 = 0` 的约定"算出"垃圾值？** 不是。手工核对 `graphJoint chainF1` 的 4 个非零点：`(x₁,x₂) = (0,0)→(f,f,f)`、`(0,1)/(1,0)→(f,f,t)`、`(1,1)→(f,f,f)`，各权重 1/4，故输出边缘 = 两点各 1/2（源码 `margY_chainF1` 711–719 正是此式，我探针 A6 复核了 3 个取值）；`mutualInfo = H(Z)`（`mutualInfo_graphJoint`，648–651：输出是输入的确定函数 ⇒ 联合熵 = H(X) ⇒ MI = H(Z)），`H(两点各 1/2)` 由 `entropy_two_point`（654–689）精确算得 `−(½·(−1)+½·(−1)) = 1`，其中 `Real.logb 2 (1/2) = −1` 来自 Track4a 已验证事实，**没有出现 `logb 0`**。`MI = 0` 侧同理（单点质量 1，`logb 1 = 0`）。故数值是真值，不是约定垃圾。

### V8.2④ V-可用信息侧（合约 §6 要求 sInf + 线性族）

| 定理 | 源码行 | 陈述 | 判定 |
|---|---|---|---|
| `vCondEntropy_chainF1` | 1095–1159 | `vCondEntropy (graphJoint chainF1) = 0` | **PASS（形式）**：`S.Nonempty`（uniformPred 在族内）、`BddBelow = 0`（每项 condCE ≥ 0）齐备；`le_antisymm` 两侧：`le_csInf` 给下界 0，`csInf_le`+`tempered t→0` 给 `sInf ≤ ε`（`−log₂(1−t) ≤ ε` 用 `log(1/(1−t)) ≤ 2t`） |
| `vCondEntropy_chainF2` | 1162–1216 | `vCondEntropy (graphJoint chainF2) = 1` | **PASS（形式）**：`BddBelow = 1` 用 AM–GM `q_a q_b ≤ 1/4` + `logb_mul`；uniformPred 取到 1（`csInf_le`）→ `le_antisymm` 收尾 |
| `v8_2_4_chain1_vInfo` / `_chain2_vInfo` / `_vInfo_noncommutative` | 1219–1234 | `vInfo = 1 / 0 / 1≠0` | **PASS（数值）**，但 **口径偏离**：族是"满支撑软预测器全族"，见 §5-I2 |

**攻击：为什么不用硬 0/1 预测器？作者称会让链 2 的 `Real.logb 2 0 = 0` 伪得 0——这是真实数学必要性还是借口？** 是**真实的**，不是借口，且与项目既定约定一致：`condCE = −Σ J·logb q`，硬预测器在真实支撑点放 0 时 Lean 中 `logb 2 0 = 0`，使 `−Σ` 得一错误偏小的值。对链 2（输出恒常数、Y 在给定输出下仍均匀）若允许硬预测器，取 `q(z*,·)=one-hot` 会算出 `condCE = 0`（而真值应为 1），下确界被伪压到 0。Track5 文件头 33–41 行已就同一问题把 `PredictorFamily` 定为"必须满支撑"并给出同样的反例说明；本文件 `PredFamily`（973–974）沿用了该约定。**理由成立**。但由此带来的代价（V-族 = 全族 ⇒ 退化）见 §5-I2。

---

## 3. 对两处 PARTIAL 的裁定（逐条）

### PARTIAL (a)：V8.1③ 的 chain rule `cmiJ i = infoJ i − infoJ (i+1)` 未形式化

**裁定：诚实 = 是；可接受 = 有条件接受（不得记作 V8.1③ 完整达成）。**

支持"诚实"的证据：
1. 文件头 **51–56 行**以独立小节"诚实标注（PARTIAL）"明写：本文件证明的"税"是加权 KL 定义的 `cmiJ`，而 `cmiJ = infoJ i − infoJ (i+1)` **未形式化**，并给出卡点（需把 `mutualInfo` 展成加权 KL 再做 KL 链式法则，约数百行）。披露位置醒目、内容与源码一致。
2. 定理 `v8_1_3_tax_zero_iff_sufficient` 的 docstring（951–953 行）也写明是"第 i 步的条件互信息 `cmi i = 0`"，没有把 `cmiJ` 冒充 `taxJ` 的已证等式。
3. `v8_1_3_cmi_nonneg` 与 `taxJ` 侧非负（`v8_1_1_dpi`）**分开独立证明**，作者没有用"M 非负"去替代"δ 非负"。

但"严格裁定"必须指出（这是我与作者报告的最关键分歧点）：

- **题面 V8.1③ 的主语是 `δ_i := I(Y;S_{i−1}) − I(Y;S_i)`。文件的主定理主语是 `cmiJ`。两者之间没有任何定理桥接。** 我用 `grep` 逐行确认：`cmiJ` 只出现于 763（定义）/948/956，`taxJ` 只出现于 450/456–483，**不存在任何包含二者或包含 `cmiJ` 与 `mutualInfo` 差分的陈述**。
- 因此，**若按字面验收，"零税 ⇔ 充分统计量"在题面 `δ_i` 上并未形式化**；文件实际交付的是"零条件互信息 ⇔ 充分统计量"。后者是 V8.1③ 的**实质数学内核**，且 `cmiJ` 的定义是**独立的标准加权 KL 式，不是循环定义**（没有定义为 `infoJ` 差，也没有拿结论当定义）。
- **我独立数值复算了 `cmiJ = I(S_i) − I(S_{i+1})`**：用与 Lean 定义逐点同构的公式（`rowJ`、`pushJ`、KL、`margY` 权重）对 `S=Fin 3`、`Y=Bool` 的非平凡联合律 + 非单射 `g` 计算：`I₀ = 0.028563828231`、`I₁ = 0.000073610748`、`I₀ − I₁ = 0.028490217482`，与 `cmi = 0.028490217482` 之差 `2.98e-16`（double 舍入级）。**数学上 `cmiJ` 就是题面的 δ_i**（这正是条件互信息链式法则），不是错量的口径。
- 结论：**"税"在数学上 = 题面的 δ_i（我已独立验证），但在形式化上 ≠（缺一条标准恒等式的形式证明）。** 故 PARTIAL(a) 是"诚实且可理解"的，但**不能算 V8.1③ 已完成**：总账应记 **V8.1③ = PARTIAL（内容 90% 完成，字面目标 60–70% 完成）**，而不是"语义已保住故视同完成"。这也意味着：若 Lead 的验收标准是"题面每个编号的字面命题都有 Lean 定理对应"，则本模块 V8.1③ 不达标；若标准是"数学结论正确且缺口已诚实披露"，则可接受。

### PARTIAL (b)：V8.1② 只做了全局单射，未做 `supp(S_{i−1})` 上单射

**裁定：诚实 = 是；可接受 = 是（有条件）。**

- 事实核查：`v8_1_2_inj_zero_tax`（547–552）前提 `Function.Injective (T ⟨i,hi⟩)`；有限类型下单射自动双射（`v8_1_2_relabel_invariant` 内用 `Finite.injective_iff_surjective`，522–523 行）。题面的"supp 上单射"严格更弱。**强假设 ⇒ 真命题、但适用范围变窄**——是"证了强版"，不是"偷换概念"。
- 它是否被"零税充要主定理"覆盖？**不完全**。`v8_1_3_tax_zero_iff_sufficient` 的 `⇐` 方向确实能推出"supp 单射 ⇒ `cmiJ = 0`"（同纤维内两个正质量点相等 ⇒ `SameRow` 平凡成立），但**推不出**题面要的 `infoJ i = infoJ (i+1)`——又回到缺少 chain rule。因此严格说，题面弱版在 `δ_i` 口径下**仍是未证的小缺口**，不能说"已被主定理覆盖"。
- 可接受的理由：① 数学上弱版是平凡推论（只需把 `pushJ` 的重标号引理限制到支撑上，或直接用"支撑上单射 ⇒ 支撑上双射 ⇒ 熵/联合熵不变"）；② 它不影响任何主结论（V8.1①③、V8.2 全都不依赖注入性假设）；③ 缺口是被主动、准确披露的"强版替代"，不是伪装。建议按 S6 补一条支撑限制版（约 30–60 行）即可完全闭合。

---

## 4. 作者声称"合约推荐路线被证伪"的核实（两条均真）

### 4.1 `condEntropy (pushJ J g) ≥ condEntropy J` 方向为假

- 合约原文（`V3_AGENT_CONTRACT.md:231`）："推荐路线：证明 `condEntropy (pushJ J g) ≥ condEntropy J`（条件熵在粗化下不减）→ 用 `mutualInfo_eq_entropy_sub_cond` 转成 MI 不等式"。
- 定义核查：`Common.condEntropy p (ι→κ→ℝ) = H(κ | ι)`（`Common.lean:305–308`，条件在**第一**坐标上）。`pushJ J g` 改的是**第二**坐标（`S ↦ g(S)`），故 `condEntropy (pushJ J g) = H(gS | Y) ≤ H(S | Y) = condEntropy J`（粗化降条件熵）。合约把方向写反了。
- 反例复核（作者给的 `S=Bool×Bool, Y=第二坐标, g=投影掉第一坐标`）：`J(y,(a,b)) = ¼·[b=y]`，`H(S|Y) = H(a|b) = 1 bit`；`g(a,b)=(false,b)` ⇒ `gS` 由 `Y` 唯一决定 ⇒ `H(gS|Y) = 0`。即 `0 ≥ 1` 为假。**数值探针**（`scratch/chk8b.py`）：`H(S|Y)=1.000000, H(gS|Y)=0.000000, 断言"≥ 方向为假" = True`。
- 正确方向作者用 `condEntropy_pushRow_ge`（328–372：`H(S|ι) ≤ H(S|h(ι))`，对**条件变量**做粗化）+ 转置 MI 形式（`mutualInfo_eq_entropy_margX_sub_condT`，387–400）搭 DPI（`mutualInfo_pushJ_le`，410–419）。**路线正确、逻辑闭合**。**作者这条自报属实。**

### 4.2 `EntropyAlgebra.Pushforward.finset_sum_mul_logb_le` 不可用（private）

- 实测 `grep -n "finset_sum_mul_logb_le" MathlibEnv/EntropyAlgebra.lean`：
  - `190: private theorem finset_sum_mul_logb_le …`（唯一声明，`private`）；
  - `242: exact finset_sum_mul_logb_le _ p (…)`（同文件内部消费）。
- 合约第 118 行把名字写成 `EntropyAlgebra.Pushforward.finset_sum_mul_logb_le`，但源码里 `Pushforward` 是 `section Pushforward`（第 219 行附近的 section，**不是 namespace**），且定理是 `private` ⇒ 跨文件根本不可引用。**作者的"不存在/private"自报属实**（严格说：存在但 private，作者原话正是"源码第 190 行是 `private theorem`"，表述准确）。
- 作者的对策：在本文件内自证了更强的通用形式 `mix_entropy_ineq`（208–308，约 100 行的 KL 凸性/Gibbs 推导），再由它搭 `condEntropy_pushRow_ge`。**这是诚实且高质量的绕行**，不是绕过数学。

---

## 5. 问题清单（按严重度）

### 致命：0 条

无假命题、无 `sorry`/`admit`/自定义公理、无禁用词、无 fresh-elaboration 失败、无公理超界。

### 重要：2 条

| ID | 位置 | 现象 | 影响 | 怎么修 |
|---|---|---|---|---|
| **I1** | 763（`cmiJ`）、954–961（`v8_1_3_tax_zero_iff_sufficient`）、文件头 51–56 | **缺 chain rule**：`cmiJ i = infoJ i − infoJ (i+1)` 未形式化（全文无桥接定理）。主定理的"税"于是是 `cmiJ` 而非题面 `δ_i`。定理名含 `tax`、docstring 用"零税"，读者容易误据名字认为题面 `δ_i` 已闭合。 | 中高：**若验收按题面字面，V8.1③ 未完成**；数学上我知道二者相等（已数值复核），但这是"作者报告之外的信任假设"，不能计入已证。 | 优先补 chain rule（把 `mutualInfo` 展成 `Σ margY(s)·KL(rowJ s ‖ margY_pushed(gs)/… )` 的两项差 + 加权 KL 恒等）。若不补：总账如实记 V8.1③ = PARTIAL，并把定理改名/加注为 `cmi_zero_iff_sufficient`，别用 `tax` 字样。 |
| **I2** | 973–974（`PredFamily`）、977–983、995–996、1095–1234 | **V8.2④ 的 V-族是"Bool³ 上逐点严格正、行归一的软预测器全族"**（即 Track5 的 `Vuniv` 式全族），而非合约 §6 第 241 行要求的"Track5 同款（或本地定义）**线性族**"。在全族下（Track5 `v5_1_exact_recovery_nontrivial` 已建立同一现象）`vCondEntropy ≡ H(Y|Z)`（Shannon 条件熵的 inf 逼近），因此 **V-可用信息 ≡ 香农互信息**；V8.2④ 的 "1 vs 0" 只是把 V8.2② / V8.2③ 的香农结论重算了一遍，**不构成独立的"V-可读信息"度量**，无法证明"线性可读性"层面的结论。另 `vInfo`/`condCE` 的类型被写死为 `(Bool×Bool) → Bool³`，`hY` 硬编码 1（只对 X 均匀的 XOR 设置成立）。 | 中：不影响任何定理的正确性（两条 V-定理为真且证明结构完整），但**缩小了 V8.2④ 的实质增量**，且与合约推荐口径不一致。文件在"诚实标注"第三条与 §9 注释里披露了"全族/软预测器"，但**没有把它标成 PARTIAL**，也没有说明"因此 V-侧 ≡ 香农侧"。 | 换用 Track5 的 `Vlift`/`Vraw` 线性族（`qOf` sigmoid 打分）重证 1 vs 0；或保留现证明但显式加一条注记"本族 = 全族，故本小节数值与香农侧恒等，独立信息量为 0；线性族版本留待后续"。后者更省且诚实。 |

### 建议：6 条

| ID | 位置 | 现象 / 修法 |
|---|---|---|
| S1 | 754 行注释 | "「信息税 = 条件互信息」的等式性说明见 §9 文件尾注释" —— **死链**：§9（963 行起）是 V-可用信息小节，文件尾 1218–1238 也没有任何 chain-rule 说明。删除该引用或补上说明。 |
| S2 | 88 行 | 文件级 `set_option linter.unusedSectionVars false`。不掩盖证明错误，但会掩盖"未使用的 section 变量"审计信号；建议改为局部（`_x` 前缀）或按需最小化。 |
| S3 | 432/434 行 | 2 条 `@[simp] theorem`（`chain_zero`/`chain_succ`）因 `verify_v3.py` 正则不含 `@[simp]` 而**未进公理审计**；二者是 `rfl`，零风险，但总账的"66"与源码"68"要在口径说明里写清。 |
| S4 | 487、520、730、991、1024 行 | 5 处风格 warning：未使用 binder `hinj`/`hJ`、`<;>` 冗余、simp 参数未用、不可达 `ring`。建议清理（`hinj`/`hJ` 可加下划线或删除；不影响正确性）。 |
| S5 | 606–608（`graphJoint`）与 733/744 docstring | `graphJoint` 的联合律是 `(X, 输出)`，故 `v8_2_2_chain1_bit` 严格算的是 `I(X; 输出)` 而非题面的 `I(Y; 输出)`；因 `chainF1` 的输出恰为 XOR 标签（链 2 为常数），两种量数值相同（1 / 0），**结论不受影响**，但建议 docstring 写明这一等价前提。 |
| S6 | 547–552 / 题面 V8.1② | 补"`supp` 上单射"弱版：把重标号引理限制到支撑（支撑上单射 ⇒ 支撑上双射），或直接证"`pushJ` 在支撑上不改变联合熵/互信息"；约 30–60 行即可闭合 PARTIAL(b)。 |

---

## 6. 实际攻击记录（攻过但**没能打破**的点）

探针：`<build-workspace>/scratch\review8_probe.lean`（`lake env lean` exit 0，0 error）；数值重算：`scratch/chk8.py`、`scratch/chk8b.py`。

| # | 攻击 | 结果 | 结论 |
|---|---|---|---|
| A1 | V8.1① `k=0`：望远镜是否退化为可疑的 `0=0` 空转 | 探针实例证明 `with k=0` 即 `0−0 = ∑_{i<0}`，真；题面无 `k≥1` 隐藏假设，作者也没用它 | **未打破**（退化但真实；信息量在 k≥1，非空真） |
| A2 | `S`/`Y` 退化为单点时 DPI 是否空真 | 探针给出 `J(Unit,Unit)=1` 的 `IsJointPMF` 实例并证出 `infoJ 1 ≤ infoJ 0`；前提可满足 | **未打破** |
| A3 | `i`/`i+1` 是否 off-by-one（`infoJ i` 对应 `S_i` 还是 `S_{i-1}`） | 探针证 `chain T 2 = T₁ ∘ T₀ ∘ id`；`taxJ i = δ_{i+1}` 与文件头 15–16 行声明一致；`v8_1_2_inj_zero_tax` 用 `T ⟨i,hi⟩` 与 `infoJ i = infoJ(i+1)` 自洽 | **未打破**（口径正确且文档化） |
| A4 | V8.1② 重标号：单射 `g` 是否真只重排、`mutualInfo` 是否真不变（`pushJ` 多对一会不会漏质量） | 单射 ⇒ 纤维单点（`pushJ_apply_of_injective`），`Equiv.sum_comp` 重排 `Y×S` 联合熵、`entropy_comp_equiv` 重排 `S` 边缘；逻辑闭合 | **未打破** |
| A5 | V8.1③ `SameRow` 是否只是"比例相同但未归一"的弱条件 | `rowJ = P(y,s)/margY(s)`，正质量处即归一化条件分布（`rowJ_isPMF`）；零质量行因 `x/0=0` 纯零，但双向定理两侧都有 `0<margY` 前提 | **未打破**（定义恰为题面"条件分布完全一致"） |
| A6 | V8.1③ 零 KL 是否可能误判（`Real.logb 2 0 = 0`） | `⇒` 用 `klDiv_eq_zero_iff`（要求 q 在 p 支撑上严格正，由 `rowJ_pushJ_pos` 提供）；`⇐` 用 `klDiv_self_zero`；两侧都未触及 `logb 0` 误判 | **未打破** |
| A7 | V8.2② MI=1 是否 `logb 0` 垃圾 | 4 个非零点权重 1/4、输出两点各 1/2，`H = 1` 精确（`entropy_two_point` 只用 `logb(1/2)`）；`MI = H(Z)`（确定性函数）+ 重排核对 | **未打破**（真值） |
| A8 | V8.2③ 链 2 MI=0 是否靠常量输出"自动 0"而无信息 | 输出常数 ⇒ `H(Z)=0`，MI = 0，数学正确；`margY_chainF2` 由 4 输入枚举核出单点质量 1 | **未打破** |
| A9 | V8.2④ `sInf` 论证是否缺 `Nonempty`/`BddBelow`/方向错 | 两条定理都给了 `hne`（uniformPred 在族内）与 `hbdd`（0 / 1）；`le_csInf` 用于下界、`csInf_le` 用于上界、`le_antisymm` 收尾；链 1 的 `tempered t→0` 与链 2 的 AM–GM 均独立核对 | **未打破**（形式完整） |
| A10 | V8.2④ 硬预测器被排除是否借口 | 若允许硬预测器，链 2 的 `condCE` 会因真实支撑点被预测 0（`logb 2 0 = 0`）伪得 0，破坏下界 1；Track5 文件头 33–41 行已记录同一陷阱并采用同款"满支撑"约定 | **未打破**（理由真实；但见 I2 的代价） |
| A11 | 作者自报"合约 DPI 路线方向为假"是否为找借口 | 数值反例复现：`H(S|Y)=1 > 0=H(gS|Y)`；合约确实写反；文件用正确的转置形式证 DPI | **未打破**（自报属实） |
| A12 | 作者自报 `finset_sum_mul_logb_le` 不存在是否甩锅 | `grep` 实测：第 190 行 `private theorem`，`section Pushforward` 非 namespace，跨文件不可用；作者自证 `mix_entropy_ineq` 替代 | **未打破**（自报属实） |
| A13 | V8.1③ 是否循环定义（把税定义成税） | `cmiJ` 定义是独立加权 KL 式和（763），非 `infoJ` 差；非循环 | **未打破循环性指控**（但见 PARTIAL(a) 的桥接缺失） |

---

## 7. 结构质量与统计

- **规模**：1238 行，61372 bytes；66 条审计口径 public theorem（源码 68 条声明，2 条 `@[simp]` 见 S3）。
- **目标/辅助**：20 条题号对应定理（V8.1 侧 7、V8.2 侧 13，其中若干兼桥接）+ 46 条纯辅助（审计口径）。
- **骨架**：`namespace MathlibEnv.V3.Track8` → `noncomputable section` → `end` → `end …`（90/92/1236/1238 行）合规；`variable {S} [Fintype S] [DecidableEq S]` / `{Y}` 统一类型，符合合约 §6 建议。
- **依赖**：`import Mathlib` + `MathlibEnv.Common` + `MathlibEnv.EntropyAlgebra` + `MathlibEnv.Track4a_Expressivity`（XOR 侧 `logb_two_half`/`logb_two_quarter` 复用，合规；未改任何 plan_v2 模块）。
- **文件头质量**：口径说明（1–30 行）、"编号↔名字↔一句话"表（32–49 行）、诚实标注（51–66 行）、与 plan_v2 的桥（68–79 行）、对合约路线的修正说明（72–79 行）——**非常完整**，是 8 个 Track 中最规范的头部之一；仅 S1 一处死链。
- **公共 API 干净**：无 `#check`/`#print`/`example` 残留，无 `private` 教学残留（`finset_sum_mul_logb_le` 是他人文件的 private，不是本文件），无调试输出。
- **证明风格**：局部 `have` 拆解为主，`cases` 全枚举（Bool³ 8 种 / 4 输入），关键引理（混合不减熵 208–308、粗化不减条件熵 328–372、KL 零刻画 860–944）都是"从底座重建"而非引用黑箱，可审计性好。

---

## 8. 复核者声明

- 本报告由 R8 独立完成：**未与 Track8 作者交换证明细节**，未采信其报告中的任何断言；所有关键断言均以 `lake build` / fresh `lake env lean` / `#print axioms`（经 verify_v3 私有副本）/ 自写 Lean 边界探针 / 自写数值重算脚本独立复核。
- **未修改任何 `.lean` 文件**。scratch 产物（`review8_probe.lean`、`verify_v3_review8.py`、`chk8.py`、`chk8b.py`）不交付、可随时删除；唯一交付物是本报告。
- 复核时间约 25 分钟；失败/被打破的攻击 0 条；未能推翻的指控集中在 §5 的 I1（chain rule）与 I2（V-族口径），其余全部 PASS。
- 给 Lead 的一句话总账建议：**Track8 = 数学正确、工程扎实、诚实度高，但 V8.1③ 只应记 PARTIAL（缺 chain rule 桥），V8.2④ 的 V-侧应按"全族退化"降权（不构成独立 V-信息证据）**；修完 I1/I2 后可升为纯 PASS。
