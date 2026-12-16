# REVIEW_Track5 — 红队零信任复核报告

- 复核对象：`mathlib_env/MathlibEnv/V3/Track5_VInfoAndDualBoundary.lean`（771 行 / 50 public `theorem`）
- 题面：`plan_v3/10_plan_v3_差异多维量化与跨学科结构探索.md` 第 48–52 行（V5.1/V5.2/V5.3）
- 合约：`plan_v3/V3_AGENT_CONTRACT.md` §6 Track5（+ §0 五条红线、§5 数学口径铁律）
- 复核人：红队审稿人 R5（零信任）；日期：2026-12-13
- 写权限说明：本复核**只读**全部 `.lean` 文件，未修改任何 `.lean`；探针与日志只写在 `<build-workspace>/scratch\review5_*`，本报告是唯一交付文件。

---

## 0. 结论：**PASS-with-concerns**

- 编译、白名单、公理审计全绿：50/50 定理通过 axiom audit，公理仅为 `{propext, Classical.choice, Quot.sound}`；无 `sorry/admit/axiom/native_decide/unsafe/implemented_by/extern`。
- 题面 V5.1（①②③ + 反 DPI 打包）、V5.2（①②）、V5.3（①②③）**全部有对应 public 定理且数学内容正确**，未发现"假定理被证成"或空真（vacuous）蒙混之处。
- 三个指定高风险点全部逐项核实：**`pos` 反例为真**（已机器复验：交叉熵 0 < 条件熵 1）；**`pos` 后仍有非空实例**（`Vuniv` + `v5_1_exact_recovery_nontrivial` + 具体 Bool 实例）；**V5.3③ "题面公式不是偶校验"的数学判断成立**（真值表机器枚举 + 用题面自身见证做的内部一致性反证），但"题面错误"这一**出处无法在 plan_v3 中溯源**；**反 DPI 定理本身成立**，但其叙事边界被我的攻击部分命中（增加机制是"预测子族扩张"，与 `Φ` 单射性无关；非单射粗化也能增加 V-信息）。
- 不能直接判 PASS 的原因：`pos` 是对题面定义域的**实质性加强假设**（缩小了 V5.1② 的适用范围），合约红线 4 要求"报告单列一节"而磁盘上不存在 Track5 交付报告，披露只落在 `.lean` 文件头；另有 1 处未使用假设导致 linter 警告、1 处叙事需改写。**无致命缺陷。**

问题计数：**致命 0 / 重要 4 / 建议 6（共 10 条）**。

---

## 1. 复跑证据（全部为本次独立执行）

| # | 命令 / 探针 | 结果 |
|---|---|---|
| 1 | `cd /f/Leantest/mathlib_env && lake.exe build MathlibEnv.V3.Track5_VInfoAndDualBoundary` | `Build completed successfully (18259 jobs)`（replayed，无新错误） |
| 2 | **绕过 olean 缓存的源码级 typecheck**：`lake env lean lean/MathlibEnv/V3/Track5_VInfoAndDualBoundary.lean` | exit 0；唯一诊断 = `539:43 Variable name hP is not explicitly referenced` → **源文件本身可编译**，不依赖陈旧 olean |
| 3 | 复制 `verify_v3.py` 为 `scratch/verify_v3_review5.py` 后执行（日志：`scratch/review5_verify.log`） | `[OK] Built ... (771 lines, 50 public theorems, 0 forbidden words)`；`[PASS] All 50 theorems ... passed axiom audit cleanly` |
| 4 | `#print axioms`（V5.1 五条 + V5.2 两条 + V5.3 三条主定理） | 全部 `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| 5 | 全文扫描 | 模块内无 `#check/#print/example` 垃圾；无 `Common.ReconSet`（仅 `Track5b.LocReconSet`，符合红线 2）；`rg -c '^theorem '` = **50**；行数 = **771** ✓ |
| 6 | `scratch/review5_probe1.lean`（exit 0） | 机器验证：csInf API 签名/方向；`pos` 反例（CE=0、condEntropy=1，P 为合法 PMF）；A3/W3 各 8 项真值表；`x↦x₁`、`x↦x₀⊕x₁` 非单射；`Vraw.preds ⊆ Vlift.preds`；由单调性推出 `vInfo Vraw ≤ vInfo Vlift` |
| 7 | `scratch/review5_probe2.lean`（exit 0） | 作者反例的严格形式**机器复验通过**：`condCrossEntropy P q = 0 < 1 = condEntropy P`，其中 `P ≡ 1/8` 是真正的 `IsJointPMF`，`q(y)=[y]` 满足非负+行和 1（即"只加非负+行和"时 V5.1② 为假） |
| 8 | `scratch/review5_probe3.lean`（故意失败，作为反证） | 去掉 `[Nonempty E]` 后 `Function.factorsThrough_iff` **合成实例失败**（`failed to synthesize Nonempty E`）→ `[Nonempty E]` 是 Mathlib 引理硬要求，不是作者随意偷加；`#check` 显示该引理签名确实带 `[Nonempty γ]` |
| 9 | Python 独立数值（非 Lean，用于反 DPI 攻击） | 非单射粗化 `Φ(x)=x₁∧x₂`：最优交叉熵 `(3ln2+G(−1))/(4ln2)=0.86299<1` ⇒ `vInfo ≥ 0.137 > 0`；`Φ(x)=x₀⊕x₁`（即标签本身，非单射）：w=20 时 CE≈6.5e−5 ⇒ `vInfo ≥ 0.99993` |

---

## 2. 逐条核对表

| 题面条目 | 实现位置 | 核对要点（含机检） | 结论 |
|---|---|---|---|
| **V5.1①** 读出器单调性 `V₁⊆V₂ ⇒ H_{V₂}≤H_{V₁}` | 165–181 | 用 `csInf_le_csInf`；`#check` 实测签名 `BddBelow t → s.Nonempty → s ⊆ t → sInf t ≤ sInf s`，作者映射 `t=V₂像, s=V₁像`，得到 `sInf(V₂) ≤ sInf(V₁)` → **方向未写反**。`BddBelow` 下界 `condEntropy P` 由逐预测子 Gibbs（依赖 `pos`）给对（177–180）。`Nonempty` 来自 `V₁.nonempty`（174–176） | ✅ |
| **V5.1②** 香农下界 | 186–193 | `le_csInf`（需 `Nonempty`，来自 `V.nonempty` 189–191）＋ 每个预测子的 Gibbs 下界（依赖 `pos`）→ 正确 | ✅（口径受限，见 I1） |
| **V5.1②** 精确恢复 | 197–208 | `le_antisymm`：`≥` 用上一条；`≤` 用 `csInf_le`（`BddBelow` 用 Gibbs，`condEntropy P ∈ 像` 由 `posterior` 与 `condCrossEntropy_posterior` 的 rfl 恒等式 158–161 给出） | ✅ |
| **V5.1②** 非空性（作者声称的修法） | `Vuniv` 212–234；`v5_1_exact_recovery_nontrivial` 265–268；`v5_1_exact_recovery_bool_example` 273–283 | `Vuniv` 在 `[Nonempty κ]` 下非空（构造常值预测子 `(card κ)⁻¹`）；满支撑 `P` 的 `posterior` 逐点正 + 行和 1 ⇒ 属于 `Vuniv`；Bool 具体实例有实际数值。**非空真成立**；但注意 `pos` 使"后验∈族"仅可能发生在 `P` 满支撑时（已在 39–41 行披露） | ✅（非空，边界已披露） |
| **V5.1③** 原始族 `H_{Vraw}=1` | 412–432 | 下界 `1 ≤ lossRaw`（复用 Track4a，AM-GM）＋取等 `lossRaw 0 0 0 = 1`（Track4a + `G_zero` 352–356）→ `sInf` 双不等式完整；桥 `condCrossEntropy_jointX_qOf = lossOf`（329–350）逐项对 | ✅ |
| **V5.1③** 升维族 `H_{Vlift}=0` | 434–466 | 下界 `0` 来自 `condCrossEntropy_nonneg`（**只需 nonneg+row_sum**，`logb 2 q ≤ 0` 由 `q ≤ 1` 导出，无需 `pos`）；上界：`∀ε>0` 取 Track4a 的 `lossPhi_lt_of_pos` 的 ε-逼近 + `csInf_le`，再 `le_of_forall_pos_le_add` → 正确 | ✅ |
| **V5.1③** 反 DPI 打包 | `vInfo` 0/1（469–478）、严格（483–485）、9 合取打包（494–503） | `I_Vraw=0<1=I_Vlift`；Shannon MI 两侧 `=1` 且相等（Track4a 已封版）；`Φ=phiFeature` 单射（Track4a 已证） | ✅（定理成立；叙事边界见 I2） |
| **V5.2①** VOI 非负 | 定义 533–535、证明 538–553 | `∑_x max_a infoUtil ≥ max_a priorUtil`，由 `max ≥ 任一` 直接得；数值自洽。**但 `hP` 全程未用**（唯一 linter 警告，见 I4） | ✅ 数学；⚠️ 假设冗余 |
| **V5.2②** 正比特/零价值 | `U0` 556、反例 604–632、`v5_2_positive_info_zero_value` 635–637 | `U0 a y=[a=false]` 与 `y` 无关 ⇒ 行动 `false` 占优 ⇒ `VOI=0`；同时 `mutualInfo jointX=1`（Track4a）⇒ 两者同时成立（我核算 4×(1/4)−1=0） | ✅ |
| **V5.3①** H3 归纳 | 661–670 | `step^[n]` 归纳：`zero` 用假设，`succ` 用 `iterate_succ_apply` + `encap` → 无洞 | ✅ |
| **V5.3②** H4 充要 | `reconstruct_escape_iff` 673–683、`factorsThrough_iff` 686–690、主命题 `escape_iff` 694–703 | `[Nonempty E]` 只加在"∃e 重构"两条上，因 Mathlib `Function.factorsThrough_iff` 带 `[Nonempty γ]`（我实测去掉即失败，见证据 8）→ **不是偷加**；**主命题 `v5_3_H4_escape_iff` 为纯逻辑等价，确实不需要 `[Nonempty E]`** | ✅ |
| **V5.3③** S5 伪独立切分缺口 | `W3` 709、`J3` 712、`missing3` 715、三窗见证 725–739、`loc_mem` 742–755、`not_mem` 758–760、`deltaSplit` 763、`gap_nonempty` 766–767 | 使用 **`Track5b.LocReconSet`**（非 `Common.ReconSet`，合红线 2）；三窗 `{0,1},{0,2},{1,2}` 见证分别 `missing3 2/1/0 ∈ W3`；`allTrue3 ∉ W3`；`Δ=LocRecon\W` 显式非空 | ✅（题面公式溯源见 I3） |

---

## 3. 问题清单

### 致命（0 条）
无。未发现假定理、空真蒙混、禁用词、目标定理 `private`、退化 `ReconSet`。

### 重要（4 条）

**I1（重要，口径/披露）`pos` 是实质性加强假设，披露位置不合合约要求，且头部措辞不准确。**
- 数学必要性已核实（证据 7）：只保留 `nonneg+row_sum` 时，`P≡1/8`（Bool×Bool×Bool 上 8 点均匀，真 `IsJointPMF`）、`q(y)=[y]` 合法，但 `condCrossEntropy P q = 0 < 1 = condEntropy P`，故 **V5.1② 按字面为假**（根因 `Real.logb 2 0 = 0`）。所以 `pos` 不属于"无理由凑证明"，且文件头 33–41 行已披露必要性 + 反例 + 适用边界。
- 但 (a) 合约红线 4 要求"在报告里**单列一节**写明"；`plan_v3/report/` 不存在，`plan_v3/*.md` 只有题面与合约，磁盘上**没有 Track5 交付报告**，披露仅在 `.lean` 文件头 → 交付缺件。(b) 头部称"题面四个字段（`preds/nonempty/nonneg/row_sum`）"**不准确**：题面（plan L49）只强制 `preds+nonempty`，`nonneg/row_sum` 是合约 §6 的"建议"，而 `pos` 是新增的**第 5 个**字段。
- 修法：补交付报告一节"原题面口径 + 修正 + 反例（显式 `P≡1/8`）+ 适用范围（排除 0/1 确定性预测子，精确恢复仅满支撑 P）"；头部改为"题面仅规定 `preds/nonempty`（并建议 `nonneg/row_sum`）；本实现另加 `pos`，属为修复 V5.1② 假命题而做的口径加强"。

**I2（重要，叙事/精确边界）"反 DPI"的增加机制是"预测子族扩张"，不是单射特征提升；"粗化不能增加"的边界说法是错的。**
- 机检：`Vraw.preds ⊆ Vlift.preds` 成立（探针 exit 0），因此 `vInfo Vraw ≤ vInfo Vlift` **就是 V5.1① 单调性的直接推论**；两个数值端点 0、1 只是把不等式变严格。`Φ` 的单射性只服务于"Shannon MI 不变"半边（`mutualInfo jointX = mutualInfo jointPhi`，Track4a 已证），**与 V-信息增加无关**。
- 攻击命中：把 `Φ` 换成**非单射粗化映射**，V-信息仍能增加——`Φ(x)=x₁∧x₂`：最优 CE `=0.86299<1` ⇒ `vInfo ≥ 0.137>0`；`Φ(x)=x₀⊕x₁`（恰好是标签，非单射）：w=20 时 CE≈6.5e−5 ⇒ `vInfo ≥ 0.99993`。所以若在注释里写"增加靠特征提升而非粗化"，**该边界陈述不成立**：粗化/降维也可能增加（只要粗化后的表示对目标更"充分"）。正确不变量是**族表达力/族包含关系**（或"新族包含更好的预测子"）。
- 修法：注释改为"V-信息是族相对量：增加由族变化驱动（本例由 `Vraw ⊂ Vlift` + V5.1① 立即给出）；`Φ` 单射只保证 Shannon MI 不变。故这不是 Shannon DPI 的反例，而是 V-info≠MI 的体现"；docstring 中"违反 DPI"限定为"violates the V-information version of the DPI intuition, not Shannon DPI (I(X;Y)=I(Φ(X);Y)=1)"。

**I3（重要，可溯源性）V5.3③ "题面公式错误"的数学判断成立，但所指公式在 plan_v3 全文查找不到。**
- 机检真值表（8+8 项 `decide`，探针 exit 0）：`A3 := (x 0 == x 1) = (x 1 == x 2)` 在 `FFF, FTF, TFT, TTT` 为真 → **不是偶校验类**（混合奇偶、且含权重 3 的 `TTT`）；`W3 := (x 0 != x 1) = x 2` 在 `FFF, FTT, TFT, TTF` 为真 → **恰为权重偶的 3 位偶校验**（与合约 §6 明文 `evenParity = {x | xor 全为 false}` 一致）；指定的两点 `(T,T,T)`、`(F,T,F)` 都满足 `A3` 但都不在 `W3`；两公式不等价（`decide`）。
- **内部一致性反证**：若令 `W=A3`，则 `(T,T,T) ∈ W`，于是题面自己要求的"显式见证 `(true,true,true) ∈ LocReconSet\W`"必然失败 ⇒ 题面若真给了 `A3`，则题面自相矛盾，作者的 XOR 口径是**唯一能救回题面自身见证**的读法。因此"数学判断"成立。
- 但：`rg -F "x 0 == x 1"`、`rg "=="` 对 `10_plan_...md`、`V3_AGENT_CONTRACT.md`、`research_v3/*.md`、`recon/*.md` **全部零命中**；题面 L51 只写"三模块偶校验"，合约也只写 `evenParity`。即"题面公式 `(x0==x1)=(x1==x2)`"的出处**不可核**（若来自 Lead 的任务简报，需引用其原文/行号）。
- 修法：要么引用确切出处（文件:行，附录原句），要么把表述改为"按合约 `evenParity` 口径实现为 `(x0!=x1)=x2`（与 `x0⊕x1⊕x2=false` 等价）；若按某简报写作 `(x0==x1)=(x1==x2)`，则该式非偶校验且与题面自身见证矛盾"。

**I4（重要，质量）`v5_2_voi_nonneg` 的 `hP` 全程未使用（唯一 linter 警告）。**
- `v5_2_voi_nonneg ... (hP : IsJointPMF P)`（539 行）证明只用到求和交换与 `max ≥ 任一`，**对任意 `P : ι → Bool → ℝ` 都成立**（甚至不需要非负/归一）。这不是不诚实，但属"声明了比所用更强的假设"的噪声，且会让读者误以为用到了概率结构。
- 修法：删除 `hP` 参数（`v5_2_voi_nonneg (U) (P)`）；若需保持题面 API，改成 `_hP` 并在 docstring 注明"非负性不依赖归一性"，或另立 `v5_2_voi_nonneg_pmf` 推论。

### 建议（6 条）
- **S1** `vInfo` docstring 补一句口径：由 V5.1② 得 `vInfo ≤ mutualInfo`，且对差族 `vInfo` 可为负（`H_V` 可 > `H(Y)`）；强调"V-信息是族相对量，不是互信息"。
- **S2** `v5_1_exact_recovery_bool_example` 顺带把右侧 `condEntropy` 算成 `1`（`norm_num [condEntropy, ..., logb_two_half]` 可证），使实例可读可核。
- **S3** `v5_3_S5_window_witnesses`（725–739）与 `v5_3_S5_loc_mem`（742–755）内容重复：前者是后者逐窗展开。可合并，或加注"前者为可读性见证，主定理用后者"。
- **S4** `pos` 蕴含 `nonneg`，`nonneg` 字段逻辑冗余；因题面建议字段而保留可以，但应在 structure docstring 注明"`nonneg` 由 `pos` 蕴含，保留以对齐题面建议字段"。
- **S5** 给两处 `[Nonempty A]` / `[Nonempty E]` 加 docstring 说明来源：`bestUtil` 用 `sup'` 需行动集非空；`Function.factorsThrough_iff` 自带 `[Nonempty γ]`（我实测去掉即失败）；并注明**主命题 `v5_3_H4_escape_iff` 不需要 `Nonempty E`**。这两条已核实不是偷加题面外假设。
- **S6** 反例写显式数值：`P ≡ 1/8`（Bool×Bool×Bool 上 8 点均匀）。头注释"Bool × Bool 上均匀联合分布"易被读成 `P ≡ 1/4`（此时行和 2、不是 PMF，反例失效）。

---

## 4. 攻击未破点（防守成立的环节）

1. **sInf 空集/无下界约定被完全遮蔽**：三处 `sInf` 用法都显式提供所需前提——`csInf_le` 需 `BddBelow`、`le_csInf` 需 `Nonempty`、`csInf_le_csInf` 需 `BddBelow t + s.Nonempty + s ⊆ t`（`#check` 实测签名逐一对上）。故不会从 ℝ 的 `sInf` 缺省约定漏出假结论。
2. **两个 `BddBelow` 证明给对**：下界 `condEntropy P` 由逐行分解（`condCrossEntropy_eq_sum_mul_crossEntropy`）＋`entropy_le_crossEntropy` 逐预测子得到，`pos` 恰好提供 `hqpos`；Vraw/Vlift 用显式下界 `1` 与 `0`（`lossRaw_ge_one`；`condCrossEntropy_nonneg` 只需 nonneg+row_sum，`logb 2 q ≤ 0` 由 `q ≤ 1` 推出）。无洞。
3. **V5.1③ 数值端点与打包**：`Vraw=1`（下界 + 取等 `lossRaw 0 0 0=1`）、`Vlift=0`（ε 技术 + CE≥0）链条完整；打包 9 个合取项与题面一一对应，MI 两侧=1/相等来自已封版 Track4a，非自证。
4. **V5.2 正比特/零价值**：`U0` 与标签无关 ⇒ 存在占优行动 ⇒ `VOI=0`；`mutualInfo jointX=1` 独立来自 Track4a ⇒ 两者同时成立（数值自洽，非空真：`U0` 是显式效用，`jointX` 是显式联合分布）。
5. **V5.3 全部三条**：H3 归纳无洞；H4 主命题纯逻辑、无需 `Nonempty E`；S5 严格按合约用 `Track5b.LocReconSet`（红线 2），三窗见证码字均 ∈ `W3`、`allTrue3 ∉ W3`、缺口显式非空。
6. **反 DPI 定理本身**（"MI 不变 ∧ V-info 0→1"）未被攻破：这是两个不同泛函的并存事实，定理陈述为真。被攻破的只是"其解释边界/注释表述"（见 I2）。
7. **禁用项/垃圾项**：无 `sorry/admit/axiom/native_decide/unsafe/implemented_by/extern`，模块内无 `#check/#print/example`，无退化 `Common.ReconSet` 引用，50 个目标定理全为 public 且带 `v5_*` 题号前缀。

---

## 5. 两个指定问题的明确回答

**(1) `pos` 的引入算不算"偷加题面外假设"？**
**不算"偷加"，但算"实质性口径加强"，需要补报告披露才能判 PASS。** 理由：(i) 必要性有真反例支撑，且我已独立机器复验（证据 7）；(ii) 作者在文件头 33–41 行如实披露了"题面+1 字段"、反例、以及"精确恢复只在满支撑 P 成立"的适用边界；(iii) 提供了非空实例（`Vuniv` + nontrivial + 具体 Bool 例）修掉空真——这三点正是合约红线 4 允许"改成最自然真命题"的配套要求。风险点：合约要求披露在**交付报告的单列一节**，而磁盘上不存在 Track5 交付报告；且头部"题面四个字段"的措辞不准确、`pos` 实质缩小了定理适用范围（排除确定性预测子、把精确恢复限制在满支撑 P）。**建议：补报告节 + 修正头部措辞后升为 PASS。**

**(2) V5.3③ "题面公式错误"的判断是否成立？**
**数学判断成立，但"题面错误"的指控不可溯源。** (i) 真值表机器枚举证明 `(x0==x1)=(x1==x2)` 在 `TTT/FTF/TFT/FFF` 为真、含权重 3 的 `TTT`，**不是**偶校验；作者 `W3=(x0!=x1)=x2` 恰为权重偶校验，且与合约 §6 明文的 `evenParity` 一致；`(T,T,T)∉W3` ✓。(ii) 更强的内部一致性论证：若 `W=A3`，题面自己要求的见证 `(true,true,true)` 就落在 `W` 里，缺口见证必然失败 ⇒ 题面若写 `A3` 则自相矛盾，作者的 XOR 读法是唯一能同时满足题面见证与"偶校验"的读法。(iii) 但在 `plan_v3` 全文中 `rg` 找不到该公式（题面 L51 只说"三模块偶校验"，合约只说 `evenParity`），所以"题面有错"应改为"按合约 `evenParity` 口径实现；若简报确写 `(x0==x1)=(x1==x2)` 则其为非偶校验"，并附确切出处，避免"制造题面错误"的印象。

---

## 6. 附：本次复核使用的只读/草稿路径

- 只读复核对象：`mathlib_env/MathlibEnv/V3/Track5_VInfoAndDualBoundary.lean`
- 只读依赖核对：`mathlib_env/MathlibEnv/Track4a_Expressivity.lean`、`Track5b_BellMoore.lean`、`Common.lean`、`EntropyAlgebra.lean`、`plan_v3/verify_v3.py`
- 草稿/日志（scratch，不进交付）：`scratch/review5_probe1.lean`、`review5_probe2.lean`、`review5_probe3.lean`（故意失败）、`review5_axioms.lean`、`verify_v3_review5.py`、`review5_verify.log`
- 未修改任何 `.lean` 文件。
