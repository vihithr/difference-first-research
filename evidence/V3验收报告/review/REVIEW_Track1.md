# REVIEW — Track1（差异边代数 / 次模性 / ℓ₁ 嵌入）红队复核报告

- **复核人**：红队审稿人 R1（零信任，独立复跑 + 数学攻击）
- **日期**：2026-12-13
- **最终审计快照**：`lean/MathlibEnv\V3\Track1_DiffEdgeAlgebra.lean`
  - **593 行 / SHA256 `FB68D8658D5D8CB57A2BBF146668A5033BC67DFAE42429A1E2AC3DEDD86DC84D` / mtime 2026-12-13 04:25:06**
- **题面来源**：`plan_v3/10_plan_v3_差异多维量化与跨学科结构探索.md` 第 24–28 行；合约 `V3_AGENT_CONTRACT.md` §6 Track1 / §0 五条硬红线
- **只读承诺**：本报告为唯一交付文件；**未修改任何 `.lean` 模块文件**。唯一临时 Lean 文件在合约 §2 允许的 `scratch/` 草稿区（`review1_probe.lean`，不在 `MathlibEnv/` 内）；公理审计脚本副本亦在 `scratch/`。

> ⚠ **版本沿革（零信任要点，请 Lead 注意）**：复核期间作者**三次改动**该模块，每次都已重跑：
> | 快照 | 行数 | public 定理 | 复核状态 |
> |---|---|---|---|
> | 初稿（04:11 审计） | 467 | 16 | build 0 error；verify PASS 16 |
> | 04:15:08 | 495 | 18 | 新增 C₅ 非传递 + 指示非度量；verify PASS 18 |
> | **04:25:06（最终）** | **593** | **20** | 新增 V1.2 严格次模判据 + 满支撑严格实例、扩写口径说明；**verify PASS 20** |
>
> 9 个定义（`edgeOf`…`cutDist`，L60–91）与 C₅ 相关定义（L496–500）逐字比对**三个快照间一致**，故 ℚ 数值探针证据对最终快照继续有效。**建议 Lead 对外发布前冻结此快照**（SHA `FB68…`）；审稿期间被改动属协作风险。

---

## 0. 结论

### **PASS-with-concerns**

- **致命问题：0**
- **重要问题：0**（原 I1“严格次模性缺失”已在最终快照**以判据形式补齐**并诚实声明“无条件严格为假”，复核通过）
- **建议问题：6**（S1–S6，全部为非阻塞：冗余假设 / 代码卫生 / 可选加强）
- **攻击未破点：10 组**（见 §5），覆盖题面点名的全部重点：**两个 `D` 是否真的不同**、V1.1 次模方向、双计数桥引理、`sum_pos` 冗余刻画、C₅ 的 `decide` 真值、ℓ₁ 等距的 `hα` 必要性、**“最短链长度量 vs 0/1 指示”**、以及新增的**严格次模判据**。

**一句话理由**：**20/20** 条 public 定理通过 `lake build`（0 error）与 `#print axioms` 审计（仅 `propext / Classical.choice / Quot.sound`），V1.1–V1.4 四组断言与题面逐字对应；题面点名的两个数学歧义（`D_A` vs `D_C5`、最短链量 vs 指示）都被**真正分开**并**主动书面声明**，C₅ 反例由 `decide` 真算；V1.2 的“严格次模性”以 `delta > 0 ⟺ 存在正权新区分对` 的判据 + 满支撑非空真实例兑现，并说明“无条件严格为假”。剩下 6 条均为口径冗余/风格问题，不影响数学正确性。

---

## 1. 复跑证据（独立执行，未采信作者自述）

### 1.1 `lake build`（0 error，最终快照）

```
cd /f/Leantest/mathlib_env
/f/Leantest/lean-4.36.0-windows/bin/lake.exe build MathlibEnv.V3.Track1_DiffEdgeAlgebra
```

结果：`Build completed successfully (18253 jobs).` / `BUILD_EXIT=0`。
warning 仅：module-system 提示（`import Mathlib` 全工程通病）、`unusedSectionVars` 若干、`unusedVariables`（**303:58 `hp`**）、`unusedSimpArgs`（**506:8 / 535:10 的 `hc`**）。**无 error**。

### 1.2 私有副本 + 公理审计（合约 §7.1 强制流程）

```
python -c "import re;s=open(r'<build-workspace>/plan_v3/verify_v3.py',encoding='utf-8').read();s=s.replace('_tmp_verify_v3_axioms.lean','_tmp_verify_v3_review1.lean');open(r'<build-workspace>/scratch/verify_v3_review1.py','w',encoding='utf-8').write(s)"
python <build-workspace>/scratch/verify_v3_review1.py MathlibEnv.V3.Track1_DiffEdgeAlgebra
```

最终快照原始输出：

```
=== Building MathlibEnv.V3.Track1_DiffEdgeAlgebra via lake build ===
[OK] Built MathlibEnv.V3.Track1_DiffEdgeAlgebra (593 lines, 20 public theorems, 0 forbidden words)
[PASS] All 20 theorems in MathlibEnv.V3.Track1_DiffEdgeAlgebra passed axiom audit cleanly (zero-axiom: 0)!
VERIFY_EXIT=0
```

公理全部落在允许集 `{propext, Classical.choice, Quot.sound}` 内（脚本 `ALLOWED_AXIOMS` 之外无命中）。

### 1.3 禁用词 / 垃圾指令静态扫描（最终快照，脚本内外双查）

```
grep -nE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b' Track1_DiffEdgeAlgebra.lean  → 无输出
grep -nE '#check|#print|#eval|^\s*example' Track1_DiffEdgeAlgebra.lean                                      → 无输出
```

`private theorem` 19 条 + public `theorem` 20 条；**模块内无 `example`/`#check` 垃圾**。

### 1.4 独立数学探针（不信任模块证明：用 ℚ 逐字重实现定义并实测）

草稿：`<build-workspace>/scratch\review1_probe.lean`（`lake env lean`，**`PROBE_EXIT=0`**）。输出与解读：

| 探针输出 | 含义 |
|---|---|
| `0` / `1` / `1` / `0` | `cov(∅)=0`, `cov({0})=1`, `Δ(k\|∅)=1`, `Δ(k\|{0})=0` ⇒ **`Δ(k\|B) ≤ Δ(k\|A)` 方向正确**（t₁=t₂ 时严格下降） |
| `(0, 0)` | `A=∅ ⊊ B={1}`、测试恒常无边时 `Δ(k\|B)=Δ(k\|A)=0` ⇒ **无条件“严格次模性”为假**（作者最终快照的“判据形式”处理是正确的） |
| `3 / 8` / `3 / 8` | V1.2 桥引理：`t=(T,F,T)`, `P=(1/2,1/4,1/4)` 下两侧独立重算相等（非恒 0，能区分错因子） |
| `(true, false, false, true, true, true, true)` | `C5Adj` 恰为 C₅ 的 5 条邻边（0-1,1-2,2-3,3-4,4-0），且 `C5Adj 0 4=true, 0 2=false, 2 4=false` |
| `(1, -1)` | **负权** `α≡-1`：`\|φ差\|=1` 而 `α·指示=-1`，等式失败 ⇒ V1.4 的 `hα : ∀ k, 0 ≤ α k` 是语句必需前提 |
| `(2, 2)` | 非负权 `α≡2`：逐项等式成立 |
| `@DA : ... → (κ → ι → Bool) → Finset κ → ι → ι → ℝ`；`DC5 : Fin 5 → Fin 5 → ℝ`；`C5Adj : Fin 5 → Fin 5 → Bool` | **两个 D 是不同对象**（类型、参数、语义均不同） |
| 5 条 `example`（`Fin 3`/`Fin 4`）全部编译：4 条把 V1.1 单调/次模、V1.3 超度量、V1.4 ℓ₁ 等距直接实例化到 `Fin n`；第 5 条证 `DA T ∅ x y = 0`；另 `#check @v1_2_covWeight_eq` 确认其签名可实例化 | `Fin n` 可直接实例化各主定理；`A=∅` 极限情形为真 |

---

## 2. 逐条核对表（最终快照）

> 记号：`Δ(k|A) := covWeight(insert k A) − covWeight A`（= `delta T w k A`）。
> public theorem 共 **20** 条 = V1.1 三条 + V1.2 **八**条 + V1.3 **五**条 + V1.4 四条（V1.2/V1.3 比题面多出口径加固定理，均非弱化）。

### 2.1 V1.1（题面三性质）

| # | 条目 | 定理（行号） | 核对方法 | 判定 |
|---|---|---|---|---|
| 1 | 单调性 | `v1_1_cover_monotone` (L113) | `coveredEdges_mono` + `sum_le_sum_of_subset_of_nonneg`；`hw : 0 ≤ w` 在语句里且真用了 | **PASS** |
| 2 | 次模性（方向） | `v1_1_cover_submodular` (L149) | 先证 `delta_eq_sum`：`Δ(k\|A)=∑_{p∈edgeOf(k)\covered(A)} w p` (L142)；`A⊆B ⇒ covered(A)⊆covered(B) ⇒ sdiff 反单调`；**ℚ 实算 `Δ(k\|{0})=0 ≤ 1=Δ(k\|∅)`** | **PASS**（方向未反） |
| 3 | 冗余刻画 | `v1_1_redundancy_iff` (L161) | 正权 `hwpos` **真被使用**：`Finset.sum_pos (hwpos) (nonempty_iff_ne_empty 反证)` + `linarith`；`sdiff=∅ → sum=0`。对 `k∈A` 亦自洽（`insert k A=A`） | **PASS** |

**`biUnion` 语义攻击（题面点名）**：`coveredEdges := A.biUnion (fun k => edgeOf (T k))`（L64–65）。`Finset.biUnion` 在 Mathlib 是 `s.sup f`（**并集、去重**），不是多重计数。`coveredEdges_eq_filter`（L280–292）把它**精确**重写为 `univ.filter (p.1<p.2 ∧ ∃k∈A, T k p.1≠T k p.2)`——不存在“幽灵边/重复边”。`edgeOf` 是 `univ.filter`（L60），天然无重复；跨测试重复边被并集去重，与“覆盖代价 = 被覆盖边权和”一致。`sdiff` 用法正确（`sum_sdiff` 前显式给 `subset`，并证 `(E∪C)\C = E\C`）。**攻击未破**。

### 2.2 V1.2（题面约五组断言；文件给出 8 条 theorem）

| # | 条目 | 定理（行号） | 核对方法 | 判定 |
|---|---|---|---|---|
| 1 | 桥引理（有序/无序口径） | `v1_2_weight_bridge` (L260) | 纯双计数：`if t i=t j then 0 else 1` ↔ `if ≠ then 1 else 0`；通用三段 `sum_ite_eq_sum_filter` / `sum_filter_double_eq_sum_filter_prod` / `filter_eq_union_swap`（需 `hsymm`,`hirr`，L234–256）；`two_mul_sum_image_swap`（`E` 与 `swap(E)` 不交，L194–205）。`i=j` 项由 `hirr : ¬r i i` 灭掉，`i≠j` 由 `LinearOrder` 分 `i<j`/`j<i` 各一次 | **PASS**（ℚ 独立算 3/8=3/8） |
| 2 | 概率赋权恒等式 | `v1_2_covWeight_eq` (L303) | `covWeight = 2∑_{p∈covered} P p₁P p₂` → `coveredEdges_eq_filter` → 同一套双计数；ℚ 实例数值吻合 | **PASS**（注：`hp` 未被使用，见 S1） |
| 3 | 单调性继承 | `v1_2_cover_monotone` (L329) | 包装 `v1_1` + `wP_nonneg`（`IsPMF` 非负，L294–300） | **PASS** |
| 4 | 次模性继承 | `v1_2_cover_submodular` (L335) | 同上；`wP_nonneg` 用 `mul_nonneg` + `nlinarith` | **PASS** |
| 5 | 逻辑熵包装 | `v1_2_logicEntropy_monotone` (L341) / `_submodular` (L347) | `logicEntropy` 定义即 `covWeight (wP P)`，两条是**定义级**搬运（文件头如实写“定义级包装”） | **PASS**（如实、非注水冒充新定理） |
| 6 | **严格次模判据**（题面标题“严格次模性”） | `v1_2_strict_delta_iff` (L389) | 断言 `0 < Δ(k\|A) ⟺ ∃ i j, i≠j ∧ 0<P i P j ∧ T k i≠T k j ∧ ∀k'∈A, T k' i=T k' j`。证明经 `strict_delta_aux`（L364）：`Δ = ∑_{sdiff} wP`，正 ⟺ sdiff 中有正项；核心是 `wP_pos_iff`（L359）与 `hP` 给出的其余项非负（`sum_pos'`），反向用 `push_neg` + `sum_nonpos`。双向都逐项验过：`i>j` 分支用 `(j,i)` 配对 + `mul_comm`；`∀k'∈A` 与 `¬∈coveredEdges` 的互推由 `mem_coveredEdges`/`mem_edgeOf` 完成 | **PASS**（数学正确；判据形式已足够推出严格次模，见 S6） |
| 7 | 满支撑严格实例 | `v1_2_strict_of_fullsupport` (L422) | 满支撑 `∀i,0<P i` + `T k` 非常数 ⇒ `0 < Δ(k\|∅)`：非常数给出某对 `i≠j`，线序取有序边 `p`，`A=∅` 时 `sdiff=edgeOf(k)` 非空且 `wP p>0` ⇒ `sum_pos'`。前提 `hk` 可满足（取非常数测试），**非空真** | **PASS** |
| — | 题面标题“严格次模性”是否兑现？ | 由 #6/#7 兑现 | 最终快照头部 L36–44 明确写“**不是无条件的**：若 `edgeOf(T k) ⊆ coveredEdges T A` 则增量为 0，故一般形式只能是弱次模；本文件以判据形式兑现严格性”——与事实（探针 `(0,0)` 反例）完全一致，**诚实** | **PASS**（原 I1 已解决） |

### 2.3 V1.3（题面三条；文件给出 5 条 = 题面三条 + 两条口径加固）

| # | 条目 | 定理（行号） | 核对方法 | 判定 |
|---|---|---|---|---|
| 1 | 强超度量 | `v1_3_ultrametric` (L456) | 两支都验：`¬∃`（即 `DA x z=0`）→ `0 ≤ max`（`DA_nonneg`+`le_max_left`）；`∃`（`=1`）→ 取见证 k，`T k x=T k y` 则 `DA y z=1`、否则 `DA x y=1`，`max=1`（`max_eq_right/left`+`DA_le_one`） | **PASS**（两支实质推理，非 `simp` 硬过） |
| 2 | 三角不等式 | `v1_3_triangle` (L480) | 超度量 + `max_le`（两个 `le_add_of_nonneg_*`）严格推出 | **PASS** |
| 3 | C₅ 容差非传递（**新增**） | `v1_3_C5_tolerance_not_transitive` (L510) | `∃ x y z, C5Adj x y ∧ C5Adj y z ∧ ¬C5Adj x z`，`⟨0,1,2⟩` + `decide`（L512–513）；探针 7 个邻接真值全对 | **PASS**（真实机检，非空洞） |
| 4 | C₅ 指示非度量（**新增**） | `v1_3_C5_indicator_not_metric` (L518) | `∃ x y, x≠y ∧ DC5 x y = 0`，取 `(0,2)`：`decide` + `DC5_zero_two`（L502，由 `decide` 定值） | **PASS** |
| 5 | C₅ 破三角 | `v1_3_C5_triangle_failure` (L525) | `C5Adj`(L496–497) 由 `(x+1)%5==y ‖ (y+1)%5==x` 定义；`DC5`(L500) 再归约；`DC5 0 4=1`（`decide`）、`DC5 0 2`、`DC5 2 4` 由 `decide` 得 `0` ⇒ `1 > 0+0` | **PASS**（真由 `decide` 计算；`hc` 冗余见 S3） |

**`A=∅` 空真攻击**：`DA T ∅ x y ≡ 0`（探针机检），故超度量退化为 `0 ≤ max 0 0`——**平凡但为真**，不是“用空集把命题变垃圾真”：定理对任意非空 `A` 有实质内容（`A` 含一个能区分 `x,z` 的测试即触发第一支）。**攻击未破**。

**两个 D 是否真的不同（重点）**：`DA`(L83–84) = `if ∃ k∈A, T k x ≠ T k y then 1 else 0`（区分指示，0-层是 `∀k∈A, T k x=T k y` 的等价关系）；`DC5`(L500) = `if x≠y ∧ C5Adj x y then 1 else 0`（相邻/相容指示）。**定义体、参数类型（`Finset κ` vs `Fin 5`）、语义完全不同**；文件从未把 `DA` 实例化到 C₅，也从未用 `DC5` 证超度量。**题面警告的“若取最短容差链长度则反例不成立”这一坑，文件已在头部 L29–34 与 L488–495 显式声明**（“若改用最短链长度量：`d(0,4)=1 ≤ d(0,2)+d(2,4)=2+2`，三角成立；本反例只针对指示，不针对路径度量”）。**歧义被如实区分且主动防误读——这是加分项，攻击未破。**

### 2.4 V1.4（题面四条）

| # | 条目 | 定理（行号） | 核对方法 | 判定 |
|---|---|---|---|---|
| 1 | ℓ₁ 等距 | `v1_4_cutDist_eq_l1` (L548) | 核心 `abs_phi_sub_eq` (L541–546)：对 `T k x/T k y` 四种取值逐一化简，`\|α−0\|=\|0−α\|=α` **显式用 `abs_of_nonneg (hα k)`**；再 `sum_congr` | **PASS**（`hα` 在语句中；探针证明去掉即假：`(1,-1)` vs `(2,2)`） |
| 2 | 自距离 | `v1_4_cutDist_self` (L557) | `∑ α k * 0 = 0`，无需 `hα`（正确：`T k x≠T k x` 恒假） | **PASS** |
| 3 | 对称 | `v1_4_cutDist_comm` (L565) | `Ne.symm` 两支 `simp` | **PASS** |
| 4 | 三角 | `v1_4_cutDist_triangle` (L577) | 用 (1) 把三个 `cutDist` 换成 ℓ₁ 和，`abs_add_le` 逐项 | **PASS**（前提 `hα` 显式出现） |

---

## 3. 诚实度与口径审计

| 检查项 | 结果 |
|---|---|
| 泛化 `ι` 到任意有限线序是加强还是弱化？ | **加强**。`Fin n` 满足 `[Fintype] [LinearOrder] [DecidableEq]`；探针中 V1.1 单调/次模、V1.3 超度量、V1.4 ℓ₁ 等距 4 条 `example` 在 `Fin 3/Fin 4` 上直接实例化通过，`#check @v1_2_covWeight_eq` 亦确认签名可实例化 |
| 泛化是否引入不可满足前提？ | **否**。`Fin 1` 即可同时满足三 instance；`Fin 0` 域空使 `x y z : Fin 0` 的定理空真（`∀` 无实例），属极值情形不构成缺陷。C₅ 反例无任何 typeclass 前提（具体 `Fin 5`）；`v1_2_strict_of_fullsupport` 的 `hk`/`hpos` 可同时满足（满支撑 + 非常数测试） |
| docstring 与内容一致？ | **一致**。头部 L9–44 列出的 20 条与实现逐条对应；L29–34 声明最短链量口径，L36–44 声明“严格次模非无条件、以判据形式兑现”，均与机检/探针事实吻合 |
| 是否有 `#check`/`example`/`#print` 垃圾？ | **无**（双 grep 空输出） |
| 禁用词（含注释/docstring）？ | **无**（脚本全文扫描 `0 forbidden words`，grep 复核为空） |
| 目标定理是否 public + 题号前缀？ | **20/20 是**（`private` 只用于 19 条辅助引理，合规） |
| 是否存在“改名冒充/偷弱命题”？ | **未发现**。四组主定理签名与题面逐字对齐（仅 `ι` 泛化加强）；V1.2 的 8 条、V1.3 的 5 条都是题面要求的**超集**（多出的是口径判据/反例加固）；题面标题“严格次模性”以判据形式交付且如实说明非无条件 |
| 空真/垃圾真风险 | 逐条查过：`v1_1` 前提可满足（`w≡1`）、`v1_2` 前提可满足（均匀分布/满支撑）、`v1_4` 前提可满足（`α≡0` 或 `α≡1`）；**无一条靠不可满足前提空过** |

---

## 4. 问题清单

### 致命（必须打回）

**无。**

### 重要

**无。**（初稿曾列 I1“严格次模性缺失”；最终快照 04:25:06 已新增 `v1_2_strict_delta_iff`（L389）与 `v1_2_strict_of_fullsupport`（L422）并在头部 L36–44 说明“无条件严格为假”，本报告已复核其数学正确性并**关闭 I1**。）

### 建议（不影响正确性）

**S1｜`v1_2_covWeight_eq`（L303）的 `hp : IsPMF P` 完全未被使用。**
Lean 明确警告 `303:58: Variable name 'hp' is not explicitly referenced`。该恒等式对**任意** `P : ι → ℝ` 成立（`hsplit` 只用 `wP` 定义式，桥引理是纯双计数）。即语句比可证的弱。修法：删掉 `hp`（更强、更干净），或保留并加注释“仅为与题面口径对齐，证明未用”。建议删——顺带消 warning。

**S2｜`v1_1_redundancy_iff`（L161）的 `hwpos : ∀ p, 0 < w p` 强于所需。**
实际只需在 `edgeOf (T k)` 上（乃至 `edgeOf (T k) \ coveredEdges T A` 上）正。收窄前提可让定理更锐，也更贴合“正权 ⇒ 非空集合和 > 0”的关键点；当前不影响正确性。

**S3｜C₅ 证明 506:8 / 535:10 的 `hc` 是未使用 simp 参数（linter `unusedSimpArgs`）。**
`DC5_zero_two`（L502）与 `DC5 2 4 = 0`（L531 附近）中 `hc` 被 `simp` 忽略，真正归约来自 `hcf : C5Adj _ _ = false := by decide`。结论仍由 `decide` 机检得出（**不是**手写 `simp` 硬塞），但建议删 `hc` 或直接对 `¬(…)`/`C5Adj=false` 出 `decide` 证据，消除“证明确实用 decide 还是看似用了”的审计歧义。

**S4｜缺 `cutDist_nonneg`。**
题面 V1.4 要“伪度量”，文件给了 self/comm/triangle，但未给 `0 ≤ cutDist T α x y`（`hα : ∀ k, 0 ≤ α k` 下逐项非负，一行 `Finset.sum_nonneg`）。补上后“伪度量”叙事完整。

**S5｜大量 `unusedSectionVars` 警告（10+ 处）。**
`variable`（L93）把 `[Fintype κ] [DecidableEq κ]` 等带进不需要的引理。建议对辅助引理 `omit` 或把 `variable` 收窄，使 build 输出干净。

**S6｜（可选加强）“严格次模”目前是判据 + 单点实例，尚未写成两集合形式。**
可用现有 `v1_2_strict_delta_iff` 三行推出经典形式：
```lean
theorem v1_2_strict_submodular {A B : Finset κ} (hAB : A ⊆ B) (k : κ)
    (hposA : 0 < delta T (wP P) k A) (hzB : delta T (wP P) k B = 0) :
    delta T (wP P) k B < delta T (wP P) k A
```
数学上已由判据蕴含（`B` 上无正权新边 ⇒ `A` 上更不可能有——因 `coveredEdges A ⊆ coveredEdges B`），但**未显式成定理**。属“锦上添花”，不影响已有交付的诚实性（头部已叫“判据形式”）。

---

## 5. 攻击未破点（确认这些点是真的稳，不是我没想出攻击）

1. **V1.1 次模方向**：`Δ(k|B) ≤ Δ(k|A)`（题面方向），ℚ 手算 `Δ(k|{0})=0 ≤ 1=Δ(k|∅)` 严格成立；反向会要求 `1 ≤ 0` 假。证明走 `sdiff` 反单调 + `sum_le_sum_of_subset_of_nonneg`，**没有把不等号写反**，也没有偷偷假设 `k∉B`（`k∈A` 时两边同为 0 亦成立）。
2. **V1.1 冗余刻画**：`hwpos` **真的被消费**在 `Finset.sum_pos` + `nonempty_iff_ne_empty` 反证里，不是摆设；`sdiff=∅ ⇒ sum=0` 一支也正确。对 `k∈A` 情形自洽。
3. **`coveredEdges` 的 `biUnion` 语义**：`biUnion` = 并集/去重，`coveredEdges_eq_filter` 给出精确 `filter` 等价，排除“重复边重复计权/幽灵边”导致的错算；`sum_sdiff` 前 `subset` 有显式证明、`union\sdiff` 化简正确。
4. **V1.2 桥引理**：纯双计数可逐项验：`i=j` 项为 0（`hirr`），`i≠j` 且 `t i≠t j` 时 `(i,j)`、`(j,i)` 各一次且各贡献 `P i P j`，故 `2·∑_{i<j}P i P j` 与右侧一致；`LinearOrder` 只用于把 `i≠j` 二分为 `i<j`/`j<i`，**未漏不可比/相等情形**（线序下不存在不可比）；公共签名无 `DecidableRel` 怪前提（实例化后自动消去）。ℚ 数值 3/8 = 3/8 独立复算吻合。
5. **V1.2 恒等式**：`covWeight = 2∑_{edgeOf}P p₁P p₂` 与有序对双和两条路径都落到同一 `filter` 谓词；`coveredEdges_eq_filter` 与 `edgeOf` 定义完全一致（`p.1<p.2 ∧ 差异`）。
6. **V1.2 严格判据（新增）**：`0 < Δ(k|A) ⟺ 存在正权新区分对` 是**真双条件**：正向对 `sdiff` 项逐项 `push_neg` 取非正、`sum_nonpos` 矛盾；反向 `wP_pos_iff` + `hP` 给其余项非负，`sum_pos'` 得正。退化情形（`A=∅`、`T k` 常值、零质量点对）都被覆盖；`i>j` 用 `(j,i)` 消解“`edgeOf` 只收 `i<j`”。**不是把 `delta>0` 用同义反复定义成 `>0`**——它把正性转成可检验的有限见证。
7. **V1.3 超度量两支**：`=0` 支 `0 ≤ max(·,·)`；`=1` 支取见证 `k`，无论 `T k x = T k y` 与否都能把 `max` 推到 `1`，且 `DA_le_one` 保证 `max` 不被其他支撑爆。`A=∅` 退化为 `0 ≤ 0`，平凡真而非垃圾真。
8. **V1.3 C₅ 数值与口径**：`C5Adj` 算术确实给出 C₅ 五条邻边（探针 7 值全对），`DC5 0 4=1`、`DC5 0 2=DC5 2 4=0` 由 `decide` 计算；题面 `(0,2,4)` 三元组选法正确（`0~4`，而 `0`、`4` 到 `2` 都非邻）。**“最短链长度量下三角成立”的对照已在 docstring 显式声明**。新增的非传递/非度量两条是真实机检，不是空洞凑数。
9. **V1.4 ℓ₁ 等距**：`abs_phi_sub_eq` 四情形逐一化简且 `α≥0` 显式用于 `abs_of_nonneg`；探针证明 `α≡-1` 时两端 `1 ≠ -1`——`hα` 在**语句**中，未被移进证明内部或偷换为 `0<α`。三角不等式经 ℓ₁ 表示 + `abs_add_le` 严格推出，无循环论证。
10. **无循环依赖**：V1.2 桥引理/恒等式只依赖已证 `private` 求和引理；V1.3/V1.4 均不依赖任何待证命题；`v1_2_strict_*` 只依赖 `delta_eq_sum`/`wP_nonneg`/`wP_pos_iff`（均已证）。

---

## 6. 给 Lead 的一句话

Track1 可收（**PASS-with-concerns，0 致命 0 重要**）：**20/20** 定理机检、公理干净、`Fin n` 可实例化；两个 `D` 的歧义处理正确，且“最短链量”与“严格次模非无条件”两个坑都已在文件中主动书面声明；C₅ 反例为真 `decide` 计算；V1.2“严格次模性”以判据 + 满支撑实例补齐（原 I1 关闭）。剩余 6 条均为非阻塞建议（最值得改的是 **S1**：`v1_2_covWeight_eq` 的 `hp` 未使用，删掉可获更强无条件恒等式并消 warning）。**请冻结 SHA `FB68…`/593 行版本后再对外发布**——复核期间该文件被改动三次（467→495→593 行），本报告已按最终快照重跑全部证据。
