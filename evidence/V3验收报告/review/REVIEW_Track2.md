# REVIEW_Track2 — 红队零信任复核：`V3/Track2_KernelWelch.lean`

> 复核人：红队审稿人 R2（独立复跑 + 数学攻击 + 退化学攻击 + 诚实度审查）
> 复核时间：2026-12-13 ｜ 复核对象：`lean/MathlibEnv\V3\Track2_KernelWelch.lean`（447 行 / 24 theorem / 11 def）
> 题面口径：`plan_v3/10_plan_v3_差异多维量化与跨学科结构探索.md` 第 30–34 行（试验场 2，V2.1–V2.3）
> 合约：`plan_v3/V3_AGENT_CONTRACT.md`
> 声明：本次复核**没有修改任何 `.lean` 源文件**；只新建了探针 `scratch/review2_probe.lean`、私有验收脚本 `scratch/verify_v3_review2.py` 与本报告。

---

## 一、结论

**PASS-with-concerns**（无致命、无重要缺陷；3 条建议级问题 + 构建 warning 清理）

- V2.1 ①–④、V2.2 两式、V2.3 两例 **全部忠实于题面口径，机检通过，无弱化、无空真取巧、无公理污染**。
- 所有退化情形（`N=0`、`d=0`、`N=1`、`d=0` 的除零垃圾值）经独立探针逐个实测：**没有一条结论依赖垃圾值成立**；`v2_2_exists_pair_lower_bound` 的存在量词在题设下确有真实见证（`1≤d<d<N` ⇒ `N≥2`）。
- 作者自承「`d < N` 在 `v2_2_offdiag_lower_bound` 中未被使用」——**经复现为真，且是"陈述比可证事实弱"，不是掩盖缺口**：我在探针里把 `hdN` 删掉重证了强化版，编译通过（见 §4-D）。
- 唯一"文本略强于形式"的地方：V2.3 docstring 说"打平下界"，但两条定理的形式结论只写了**逐对平方 = 门限数值**，未把 `offDiagSq φ = N(N-d)/d` 单独列成定理（数学上一步可推，我在探针里已证出 `3/2` 与 `4/3` 两个等式，见 §4-G/H）。
- 构建有 **13 行 linter warning**（含 `hdN` 未被引用、`push_neg` deprecated、4 处 `<;>` 组合其中一处 `norm_num` 从未执行），0 error。建议清理到零 warning。

**规模**：24 个 public theorem = 11 个题号目标定理 + 13 个辅助引理；无 `private`、无 `example`/`#check`/`#print` 垃圾、无禁用词。

---

## 二、独立复跑证据（关键输出行）

### 2.1 `lake build`（cwd = `lean`）

```
⚠ [18253/18253] Ran MathlibEnv.V3.Track2_KernelWelch:irArts
Build completed successfully (18253 jobs).
```

0 error。与 Track2 文件相关的 warning 共 13 行（完整清单，机器输出去掉前缀）：

```
warn:237:18: Variable name `hdN` is not explicitly referenced.
warn:314:2:  `push_neg` has been deprecated. Prefer using `push Not` instead.
warn:362:57: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice / Unused tactic linter
warn:378:51: Unused tactic linter: `<;>` can be removed.
warn:388:52: Used `tac1 <;> tac2` ... / Unused tactic linter
warn:407:70: this tactic is never executed
warn:407:66/70: Unused tactic linter: `<;>` can be removed / `norm_num` is never executed
warn:422:53: Used `tac1 <;> tac2` ... / Unused tactic linter
warn:432:54: Used `tac1 <;> tac2` ... / Unused tactic linter
```
（另有 `import Mathlib` 的 module-system 提示，属环境级提示，非本文件问题。）
`warn:237:18` 就是编译器对作者自承"`hdN` 未使用"的独立确认。

### 2.2 验收脚本（私有副本，防 8 人抢临时文件）

生成方式与题面一致：把 `_tmp_verify_v3_axioms.lean` 改名后写入 `<build-workspace>/scratch\verify_v3_review2.py`，执行：

```
=== Building MathlibEnv.V3.Track2_KernelWelch via lake build ===
[OK] Built MathlibEnv.V3.Track2_KernelWelch (447 lines, 24 public theorems, 0 forbidden words)
[PASS] All 24 theorems in MathlibEnv.V3.Track2_KernelWelch passed axiom audit cleanly (zero-axiom: 0)!
```

### 2.3 探针（`scratch/review2_probe.lean`，cwd = `lean`）

`lake env lean <build-workspace>/scratch/review2_probe.lean` → **exit 0，0 error / 0 sorry**。关键输出：

```
#check @v2_2_sum_sq_identity :
  ∀ {N d : ℕ} (φ : Fin N → EuclideanSpace ℝ (Fin d)),
    ∑ a, ∑ b, coordGram φ a b ^ 2 = ∑ i, ∑ j, gramK φ i j ^ 2
#check @v2_2_offdiag_lower_bound :
  ∀ {N d : ℕ} (φ), 1 ≤ d → d < N → (∀ i, ‖φ i‖ = 1) → ↑N * (↑N - ↑d) / ↑d ≤ offDiagSq φ
#check @v2_2_exists_pair_lower_bound :
  ∀ {N d : ℕ} (φ), 1 ≤ d → d < N → (∀ i, ‖φ i‖ = 1) →
    ∃ i j, i ≠ j ∧ (↑N - ↑d) / (↑d * (↑N - 1)) ≤ gramK φ i j ^ 2
#check @v2_1_gram_rank_le : ∀ {N d} (φ), (gramMat φ).rank ≤ d
#check @v2_3_triangle_exists : ∃ φ : Fin 3 → EuclideanSpace ℝ (Fin 2), (∀i, ‖φ i‖=1) ∧
    (∀ i j, i≠j → ⟪φ i,φ j⟫_ℝ = -(1/2)) ∧ (∀ i j, i≠j → ⟪φ i,φ j⟫_ℝ^2 = (3-2)/(2*(3-1)))
#check @v2_3_tetrahedron_exists : ∃ φ : Fin 4 → EuclideanSpace ℝ (Fin 3), (∀i, ‖φ i‖=1) ∧
    (∀ i j, i≠j → ⟪φ i,φ j⟫_ℝ = -(1/3)) ∧ (∀ i j, i≠j → ⟪φ i,φ j⟫_ℝ^2 = (4-3)/(3*(4-1)))

'...v2_2_sum_sq_identity'        depends on axioms: [propext, Classical.choice, Quot.sound]
'...v2_2_offdiag_lower_bound'    depends on axioms: [propext, Classical.choice, Quot.sound]
'...v2_2_exists_pair_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'...v2_3_triangle_exists'        depends on axioms: [propext, Classical.choice, Quot.sound]
'...v2_3_tetrahedron_exists'     depends on axioms: [propext, Classical.choice, Quot.sound]
'...v2_1_gram_rank_le'           depends on axioms: [propext, Classical.choice, Quot.sound]
```

探针内**全部 `example` 编译通过**，逐项结果见 §4；未使用的 `example` 不会进入 V3 目录（合约要求已满足）。

**结论**：环境可复现，作者自检的口径（0 error / 24 定理 / 公理只含允许三项）全部被独立复现。

---

## 三、逐条核对表

记 `K := gramK φ`，`M := coordGram φ`，`offDiagSq φ := ∑ i ∑_{j≠i} K_ij²`（有序对）。

### V2.1（plan 第 31 行）

| # | 定理 | 精确签名（源码为准） | 题面忠实度 | 退化安全性 |
|---|---|---|---|---|
| ① | `v2_1_gram_symmetric` | `∀ {N d} (φ : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N), gramK φ i j = gramK φ j i` | 完全一致（对称性，无限定） | `N=0` 无 `i,j`，真；`d=0` 两侧恒 0，真；无除法 |
| ② | `v2_1_gram_quadratic` | `∀ {N d} (φ) (c : Fin N → ℝ), ∑ i ∑ j, c i * K i j * c j = ‖∑ i, c i • φ i‖²` | 完全一致（等式形；plan 写 `∑i j, c i K i j c j`） | 无假设；`N=0` 两边 0；`d=0` 两边 0；`ring`+`inner_sum` 路线无隐藏前提 |
| ② | `v2_1_gram_psd` | `∀ {N d} (φ) (c), 0 ≤ ∑ i ∑ j, c i * K i j * c j` | 一致（由②取 `sq_nonneg`） | 同上，恒 0 也满足 `≤` |
| ③ | `v2_1_polarization` | `∀ {N d} (φ) (i j), ‖φ i - φ j‖² = K i i + K j j - 2 * K i j` | 完全一致 | `d=0` 时三项全 0，真；无除法 |
| ④ | `v2_1_gramMat_eq_mul_transpose` | `∀ {N d} (φ), gramMat φ = coordMat φ * (coordMat φ)ᵀ` | 一致（`ext`+`Matrix.mul_apply`+`gramK_coord`，逐元素求和顺序一致） | `d=0` 右侧 `N×0·0×N`=0 矩阵，`K` 全 0，真 |
| ④ | `v2_1_gram_rank_le` | `∀ {N d} (φ), (gramMat φ).rank ≤ d` | 一致（`rank_mul_le_left` + `rank_le_width`） | `d=0`：Gram 全 0，rank 0 ≤ 0，真；`N=0` 空矩阵 rank 0 ≤ d，真 |

### V2.2（plan 第 32–33 行）

| # | 定理 | 精确签名 | 题面忠实度 | 退化安全性 |
|---|---|---|---|---|
| 恒等式 | `v2_2_sum_sq_identity` | `∀ {N d} (φ), ∑ a ∑ b (M a b)² = ∑ i ∑ j (K i j)²` | 完全一致（plan 的 `M_ab = ∑_i (φ_i)_a (φ_i)_b`） | **无条件量词**、**无 N/d 假设**；`N=0` 或 `d=0` 两边均为空和 0；证明是纯换序（`sum_comm` 链）+ `ring`，不依赖任何基数/正性前提 |
| ① | `v2_2_offdiag_lower_bound` | `∀ {N d} (φ), 1 ≤ d → d < N → (∀ i, ‖φ i‖ = 1) → (↑N*(↑N-↑d))/↑d ≤ offDiagSq φ` | 一致（有序对 `∑_{i≠j}`；`offDiagSq` 定义正是 `∑ i ∑_{j∈univ.filter(j≠i)}`） | `1 ≤ d` 显式排除除零；`N=0/1` 时 `1≤d ∧ d<N` 不可满足（`omega`：`N≥2`），无空真结论；`d<N` 实际未被证明使用（见 §四-D） |
| ② | `v2_2_exists_pair_lower_bound` | `∀ {N d} (φ), 1 ≤ d → d < N → (∀ i, ‖φ i‖=1) → ∃ i j, i ≠ j ∧ (↑N-↑d)/(↑d*(↑N-1)) ≤ K i j²` | 一致（存在一对，平方下界正是 `(N-d)/(d(N-1))`） | 假设强制 `N≥2` ⇒ `∃ i≠j` 有真实见证（探针 `Fin 1`/`Fin 0` 上 `¬∃` 由 `decide` 证实）；`d≠0`、`N-1≠0` 在证明中显式建立（`hdne`/`hN1ne`）后才做除法，无垃圾值路径 |

### V2.3（plan 第 34 行）

| # | 定理 | 精确签名 | 题面忠实度 | 退化安全性 |
|---|---|---|---|---|
| ① | `v2_3_triangle_exists` | `∃ φ : Fin 3 → EuclideanSpace ℝ (Fin 2), (∀i,‖φ i‖=1) ∧ (∀ i j, i≠j → ⟪φ i,φ j⟫=-1/2) ∧ (∀ i j, i≠j → ⟪φ i,φ j⟫²=(3-2)/(2*(3-1)))` | 一致：顶点 `(1,0),(-1/2,√3/2),(-1/2,-√3/2)`；**显式构造** `triCoords`/`triVec`，不是 `Classical.choice` 变出；`triVec_ofLp` 是 `rfl`；`fin_cases` 逐对（含对角 `absurd rfl hij`）验证 | 全具体 `d=2,N=3`，无退化；`triS=√3/2` 用 `triS_sq` 处理 |
| ② | `v2_3_tetrahedron_exists` | `∃ φ : Fin 4 → EuclideanSpace ℝ (Fin 3), (∀i,‖φ i‖=1) ∧ (∀ i j, i≠j → ⟪φ i,φ j⟫=-1/3) ∧ (∀ i j, i≠j → ⟪φ i,φ j⟫²=(4-3)/(3*(4-1)))` | 一致：3 位偶校验 `±1/√3` 四顶点，`tetCoords`/`tetVec` 显式；`fin_cases` 4×4 逐对验证 | 全具体 `d=3,N=4`，无退化；`invSqrt3_sq` 处理 `1/√3` |

**「打平」核对**：`(3-2)/(2*(3-1)) = 1/4 = (-1/2)²`、`(4-3)/(3*(4-1)) = 1/9 = (-1/3)²`（`norm_num` 探针实证）；更关键的 `offDiagSq` 打平：`3×2×(1/4) = 3/2 = N(N-d)/d`、`4×3×(1/9) = 4/3 = N(N-d)/d`，我在探针里从"逐对平方=门限"直接推出 `offDiagSq triVec = 3/2`、`offDiagSq tetVec = 4/3`，**编译通过**（§四-G/H），所以"打平"在数学上确凿，只是源码未把它列成独立定理。

---

## 四、攻击记录（数学攻击 + 退化学攻击，逐条实测）

> 全部写在 `<build-workspace>/scratch\review2_probe.lean`，用 `lake env lean` 复跑，exit 0。

**A. 签名/量词核对（`#check @...`）**：V2.2 三条的量词、假设顺序、`Fin d` vs `Fin N` 下标类型均与题面一致；恒等式左侧 `a b : Fin d`、右侧 `i j : Fin N`，是 `tr(M²)=tr(K²)` 的换序（`K = X Xᵀ`、`M = Xᵀ X`），两端四重和都是 `∑_a∑_b∑_i∑_j φia φib φja φjb`，与证明中的 `sum_sum_comm4`（纯 `sum_comm` 链，任意 Fintype 成立，**无基数前提**）吻合。**没有"只在某条路径上成立"的漏洞**。

**B. 恒等式退化**：`N=0` 或 `d=0` 时两侧都是空和 0；定理语句无条件量词、证明无分支，故对所有 `φ, N, d` 成立。**未打破**。

**C. `offDiagSq` 与 `i≠j` 语义**：定义即 `∑ i ∑_{j∈univ.filter (j≠i)} K_ij²`，是有序对；`Finset.filter_ne'` 把过滤集转成 `univ.erase i`，`card_filter_ne_cast` 给出 `N-1`。`N=1` 时探针证 `offDiagSq = 0`（过滤集为空），与"无离对角对"一致。

**D. 「`d<N` 未被使用」真伪**：直接把 `v2_2_offdiag_lower_bound` 的证明复制、**删掉 `hdN` 参数**，结论不变（`1 ≤ d → (∀i,‖φ i‖=1) → N(N-d)/d ≤ offDiagSq φ`），**编译通过**。⇒ 作者自承属实；这是"陈述比可证事实弱"（保留了题面口径的多余假设），**不是掩盖缺口**。另：`d≥N` 时下界 `≤0`，命题本身仍真，删假设安全。

**E. `d=0` 除零垃圾值**：探针证 `offDiagSq φ = 0`（`Fin 0` 维时 `K ≡ 0`）且 Lean 里 `2*2/0 = 0`，所以**去掉 `1≤d` 的版本会是垃圾真**；但实际定理带 `h1`，且证明里 `div_le_iff₀ hdpos` 需要 `0<d`，**走的不是垃圾值路径**。结论：`1≤d` 拦住了，退化安全。

**F. `∃ i j, i≠j` 的非空真**：`decide` 证 `∃ i j : Fin 3, i≠j` 为真、`¬∃ i j : Fin 1, i≠j` 与 `¬∃ i j : Fin 0, i≠j` 为真。题设 `1≤d ∧ d<N` 下 `N≥2`（证明中 `hN2 : 2 ≤ N := by omega`），存在量词有真实见证；结论分母 `↑d*(↑N-1)` 由 `hdne`+`hN1ne` 显式非零。**未打破**。

**G/H. V2.3 紧性**：从"任意 `φ : Fin 3→EuclideanSpace ℝ (Fin 2)` 且 `∀ i≠j, ⟪φ i,φ j⟫=-1/2`"推 `offDiagSq φ = 3/2`（每行 `card=2` 个 `1/4`，共 3 行），以及 4 维版 `offDiagSq φ = 4/3`（每行 3 个 `1/9`，共 4 行），**均编译通过**（`Finset.sum_const` + `card_filter` 枚举 / `decide`）。即"打平"是可由形式内容一步导出的真命题。

**I. V2.2 × V2.3 互通**：从 `v2_3_triangle_exists` 取见证 `φ`，直接调用 `v2_2_offdiag_lower_bound φ (by norm_num) (by norm_num) hunit` 得 `3/2 ≤ offDiagSq φ`；四面体同理。两节不是各自孤立的数值断言，**可以对接**，编译通过。

**J. 构造 vs choice**：`triVec`/`tetVec` 是显式坐标数组经 `EuclideanSpace.equiv.symm` 送入；`triVec_ofLp` 为 `rfl`；`triVec_unit`/`triVec_pair_inner` 用 `fin_cases i <;> fin_cases j` 全枚举（对角情形用 `absurd rfl hij` 排除），**不是从某处 choice 变出向量**； axioms 仅允许三项（`Classical.choice` 只来自 `Real.sqrt`/`EuclideanSpace.equiv` 的 noncomputable 包装，不携带内容）。

**K. 垃圾/诚实度扫描**：
- 原始文件全文正则扫描 `\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b` → **0 命中**（注释也被我手动读过，无这些词）。
- `#check`/`#print`/`#eval`/`example` 行 → **0 命中**。
- 定理编号 ↔ 名字 ↔ 内容对照表：11 条目标定理全部存在、名字与表一致（`v2_1_*`, `v2_2_*`, `v2_3_*`），无改名冒充、无遗漏。
- `#print axioms` 抽查 6 条主定理全部只依赖 `[propext, Classical.choice, Quot.sound]`；脚本对 24 条全量审计 PASS。
- docstring 与内容一致性：V2.1/V2.2 描述与形式语句逐字对应；V2.3 的"打平下界 1/4 与 1/9"在形式语句中是逐对平方等式（不是 `offDiagSq` 等式），属"文本一步推论未单列定理"，非虚假陈述。

---

## 五、问题清单

### 致命（0）
无。

### 重要（0）
无。

### 建议（3）

1. **`v2_2_offdiag_lower_bound` 的 `hdN : d < N` 是冗余假设**（编译器 `warn:237:18: Variable name 'hdN' is not explicitly referenced.`；我删掉它重证的强化版编译通过）。
   修法：二选一——(a) docstring 注明"`d < N` 仅为与题面 V2.2 口径一致，本界对任意 `1 ≤ d` 成立，证明未用"；(b) 删掉 `hdN`（更强陈述，仍忠实题面）。**不要**为了"用上"而把它塞进证明当装饰。
2. **V2.3「打平下界」未单列定理**。修法：加两条 corollary（我探针里已证出可编译）：
   - `theorem v2_3_triangle_tight : offDiagSq triVec = 3 / 2`（`= 3*(3-2)/2`）
   - `theorem v2_3_tetrahedron_tight : offDiagSq tetVec = 4 / 3`（`= 4*(4-3)/3`）
   这样"紧"直接机检，不与 docstring 之间留解释空隙。
3. **13 行 linter warning，建议清零**（不影响正确性，但影响人工审计体验）：
   - `237:18` unused `hdN`（见建议 1）；
   - `314:2` `push_neg` deprecated → 改 `push Not`（或直接 `simp only [not_exists, not_and, ...]` 手工展开）；
   - `362/388/422/432` 的 `<;>` 可换 `;`；`378` 多余 `<;>`；
   - **`407:70` "this tactic is never executed" + "`norm_num` is never executed"**：`invSqrt3_sq` 的 `<;> norm_num` 里 `norm_num` 是死代码，说明该行证明靠 `<;>` 的展开运气过关，建议改成显式两行，消除脆弱性。

### 补充（可选，不计入问题数）
- 可在文件头对照表中把 13 个辅助引理也列出（脚本已自动审计全部 24 条，非必须）。
- `coordGram_trace`/`sum_filter_ne_const` 属公共可用小引理，若 Lead 认为有复用价值可考虑下沉 `Common`（但合约规定不要动 `Common.lean`，留在本文件即可）。

---

## 六、我攻击过但没打破的点

1. **恒等式退化成"四重和换序只在某路径成立"** → 未打破：证明是纯 `sum_comm` 链（任意 Fintype、无基数前提），无条件量词，`N=0/d=0` 空和两边 0。
2. **`offDiagSq` 定义不等于 `∑_{i≠j}`** → 未打破：`filter (j≠i)` + `erase` 展开即有序离对角对；`N=1` 为 0。
3. **`d=0` 除零垃圾真** → 只在不带 `1≤d` 的假想版本成立；实际定理 `1≤d` 使证明走 `div_le_iff₀`，非垃圾路径；且 `1≤d ∧ d<N` 排除 `N≤1` 空真。
4. **`∃ i j, i≠j` 空真 / 分母为零** → 未打破：`N≥2`、`d≥1` 均由假设显式建立，`Fin 1` 上无相异对（`decide` 实证）。
5. **`hdN` 是掩盖缺口** → 反证：删掉 `hdN` 的强化版可证，冗余假设无害（陈述更弱但结论本身更强）。
6. **V2.3 由 `Classical.choice` 变出向量** → 未打破：`triCoords`/`tetCoords` 显式数组、`triVec_ofLp` 为 `rfl`、`fin_cases` 全枚举逐对验证内积与范数。
7. **V2.3 数值不是真门限** → 未打破：`norm_num` 实证 `1/4`、`1/9`；并从逐对等式推出 `offDiagSq = 3/2`、`4/3` 恰等于 `N(N-d)/d`。
8. **公理污染 / 禁用词 / 垃圾 tactic** → 未打破：24 条全量公理审计只含允许三项；原文 0 禁用词、0 `#check/example`。
9. **V2.2 与 V2.3 不能对接、各自孤立** → 未打破：把 V2.3 的见证代入 V2.2 的界，编译通过（§四-I）。
10. **`K.rank ≤ d` 的秩界路线是否真用乘法秩不等式** → 成立：`gramMat = coordMat * coordMatᵀ` → `rank_mul_le_left` → `rank_le_width`，`d=0` 时 rank 0 ≤ 0。

---

## 七、给 Lead 的一句话

**Track2 数学上可以放行（PASS-with-concerns）**：机检、公理、退化、紧性、诚实度五项全部核对通过；放行前建议让作者顺手做 3 件小事——删/注 `hdN`、补两条 `offDiagSq` 打平 corollary、清 13 行 warning（尤其 407 行的死 `norm_num`）。
