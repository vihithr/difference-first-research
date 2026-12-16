# predict 包交付报告（P1 / P3）

**包**：predict；**题号**：P1（补 V4-D2 的预测半边）、P3（候选集均匀读出）。
**交付文件**：
* `mathlib_env/MathlibEnv/V6/Prediction.lean`（P1，**编译退出码 0**）
* `mathlib_env/MathlibEnv/V6/LocalTables.lean`（P3 精确小例，**编译退出码 0**）
* 本报告 `plan_v6/runs/predict/RESULT.md`
* 子代理产物：`runs/predict/sub_enum/`（n,k≤3 全量枚举校验）、`runs/predict/sub_p3/`（P3 数值攻击）
* 草稿/探针/日志：`runs/predict/draft/`（`compile_prediction.log`、`compile_localtables.log`、`axioms.log`）

**纪律核查**：两个 Lean 文件均无 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`extern`
（含注释，grep 为空）；`#print axioms` 对 12 条主定理全部只有 `[propext, Classical.choice, Quot.sound]`；
未写他人文件、未跑 `lake build`、未做 git、未装包、未外发。

---

## 0. 一句话结论（最值得写进人话报告的一条）

**P1 的"预测半边"不是一条定理，而是"两条无条件的联表/候选集恒等式 + 一条真正有条件的秩缺口链接"。**
`P' = L + (Ŵ_r×{0})` 的均匀分布与 `P` 的**每个 `(S_J,Y)` 联表相同**（`|J| ≤ r`）、**候选标签集恰为
`L'` 的标签纤维**——这两条对**任意**子空间 `L ⊆ F2ⁿ×F2ᵏ` 都成立（Lean 无条件证明；`n,k ≤ 3` 全量
14611 例数值复核 14611/14611 通过）。真正需要假设的是 `|V'| = |V|·2^{d-d_r}`（`V' = Vsub L'`），
它等价于 **`S`-投影满射**；反例（最小：`n=k=1, r=0, L={0}`）里 `L* = H_P = 0` 而 `d-d_r = 1`。
所以主等式应写成更稳的形式 **`L*_r − H_P(Y|S) = log₂(|V'|/|V|)`**；`proj₁` 满时 `|V'|/|V| = 2^{d-d_r}`，
才回到题书的 `d − d_r`。

---

## NEW（第三轮，2026-12-14）：**P1 主等式无条件成立**（仅假设 `S`-投影满）

### N4. 关键补丁：一般 `r` 的损失不变性已证

`P1LossInvariance L r` 已证（`p1_loss_invariance`）。该 `def` 现在**内含 `S`-投影满假设**
（一般 `r` 下不带投影假设不成立：`P_S` 与 `s` 的支撑集都会不同）。本轮新增引理：

| 引理 | 内容 | 状态 |
|---|---|---|
| `card_patternKernel`、`extendZero` | `|{a | a 在 J 上与 c 一致}| = 2^(n−|J|)`（平移 → 核 → 补集函数空间计数） | **NEW 已证** |
| `sum_local_pattern` | `∑_a [a|_J=c|_J]·g(a) = 2^(n−|J|)·g(c)`（`g` 只依赖 `J` 上的值） | **NEW 已证** |
| `sum_L_eq_winCount` | **按窗口模式的有限和重排**：`∑_{p∈L} f(p₂,p₁) = (2^(n−|J|))⁻¹·∑_{a,y} winCount_L(J,a,y)·f(y,a)` | **NEW 已证** |
| `expCE_split` | `expCE P a = (ln2)⁻¹·(B − A)`，`B = ∑ P·log Z_a`、`A = ∑ P·a` | **NEW 已证** |
| `weighted_sum_unifOn` | 立方体 ↔ 子类型：`∑_{x,y} P(x,y)·g(y,cubeEquiv x) = |L|⁻¹·∑_{p∈L} g(p₂,p₁)` | **NEW 已证** |
| **`p1_loss_invariance`** | **`P1LossInvariance L r`（一般 `r`）** | **NEW 已证** |
| **`p1_Lstar_gap`** | **`Lstar P r = H_P(Y\|S) + (d − d_r)`（仅假设 `S`-投影满；`r` 任意）** | **NEW 已证（无条件）** |
| `p1_GapClaim_holds` | 第二轮的显式命题 `P1GapClaim` 现在**成立** | **NEW 已证（不再是 PARTIAL）** |

证明骨架（`p1_loss_invariance`）：`expCE = (ln2)⁻¹(B − A)`（`expCE_split`）；`B` 只依赖行质量，
投影满时 `P_S ≡ 2^{-n}`，故 `B` 两侧相等；`A` 按 `a_y(s)=b_y+∑_J u_J` 拆：`b_y` 项用
`p1_Ymarginal_eq`，每个 `u_J` 项经 `weighted_sum_unifOn` 转到子类型和、再用 `sum_L_eq_winCount`
重排为 `(2^{n-|J|})⁻¹∑ winCount·u`，逐项用 `p1_local_tables_agree`
（交叉相乘 `winCount_L·|L'| = winCount_{L'}·|L|`）得相等。因子 `2^{n-|J|}` 两侧相同、
`|V|/|L| = 2^{-n}` 常数相同，全部约去。

### N5. P1 最终状态

* **`p1_Lstar_gap`：已证、无条件（除 `S`-投影满）**；`r = 0`、`r ≥ n`、一般 `r` 由同一定理统一覆盖
  （`p1_Lstar_gap_r0` 保留为 `r=0` 的对照特例）。
* 单位：`condEntropy`、`Lstar`、`localB` 都是 bit（`Real.logb 2`），`d−d_r` 显式转 `ℝ`，无单位假设。
* **P1 不再有 PARTIAL**。P3 的必要性方向仍只在纸面/数值（见 §3、§5.2）。

---

## NEW（第二轮，2026-12-14）：主等式在显式假设 (a) 下已机检；`r = 0` **无条件**成立

### N1. 新增已证定理（`Prediction.lean` §9–§10；`lake env lean` 退出码 0，公理仍只有
`propext / Classical.choice / Quot.sound`，已用 `#print axioms` 逐条核过）

| 定理 | 内容 | 状态 |
|---|---|---|
| `card_ker_proj1L`、`card_f2`、`card_L_eq_pow_mul_card_Vsub` | 投影满 ⇒ `∣L∣ = 2^n·∣V∣`（`V = Vsub L`） | **NEW 已证** |
| `card_labelFibre`、`card_Wfibre` | 标签纤维 / 零标签纤维基数 = `∣V∣` / `∣W∣` | **NEW 已证** |
| `rowMass_unifOn` | 投影满时 `P_S(s) ≡ ∣V∣/∣L∣`（与 `s` 无关） | **NEW 已证** |
| `candFinset_card_unifOn` | 支撑行候选数 = `∣V'∣` | **NEW 已证** |
| `localB_unifOn` | `localB P r = log₂∣V'∣`（**无需投影假设**） | **NEW 已证** |
| `p1_upper` | **(c) 上界**：`Lstar P r ≤ log₂∣V'∣`（mask 界 + 候选数；**无条件**） | **NEW 已证** |
| `p1_condEntropy_unifOn` | 投影满 ⇒ `H_P(Y∣S) = log₂∣V∣`（条件分布在陪集上均匀） | **NEW 已证** |
| `p1_gibbs_lower` | **(b)**：任意 Softmax 分数 `a`，`expCE P' a ≥ log₂∣V'∣`（V4 `condEntropy_le_expCE` + 上式） | **NEW 已证** |
| `p1_lstar_eq_of_loss_invariance` | (a) ⇒ `Lstar P r = Lstar P' r`（两边下确界同集合） | **NEW 已证** |
| **`p1_Lstar_gap_of_loss_invariance`** | **(a) + 投影满 ⇒ `Lstar P r = H_P(Y∣S) + (d − d_r)`** | **NEW 已证（条件于显式 (a)）** |
| `isLocalScore_zero_eq_const`、`sm_const_of_zero`、`unifOn_Ysum_of_exists/_of_not`、`p1_Ymarginal_eq`、`expCE_zero_eq`、`p1_loss_invariance_zero` | `r = 0` 时 (a) 成立：分数与 `s` 无关 ⇒ 损失只依赖 `Y` 边缘，而 `Y` 边缘相同 | **NEW 已证** |
| **`p1_Lstar_gap_r0`** | **`r = 0` 的无条件主等式**：`Lstar P 0 = H_P(Y∣S) + (d − d_0)`（仅假设 `S`-投影满） | **NEW 已证** |

拼装链（`p1_Lstar_gap_of_loss_invariance` 的实际证明骨架）：
`p1_upper` 给 `Lstar P ≤ log₂∣V'∣`；`p1_gibbs_lower` 给 `log₂∣V'∣ ≤ condEntropy P' ≤ Lstar P'`；
(a) 给 `Lstar P' = Lstar P`，两侧夹出 `Lstar P = log₂∣V'∣`；再用
`p1_condEntropy_unifOn` 与 `∣V'∣/∣V∣ = ∣L'∣/∣L∣ = ∣Ŵ_r∣/∣W∣ = 2^(d−d_r)`（`card_L_eq`、`card_Lexp_eq`、
`d2_rank_gap`）得到 `= H_P + (d−d_r)`。

### N2. 单位确认
`condEntropy`（`MathlibEnv/Common.lean`）定义为 `-∑_{x,y} p(x,y)·log₂(p(x,y)/p(x))`，**已是 bit**；
`Lstar/localB` 也用 `Real.logb 2`（bit）。`dDef − drDef` 是 `ℕ`，陈述里显式转 `ℝ`
（`(V4.dDef L : ℝ) - (V4.drDef L r : ℝ)`）。两端单位一致，无需单位假设。

### N3. 现在唯一缺口：一般 `r` 的 (a)
`P1LossInvariance L r`（= `∀ 允许分数 a, expCE P a = expCE P' a`）一般 `r` 未证（`r = 0` 已证）。
纸面路线已明确：`expCE_eq_dualCE` 化 `expCE` 为
`−∑_{s,y} P(s,y)a_y(s) + ∑_s P_S(s)·log Z_a(s)`；第二项由 `P_S` 相同消除（`rowMass_unifOn` +
`card_L_eq/card_Lexp_eq`）；第一项按 `a_y(s)=b_y+∑_J u_J y s` 逐项拆：`b_y` 部分用 `Y` 边缘相同
（`p1_Ymarginal_eq`），每个 `u_J` 部分用 `(S_J,Y)` 联表相同（`p1_local_tables_agree`）——
**差的只是一个有限和重排引理**（把 `∑_{p∈L} u_J(p.2,p.1)` 与窗口联表联系，因子 `2^{n−|J|}`
两边相同可约去），未写。主等式对一般 `r` 目前是"条件于 (a)"的定理，不是纸面断言。

---

## 1. P1 逐子步骤状态

| 子项 | 状态 | Lean 定理 |
|---|---|---|
| 候选集 = 扩大后的纤维（有限集合等式） | **已证（无条件）** | `p1_fibre_candidate_set`、`mem_Lexp_iff_candidate`、`p1_candFinset_unifOn`（V4 `candFinset` 语言）、`p1_candidate_card` |
| `P` 与 `P'` 的每个 `(S_J,Y)` 联表相同（`|J| ≤ r`） | **已证（无条件）** | `p1_local_tables_agree`（交叉相乘形式）、`p1_local_tables_agree_real`（归一化形式） |
| `log₂(|Ŵ_r|/|W|) = d − d_r` | **已证（直接取 V4）** | `p1_rank_gap_log`、`p1_rank_gap_ratio` |
| mask 上下界（主等式上界半边 + Gibbs 下界入口） | **已证（V4 实例化）** | `p1_mask_bound`（= `d1_mask_bound_sharp` 作用在 `unifOn L` 上） |
| 主等式 `L_r^* − H(Y|S) = d − d_r` | **已证（无条件，仅假设 `S`-投影满；见 §NEW 第三轮）** | `p1_Lstar_gap`（一般 `r`）、`p1_loss_invariance`、`p1_GapClaim_holds`；条件版 `p1_Lstar_gap_of_loss_invariance` 与 `r=0` 特例 `p1_Lstar_gap_r0` 保留对照 |

### 1.1 关键构造与已证内容

* `WrProd L r`：`Ŵ_r × {0} ⊆ F2ⁿ×F2ᵏ`；`Lexp L r := L ⊔ WrProd L r`（即题书 `L'`）。
* `mem_Lexp_iff`：`(s,y) ∈ L' ↔ ∃ w ∈ Ŵ_r, (s+w, y) ∈ L`（特征 2，`Ŵ_r = Wr L r`）。
* `Wsub_Lexp_eq`：`Wsub L' = Ŵ_r`；`range_proj2L_Lexp`：`proj₂ L' = proj₂ L`；
  `fibre_Lexp_coset`：`L'` 在标签 `y` 处的纤维是 `Ŵ_r` 的平移（`s_y + Ŵ_r`）。
* 计数引擎：`natCard_eq_card_ker_mul_card_range`（`|M| = |ker f|·|range f|`，用
  `Equiv.sigmaFiberEquiv` + 平移双射，不依赖 `finrank`）；`card_L_eq`：`|L| = |W|·|proj₂ L|`；
  `card_Lexp_eq`：`|L'| = |Ŵ_r|·|proj₂ L|`；`card_patternFibre`、`card_ker_range_Wsub`、
  `card_ker_range_Wr`、`range_restrictMap_eq`（`W` 与 `Ŵ_r` 的窗口像相同，靠 V4 `d2_local_counts_window`）。
* 联表证明路线：`winCount`（联表分子）→ `winCount_L`/`winCount_Lexp`（= 窗口纤维基数）→
  可达性 `pattern_achiev_iff`（V4 窗口计数一致）→ 核/像交叉相乘。**未用任何投影满射假设**。

### 1.2 r = 0 与 r ≥ n 边界

* `r = 0`：`Wlow = 0`、`d_0 = 0`、`Ŵ_0 = W^⊥⊥ = W` 的闭包 —— 一般 `Ŵ_0` 是 `W` 的二次闭包
  （`Track2.approx` 给 `r=0` 时按空窗口闭包），主等式预测 `L*_0 = H + d`。数值枚举覆盖 `r=0` 全部例。
* `r ≥ n`：`Ŵ_r = W`（`|J| = n` 的全窗口直接决定）、`d_r = d`，于是 `d − d_r = 0`、`L' = L`，
  主等式退化为 `L*_n = H_P(Y|S)`（完全信息下最优即真实条件分布）。Lean 里 `Wsub_Lexp_eq` 在
  `r ≥ n` 时给出 `Wsub L' = W`；`p1_local_tables_agree` 对 `r ≥ n` 也成立（此时就是全表相等）。
* 数值枚举（`sub_enum`）对每个 `(n,k)` 跑 `r = 0..n`，含两个端点。

### 1.3 与 V4 声明的对应

| 本包 | V4/根命名空间来源 | 用法 |
|---|---|---|
| `Lexp`、`mem_Lexp_iff` | `V4.Wsub/Vsub/Wr`、`V4.mem_Wsub`、`V4.mem_Vsub`、`V4.mem_Wr_iff` | 定义与逐窗闭包语义 |
| `p1_rank_gap_log`/`_ratio` | `V4.d2_rank_gap`（第三/四项） | 直接取用 |
| 候选集/纤维 | `V4.d2_fibre_coset`、`V4.d2_Sfibre_coset`、`V4.coset`、`V4.mem_coset` | 纤维 = 陪集 |
| 窗口可达性 | `V4.d2_local_counts_window` | `W` 与 `Ŵ_r` 同窗口像 |
| `p1_mask_bound` | `V4.d1_mask_bound_sharp` + `V4.Lstar/localB/candFinset/winOK` | mask 界实例化 |
| `unifOn` ↔ V4 立方体 | `V4.cubeEquiv`、`V4.cubeEquiv_apply`、`V4.toZMod_injective` | 布尔立方体与 `F2 n` 互换 |
| `condEntropy`、`IsJointPMF` | 根 `MathlibEnv`（`Common.lean`） | 熵/概率约定 |

**命名未混**：本包只处理 V4-D2（预测缺损）；V6-D2（多子方秩）由 rank 包负责，本包不引用、不声称。

---

## 2. 定理全名与完整类型（`Prediction.lean`）

```lean
-- 构造
def WrProd  {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ) :
    Submodule (ZMod 2) (V4.F2 n × V4.F2 k)
def Lexp    {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ) :
    Submodule (ZMod 2) (V4.F2 n × V4.F2 k)
def proj2L  {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) : ↥L →ₗ[ZMod 2] V4.F2 k
def restrictMap {n : ℕ} (W : Submodule (ZMod 2) (V4.F2 n)) (J : Finset (Fin n)) :
    ↥W →ₗ[ZMod 2] (J → ZMod 2)
def winCount {n k : ℕ} (L : …) (J : Finset (Fin n)) (a : V4.F2 n) (y : V4.F2 k) : ℕ
noncomputable def unifOn {n k : ℕ} (L : …) : V4.Cube n → V4.F2 k → ℝ
noncomputable def labelFinset {n k : ℕ} (L : …) (r : ℕ) (s : V4.F2 n) : Finset (V4.F2 k)

-- P1 四条主线
theorem p1_fibre_candidate_set {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ)
    (s : V4.F2 n) :
    {y : V4.F2 k | (s, y) ∈ Lexp L r}
      = {y : V4.F2 k | ∀ J : Finset (Fin n), J.card ≤ r →
          ∃ s' : V4.F2 n, (s', y) ∈ L ∧ ∀ i ∈ J, s' i = s i}

theorem mem_Lexp_iff_candidate {n k : ℕ} (L : …) (r : ℕ) (s : V4.F2 n) (y : V4.F2 k) :
    (s, y) ∈ Lexp L r ↔ ∀ J : Finset (Fin n), J.card ≤ r →
      ∃ s' : V4.F2 n, (s', y) ∈ L ∧ ∀ i ∈ J, s' i = s i

theorem p1_rank_gap_log {n k : ℕ} (L : …) (r : ℕ) :
    Real.logb 2 ((Nat.card ↥(V4.Wr L r) : ℝ) / (Nat.card ↥(V4.Wsub L) : ℝ))
      = (V4.dDef L : ℝ) - (V4.drDef L r : ℝ)

theorem p1_rank_gap_ratio {n k : ℕ} (L : …) (r : ℕ) :
    (Nat.card ↥(V4.Wr L r) : ℝ) / (Nat.card ↥(V4.Wsub L) : ℝ)
      = (2 : ℝ) ^ (V4.dDef L - V4.drDef L r)

theorem p1_local_tables_agree {n k : ℕ} (L : …) (r : ℕ) (J : Finset (Fin n))
    (hJ : J.card ≤ r) (a : V4.F2 n) (y : V4.F2 k) :
    winCount L J a y * Nat.card ↥(Lexp L r) = winCount (Lexp L r) J a y * Nat.card ↥L

theorem p1_local_tables_agree_real {n k : ℕ} (L : …) (r : ℕ) (J : Finset (Fin n))
    (hJ : J.card ≤ r) (a : V4.F2 n) (y : V4.F2 k) :
    (winCount L J a y : ℝ) / (Nat.card ↥L : ℝ)
      = (winCount (Lexp L r) J a y : ℝ) / (Nat.card ↥(Lexp L r) : ℝ)

-- P 的立方体实例与 V4 语言
theorem unifOn_isJointPMF {n k : ℕ} (L : …) : IsJointPMF (unifOn L)
theorem p1_mask_bound {n k : ℕ} (L : …) (r : ℕ) :
    condEntropy (unifOn L) ≤ V4.Lstar (unifOn L) r ∧
      V4.Lstar (unifOn L) r ≤ V4.localB (unifOn L) r
theorem winOK_unifOn_iff {n k : ℕ} (L : …) (J : Finset (Fin n)) (y : V4.F2 k) (x : V4.Cube n) :
    V4.winOK (unifOn L) J y x ↔ ∃ s' : V4.F2 n, (s', y) ∈ L ∧ ∀ i ∈ J, s' i = V4.cubeEquiv n x i
theorem p1_candFinset_unifOn {n k : ℕ} (L : …) (r : ℕ) (x : V4.Cube n) :
    V4.candFinset (unifOn L) r x = labelFinset L r (V4.cubeEquiv n x)
theorem p1_candidate_card {n k : ℕ} (L : …) (r : ℕ) {s : V4.F2 n} {y₀ : V4.F2 k}
    (hy₀ : (s, y₀) ∈ Lexp L r) :
    Nat.card {y : V4.F2 k // (s, y) ∈ Lexp L r} = Nat.card ↥(V4.Vsub (Lexp L r))

-- PARTIAL：显式命题（不声称成立）
def P1GapClaim {n k : ℕ} (L : …) (r : ℕ) : Prop :=
  (∀ s : V4.F2 n, ∃ y : V4.F2 k, (s, y) ∈ L) → (∀ y : V4.F2 k, ∃ s : V4.F2 n, (s, y) ∈ L) →
    V4.Lstar (unifOn L) r - condEntropy (unifOn L)
      = (V4.dDef L : ℝ) - (V4.drDef L r : ℝ)
```

辅助定理（同文件，均已证）：`mem_WrProd`、`mem_Lexp_iff`、`zmod2_add_self_eq_zero`、
`zmod2_add_add_self`、`natCard_eq_card_ker_mul_card_range`、`card_ker_proj2L`、`range_proj2L_Lexp`、
`Wsub_Lexp_eq`、`card_L_eq`、`card_Lexp_eq`、`card_patternFibre`、`winCount_L`、`fibre_Lexp_coset`、
`winCount_Lexp`、`pattern_achiev_iff`、`range_restrictMap_eq`、`card_ker_range_Wsub`、
`card_ker_range_Wr`、`unifOn_apply_mem`、`unifOn_apply_notMem`、`unifOn_nonneg`、`unifOn_sum`、
`mem_labelFinset`。

---

## 3. P3（`LocalTables.lean`）：n ≤ 3 精确小例，**只证明跑过的范围**

方法：显式点表（`pts2/pts3` 全点）+ 全窗口表（`wins2r1/wins3r1/wins3r3`）+ 整数权重（统一放大 16 倍），
全部结论是 `decide` 的有限计算。**没有浮点、没有抽样**。

* `n = 3`、`P = (s, parity3 s)` 上均匀、`P'` = 全空间均匀（`r = 1` 时 `L'` 恰为全空间，权重见 docstring）：
  * `cand_wPar3_r1`：`r = 1` 候选集恒为 `{0,1}`（`card = 2 = |V|·2^{d-d_1} = 1·2^1`）；
  * `cand_wPar3_r0`、`cand_wPar3_r3`、`card_cand_wPar3_r3`：`r = 0` 候选集仍为全体；
    `r = 3` 退化为真正的条件支撑（`|C_3| = 1 = |V|·2^{d-d_3}`）——两个边界都给精确值；
  * **充分性方向**：`tables_agree_wPar3_r1` 证 `∀ |J| ≤ 1, ∀a,y, tableZ P = tableZ P'`；
    对照 `tables_differ_wPar3_r3`（+ 见证 `tables_differ_wPar3_r3_witness`：`J=univ` 处 `2 ≠ 1`），
    即联表相等只在**允许的窗口阶数内**成立——这正是充分性论证用到的条件。
* `n = 2`、`r = 1` 的 P3 扰动例 `wP3a`（行内条件分布不均匀：`(00)↦(2,2)`, `(01)↦(3,1)`,
  `(10)↦(1,3)`, `(11)↦(2,2)`，放大 16 倍）与"候选集上均匀" `wP3b`：
  * `cand_wP3a_r1`/`cand_wP3b_r1`：两者候选集都恒为全体（mask 上界相同）；
  * `tables_differ_wP3a` + `tables_differ_wP3a_witness`：窗口联表**不同**（`J={0}, a=(true,_), y=false`
    处 `3 ≠ 4`）；`tables_agree_wP3a_empty` 对照空窗口相同。
  * 该例的**严格改进**（数值，见 §5）：存在局部打分使期望交叉熵 `= 3/2 − (3/8)log₂3 = 0.9056390622 < B_1 = 1`，
    且 `L* = H_P` 精确。这是"mask 上界一般不取等"的精确见证。

P3 的**必要性方向**（"mask 取等 ⇒ 联表相同"）本包未形式化：`sub_p3` 给出纸面恒等式
`F_P − F_Q = −⟨T^P − T^Q, θ⟩/ln 2` 与数值校验（1.2e-14），并说明 gap ∝ ‖Δ‖²；这属于**纸面/外部条件**，
未进入 Lean。

---

## 4. PARTIAL 清单与缺口（**未把结论塞进假设**）

**第三轮更新（NEW）**：**P1 已无 PARTIAL**。一般 `r` 的损失不变性 `P1LossInvariance` 已证
（`p1_loss_invariance`），主等式 `p1_Lstar_gap` 无条件成立（仅需 `S`-投影满），`P1GapClaim`
由 `p1_GapClaim_holds` 证掉。剩余的非 Lean 内容只有 P3 必要性方向的纸面/数值论证（§3、§5.2）。
以下为第一、二轮的历史记录（保留以说明演化）。

**第二轮更新**：本节原来的两步缺口已被大部分填上——(b) Gibbs 下界与熵计算已证
（`p1_gibbs_lower`、`p1_condEntropy_unifOn`），(c) 上界已证且**无条件**（`p1_upper`、`localB_unifOn`），
主等式在显式 (a) + 投影满下已机检（`p1_Lstar_gap_of_loss_invariance`），`r = 0` 时 (a) 被证、
主等式**无条件**成立（`p1_Lstar_gap_r0`）。**现在只剩一般 `r` 的 (a)**，见 §NEW N3。
以下为第一轮的原始缺口记录（保留以说明演化）。

`P1GapClaim` 只是**显式命题**（`def`），Lean 里没有它的证明，也没有以它为假设证明任何东西。缺口精确如下：

1. **已有机检的部分**：
   * 上界：`p1_mask_bound` 给 `Lstar (unifOn L) r ≤ localB (unifOn L) r`，
     且 `localB` 的每行是 `log₂|candFinset| = log₂|C_r(s)|`，而由 `p1_candFinset_unifOn`、
     `p1_candidate_card`，`|C_r(s)| = |V'| = |Vsub L'|`（对支撑行）；
   * 下界入口：`p1_mask_bound` 给 `condEntropy (unifOn L) ≤ Lstar (unifOn L) r`；
   * 联表相等：`p1_local_tables_agree`。
2. **缺的第 1 步（Gibbs/联表 → 损失相等）**：需要把 `V4.expCE P a` 按窗口分解
   `expCE = −∑_{J}ᵢ E_P[u_{J,Y}(S_J)] + ∑_s P_S(s) log₂ Z_a(s)`，从而"联表相同 + `P_S` 相同 ⇒ 任意
   局部加分的期望损失相同"。这在纸面上是初等的（见题书 P1 段），但在 Lean 里需要对
   `V4.IsLocalScore` 的分解式做大规模 `Finset.sum` 重排，本轮**未完成**。
3. **缺的第 2 步（`H_{P'}(Y|S) = log₂|V'|` 与 `|V'| = |V|·2^{d−d_r}`）**：
   * `H_{P'}(Y|S) = log₂|V'|` 是"陪集上均匀 ⇒ 条件熵 = log₂势"，需要熵的精确计算；
   * `|V'| = |V|·2^{d−d_r}` **只在 `proj₁` 满射时成立**（见 §5 反例），需要
     `proj₁ L = ⊤ ⇒ |L| = 2ⁿ·|V| = |W|·2ᵏ` 的计数（本包已有 `card_L_eq`，但还差 `proj₂` 满时的
     `2ᵏ` 代入与 `V'` 的基数比较）。
   * 结论：**主等式的正确无条件形式是 `L*_r − H_P(Y|S) = log₂(|V'|/|V|)`**；`proj₁` 满时右边
     `= d − d_r`，即题书形式。建议后续按此改写题面（与 `sub_enum` 的全量数值一致）。

---

## 5. 搜索范围与最小反例（"未找到"写清遍历了什么）

### 5.1 `sub_enum`：`n, k ≤ 3` 全部子空间（RREF 枚举 + 去重，公式核对）

* 覆盖：`n,k ∈ {1,2,3}` 全部 9 对，子空间数 5, 16, 16, 67, 67, 67, 374, 374, 2825（合计 **3811**，
  与高斯二项式系数逐项吻合）；`(n,k,r,L)` 全量 **14611** 例。
* 两投影满的 2616 例：(A) `|C_r(s)|` 与 `s` 无关且 `= |V|·2^{d−d_r}`：**2616/2616 通过**；
  (B) `P` 与 `P'` 的窗口联合表相等：**2616/2616 通过**；无反例。
* 超出规定范围的全量结果：**联表等式在全部 14611 例成立**（`proj₁` 不满也不失败）；
  候选**基数公式**只在 `proj₁` 不满时失败（3000/9304 中招），`proj₁` 满的 5307 例全过。
* **(D) 最小反例**（按 `n+k`、再按 `|L|`）：`n=1, k=1, r=0, L={0}`：`d=1, d_r=0, |V|=|V'|=1,
  |C_0(0)|=1`（公式值 2），`B_0=0` 而 `log₂|V| + d − d_r = 1`；非退化版 `L = rowspan{(0|1)}`
  （`dim L = 1`，`proj₂` 满）：`|C_0|=2 vs 4`，`B_0 = 1 vs 2`。
* 重放：`python -B plan_v6\runs\predict\sub_enum\enum_subspaces.py`（约 2.6 s，Python 3.12.13）；
  独立暴力复核 590 例 0 不符（`verify_bruteforce.py`）；最小反例单文件 `repro_D_min.py`、`repro_D_nondeg.py`。

### 5.2 `sub_p3`：mask 上界取等 vs 联表相同（数值/精确攻击）

* 族 I（候选集上均匀 / 保表扰动）：**全部取等**（误差 ≤ 2.2e-16；`P=Q` 时 251 例 `|C_r|≡L` 亦取等；
  其余 549 例 `C_r ⊊ Y` 时是"不可达下确界"，`L̂−B_r = 3.8e-12…2.9e-11`）。
* 族 II（随机 `P` + 凸优化求 `L*`）：覆盖 9072 例（含 `n=2,r=1,|Y|=2` 的 256 个支撑模式全穷举）
  + 3 个新种子审计 3600 例 + 不动点扰动 840 点；判定"`|gap| ≤ 1e-6` 且 `grad ≤ 1e-9`"的
  **"取等但表不同"反例：0 个**；99.5–100% 实例 `gap > 1e-6`，最接近取等者 `gap = +5.8e-8`。
* 精确小例（`n=2, r=1, |Y|=2`）：`P(00)=P(11)=(1/8,1/8)`, `P(01)=(3/16,1/16)`, `P(10)=(1/16,3/16)`；
  `C_1 ≡ {0,1}`、`B_1 = 1`；见证打分 `a_1 = ln3·(s0−s1)`（即 `u_{0,1}=ln3·s0`, `u_{1,1}=−ln3·s1`），
  `expCE = 3/2 − (3/8)log₂3 = 0.9056390622 < 1`，且 `L* = H_P` 精确 —— 与 `LocalTables.lean` 的
  `tables_differ_wP3a_witness`（联表差 `3 ≠ 4`）是同一个例。
* `sub_p3` 还给出必要性方向的纸面证明（联表线性化恒等式 `F_P−F_Q = −⟨T^P−T^Q,θ⟩/ln2` + mask 单项
  扰动见证打分；数值校验 1.2e-14、压界 0.017–0.21 bit），即 P3 猜想两个方向都成立、搜索找不到反例；
  该证明**未形式化**（外部/纸面）。
* 重放：见 `plan_v6\runs\predict\sub_p3\RESULT_P3.md`（含种子 20261213/771013/1001-1003/424242/999331）。

---

## 6. 重放命令（在 `lean` 下）

```powershell
Set-Location lean
$env:PATH = "<lean-bin>;$env:PATH"
lake env lean MathlibEnv/V6/Prediction.lean     # 退出码 0
lake env lean MathlibEnv/V6/LocalTables.lean    # 退出码 0
```

`#print axioms` 复核（12 条主定理全部只有 `[propext, Classical.choice, Quot.sound]`）：
`lake env lean MathlibEnv/V6/Prediction.lean` 的日志见 `runs/predict/draft/compile_prediction.log`；
axioms 输出见 `runs/predict/draft/axioms.log`（做法：临时在文件末尾附加 `#print axioms`/`#check` 后编译，
再恢复原文件——恢复后的文件即交付版本，已再次编译确认退出码 0）。

---

## 7. 交接备注（给主代理 / rank 包）

* 入口由主代理写：`import MathlibEnv.V6.Prediction` 与 `import MathlibEnv.V6.LocalTables` 即可
  （两文件都只 import `MathlibEnv.V6.Core`）。
* **本包新增了一个全局非计算实例** `instFintypeSubmodule`（`Fintype ↥S`，`S : Submodule (ZMod 2) M`，
  `M` 有 `Fintype`）：只在本包内用于 `Nat.card` 计数；若集成时与其他包的实例撞车/歧义，删掉它并
  把 `natCard_eq_card_ker_mul_card_range` 的 `[Fintype M]` 参数改为显式传入即可（数学不依赖它）。
* 本包不触碰 V4-D2 与 V6-D2 的边界：只复用 V4 的 `Wr/Wsub/d2_*`，未改任何 V4/V5 文件。
