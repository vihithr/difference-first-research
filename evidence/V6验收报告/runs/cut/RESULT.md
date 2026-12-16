# V6 · C1–C4（cut 包）结果报告

**工作根** `<build-workspace>`；Lean 工程 `lean`（Lean 4.36.0 + Mathlib v4.36.0）。
**冻结接口** `import MathlibEnv.V6.Core`（`Side/sgn/chi/cutPrice/cutMoment/IsCutWt` 与 `rfl` 钉）。
**独占文件**：`mathlib_env/MathlibEnv/V6/Cut.lean`、`mathlib_env/MathlibEnv/V6/CutInverse.lean`
（未改入口、未改他人文件、未 git、未装包、未跑 `lake build`）。

## 0. 编译与公理审计（结论：两份都通过；零 `sorry`、零自定义公理）

在 `lean` 下：

```powershell
$env:PATH = "<lean-bin>;$env:PATH"
lake env lean MathlibEnv/V6/Cut.lean          # exit 0
lake env lean MathlibEnv/V6/CutInverse.lean   # exit 0
```

* 两份文件都只 `import MathlibEnv.V6.Core`；无 `sorry/admit/axiom/native_decide/unsafe/implemented_by/extern`
  （含注释，脚本扫描 0 命中）。除 public 交付项外，辅助引理均 `private`。
* 全部 **33 条 public 定理**逐条 `#print axioms`（把 `#print axioms` 追加到同文件副本后单文件内省；
  产物 `draft/ax_cut.lean`、`draft/ax_cutinv.lean`、`draft/ax_cutinv2.lean`、`draft/ax_cutinv3.lean`、
  `draft/ax_cutinv4.lean`）：**一致为 `[propext, Classical.choice, Quot.sound]`，均在允许集内。**
* 验收器口径自测（复刻 `plan_v6/verify_lean_v6.py` 的 `strip_comments + extract_theorems`，不跑 `lake build`）：
  `MathlibEnv.V6.Cut` 提取 5 条 / 非 private 关键字 5 个；`MathlibEnv.V6.CutInverse` 提取 **28** 条 / 28 个；
  禁用词 0。可过其“名字与计数一致”检查。
* 只验证了 `lake env lean` 单文件；未跑 `lake build`（遵守派工纪律；真实集成构建由主代理串行执行）。
* 未新建 `CutDecision.lean` / `CutStable.lean`：C4 判定论与 C4+ 内容全部追加在 `CutInverse.lean` 内
  （入口/清单无需改动）。

## 1. C1（`Cut.lean`）：全部已证

五个非空点上的两个显式有理函数切割分布：

```lean
def firstFour : Finset (Fin 5) := (Finset.univ : Finset (Fin 5)).erase 4
noncomputable def fiveWtA : CutWt 5 := fun x => (1 - (chi firstFour x : ℚ)) / 32
noncomputable def fiveWtB : CutWt 5 := fun x =>
  (1 - (∑ T ∈ (Finset.univ : Finset (Fin 5)).powersetCard 4, (chi T x : ℚ)) / 5) / 32
def fivePriceA (S : Finset (Fin 5)) : ℚ :=
  if S.card = 1 then 0 else if S.card = 2 then 1/2 else if S.card = 3 then 3/4
  else if S.card = 4 then (if firstFour ⊆ S then 1 else 7/8) else 1
def fivePriceB (S : Finset (Fin 5)) : ℚ :=
  if S.card = 1 then 0 else if S.card = 2 then 1/2 else if S.card = 3 then 3/4
  else if S.card = 4 then 9/10 else 1
```

分布含义：`wA` = 前四点奇数个在正侧（即均匀挑前四点之一与其余三点分开）、第五点自由，对称提升后每方向 `1/16`；
`wB` = 等概率 1-vs-4 与 2-vs-3 并各自均匀选小侧，对称提升后 `wB = (1 − e₄/5)/32`，
`e₄ = ∑_{|T|=4} χ_T`（5 个 4-子集 = 5 个“去掉一点”，故 `e₄ ∈ {5,−3,−2}`，非负性由此而来）。

### 1.1 精确 31 组价格表（`five_cut_all_prices`，已证）

对全部 31 个非空 `S ⊆ Fin 5`：

| `|S|` | 个数 | `C_A(S)` | `C_B(S)` |
|---|---|---|---|
| 1 | 5 | `0` | `0` |
| 2 | 10 | `1/2` | `1/2` |
| 3 | 10 | `3/4` | `3/4` |
| 4 | 1（`S = {0,1,2,3}`） | `1` | `9/10` |
| 4 | 4（其余四元组） | `7/8` | `9/10` |
| 5 | 1 | `1` | `1` |

**要点（人话）**：A 与 B 在所有 `≤3` 阶与 5 阶价格上完全相同，只在四阶分开：
`1234 上 1 vs 9/10，其余四组 7/8 vs 9/10`；因此“看到四阶”是可辨识的门槛候选。

### 1.2 定理（完整类型见源文件）

* `cut_triple {n} (w : CutWt n) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    cutPrice w {i,j,k} = (cutPrice w {i,j} + cutPrice w {i,k} + cutPrice w {j,k}) / 2`
  ——**对任意权重 `w`（不要求 `IsCutWt`）**；逐点：三点内“被切开”⇒恰两条边被切。
* `five_cut_all_prices : (∀ S : Finset (Fin 5), S.Nonempty → cutPrice fiveWtA S = fivePriceA S) ∧
    (∀ S, S.Nonempty → cutPrice fiveWtB S = fivePriceB S)`
* `fiveWtA_ne_fiveWtB : fiveWtA ≠ fiveWtB`（由 `C_A({0,1,2,3}) = 1 ≠ 9/10 = C_B({0,1,2,3})`）
* `five_cut_collision : IsCutWt fiveWtA ∧ IsCutWt fiveWtB ∧ fiveWtA ≠ fiveWtB ∧
    (∀ S, S.Nonempty → S.card ≠ 4 → cutPrice fiveWtA S = cutPrice fiveWtB S) ∧
    (∃ S, S.card = 4 ∧ cutPrice fiveWtA S ≠ cutPrice fiveWtB S)`
* `pair_complete_le_four : ∃ w₁ w₂ : CutWt 5, IsCutWt w₁ ∧ IsCutWt w₂ ∧ w₁ ≠ w₂ ∧
    (∀ S, S.Nonempty → S.card ≤ 3 → cutPrice w₁ S = cutPrice w₂ S) ∧
    cutPrice w₁ univ = 1 ∧ cutPrice w₂ univ = 1 ∧
    (∃ S, S.card = 4 ∧ cutPrice w₁ S ≠ cutPrice w₂ S)`
  ——“四阶以下（含归一化 `C(univ)=1`）价格表相同但分布不同 ⇒ 低阶不可辨识”的精确形式；
  见证 `(w₁,w₂) = (fiveWtA, fiveWtB)`（**没有把结论塞进假设：两个 `IsCutWt` 与全表都是证出来的**）。

内部关键 private 引理（均已证）：`IsCutWt` 四条的展开/总质量 1/非负/对称/常值零；
Walsh 字符正交性 `∑_x χ_U(x)χ_T(x) = 2^n·[U=T]`（任意 `U,T`）；`∑_x χ_T(x) = 0`（`T ≠ ∅`）；
偶阶子集恒等式 `2^{|S|−1}·[S 上符号全同] = ∑_{T⊆S, |T| 偶} χ_T(x)`；
由此得 `2^{|S|−1}(1 − C_w(S)) = ∑_{T⊆S, |T| 偶} m_T`（`w` 为 `IsCutWt` 时）。

## 2. C2（`CutInverse.lean`）：全部已证

* `even_moment_recurrence {n} {w} (hw : IsCutWt w) {S} (hS : S.Nonempty) :
    (2:ℚ)^(S.card−1) · (1 − cutPrice w S) = ∑ T ∈ S.powerset.filter (fun T => Even T.card), cutMoment w T`
* `odd_moment_zero {n} {w} (hw) {T} (hT : Odd T.card) : cutMoment w T = 0`
* `moment_sum_zero {n} {w} (hw) (hn : 0 < n) :
    ∑ T ∈ univ.powerset.filter (fun T => Even T.card), cutMoment w T = 0`
* `walsh_inversion {n} {w} (hw) (x : Side n) :
    w x = (∑ T ∈ univ.powerset.filter (fun T => Even T.card), cutMoment w T · χ_T(x)) / (2:ℚ)^n`
* `cut_reconstruction {n} {w₁ w₂} (h₁ : IsCutWt w₁) (h₂ : IsCutWt w₂)
    (hm : ∀ T, Even T.card → cutMoment w₁ T = cutMoment w₂ T) : w₁ = w₂`
* `moments_of_prices {n} {w₁ w₂} (h₁) (h₂)
    (hprice : ∀ S, S.Nonempty → cutPrice w₁ S = cutPrice w₂ S) :
    ∀ T, Even T.card → cutMoment w₁ T = cutMoment w₂ T`
  ——“价格 ⇒ 矩”的强归纳（`Finset.strongInductionOn`；递推 `m_T = 2^{|T|−1}(1−C(T)) − ∑_{偶真子集} m_U`）。
* `cut_reconstruction_of_prices {n} {w₁ w₂} (h₁) (h₂)
    (hprice : ∀ S, S.Nonempty → cutPrice w₁ S = cutPrice w₂ S) : w₁ = w₂`
  ——**C2 合成命题：全部非空价格可恢复切割分布**。

`walsh_inversion` 另用一条完备性 `∑_T χ_T(y)χ_T(x) = 2^n·[y=x]`（由 `∏_i (1+χ_i(y)χ_i(x))` 展开，`T` 遍取全部子集），
再减去奇阶项；全部在 `ℚ` 上，未引实数、未引外部定理。

## 3. C3：**两侧都已证**（`k_n = 2⌊(n−1)/2⌋` 的最小性）

`probeK : ℕ → ℕ := fun n => 2 * ((n−1)/2)`（= `k_n`）；已证 `probeK n ≤ n−1`、`Even (probeK n)`、
`n ≥ 3 → 2 ≤ probeK n`、`Odd n → probeK n = n−1`、`Even n (n>0) → probeK n = n−2`。

显式不可分对（`n ≥ 3`，字符构造，非枚举）：

```lean
noncomputable def probeU (n) : Finset (Fin n) := univ.map (Fin (probeK n) ↪ Fin n, i ↦ i)    -- U = {0,…,k_n−1}
noncomputable def probeV (n) : Finset (Fin n) := univ.map (Fin (probeK n) ↪ Fin n, i ↦ i+1)  -- V = {1,…,k_n}
noncomputable def probeWtPos (n) : CutWt n := fun x => (1 + χ_U(x)) * (1 − χ_V(x)) / 2^n
noncomputable def probeWtNeg (n) : CutWt n := fun x => (1 − χ_U(x)) * (1 + χ_V(x)) / 2^n
```

已证 `IsCutWt (probeWtPos n)`、`IsCutWt (probeWtNeg n)`（`n ≥ 3`）；`U ≠ V`、`|U| = |V| = k_n` 偶数；
两分布支撑不交。

* **上界（`k_n` 够）**：
  * `moments_of_prices_bounded {n K} ... (hprice : ∀ S, S.Nonempty → S.card ≤ K → 价格相同) :
      ∀ T, Even T.card → T.card ≤ K → cutMoment w₁ T = cutMoment w₂ T`（截断强归纳）；
  * `probe_upper_odd {n} (hn : Odd n) ... : w₁ = w₂`（`K = k_n = n−1` 覆盖全部偶阶矩）；
  * `probe_upper_even {n} (hn : Even n) (hn0 : 0<n) ... : w₁ = w₂`（`K = n−2`；唯一缺的 `m_univ` 由 `moment_sum_zero` 反解）；
  * `probe_upper {n} (hn0 : 0<n) ... (hprice : ∀ S, S.Nonempty → S.card ≤ probeK n → 价格相同) : w₁ = w₂`
    ——**价格读到 `k_n` 阶（含归一化）即可恢复分布**。
* **下界（`< k_n` 不够）**：
  * `probe_lower_bound {n} (hn : 3 ≤ n) {k} (hk : k < probeK n) : ∃ w₁ w₂, IsCutWt w₁ ∧ IsCutWt w₂ ∧ w₁ ≠ w₂ ∧
      (∀ S, S.Nonempty → S.card ≤ k → cutPrice w₁ S = cutPrice w₂ S)`
    ——机制：`Δm_T = 2([T=U] − [T=V])`，偶阶递推给 `C⁺(S) − C⁻(S) = −2([U⊆S]−[V⊆S]) / 2^{|S|−1}`；
    `|S| < k_n ⇒ U,V ⊄ S ⇒ 差为 0`。
  * `probe_price_gap : cutPrice (probeWtPos n) (probeU n) − cutPrice (probeWtNeg n) (probeU n)
      = −(1 / 2^{k_n−2})`（`S=U` 处差绝对值 `2^{2−k_n}`）。

由上下两方向即得 `k_n` 最小（两个定理分别精确陈述；“合并成一句”的推论未单列，避免重复）。

## 4. C4：已证（含 NEW 判定论表述）；C4+ 只给下界

### 4.1 稳定性（首轮，已证）

* `probe_price_gap_sup {n} (hn : 3 ≤ n) :
    (∀ S : Finset (Fin n), S.Nonempty → |C⁺(S) − C⁻(S)| ≤ 1 / 2^{k_n−2}) ∧
    |C⁺(U) − C⁻(U)| = 1 / 2^{k_n−2}`
  ——**`sup_S |C⁺(S) − C⁻(S)| = 2^{2−k_n}`，在 `S = U` 取等**（含奇数 `n` 时可能变化的 `n−1` 阶，未只查偶阶点）。
* `probe_tv_eq_one {n} (hn : 3 ≤ n) : cutTV (probeWtPos n) (probeWtNeg n) = 1`
  其中 `cutTV w₁ w₂ := 1/2 · ∑_x |w₁ x − w₂ x|`；两支撑不交 ⇒ `TV = 1`。
  ——即“完全可辨识（`k_n` 阶）也可能极不稳定”：同一对分布在 `k_n` 阶以下完全分不开，却相差总变差 1。

### 4.2 NEW：判定论表述（本轮新增，全部已证，仍纯 `ℚ`）

`tvDist {n} (w v : CutWt n) : ℚ := 1/2 · ∑_x |w x − v x|`（与 `cutTV` 定义相同）。

* `tvDist_nonneg`、`tvDist_comm`（对称）、`tvDist_triangle`（三角不等式，任意三个 `CutWt`）、
  `tvDist_le_one`（非负 + 总质量 1 ⇒ `tvDist ≤ 1`）——**基础度量引理，C4+ 可复用**；
  `tvDist_probe_eq_one (hn : 3 ≤ n) : tvDist (probeWtPos n) (probeWtNeg n) = 1`。
* `c4_price_box_overlap {n} (hn : 3 ≤ n) : ∃ p : Finset (Fin n) → ℚ,
    (∀ S, |p S − C⁺(S)| ≤ (1/2^{k_n−2})/2) ∧ (∀ S, |p S − C⁻(S)| ≤ (1/2^{k_n−2})/2)`
  ——**存在价格向量同时落在两世界各自的 `δ/2` 容差盒内**（`δ = 2^{2−k_n}`；见证 `p S = (C⁺(S)+C⁻(S))/2`；
  空集单独处理，`cutPrice ∅ = 0`）。
* `c4_two_world_error_bound {n} {ρ w v} {e_w e_v} (hew : tvDist ρ w ≤ e_w) (hev : tvDist ρ v ≤ e_v) :
    tvDist w v ≤ e_w + e_v` ——只用三角不等式 + 对称性。
* `c4_estimator_tv_error {n} (hn : 3 ≤ n) {ρ : CutWt n} (_hρ0 : ∀ x, 0 ≤ ρ x) (_hρ1 : ∑ x, ρ x = 1)
    {e_w e_v : ℚ} (hew : tvDist ρ (probeWtPos n) ≤ e_w) (hev : tvDist ρ (probeWtNeg n) ≤ e_v) :
    e_w + e_v ≥ 1 ∧ max e_w e_v ≥ 1 / 2`
  ——**任一输出分布 `ρ` 都不能同时逼近两个世界**：误差和 ≥ 1（= 两世界间 TV），故 `max ≥ 1/2`。
  随机化恢复器的期望误差是其确定性输出误差的凸组合，逐点套用该不等式即得（陈述按任务只对单个 `ρ`）。
* `c4_plus_worst_ratio_lower {n} (hn : 3 ≤ n) :
    tvDist (probeWtPos n) (probeWtNeg n) / (1 / 2^{k_n−2}) = 2^{k_n−2}`
  ——该对的 `TV / 最大价格差 = 2^{k_n−2}`，故 `sup_{w≠v} tvDist(w,v)/‖C_w−C_v‖_∞ ≥ 2^{k_n−2}`。

**余下**：C4+ 的精确常数见 §4.3（已给显式通用上界 + 有限 LP 精确小 `n`）；
随机化恢复器的“输出分布凸组合”归约仍未对象化（只按任务对单个 `ρ` 陈述）。

### 4.3 NEW：C4+ 逆稳定性上界（本轮），附有限 LP 的精确小 `n`

**精确反演链（Lean 全部已证，`CutInverse.lean` 末尾）**：
* `price_gap_moment_recurrence`：对任意 `IsCutWt w v`、非空 `S`，
  `2^{|S|-1}(C_v(S)-C_w(S)) = Σ_{T⊆S, |T| 偶} (m_w(T)-m_v(T))`
  （归一化 `α=1` 情形；任意未归一化 `CutWt` 只需在两边加 `2^{|S|-1}(Σw-Σv)`，未单独形式化）。
* `tvDist_le_half_moment_l1`：`tvDist w v ≤ (1/2)Σ_{T 偶}|Δm_T|`
  （由 Walsh 反演差 `Δμ(x)=2^{-n}Σ_{T 偶}Δm_Tχ_T(x)`、`|χ_T|=1` 与 `Σ_x 1=2^n`）。
* `moment_gap_bound`：若 `∀∅≠S, |ΔC(S)| ≤ δ` 且 `δ≥0`，则对偶 `T`，
  `|Δm_T| ≤ 2^{|T|²+|T|}·δ`（对 `|T|` 强归纳；`T≠∅` 时用递推拆出 `Δm_T`，余项按子集数 `≤2^{|T|}` 计）。
* `tvDist_le_price_sup_bound`：⇒ **`tvDist w v ≤ B_n·δ`，`B_n = 2^{n²+2n−1}`**（`n≥1`）。
  即 `sup_{w≠v} TV/‖ΔC‖_∞ ≤ 2^{n²+2n−1}`；数值：`B_3=2^14`、`B_4=2^23`、`B_5=2^34`。
  **这是可证但很粗的通用上界**（差距见下）；更紧的可证形式（纸面，未形式化）是
  `c_0=0, c_k = 2^{k-1} + Σ_{j<k, j 偶} C(k,j)c_j`（`c_2=2, c_4=20, c_6=362`），
  可给 `tvDist ≤ (1/2)Σ_{j 偶≤n}C(n,j)c_j·δ`（`n=3,4,5` 时上界 `3,16,60`）。

**有限 LP 的精确小 `n`（`plan_v6/runs/cut/sub_c4plus/c4plus_exact.py`，精确有理数 Bland simplex）**：
把问题归约为 `max_f Σ_reps|f| s.t. |E_S f|≤1 (2≤|S|≤n−1), Σ_reps f=0`（`f` 为偶函数、常值处 0；
`Δμ=2^{-n}f`、`ΔC(S)=-2^{-n}E_S f`），用 `||f||_1=max_{ε∈{±1}^m} ε·f` 与 `S_n×{±1}` 轨道约化
（`n=5` 时 272 个轨道，非 16384 个 ε），每个轨道用精确有理 simplex 求值。结果（`c4plus_exact.json` 含
精确分数、最优 `f`、以及**可实现的 w,v**——用 `base ± t·Δw/2` 构造并检验 IsCutWt 五条）：

| `n` | `k_n` | 精确 `sup TV/‖ΔC‖∞` | 下界 `2^{k_n−2}` | 是否相等 |
|---|---|---|---|---|
| 3 | 2 | **1** | 1 | 相等 |
| 4 | 2 | **4** | 1 | **不相等**（大 4 倍） |
| 5 | 4 | **10** | 4 | **不相等**（大 2.5 倍） |

（每行为有限 LP 精确最优；并已给出达到该比值的实际 `w,v ∈ CutWt n`（非负、对称、总质量 1、常值 0），
例如 `n=4` 时 `TV=1/4, δ=1/16`，比值 `4`；故是精确值而非仅上界。）

**判定（回答“2^{k_n−2} 是否精确常数”）**：
* **不是**。`n=3` 时 `2^{k_n−2}=1` 恰为精确值（“小 n=3 已确定”）；
  `n=4` 时精确值为 `4 > 1 = 2^{k_n−2}`，`n=5` 时精确值为 `10 > 4`。
* 因此 `2^{k_n−2}` 只是**下界**（由 C4 的显式不可分对给出）；一般 `n` 的精确常数仍未知。
  已有可复核区间：`2^{k_n−2} ≤ C_n`（下界，已证/已构造），`C_n ≤ 2^{n²+2n−1}`（Lean 已证的粗上界）；
  `n=3,4,5` 的精确值 `1,4,10` 把区间收紧到点。
* 差距来源：Lean 通用上界用的是“子集个数 × 单矩界”的粗估计；精确值由有限 LP 给出。
  若后续要把通用上界改进到接近精确值，需要把 `moment_gap_bound` 的常数换成递推的 `c_k`（纸面公式已给出）。

## 5. 数值复跑（`python -B plan_v6\check_v6_seeds.py`，exit 0）

```
C1 | 31 subsets; prices on 1234: 1 vs 9/10; on other quadruples: 7/8 vs 9/10
C2-C4 | n=3 k=2 TV=1; sup price gap=1; complete inversion
C2-C4 | n=4 k=2 TV=1; sup price gap=1; complete inversion
C2-C4 | n=5 k=4 TV=1; sup price gap=1/4; complete inversion
C2-C4 | n=6 k=4 TV=1; sup price gap=1/4; complete inversion
C2-C4 | n=7 k=6 TV=1; sup price gap=1/16; complete inversion
C2-C4 | n=8 k=6 TV=1; sup price gap=1/16; complete inversion
C2-C4 | n=9 k=8 TV=1; sup price gap=1/64; complete inversion
（其余 D 线输出略；末行 V6 SEED CHECKS PASSED）
```

与 Lean 对照：`n=3..9` 的 `k_n`、`TV=1`、最大价格间隙 `2^{2−k_n}`（`n=5:1/4`、`n=7:1/16`、`n=9:1/64`）
与 `probe_price_gap`/`probe_price_gap_sup`/`probe_tv_eq_one` 一致；seed 的“complete inversion”对应
`cut_reconstruction_of_prices`（有限范围）。

## 6. 重放命令

```powershell
Set-Location <build-workspace>
$env:PATH = "<lean-bin>;$env:PATH"
Set-Location lean
lake env lean MathlibEnv/V6/Cut.lean
lake env lean MathlibEnv/V6/CutInverse.lean
Set-Location <build-workspace>
python -B plan_v6\check_v6_seeds.py
# C4+ 有限 LP 精确小 n（精确有理 simplex，含可实现对证书）：
python -B plan_v6\runs\cut\sub_c4plus\c4plus_exact.py
```

`#check` / `#print axioms` 单文件内省（无需 `lake build`）：把
`#check @MathlibEnv.V6.<name>` 或 `#print axioms MathlibEnv.V6.<name>` 追加到对应 `.lean` 副本后 `lake env lean`。
public 名字清单见 §7；审计产物在 `draft/ax_cut.lean`、`draft/ax_cutinv.lean`、`draft/ax_cutinv2.lean`、
`draft/ax_cutinv3.lean`（NEW 判定论块）。

## 7. public 定理/定义清单

`Cut.lean` —— 5 定理：`cut_triple`, `five_cut_all_prices`, `fiveWtA_ne_fiveWtB`, `five_cut_collision`,
`pair_complete_le_four`；5 定义：`firstFour`, `fiveWtA`, `fiveWtB`, `fivePriceA`, `fivePriceB`。

`CutInverse.lean` —— **28 定理**：`even_moment_recurrence`, `odd_moment_zero`, `moment_sum_zero`,
`walsh_inversion`, `cut_reconstruction`, `moments_of_prices`, `cut_reconstruction_of_prices`,
`moments_of_prices_bounded`, `probe_lower_bound`, `probe_upper_odd`, `probe_upper_even`, `probe_upper`,
`probe_price_gap`, `probe_price_gap_sup`, `probe_tv_eq_one`；
**判定论块**：`tvDist_nonneg`, `tvDist_comm`, `tvDist_triangle`, `tvDist_le_one`, `tvDist_probe_eq_one`,
`c4_price_box_overlap`, `c4_two_world_error_bound`, `c4_estimator_tv_error`, `c4_plus_worst_ratio_lower`；
**C4+ 块（NEW）**：`price_gap_moment_recurrence`, `tvDist_le_half_moment_l1`, `moment_gap_bound`,
`tvDist_le_price_sup_bound`；
8 定义：`cutTV`, `tvDist`, `probeK`, `probeU`, `probeV`, `probeWtPos`, `probeWtNeg`
（+ `probeK` 系列 private 引理）。

## 8. 草稿/断点（均在 `plan_v6/runs/cut/draft/`，不在验收扫描范围）

`helpers.lean` + `tail1.lean` + `tail2.lean` 拼装成 `Cut.lean`；
`helpers.lean` + `cutinv_tail.lean` + `cutinv2.lean` + `cutinv3.lean` + `cutinv4.lean` + `cutinv5.lean`
+ `cutinv6.lean`（判定论块）+ **`cutinv7.lean`（NEW C4+ 块）** 拼装成 `CutInverse.lean`
（顺序拼接、删各组末尾的 `end MathlibEnv.V6`）。
`cutdraft*.lean`/`cutinvdraft*.lean` 为拼装后副本（当前最终副本 `cutinvdraft7.lean`）；
`ax_*.lean`、`ck_*.lean`、`check_*.txt` 为审计/内省。
**C4+ 有限 LP 脚本**在 `plan_v6/runs/cut/sub_c4plus/`：`c4plus_exact.py`（精确轨道约化 LP + 可实现对证书，
主结果，输出 `c4plus_exact.json`）、`c4plus_eps.py`（float ε 枚举交叉验证，输出 `c4plus_eps_results.json`）、
`c4plus_lp.py`（首版草稿，保留为断点）。
若继续推进 C4+ 精确常数，从 `draft/cutinv7.lean` 与 `sub_c4plus/c4plus_exact.py` 续写。
