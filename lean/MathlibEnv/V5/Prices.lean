import MathlibEnv.V5.Core

/-
# MathlibEnv.V5.Prices

V5 题书 14 号 §G1、§G2 的**抽象价格模块**（纯数学，不涉及 Latin / Protocol）。

## 内容

* §G1「线代转换可以导出伪度量，不能直接导出唯一几何」：把「归一化张量谱评价」
  `φ` 写成**假设**的抽象结构 `TensorPrice`：张量类型 `T`、单位张量 `1`、张量积、直和，
  限制预序 `restricts s t`（读作 `s ≼ t`，各位置分别做线性映射可把 `t` 化为 `s`），
  加上四条公理：对限制单调、对张量积乘性、对直和可加、`φ 1 = 1`；再加「二值索引线」
  的三条局部映射假设（非零线可限制成 `1`；交换线的两端互化；`i-j-k` 串接收缩成 `i-k` 线）。
  由此导出 `wire_pseudometric`、`wire_triangle`。
* 线宽扩展 `WidthPrice`（宽相乘对应张量积、截短可行）：导出 `wire_log_rate`
  （`q = 2^k` 时价格为 `d * log₂ q`）与 `wire_log_rate_sandwich`（一般实数宽度的夹逼）。
* §G2：两种计价的实数恒等式 `equilateral_shared_price`、`tripod_shared_price`、
  `shared_price_ratio`、`equilateral_prices`、`fix_D_eq_one`（及两条分项），
  以及低门槛检验 `cut_mixture_cap` 与其推论 `cut_mixture_no_three_three_quarters`。

## 边界（重要）

1. 本文件**不**声称谱点的存在性、唯一性、欧氏性。`φ` 与线的局部映射全部是假设；
   所有定理的陈述形式都是「对任意满足这些假设的结构，结论成立」。
2. 本文件**不**声称外部文献的结论（欧氏价格定理、矩阵乘法的 rank 界等）；G2 只给
   两种计价方式下的**实数恒等式**与本文件内部的切割混合引理。
3. 结论清单末尾的 docstring 列出了 PARTIAL 项（未形式化的部分）。

不使用占位证明或额外的公理声明；证明只用 Mathlib 的相容公理系统。
-/

open Finset
open scoped BigOperators

namespace MathlibEnv.V5

/- ## 1. 抽象张量定价（G1 的假设侧）

`TensorPrice T ι` 只保留 G1 公理需要的操作。`φ` 是假设的归一化张量谱评价：
沿限制单调、张量积乘性、直和可加、`φ 1 = 1`。

`restricts s t` 读作 `s ≼ t`：各位置分别做线性映射可以把 `t` 化为 `s`。
`wire i j` 是位置 `i`、`j` 之间的二值索引线。

* `wire_trivial`：非零线能限制成标量 `1`（题书 G1 第一条）；
* `wire_comm`：交换线的两端（坐标换位）是允许的局部映射，两个方向都有；
* `wire_contract`：沿 `i-j-k` 串接两条二值线并在 `j` 对两个指标做相等收缩，得到 `i-k` 线，
  即 `W_ik ≼ W_ij ⊗ W_jk`（三个位置互不相同时才谈得上）。

本结构只是公理系统，不保证有实例。 -/
structure TensorPrice (T ι : Type) where
  /-- 单位张量（标量 `1`）。 -/
  one : T
  /-- 张量积。 -/
  tmul : T → T → T
  /-- 直和。 -/
  dsum : T → T → T
  /-- 限制预序：`restricts s t` 读作 `s ≼ t`。 -/
  restricts : T → T → Prop
  /-- 位置 `i`、`j` 之间的二值索引线。 -/
  wire : ι → ι → T
  /-- 假设的归一化张量谱评价。 -/
  φ : T → ℝ
  /-- 公理（iv）：`φ 1 = 1`。 -/
  φ_one : φ one = 1
  /-- 公理（i）：对限制单调。 -/
  mono : ∀ {s t : T}, restricts s t → φ s ≤ φ t
  /-- 公理（ii）：对张量积乘性。 -/
  φ_tmul : ∀ s t : T, φ (tmul s t) = φ s * φ t
  /-- 公理（iii）：对直和可加。 -/
  φ_dsum : ∀ s t : T, φ (dsum s t) = φ s + φ t
  /-- 非零线可限制成标量 `1`。 -/
  wire_trivial : ∀ {i j : ι}, i ≠ j → restricts one (wire i j)
  /-- 交换线的两端是允许的局部映射（两个方向）。 -/
  wire_comm : ∀ i j : ι, restricts (wire i j) (wire j i) ∧ restricts (wire j i) (wire i j)
  /-- 串接收缩：`W_ik ≼ W_ij ⊗ W_jk`（三个位置互不相同）。 -/
  wire_contract : ∀ {i j k : ι}, i ≠ j → j ≠ k → i ≠ k →
    restricts (wire i k) (tmul (wire i j) (wire j k))

namespace TensorPrice

variable {T ι : Type}

/-- 线的对数价格 `P(W_ij) = log₂ φ(W_ij)`（只在 `i ≠ j` 的非零线上使用）。 -/
noncomputable def wirePrice (M : TensorPrice T ι) (i j : ι) : ℝ :=
  Real.logb 2 (M.φ (M.wire i j))

/-- 两位置间的伪距离：`d i j = P(W_ij)`，同点取 `0`。 -/
noncomputable def d (M : TensorPrice T ι) (i j : ι) : ℝ := by
  classical
  exact if i = j then 0 else M.wirePrice i j

/-- 非零线可限制成 `1`，故 `φ(W_ij) ≥ φ(1) = 1`（题书 G1：「非零线能限制成标量 1」）。 -/
theorem phi_wire_ge_one (M : TensorPrice T ι) {i j : ι} (hij : i ≠ j) :
    1 ≤ M.φ (M.wire i j) := by
  have h := M.mono (M.wire_trivial hij)
  rwa [M.φ_one] at h

/-- 非零线的 `φ` 值为正，因此对数有意义。 -/
theorem phi_wire_pos (M : TensorPrice T ι) {i j : ι} (hij : i ≠ j) :
    0 < M.φ (M.wire i j) :=
  lt_of_lt_of_le zero_lt_one (M.phi_wire_ge_one hij)

/-- `d i j = log₂ φ(W_ij)`（非对角情形）。 -/
theorem d_eq_wirePrice (M : TensorPrice T ι) {i j : ι} (hij : i ≠ j) :
    M.d i j = Real.logb 2 (M.φ (M.wire i j)) := by
  simp [TensorPrice.d, TensorPrice.wirePrice, hij]

/-- **伪度量非负性**：`0 ≤ d i j`。 -/
theorem d_nonneg (M : TensorPrice T ι) (i j : ι) : 0 ≤ M.d i j := by
  by_cases h : i = j
  · simp [TensorPrice.d, h]
  · rw [M.d_eq_wirePrice h]
    exact Real.logb_nonneg (by norm_num) (M.phi_wire_ge_one h)

/-- **对称性**：交换线的两端不改变价格，故 `d i j = d j i`。 -/
theorem d_comm (M : TensorPrice T ι) (i j : ι) : M.d i j = M.d j i := by
  by_cases h : i = j
  · subst h
    rfl
  · have hji : j ≠ i := fun h' => h h'.symm
    rw [M.d_eq_wirePrice h, M.d_eq_wirePrice hji]
    congr 1
    exact le_antisymm (M.mono (M.wire_comm i j).1) (M.mono (M.wire_comm i j).2)

/-- **同点取零**：`d i i = 0`。 -/
theorem d_self (M : TensorPrice T ι) (i : ι) : M.d i i = 0 := by
  simp [TensorPrice.d]

/-- **G1 伪度量**：对任意满足公理的 `φ`，`d` 非负、对称、对角线为零。

（题书 G1 提醒：不同点的价格可能为零，须先取零距商才可称度量；本定理只断言伪度量。） -/
theorem wire_pseudometric (M : TensorPrice T ι) :
    (∀ i j, 0 ≤ M.d i j) ∧ (∀ i j, M.d i j = M.d j i) ∧ (∀ i, M.d i i = 0) :=
  ⟨M.d_nonneg, M.d_comm, M.d_self⟩

/-- **G1 三角不等式**：沿 `i-j-k` 串接两条二值线并在 `j` 处收缩得到 `i-k` 线，
用单调性 `φ(W_ik) ≤ φ(W_ij) φ(W_jk)` 与乘性、对数乘性得 `d i k ≤ d i j + d j k`。 -/
theorem wire_triangle (M : TensorPrice T ι) (i j k : ι) :
    M.d i k ≤ M.d i j + M.d j k := by
  by_cases hik : i = k
  · subst hik
    rw [M.d_self]
    exact add_nonneg (M.d_nonneg i j) (M.d_nonneg j i)
  by_cases hij : i = j
  · subst hij
    rw [M.d_self, zero_add]
  by_cases hjk : j = k
  · subst hjk
    rw [M.d_self, add_zero]
  · have hle : M.φ (M.wire i k) ≤ M.φ (M.wire i j) * M.φ (M.wire j k) := by
      have h := M.mono (M.wire_contract hij hjk hik)
      rwa [M.φ_tmul] at h
    have hstep : Real.logb 2 (M.φ (M.wire i k))
        ≤ Real.logb 2 (M.φ (M.wire i j) * M.φ (M.wire j k)) :=
      Real.logb_le_logb_of_le (by norm_num) (M.phi_wire_pos hik) hle
    have hmul : Real.logb 2 (M.φ (M.wire i j) * M.φ (M.wire j k))
        = Real.logb 2 (M.φ (M.wire i j)) + Real.logb 2 (M.φ (M.wire j k)) :=
      Real.logb_mul (ne_of_gt (M.phi_wire_pos hij)) (ne_of_gt (M.phi_wire_pos hjk))
    rw [hmul] at hstep
    rw [M.d_eq_wirePrice hik, M.d_eq_wirePrice hij, M.d_eq_wirePrice hjk]
    exact hstep

/-- 直和可加的一个直接推论：两份单位资源（各为 `1`）的直和 `φ` 值为 `2`。 -/
theorem dsum_one_one (M : TensorPrice T ι) : M.φ (M.dsum M.one M.one) = 2 := by
  rw [M.φ_dsum, M.φ_one]
  norm_num

end TensorPrice

/- ## 2. 线宽与对数速率（G1 第三条）

`WidthPrice` 在 `TensorPrice` 上加「宽 `q ≥ 1` 的索引线」`wireQ i j q`：

* `wireQ_one`：宽 `1` 是平凡资源（等于单位张量）；
* `wireQ_two`：宽 `2` 就是二值线 `W_ij`；
* `wireQ_mono`：截短可行——宽 `s ≤ t` 的线可限制成宽 `t` 的线；
* `wireQ_mul`：线宽相乘对应张量积（两个方向）。

由此：`q = 2^k` 时价格精确等于 `k · d`（即 `d · log₂ q`），一般实数宽 `q` 给出
`2^⌊log₂ q^t⌋ ≤ q^t < 2^{⌊log₂ q^t⌋+1}` 型夹逼。 -/
structure WidthPrice (T ι : Type) extends TensorPrice T ι where
  /-- 宽 `q` 的索引线（`q ≥ 1`）。 -/
  wireQ : ι → ι → ℝ → T
  /-- 宽 `1` 的线等于单位张量。 -/
  wireQ_one : ∀ i j : ι, wireQ i j 1 = one
  /-- 宽 `2` 的线就是二值线。 -/
  wireQ_two : ∀ i j : ι, wireQ i j 2 = wire i j
  /-- 截短可行：宽 `s ≤ t` 的线可限制成宽 `t` 的线。 -/
  wireQ_mono : ∀ (i j : ι) (s t : ℝ), 0 < s → s ≤ t → restricts (wireQ i j s) (wireQ i j t)
  /-- 线宽相乘对应张量积（两个方向）。 -/
  wireQ_mul : ∀ (i j : ι) (s t : ℝ), 0 < s → 0 < t →
    restricts (wireQ i j (s * t)) (tmul (wireQ i j s) (wireQ i j t)) ∧
      restricts (tmul (wireQ i j s) (wireQ i j t)) (wireQ i j (s * t))

namespace WidthPrice

variable {T ι : Type}

/-- 宽 `q` 的线的对数价格 `log₂ φ(L_q)`。 -/
noncomputable def qPrice (W : WidthPrice T ι) (i j : ι) (q : ℝ) : ℝ :=
  Real.logb 2 (W.φ (W.wireQ i j q))

/-- 宽 `q ≥ 1` 的线可限制成宽 `1` 的线，故 `φ(L_q) ≥ 1`。 -/
theorem phi_wireQ_ge_one (W : WidthPrice T ι) {i j : ι} {q : ℝ} (hq : 1 ≤ q) :
    1 ≤ W.φ (W.wireQ i j q) := by
  have h := W.mono (W.wireQ_mono i j 1 q zero_lt_one hq)
  rwa [W.wireQ_one, W.φ_one] at h

/-- 宽 `q ≥ 1` 的线的 `φ` 值为正。 -/
theorem phi_wireQ_pos (W : WidthPrice T ι) {i j : ι} {q : ℝ} (hq : 1 ≤ q) :
    0 < W.φ (W.wireQ i j q) :=
  lt_of_lt_of_le zero_lt_one (W.phi_wireQ_ge_one hq)

/-- 宽相乘对应 `φ` 值相乘（由两个方向的限制加单调性夹出相等）。 -/
theorem phi_wireQ_mul (W : WidthPrice T ι) {i j : ι} {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    W.φ (W.wireQ i j (s * t)) = W.φ (W.wireQ i j s) * W.φ (W.wireQ i j t) := by
  have h1 : W.φ (W.wireQ i j (s * t)) ≤ W.φ (W.wireQ i j s) * W.φ (W.wireQ i j t) := by
    have h := W.mono (W.wireQ_mul i j s t hs ht).1
    rwa [W.φ_tmul] at h
  have h2 : W.φ (W.wireQ i j s) * W.φ (W.wireQ i j t) ≤ W.φ (W.wireQ i j (s * t)) := by
    have h := W.mono (W.wireQ_mul i j s t hs ht).2
    rwa [W.φ_tmul] at h
  exact le_antisymm h1 h2

/-- `φ(L_{2^k}) = φ(W)^{k}`。 -/
theorem phi_wireQ_pow_two (W : WidthPrice T ι) (i j : ι) (k : ℕ) :
    W.φ (W.wireQ i j ((2 : ℝ) ^ k)) = (W.φ (W.wire i j)) ^ k := by
  induction k with
  | zero =>
      simp only [pow_zero, W.wireQ_one, W.φ_one]
  | succ k ih =>
      have h2 : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := by rw [pow_succ]
      rw [h2, W.phi_wireQ_mul (i := i) (j := j) (s := (2 : ℝ) ^ k) (t := 2)
        (by positivity) (by norm_num), ih, W.wireQ_two]
      rw [pow_succ]

/-- 宽 `2^k` 时的价格：`log₂ φ(L_{2^k}) = k · d i j`。 -/
theorem qPrice_two_pow (W : WidthPrice T ι) {i j : ι} (hij : i ≠ j) (k : ℕ) :
    W.qPrice i j ((2 : ℝ) ^ k) = (k : ℝ) * W.toTensorPrice.d i j := by
  have hd : W.toTensorPrice.d i j = Real.logb 2 (W.φ (W.wire i j)) :=
    TensorPrice.d_eq_wirePrice W.toTensorPrice hij
  have hq : W.qPrice i j ((2 : ℝ) ^ k) = Real.logb 2 ((W.φ (W.wire i j)) ^ k) := by
    unfold WidthPrice.qPrice
    rw [W.phi_wireQ_pow_two]
  rw [hq, hd, Real.logb_pow]

/-- 价格关于宽度单调（宽 `s ≤ t`，`s ≥ 1`）。 -/
theorem qPrice_mono (W : WidthPrice T ι) {i j : ι} {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) :
    W.qPrice i j s ≤ W.qPrice i j t := by
  unfold WidthPrice.qPrice
  exact Real.logb_le_logb_of_le (by norm_num) (W.phi_wireQ_pos hs)
    (W.mono (W.wireQ_mono i j s t (lt_of_lt_of_le zero_lt_one hs) hst))

/-- **G1 对数速率（精确情形）**：宽 `q = 2^k` 的线的价格为 `d(i,j) · log₂ q`。 -/
theorem wire_log_rate (W : WidthPrice T ι) {i j : ι} (hij : i ≠ j) (k : ℕ) :
    W.qPrice i j ((2 : ℝ) ^ k) = W.toTensorPrice.d i j * Real.logb 2 ((2 : ℝ) ^ k) := by
  rw [W.qPrice_two_pow hij k]
  have hlog : Real.logb 2 ((2 : ℝ) ^ k) = (k : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hlog]
  ring

/-- **G1 对数速率（一般宽度的夹逼）**：设 `n = ⌊q^t⌋`、`s = Nat.log 2 n`，则
`2^s ≤ n ≤ q^t < 2^{s+1}`，于是
`s · d(i,j) ≤ P(L_{q^t}) ≤ (s+1) · d(i,j)`。这就是题书用
`2^⌊t log₂ q⌋ ≤ q^t < 2^{⌊t log₂ q⌋+1}` 做的夹逼（`s = ⌊t log₂ q⌋`）。`t ≥ 1` 是实质情形，
陈述对 `t = 0` 也成立（两端均为平凡线）。 -/
theorem wire_log_rate_sandwich (W : WidthPrice T ι) {i j : ι} (hij : i ≠ j) {q : ℝ}
    (hq : 1 ≤ q) (t : ℕ) :
    ((Nat.log 2 ⌊q ^ t⌋₊ : ℕ) : ℝ) * W.toTensorPrice.d i j ≤ W.qPrice i j (q ^ t) ∧
      W.qPrice i j (q ^ t) ≤
        (((Nat.log 2 ⌊q ^ t⌋₊ : ℕ) : ℝ) + 1) * W.toTensorPrice.d i j := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hqt1 : 1 ≤ q ^ t := one_le_pow₀ hq
  set n : ℕ := ⌊q ^ t⌋₊ with hn
  have hn1 : 1 ≤ n := by
    rw [hn]
    exact Nat.le_floor hqt1
  have hn0 : n ≠ 0 := by omega
  have hlowN : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
  have hhighN : n < 2 ^ (Nat.log 2 n).succ := Nat.lt_pow_succ_log_self (by norm_num) n
  have hfloor : (n : ℝ) ≤ q ^ t := by
    rw [hn]
    exact Nat.floor_le (pow_nonneg (le_of_lt hq0) t)
  have hlow : (2 : ℝ) ^ Nat.log 2 n ≤ q ^ t := by
    have h1 : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
      exact_mod_cast hlowN
    linarith
  have hhigh : q ^ t < (2 : ℝ) ^ (Nat.log 2 n).succ := by
    have h0 : q ^ t < (n : ℝ) + 1 := by
      have h := Nat.lt_floor_add_one (q ^ t)
      rwa [← hn] at h
    have h1 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (Nat.log 2 n).succ := by
      have h := Nat.succ_le_of_lt hhighN
      exact_mod_cast h
    linarith
  constructor
  · have h1 : W.qPrice i j ((2 : ℝ) ^ Nat.log 2 n) ≤ W.qPrice i j (q ^ t) :=
      W.qPrice_mono (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hlow
    rwa [W.qPrice_two_pow hij (Nat.log 2 n)] at h1
  · have h1 : W.qPrice i j (q ^ t) ≤ W.qPrice i j ((2 : ℝ) ^ (Nat.log 2 n).succ) :=
      W.qPrice_mono hqt1 (le_of_lt hhigh)
    rw [W.qPrice_two_pow hij (Nat.log 2 n).succ] at h1
    have hcast : (((Nat.log 2 n).succ : ℕ) : ℝ) = ((Nat.log 2 n : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    rw [hcast] at h1
    exact h1

end WidthPrice

/- ## 3. G2：两种计价的实数恒等式

题书 G2：把每条边**都校准为 2** 时，欧氏等边三角形的共享价为半周长 `3`；
等臂接触三脚架的共享价为 `1+1+1-(1+1+1)⁻¹ = 8/3`。两者（边价总和）/（共享价）
分别是 `2` 与 `9/4`。这是**两种计价**，不是同一尺度的归一化。若固定共享价 `D = 1`，
则两种配置的三边分别是 `2/3` 与 `3/4`。

以下只是实数恒等式，不涉及谱点的存在性或任何外部定理。 -/

/-- 等边三角形：三边都校准为 `2` 时，共享价（半周长）为 `3`。 -/
theorem equilateral_shared_price (d12 d23 d31 : ℝ) (h1 : d12 = 2) (h2 : d23 = 2)
    (h3 : d31 = 2) : (d12 + d23 + d31) / 2 = 3 := by
  subst h1
  subst h2
  subst h3
  norm_num

/-- 等臂接触三脚架：半边长为 `1` 时共享价 `1+1+1-(1+1+1)⁻¹ = 8/3`。 -/
theorem tripod_shared_price : (1 + 1 + 1 : ℝ) - (1 + 1 + 1 : ℝ)⁻¹ = 8 / 3 := by
  norm_num

/-- 两种计价下（边价总和）/（共享价）分别是 `2`（等边三角形）与 `9/4`（等臂三脚架）。 -/
theorem shared_price_ratio :
    (2 + 2 + 2 : ℝ) / 3 = 2 ∧
      (2 + 2 + 2 : ℝ) / ((1 + 1 + 1 : ℝ) - (1 + 1 + 1 : ℝ)⁻¹) = 9 / 4 := by
  constructor <;> norm_num

/-- G2 两种计价的恒等式汇总：等边三角形共享价 `3`、三脚架共享价 `8/3`，
比值 `2` 与 `9/4`。 -/
theorem equilateral_prices :
    (2 + 2 + 2 : ℝ) / 2 = 3 ∧
      ((1 + 1 + 1 : ℝ) - (1 + 1 + 1 : ℝ)⁻¹ = 8 / 3) ∧
      ((2 + 2 + 2 : ℝ) / 3 = 2) ∧
      ((2 + 2 + 2 : ℝ) / ((1 + 1 + 1 : ℝ) - (1 + 1 + 1 : ℝ)⁻¹) = 9 / 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- **`fix_D_eq_one`**：共享价归一为 `D = 1` 后，两种配置的每条边分别是 `2/3` 与 `3/4`。
其中 `a`（等边）：`3 · a = 2 · D`；`b`（三脚架）：`3 · b = (9/4) · D`。 -/
theorem fix_D_eq_one (D a b : ℝ) (hD : D = 1) (ha : 3 * a = 2 * D)
    (hb : 3 * b = 9 / 4 * D) : a = 2 / 3 ∧ b = 3 / 4 := by
  subst hD
  constructor <;> linarith

/-- `fix_D_eq_one` 的等边三角形分项。 -/
theorem fix_D_eq_one_equilateral (D a : ℝ) (hD : D = 1) (ha : 3 * a = 2 * D) : a = 2 / 3 := by
  subst hD
  linarith

/-- `fix_D_eq_one` 的等臂三脚架分项。 -/
theorem fix_D_eq_one_tripod (D b : ℝ) (hD : D = 1) (hb : 3 * b = 9 / 4 * D) : b = 3 / 4 := by
  subst hD
  linarith

/- ## 4. 切割混合上界（G2 的低门槛检验）

三点的任一**二分切割**至多切过两条边。于是任一总权重 `1` 的非负切割混合，
三条边的评价之和 `≤ 2`。推论：无法实现三条 `3/4`（因为 `3 · 3/4 = 9/4 > 2`）。
这排除的是**归一化切割混合**，不排除任意缩放的等边距离嵌入（题书 G2 末段）。 -/

/-- 切割 `S` 是否切过边 `p q`：恰有一个端点在 `S` 内时记 `1`，否则记 `0`。 -/
def cutCrosses (S : Finset (Fin 3)) (p q : Fin 3) : ℕ :=
  if p ∈ S then (if q ∈ S then 0 else 1) else (if q ∈ S then 1 else 0)

/-- 三点的任一二分切割至多切过两条边（`2^3` 种切割直接枚举）。 -/
theorem cut_crosses_sum_le_two (S : Finset (Fin 3)) :
    cutCrosses S 0 1 + cutCrosses S 1 2 + cutCrosses S 0 2 ≤ 2 := by
  by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
    by_cases h2 : (2 : Fin 3) ∈ S <;> simp [cutCrosses, h0, h1, h2]

/-- **`cut_mixture_cap`**：任一总权重 `1` 的非负切割混合下，三条边评价之和 `≤ 2`。

每条边的混合评价是 `∑_S w_S · [S 切过该边]`；逐切割上界 `≤ 2` 乘权重求和即得。 -/
theorem cut_mixture_cap (w : Finset (Fin 3) → ℝ) (hw : ∀ S, 0 ≤ w S)
    (hsum : (∑ S : Finset (Fin 3), w S) = 1) :
    (∑ S : Finset (Fin 3), w S * (cutCrosses S 0 1 : ℝ)) +
        (∑ S : Finset (Fin 3), w S * (cutCrosses S 1 2 : ℝ)) +
        (∑ S : Finset (Fin 3), w S * (cutCrosses S 0 2 : ℝ)) ≤ 2 := by
  have hpt : ∀ S : Finset (Fin 3),
      w S * ((cutCrosses S 0 1 : ℝ) + (cutCrosses S 1 2 : ℝ) + (cutCrosses S 0 2 : ℝ))
        ≤ w S * 2 := by
    intro S
    refine mul_le_mul_of_nonneg_left ?_ (hw S)
    have h := cut_crosses_sum_le_two S
    have h' : ((cutCrosses S 0 1 : ℕ) : ℝ) + ((cutCrosses S 1 2 : ℕ) : ℝ) +
        ((cutCrosses S 0 2 : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast h
    linarith
  have hsum2 : (∑ S : Finset (Fin 3), w S * 2) = 2 := by
    rw [← Finset.sum_mul, hsum]
    norm_num
  calc
    (∑ S : Finset (Fin 3), w S * (cutCrosses S 0 1 : ℝ)) +
        (∑ S : Finset (Fin 3), w S * (cutCrosses S 1 2 : ℝ)) +
        (∑ S : Finset (Fin 3), w S * (cutCrosses S 0 2 : ℝ))
        = ∑ S : Finset (Fin 3),
            w S * ((cutCrosses S 0 1 : ℝ) + (cutCrosses S 1 2 : ℝ) +
              (cutCrosses S 0 2 : ℝ)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro S _
          ring
    _ ≤ ∑ S : Finset (Fin 3), w S * 2 := Finset.sum_le_sum (fun S _ => hpt S)
    _ = 2 := hsum2

/-- **切割混合的纯实数形式**：三条非平凡切割的权重为 `a, b, c`（剩余权重落在平凡切割上），
则三边评价为 `a+b, b+c, a+c`，总和 `= 2(a+b+c) ≤ 2`。
（非负性在混合口径里由 `cut_mixture_cap` 的 `hw` 保证；这条纯实数不等式本身不需要它。） -/
theorem cut_mixture_cap_three (a b c : ℝ) (h : a + b + c ≤ 1) :
    (a + b) + (b + c) + (a + c) ≤ 2 := by
  linarith

/-- **推论**：归一化切割混合不能实现三条 `3/4`（三条边之和会是 `9/4 > 2`）。 -/
theorem cut_mixture_no_three_three_quarters :
    ¬ ∃ w : Finset (Fin 3) → ℝ, (∀ S, 0 ≤ w S) ∧
        (∑ S : Finset (Fin 3), w S) = 1 ∧
        (∑ S : Finset (Fin 3), w S * (cutCrosses S 0 1 : ℝ)) = 3 / 4 ∧
        (∑ S : Finset (Fin 3), w S * (cutCrosses S 1 2 : ℝ)) = 3 / 4 ∧
        (∑ S : Finset (Fin 3), w S * (cutCrosses S 0 2 : ℝ)) = 3 / 4 := by
  rintro ⟨w, hw, hsum, h1, h2, h3⟩
  have hcap := cut_mixture_cap w hw hsum
  linarith

/-- 纯实数形式的三条 `3/4` 不可能性（与切割混合的权重参数化对照）。 -/
theorem cut_mixture_cap_three_no_three_quarters (a b c : ℝ) (h : a + b + c ≤ 1) :
    ¬ (a + b = 3 / 4 ∧ b + c = 3 / 4 ∧ a + c = 3 / 4) := by
  rintro ⟨h1, h2, h3⟩
  have hcap := cut_mixture_cap_three a b c h
  linarith

/- ## 5. 结论清单与 PARTIAL 说明

已证（全部为 `lake env lean` 编译通过的公开定理）：

* `TensorPrice.phi_wire_ge_one`、`TensorPrice.phi_wire_pos`、`TensorPrice.d_eq_wirePrice`；
* `TensorPrice.d_nonneg`、`TensorPrice.d_comm`、`TensorPrice.d_self`；
* `TensorPrice.wire_pseudometric`：`(∀ i j, 0 ≤ d i j) ∧ (∀ i j, d i j = d j i) ∧ (∀ i, d i i = 0)`；
* `TensorPrice.wire_triangle`：`d i k ≤ d i j + d j k`；
* `TensorPrice.dsum_one_one`：`φ (1 ⊕ 1) = 2`（直和可加的一个直接推论）；
* `WidthPrice.phi_wireQ_ge_one`、`WidthPrice.phi_wireQ_pos`、`WidthPrice.phi_wireQ_mul`、
  `WidthPrice.phi_wireQ_pow_two`、`WidthPrice.qPrice_two_pow`、`WidthPrice.qPrice_mono`；
* `WidthPrice.wire_log_rate`：`P(L_{2^k}) = d(i,j) * log₂(2^k)`；
* `WidthPrice.wire_log_rate_sandwich`：`s = Nat.log 2 ⌊q^t⌋₊` 时
  `s * d ≤ P(L_{q^t}) ≤ (s+1) * d`；
* `equilateral_shared_price`、`tripod_shared_price`、`shared_price_ratio`、`equilateral_prices`、
  `fix_D_eq_one`、`fix_D_eq_one_equilateral`、`fix_D_eq_one_tripod`；
* `cut_crosses_sum_le_two`、`cut_mixture_cap`、`cut_mixture_cap_three`、
  `cut_mixture_no_three_three_quarters`、`cut_mixture_cap_three_no_three_quarters`。

PARTIAL（诚实列出未形式化的部分，均未写成定理）：

1. 一般实数宽度 `q` 的**极限**陈述 `lim_{t→∞} P(L_{q^t}) / t = d(i,j) log₂ q` 未形式化：
   本文件只证了逐 `t` 的整数夹逼 `wire_log_rate_sandwich`（其中 `Nat.log 2 ⌊q^t⌋₊`
   就是 `⌊t log₂ q⌋`）与 `q = 2^k` 的精确等式 `wire_log_rate`。要补极限需引入
   `Filter.Tendsto` 与 `Nat.log 2 ⌊q^t⌋₊ / t → log₂ q` 的算术，属于本文件的下一步。
2. G2 的矩阵乘法张量 rank 不等式 `(d12+d23+d31) log₂ n ≤ D log₂ r` 需要张量秩/分解
   的模型（题书 G2 第二段），本文件不含该模型，只给实数计价恒等式。
3. `φ` 与线的局部映射只是假设；谱点的存在性、唯一性、欧氏性均未声称，也不在本文件。
4. `cut_mixture_cap` 与 `TensorPrice.d` 的接口只是对照关系（题书 G2 明言它排除的是
   归一化切割混合，不排除任意缩放的等边距离嵌入），本文件不建立两者之间的等式。
-/

end MathlibEnv.V5
