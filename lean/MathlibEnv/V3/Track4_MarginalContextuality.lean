/-
# Track 4: 局部—全局概率相变与高阶超边盲区（V3 试验场 4）

本文件在有限离散概率框架下证明两条「局部约束 → 全局可解性」相变定理。
本地定义（三变量联合分布）：`IsJointPMF3 p` 表示 `p : ι → ι → ι → ℝ` 非负且三重和等于 1；
`marg12 / marg23 / marg13` 为对第三变量求和得到的两两边缘；
`diffProb12 / diffProb23 / diffProb13` 为对应两变量「不相等」的概率（差异概率）；
`marg1 / marg2 / marg3` 为单变量边缘。

定理编号 ↔ 定理名 ↔ 一句话数学内容：
* V4.1① `v4_1_triangle_frustration`：任意三变量 Boolean 联合分布都满足三角形挫败不等式
  `Pr[X₁≠X₂] + Pr[X₂≠X₃] + Pr[X₁≠X₃] ≤ 2`。
* V4.1② `v4_1_no_global_extension`：取 `M` 为对角 `1/20`、非对角 `9/20` 的二元表
  （差异概率 `9/10`，两个单变量边缘各 `1/2`），则不存在任何全局 `IsJointPMF3 P`
  以 `M` 为 12 / 23 / 13 三组两两边缘（三组边缘两两一致却全局无解）。
* V4.1②（机检补充）`v4_1_pairwise_marginal_consistency`：把「三组边缘两两一致」从
  注释落成定理——12/23/13 三组边缘的公共 1D 边缘逐点一致（行和 = 列和 = `1/2`）。
* V4.2① `v4_2_one_dim_marginals` / `v4_2_two_dim_marginals`：`evenParity` 与 `oddParity`
  的全部 1D 边缘逐点为 `1/2`、全部 2D 边缘逐点为 `1/4`；`v4_2_marginals_identical`
  汇总为「全部 1D 与 2D 边缘两者完全相等」。
* V4.2② `v4_2_support_disjoint`：偶、奇 parity 分布的支撑集完全不交；
  `v4_2_parity_distributions_ne`：两者作为函数互不相等。
* V4.2③ `v4_2_tv_distance`：两者全变差距离 `∑|p − q| / 2 = 1`。

## 与集合层局部重构的对比（`MathlibEnv.Track5b.loc_moore_extensive`）

Track5b 的 Moore 闭包满足扩张性 `W ⊆ LocReconSet W J`（定理 `loc_moore_extensive`）：
在**集合层**，「所有两两窗口局部一致」这一约束只会把可行集**撑大**，重构集永不空，
局部一致性不构成任何全局障碍。本文件 V4.1② 说明**概率层**有本质不同的质变：
三组两两一致、各自都完全合法的二元边缘分布，仍可能没有任何全局联合分布与之相容——
边缘相容约束的解集可以**坍缩为空集**。「局部全合法」并不蕴含「全局可解」；
集合层的扩张性与概率层的空集坍缩是两种不同层级的现象。
（本文件不 import Track5b：上面的对比是文档性说明，不需要证明桥引理。）
-/
import Mathlib
import MathlibEnv.Common

open Finset
open scoped BigOperators

namespace MathlibEnv.V3.Track4

noncomputable section

/-! ## 0. 定义：三变量联合分布、边缘与差异概率 -/

/-- 三变量联合概率分布的公理化（有限离散）：非负 + 三重和归一。 -/
structure IsJointPMF3 {ι : Type*} [Fintype ι] (p : ι → ι → ι → ℝ) : Prop where
  nonneg : ∀ x y z, 0 ≤ p x y z
  sum_eq_one : ∑ x, ∑ y, ∑ z, p x y z = 1

/-- 丢掉第三个变量得到的两两边缘（第一、二变量）。 -/
def marg12 {ι : Type*} [Fintype ι] (p : ι → ι → ι → ℝ) : ι → ι → ℝ :=
  fun a b => ∑ c, p a b c

/-- 丢掉第一个变量得到的两两边缘（第二、三变量）。 -/
def marg23 {ι : Type*} [Fintype ι] (p : ι → ι → ι → ℝ) : ι → ι → ℝ :=
  fun b c => ∑ a, p a b c

/-- 丢掉第二个变量得到的两两边缘（第一、三变量）。 -/
def marg13 {ι : Type*} [Fintype ι] (p : ι → ι → ι → ℝ) : ι → ι → ℝ :=
  fun a c => ∑ b, p a b c

/-- 丢掉第二、三变量得到的单变量边缘（第一变量）。 -/
def marg1 {ι : Type*} [Fintype ι] (p : ι → ι → ι → ℝ) : ι → ℝ :=
  fun a => ∑ b, ∑ c, p a b c

/-- 丢掉第一、三变量得到的单变量边缘（第二变量）。 -/
def marg2 {ι : Type*} [Fintype ι] (p : ι → ι → ι → ℝ) : ι → ℝ :=
  fun b => ∑ a, ∑ c, p a b c

/-- 丢掉第一、二变量得到的单变量边缘（第三变量）。 -/
def marg3 {ι : Type*} [Fintype ι] (p : ι → ι → ι → ℝ) : ι → ℝ :=
  fun c => ∑ a, ∑ b, p a b c

/-- 差异概率 `Pr[X₁ ≠ X₂]`。 -/
def diffProb12 {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ι → ι → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ z, p x y z * (if x ≠ y then (1 : ℝ) else 0)

/-- 差异概率 `Pr[X₂ ≠ X₃]`。 -/
def diffProb23 {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ι → ι → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ z, p x y z * (if y ≠ z then (1 : ℝ) else 0)

/-- 差异概率 `Pr[X₁ ≠ X₃]`。 -/
def diffProb13 {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ι → ι → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ z, p x y z * (if x ≠ z then (1 : ℝ) else 0)

/-! ## 1. 辅助引理：Bool 上的三重求和重排 -/

/-- `(∑∑∑ f) + (∑∑∑ g) + (∑∑∑ h) = ∑∑∑ (f + g + h)`（三重求和的加法合并）。 -/
private lemma sum3_add_distrib {ι : Type*} [Fintype ι]
    (f g h : ι → ι → ι → ℝ) :
    (∑ x, ∑ y, ∑ z, f x y z) + (∑ x, ∑ y, ∑ z, g x y z) +
        (∑ x, ∑ y, ∑ z, h x y z)
      = ∑ x, ∑ y, ∑ z, (f x y z + g x y z + h x y z) := by
  simp only [Finset.sum_add_distrib]

/-- 三重求和轮换：`∑∑∑ f = ∑∑∑`（把最外层指标移到最内层）。 -/
private lemma sum_rotate3 {ι : Type*} [Fintype ι]
    (f : ι → ι → ι → ℝ) :
    (∑ x, ∑ y, ∑ z, f x y z) = ∑ y, ∑ z, ∑ x, f x y z := by
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  exact Finset.sum_comm

/-- 三重求和交换内两层：`∑∑∑ f = ∑∑∑`（第二、三指标互换）。 -/
private lemma sum_swap_inner {ι : Type*} [Fintype ι]
    (f : ι → ι → ι → ℝ) :
    (∑ x, ∑ y, ∑ z, f x y z) = ∑ x, ∑ z, ∑ y, f x y z := by
  refine Finset.sum_congr rfl (fun x _ => ?_)
  exact Finset.sum_comm

/-- 三重求和把常数因子 `2` 提出来（`Bool³` 专用）。 -/
private lemma sum_triple_mul_two (p : Bool → Bool → Bool → ℝ) :
    (∑ x : Bool, ∑ y : Bool, ∑ z : Bool, p x y z * (2 : ℝ))
      = (∑ x : Bool, ∑ y : Bool, ∑ z : Bool, p x y z) * 2 := by
  simp only [Finset.sum_mul]

/-! ## 2. 差异概率与两两边缘的相容公式 -/

/-- `Pr[X₁≠X₂]` 可以用 12-边缘直接读出。 -/
theorem diffProb12_eq_marg (p : Bool → Bool → Bool → ℝ) :
    diffProb12 p =
      ∑ a : Bool, ∑ b : Bool, marg12 p a b * (if a ≠ b then (1 : ℝ) else 0) := by
  simp only [diffProb12, marg12, Finset.sum_mul]

/-- `Pr[X₂≠X₃]` 可以用 23-边缘直接读出。 -/
theorem diffProb23_eq_marg (p : Bool → Bool → Bool → ℝ) :
    diffProb23 p =
      ∑ b : Bool, ∑ c : Bool, marg23 p b c * (if b ≠ c then (1 : ℝ) else 0) := by
  simp only [diffProb23, marg23]
  rw [sum_rotate3]
  simp only [Finset.sum_mul]

/-- `Pr[X₁≠X₃]` 可以用 13-边缘直接读出。 -/
theorem diffProb13_eq_marg (p : Bool → Bool → Bool → ℝ) :
    diffProb13 p =
      ∑ a : Bool, ∑ c : Bool, marg13 p a c * (if a ≠ c then (1 : ℝ) else 0) := by
  simp only [diffProb13, marg13]
  rw [sum_swap_inner]
  simp only [Finset.sum_mul]

/-! ## 3. V4.1① 三角形挫败不等式 -/

/-- 逐 outcome：三个 Bool 上「三对不等指示之和」只可能取 0 或 2，故 `≤ 2`。 -/
private lemma tri_ind_le_two (x y z : Bool) :
    (if x ≠ y then (1 : ℝ) else 0) + (if y ≠ z then (1 : ℝ) else 0) +
        (if x ≠ z then (1 : ℝ) else 0) ≤ 2 := by
  cases x <;> cases y <;> cases z <;> norm_num

/-- **V4.1①（三角形挫败不等式）**：任意三变量 Boolean 联合分布都满足
`Pr[X₁≠X₂] + Pr[X₂≠X₃] + Pr[X₁≠X₃] ≤ 2`。
（证明要点：逐 outcome 三对不等指示之和 ∈ {0,2}；由 `p ≥ 0` 逐项放缩，最后用总质量 1。） -/
theorem v4_1_triangle_frustration (p : Bool → Bool → Bool → ℝ) (hp : IsJointPMF3 p) :
    diffProb12 p + diffProb23 p + diffProb13 p ≤ 2 := by
  -- 逐 outcome 放缩：`p·I₁₂ + p·I₂₃ + p·I₁₃ ≤ p·2`
  have hterm : ∀ x y z : Bool,
      p x y z * (if x ≠ y then (1 : ℝ) else 0) +
          p x y z * (if y ≠ z then (1 : ℝ) else 0) +
          p x y z * (if x ≠ z then (1 : ℝ) else 0) ≤ p x y z * 2 := by
    intro x y z
    have hp0 : 0 ≤ p x y z := hp.nonneg x y z
    have hmul : p x y z * ((if x ≠ y then (1 : ℝ) else 0) +
        (if y ≠ z then (1 : ℝ) else 0) +
        (if x ≠ z then (1 : ℝ) else 0)) ≤ p x y z * 2 :=
      mul_le_mul_of_nonneg_left (tri_ind_le_two x y z) hp0
    calc p x y z * (if x ≠ y then (1 : ℝ) else 0) +
          p x y z * (if y ≠ z then (1 : ℝ) else 0) +
          p x y z * (if x ≠ z then (1 : ℝ) else 0)
        = p x y z * ((if x ≠ y then (1 : ℝ) else 0) +
            (if y ≠ z then (1 : ℝ) else 0) +
            (if x ≠ z then (1 : ℝ) else 0)) := by ring
      _ ≤ p x y z * 2 := hmul
  -- 三重求和保持逐点不等式
  have hle : (∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
        (p x y z * (if x ≠ y then (1 : ℝ) else 0) +
          p x y z * (if y ≠ z then (1 : ℝ) else 0) +
          p x y z * (if x ≠ z then (1 : ℝ) else 0)))
      ≤ ∑ x : Bool, ∑ y : Bool, ∑ z : Bool, p x y z * (2 : ℝ) :=
    Finset.sum_le_sum (fun x _ =>
      Finset.sum_le_sum (fun y _ => Finset.sum_le_sum (fun z _ => hterm x y z)))
  -- 左端恰为三个差异概率之和
  have hL : diffProb12 p + diffProb23 p + diffProb13 p
      = ∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
        (p x y z * (if x ≠ y then (1 : ℝ) else 0) +
          p x y z * (if y ≠ z then (1 : ℝ) else 0) +
          p x y z * (if x ≠ z then (1 : ℝ) else 0)) := by
    rw [diffProb12, diffProb23, diffProb13, sum3_add_distrib]
  -- 右端 = 2 · 总质量 = 2
  have h2 : (∑ x : Bool, ∑ y : Bool, ∑ z : Bool, p x y z * (2 : ℝ)) = 2 := by
    rw [sum_triple_mul_two, hp.sum_eq_one]
    norm_num
  calc diffProb12 p + diffProb23 p + diffProb13 p
      = ∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
        (p x y z * (if x ≠ y then (1 : ℝ) else 0) +
          p x y z * (if y ≠ z then (1 : ℝ) else 0) +
          p x y z * (if x ≠ z then (1 : ℝ) else 0)) := hL
    _ ≤ ∑ x : Bool, ∑ y : Bool, ∑ z : Bool, p x y z * (2 : ℝ) := hle
    _ = 2 := h2

/-! ## 4. V4.1② 「局部全合法、全局无解」的反例 -/

/-- V4.1② 的二元表：对角 `1/20`、非对角 `9/20`（单个事件「不等」概率 `9/10`）。 -/
def M : Bool → Bool → ℝ := fun a b => if a = b then 1 / 20 else 9 / 20

theorem M_nonneg (a b : Bool) : 0 ≤ M a b := by
  cases a <;> cases b <;> norm_num [M]

theorem M_sum_eq_one : (∑ a : Bool, ∑ b : Bool, M a b) = 1 := by
  simp [M]
  norm_num

/-- `M` 是一个合法的二元联合分布。 -/
theorem M_isJointPMF : MathlibEnv.IsJointPMF M := ⟨M_nonneg, M_sum_eq_one⟩

/-- `M` 的行和（单变量边缘）各为 `1/2`。 -/
theorem M_row_sum (a : Bool) : (∑ b : Bool, M a b) = 1 / 2 := by
  cases a <;> simp [M] <;> norm_num

/-- `M` 的差异概率：`Pr[≠] = 9/10`。 -/
theorem M_diffProb :
    (∑ a : Bool, ∑ b : Bool, M a b * (if a ≠ b then (1 : ℝ) else 0)) = 9 / 10 := by
  simp [M]
  norm_num

/-- `M` 的列和（也是单变量边缘）各为 `1/2`。 -/
theorem M_col_sum (b : Bool) : (∑ a : Bool, M a b) = 1 / 2 := by
  cases b <;> simp [M] <;> norm_num

/-- **V4.1② 的机检补充（三组边缘两两一致）**：12 / 23 / 13 三组两两边缘的公共
1D 边缘逐点一致——`M12` 的 X2-边缘 = `M23` 的 X2-边缘（行和 = 列和），
`M12` 的 X1-边缘 = `M13` 的 X1-边缘，`M23` 的 X3-边缘 = `M13` 的 X3-边缘。
因三组边缘取同一个 `M`，具体值都是 `1/2`，故「两两一致」是严格机检的事实。 -/
theorem v4_1_pairwise_marginal_consistency :
    (∀ b : Bool, (∑ a : Bool, M a b) = (∑ c : Bool, M b c)) ∧
      (∀ a : Bool, (∑ b : Bool, M a b) = (∑ c : Bool, M a c)) ∧
      (∀ b : Bool, (∑ a : Bool, M a b) = (∑ a' : Bool, M a' b)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b
    rw [M_col_sum b, M_row_sum b]
  · intro a
    rfl
  · intro b
    rfl

/-- **V4.1②（三变量「局部全合法、全局无解」相变）**：
不存在任何三变量 Boolean 联合分布 `P` 同时以 `M` 为其 12 / 23 / 13 三组两两边缘。
（三组边缘两两一致、各自合法，但边缘相容约束的全局解集为空；证明用①，
挫败和应为 `3 · 9/10 = 27/10 > 2`，与 `≤ 2` 矛盾。） -/
theorem v4_1_no_global_extension :
    ¬ ∃ P : Bool → Bool → Bool → ℝ, IsJointPMF3 P ∧
      (∀ a b, marg12 P a b = M a b) ∧
      (∀ b c, marg23 P b c = M b c) ∧
      (∀ a c, marg13 P a c = M a c) := by
  rintro ⟨P, hP, h12, h23, h13⟩
  -- 三个差异概率都被边缘钉死为 9/10
  have e12 : diffProb12 P = 9 / 10 := by
    rw [diffProb12_eq_marg]
    simp only [h12]
    exact M_diffProb
  have e23 : diffProb23 P = 9 / 10 := by
    rw [diffProb23_eq_marg]
    simp only [h23]
    exact M_diffProb
  have e13 : diffProb13 P = 9 / 10 := by
    rw [diffProb13_eq_marg]
    simp only [h13]
    exact M_diffProb
  have hsum : diffProb12 P + diffProb23 P + diffProb13 P = 27 / 10 := by
    rw [e12, e23, e13]
    norm_num
  have hle : diffProb12 P + diffProb23 P + diffProb13 P ≤ 2 :=
    v4_1_triangle_frustration P hP
  rw [hsum] at hle
  linarith

/-! ## 5. V4.2 偶/奇 parity 均匀分布 -/

/-- 偶校验均匀分布：`x ⊕ y ⊕ z = false` 的四个点各取 `1/4`。 -/
def evenParity : Bool → Bool → Bool → ℝ :=
  fun x y z => if x ^^ y ^^ z = false then 1 / 4 else 0

/-- 奇校验均匀分布：`x ⊕ y ⊕ z = true` 的四个点各取 `1/4`。 -/
def oddParity : Bool → Bool → Bool → ℝ :=
  fun x y z => if x ^^ y ^^ z = true then 1 / 4 else 0

/-- 两个 parity 分布都是合法的三变量联合分布（各四个 `1/4` 点）。 -/
theorem v4_2_evenParity_isJointPMF3 : IsJointPMF3 evenParity := by
  constructor
  · intro x y z
    cases x <;> cases y <;> cases z <;> simp [evenParity]
  · simp [evenParity]
    norm_num

/-- 奇 parity 分布同样是合法的三变量联合分布。 -/
theorem v4_2_oddParity_isJointPMF3 : IsJointPMF3 oddParity := by
  constructor
  · intro x y z
    cases x <;> cases y <;> cases z <;> simp [oddParity]
  · simp [oddParity]
    norm_num

/-- **V4.2①（1D 边缘全同）**：两个 parity 分布的全部单变量边缘逐点为 `1/2`。 -/
theorem v4_2_one_dim_marginals :
    (∀ a : Bool, marg1 evenParity a = 1 / 2) ∧
      (∀ a : Bool, marg1 oddParity a = 1 / 2) ∧
      (∀ b : Bool, marg2 evenParity b = 1 / 2) ∧
      (∀ b : Bool, marg2 oddParity b = 1 / 2) ∧
      (∀ c : Bool, marg3 evenParity c = 1 / 2) ∧
      (∀ c : Bool, marg3 oddParity c = 1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro t <;> cases t <;> simp [marg1, marg2, marg3, evenParity, oddParity] <;> norm_num

/-- **V4.2①（2D 边缘全同）**：两个 parity 分布的全部两两边缘逐点为 `1/4`。 -/
theorem v4_2_two_dim_marginals :
    (∀ a b : Bool, marg12 evenParity a b = 1 / 4) ∧
      (∀ a b : Bool, marg12 oddParity a b = 1 / 4) ∧
      (∀ b c : Bool, marg23 evenParity b c = 1 / 4) ∧
      (∀ b c : Bool, marg23 oddParity b c = 1 / 4) ∧
      (∀ a c : Bool, marg13 evenParity a c = 1 / 4) ∧
      (∀ a c : Bool, marg13 oddParity a c = 1 / 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro u v <;> cases u <;> cases v <;>
      simp [marg12, marg23, marg13, evenParity, oddParity]

/-- **V4.2①（1D/2D 边缘 100% 相同）**：作为函数，两个 parity 分布的全部 1D 与 2D 边缘完全相等。 -/
theorem v4_2_marginals_identical :
    marg1 evenParity = marg1 oddParity ∧
      marg2 evenParity = marg2 oddParity ∧
      marg3 evenParity = marg3 oddParity ∧
      marg12 evenParity = marg12 oddParity ∧
      marg23 evenParity = marg23 oddParity ∧
      marg13 evenParity = marg13 oddParity := by
  obtain ⟨h1e, h1o, h2e, h2o, h3e, h3o⟩ := v4_2_one_dim_marginals
  obtain ⟨h12e, h12o, h23e, h23o, h13e, h13o⟩ := v4_2_two_dim_marginals
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext a; rw [h1e a, h1o a]
  · funext b; rw [h2e b, h2o b]
  · funext c; rw [h3e c, h3o c]
  · funext a b; rw [h12e a b, h12o a b]
  · funext b c; rw [h23e b c, h23o b c]
  · funext a c; rw [h13e a c, h13o a c]

/-- **V4.2②（支撑集完全不交）**：偶、奇 parity 不可能同时取到非零质量。 -/
theorem v4_2_support_disjoint (x y z : Bool) :
    ¬ (evenParity x y z ≠ 0 ∧ oddParity x y z ≠ 0) := by
  cases x <;> cases y <;> cases z <;> simp [evenParity, oddParity]

/-- **V4.2②（两分布互不相等）**：`evenParity ≠ oddParity`（见证点 `(false,false,false)`）。 -/
theorem v4_2_parity_distributions_ne : evenParity ≠ oddParity := by
  intro h
  have h1 : evenParity false false false = 1 / 4 := by simp [evenParity]
  have h2 : oddParity false false false = 0 := by simp [oddParity]
  rw [h, h2] at h1
  linarith

/-- **V4.2③（全变差距离为 1）**：`∑ |evenParity − oddParity| / 2 = 1`。
（8 个点上逐项 `1/4`，和为 `2`，除以 `2` 得 `1`。） -/
theorem v4_2_tv_distance :
    (∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
        |evenParity x y z - oddParity x y z|) / 2 = 1 := by
  have h : ∀ x y z : Bool, |evenParity x y z - oddParity x y z| = 1 / 4 := by
    intro x y z
    cases x <;> cases y <;> cases z <;> simp [evenParity, oddParity]
  simp only [h]
  norm_num

end
end MathlibEnv.V3.Track4
