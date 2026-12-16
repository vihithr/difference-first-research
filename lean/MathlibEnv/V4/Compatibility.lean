/-
# MathlibEnv.V4.Compatibility

B1：共同来源的乘积判据（plan_v4 §4.B，题书 `11` §B1）。

## 已完全证明（PROVED）

* `b1_product_necessary`：若 `g : Fin m → Cube n → ℤ` 有公共符号来源
  `SignedSource g`（同一个立方体双射 `e`、互不相同的非空支撑 `S i`、翻号
  `ε i`），则对任意**非空**指标集 `J`，联合矩 `∑ z, ∏_{j∈J} g_j(z)`
  只能是 `0` 或 `±2^n`。
* `b1_product_no_flip_necessary`：“不许翻号”变体：若所有 `ε i = 1`，
  则非空联合矩只能为 `0` 或 `+2^n`（不能取 `-2^n`）。
* 配套引理：
  - `prod_eq_one_or_neg_one`：取值 `±1` 的有限乘积仍为 `±1`；
  - `prod_character_eq_chi_sum`：`∏_{j∈J} χ_{S_j} = χ_{∑_{j∈J} suppZ S_j}`
    （特征之积对应支撑在 `ZMod 2` 下的“对称差”）；
  - `character_eq_prod` / `character_eq_one_or_neg_one`：特征在支撑上是符号
    乘积，故恒取 `±1`。

## m = 1 的完整刻画（`b1_iff_at_m_one`）

任务书草稿（本会话最初的任务描述 DELIVERABLE 2）曾希望用三票多数读数
`Maj₃(z) = sgn (signBit(z₀) + signBit(z₁) + signBit(z₂))` 在 `Cube 3` 上
推翻 `m = 1` 时的双向判据，理由是“`Maj₃` 平衡但**不是** `±` 一个 Walsh
特征”。该推理有漏洞，**反例不成立**：

`SignedSource` 中的 `e` 是**整个立方体**上的任意双射
（`Equiv.Perm (Cube n)`），并不要求它是坐标置换；而任一非空支撑的 Walsh
特征 `χ_S` 都恰有 `2^{n-1}` 个 `+1` 与 `2^{n-1}` 个 `-1`。于是对任意
`±1` 读数 `g`：`g` 平衡（`∑_z g z = 0`）当且仅当存在立方体双射把 `g` 的
`+1` 纤维送到 `χ_S` 的 `+1` 纤维，从而 `m = 1` 时
`SignedSource ⟨g⟩ ↔ g 平衡`（非恒定假设排除 `|∑ g| = 2^n` 的常值情形）。

本文件把这一更正做成机器检查的定理：

* `b1_maj3_balanced`：`∑_{z : Cube 3} Maj₃(z) = 0`（`decide`）。
* `b1_maj3_signedSource`：`SignedSource (fun _ : Fin 1 => Maj₃)`。
  显式给出立方体置换 `maj3Perm`（三个对换的复合：`100↔110`、
  `010↔101`、`001↔011`）与支撑 `univ`、翻号 `false`，并对 8 个点
  `decide` 验证 `Maj₃ z = character univ (maj3Perm z)`。
  这是**正面的 sanity witness**：预期的反例其实是合法来源。
* `b1_maj3_not_character`：`Maj₃` 作为恒等编码下的函数确实不等于任何
  `±character S`（`S` 非空）——这个事实正确，但它**不能**推出
  `¬ SignedSource`，因为 `SignedSource` 允许自由的立方体双射 `e`。
* `exists_perm_of_balanced_sign`（一般引理）：两个平衡的 `±1` 读数
  `f, h`（`∑ f = ∑ h = 0`）之间总存在立方体置换 `e` 使 `h ∘ e = f`。
  证明用“把 `f` 的 `+1` 纤维经纤维双射送入 `h` 的 `+1` 纤维”，再借
  Mathlib 的 `Finset.exists_equiv_extend_of_card_eq` 把部分双射提升为整个
  立方体的置换；补集自动被送到补集。
* `b1_iff_at_m_one`：在 `±1` 读数与非恒定假设下，
  `SignedSource (fun _ : Fin 1 => g)` 当且仅当题书的乘积矩条件
  `∀ 非空 J, JointMoment g J ∈ {0, ±2^n}`。也就是说：**题书
  `b1_common_source_iff` 在 `m = 1` 时不需要任何 `m ≥ 2` 的附加条件，
  该 iff 在 `m = 1` 为真**；任务书草稿预期的“`m = 1` 反例”不存在。
* `b1_signedSource_iff_balanced_at_one`：上述刻画的简洁形式：
  仅需 `±1` 假设就有 `SignedSource ⟨g⟩ ↔ ∑_z g z = 0`。

## PARTIAL：`m ≥ 2` 的充分方向（未完成）

`b1_common_source_suffices`（`m ≥ 2` 时满足全部乘积矩条件的 `±1` 读数族
必有公共符号来源）在题书中被拆成两步（见 `13_v4_proof_hints_and_slim_deps.md`
§三.3）：

1. `b1_affine_uniform_fibres`：取一行作基准消掉翻号；乘积恒为 `+1` 的指标
   集合形成 `F₂` 子空间；其余字符和为零；借助 `Track3_Fourier.fourier_expansion`
   重建分布，证明输出真值表恰好均匀覆盖一个仿射子空间，且每个像点有
   `2^{n-d}` 个原像。
2. `b1_lift_fibres_to_perm`：若输出像维数为 `d`，逐纤维编号补齐剩余坐标，
   把所有纤维拼成一个公共双射。

这两步是研究级任务。本文件目前**没有**给出 `m ≥ 2` 充分方向的完整证明；
为避免弱化量词或引入占位证明，本文件**不陈述** `b1_common_source_suffices`
本身，只交付其必要方向、`m = 1` 的完整刻画，以及以下可证的局部结构结果：

* `b1_product_no_flip_necessary`：“不许翻号”时非零矩只能为 `+2^n`；
* `b1_supports_distinct_of_pairwise_distinct`：在公共来源下，两两不同且不
  互为相反的读数强制其支撑集合两两不同（否则两行只差整体翻号）。
-/
import MathlibEnv.V4.Core

open Finset
open scoped BigOperators

namespace MathlibEnv.V4

/-! ## 0. 乘积与特征辅助引理 -/

/-- 取值 `±1` 的有限乘积仍为 `±1`。 -/
theorem prod_eq_one_or_neg_one {ι : Type*} [DecidableEq ι] (f : ι → ℤ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) :
    ∀ J : Finset ι, ∏ i ∈ J, f i = 1 ∨ ∏ i ∈ J, f i = -1 := by
  intro J
  induction J using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      rcases hf a with h | h <;> rcases ih with h' | h' <;> simp [h, h']

/-- 特征之积对应支撑之和（`ZMod 2` 下的“对称差”）：对任意指标集 `J`，
`∏_{j∈J} χ_{S_j}(x) = χ_{∑_{j∈J} suppZ S_j}(x)`。 -/
theorem prod_character_eq_chi_sum {n m : ℕ} (S : Fin m → Finset (Fin n)) :
    ∀ J : Finset (Fin m), ∀ x : Cube n,
      ∏ j ∈ J, character (S j) x = chi (∑ j ∈ J, suppZ (S j)) x := by
  intro J
  induction J using Finset.induction_on with
  | empty =>
      intro x
      simp
  | insert a s ha ih =>
      intro x
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih x]
      simp only [character]
      rw [chi_mul]

/-- 特征在支撑上是符号的乘积。 -/
theorem character_eq_prod {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    character S x = ∏ i ∈ S, signBit (x i) := by
  unfold character chi
  have hfun : (fun i : Fin n => if suppZ S i = 0 then (1 : ℤ) else signBit (x i))
      = fun i : Fin n => if i ∈ S then signBit (x i) else 1 := by
    funext i
    by_cases hi : i ∈ S <;> simp [suppZ, hi]
  rw [hfun, ← Finset.prod_filter]
  congr 1
  ext i
  simp

/-- 特征恒取 `±1`。 -/
theorem character_eq_one_or_neg_one {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    character S x = 1 ∨ character S x = -1 := by
  rw [character_eq_prod]
  exact prod_eq_one_or_neg_one (fun i => signBit (x i))
    (fun i => signBit_eq_one_or_neg_one (x i)) S

/-! ## 1. B1 必要方向 -/

/-- **B1 必要方向**：公共符号来源的读数族，其任意非空联合矩只能为 `0` 或
`±2^n`。

证明路线：把每个 `g_j(z) = ε_j · χ_{S_j}(e z)` 代入，乘积的符号
`∏ ε_j` 是常数（`±1`），特征之积合并为 `χ_{∑ suppZ S_j}`；用立方体双射
`e` 换元后由 Core 的 `sum_chi` 得到 `0` 或 `2^n`。 -/
theorem b1_product_necessary {n m : ℕ} {g : Fin m → Cube n → ℤ}
    (hsrc : SignedSource g) (J : Finset (Fin m)) (_hJ : J.Nonempty) :
    JointMoment g J = 0 ∨ |JointMoment g J| = (2 : ℤ) ^ n := by
  obtain ⟨e, S, flip, -, -, hg⟩ := hsrc
  have hstep : JointMoment g J =
      (∏ j ∈ J, signBit (flip j)) *
        (∑ x : Cube n, chi (∑ j ∈ J, suppZ (S j)) x) := by
    unfold JointMoment
    calc ∑ z : Cube n, ∏ j ∈ J, g j z
        = ∑ z : Cube n, (∏ j ∈ J, signBit (flip j)) *
            ∏ j ∈ J, character (S j) (e z) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.prod_congr rfl (fun j _ => hg j z), Finset.prod_mul_distrib]
      _ = (∏ j ∈ J, signBit (flip j)) *
            ∑ z : Cube n, ∏ j ∈ J, character (S j) (e z) := by
          rw [Finset.mul_sum]
      _ = (∏ j ∈ J, signBit (flip j)) *
            ∑ z : Cube n, chi (∑ j ∈ J, suppZ (S j)) (e z) := by
          congr 1
          exact Finset.sum_congr rfl fun z _ => prod_character_eq_chi_sum S J (e z)
      _ = (∏ j ∈ J, signBit (flip j)) *
            ∑ x : Cube n, chi (∑ j ∈ J, suppZ (S j)) x := by
          rw [Equiv.sum_comp e (fun x => chi (∑ j ∈ J, suppZ (S j)) x)]
  rw [hstep, sum_chi]
  by_cases hc : (∑ j ∈ J, suppZ (S j)) = 0
  · -- 支撑之和为零：矩为 `±2^n`（`J` 的对称差为空）。
    right
    rw [if_pos hc]
    rcases prod_eq_one_or_neg_one (fun j => signBit (flip j))
        (fun j => signBit_eq_one_or_neg_one (flip j)) J with hP | hP
    · rw [hP, one_mul, abs_of_nonneg (by positivity)]
    · rw [hP, neg_one_mul, abs_neg, abs_of_nonneg (by positivity)]
  · -- 非零系数特征消失：矩为 `0`。
    left
    rw [if_neg hc, mul_zero]

/-- **B1 必要方向的“不许翻号”变体**：若公共来源中的所有翻号均为 `+1`，
则非空联合矩只能为 `0` 或 `+2^n`，不能取 `-2^n`。 -/
theorem b1_product_no_flip_necessary {n m : ℕ} {g : Fin m → Cube n → ℤ}
    (hsrc : ∃ (e : Equiv.Perm (Cube n)) (S : Fin m → Finset (Fin n)),
      (∀ i, (S i).Nonempty) ∧ Function.Injective S ∧
        ∀ i z, g i z = character (S i) (e z))
    (J : Finset (Fin m)) (_hJ : J.Nonempty) :
    JointMoment g J = 0 ∨ JointMoment g J = (2 : ℤ) ^ n := by
  obtain ⟨e, S, -, -, hg⟩ := hsrc
  have hstep : JointMoment g J =
      ∑ x : Cube n, chi (∑ j ∈ J, suppZ (S j)) x := by
    unfold JointMoment
    calc ∑ z : Cube n, ∏ j ∈ J, g j z
        = ∑ z : Cube n, ∏ j ∈ J, character (S j) (e z) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          exact Finset.prod_congr rfl (fun j _ => hg j z)
      _ = ∑ z : Cube n, chi (∑ j ∈ J, suppZ (S j)) (e z) := by
          exact Finset.sum_congr rfl fun z _ => prod_character_eq_chi_sum S J (e z)
      _ = ∑ x : Cube n, chi (∑ j ∈ J, suppZ (S j)) x := by
          rw [Equiv.sum_comp e (fun x => chi (∑ j ∈ J, suppZ (S j)) x)]
  rw [hstep, sum_chi]
  by_cases hc : (∑ j ∈ J, suppZ (S j)) = 0
  · right
    rw [if_pos hc]
  · left
    rw [if_neg hc]

/-! ## 2. 平衡 `±1` 读数的公共双射（m = 1 更正的核心引理） -/

/-- 取 `±1` 的函数，其和等于 `+1` 纤维与“非 `+1`”（即 `-1`）纤维大小之差。 -/
theorem sum_eq_card_filter_sub_card_filter_not {α : Type*} [Fintype α]
    (f : α → ℤ) (hf : ∀ a, f a = 1 ∨ f a = -1) :
    ∑ a, f a = ((Finset.univ.filter fun a => f a = 1).card : ℤ) -
      ((Finset.univ.filter fun a => ¬ f a = 1).card : ℤ) := by
  have hpoint : ∀ a, f a =
      (if f a = 1 then (1 : ℤ) else 0) - (if f a = 1 then (0 : ℤ) else 1) := by
    intro a
    rcases hf a with h | h <;> rw [h] <;> norm_num
  have h1 : (∑ a : α, if f a = 1 then (1 : ℤ) else 0) =
      ((Finset.univ.filter fun a => f a = 1).card : ℤ) := by
    rw [Finset.sum_boole]
  have h2 : (∑ a : α, if f a = 1 then (0 : ℤ) else 1) =
      ((Finset.univ.filter fun a => ¬ f a = 1).card : ℤ) := by
    have hfun : (fun a : α => if f a = 1 then (0 : ℤ) else 1) =
        fun a : α => if ¬ f a = 1 then (1 : ℤ) else 0 := by
      funext a
      by_cases h : f a = 1 <;> simp [h]
    rw [hfun, Finset.sum_boole]
  calc ∑ a, f a
      = ∑ a, ((if f a = 1 then (1 : ℤ) else 0) -
          (if f a = 1 then (0 : ℤ) else 1)) :=
          Finset.sum_congr rfl fun a _ => hpoint a
    _ = (∑ a, if f a = 1 then (1 : ℤ) else 0) -
          (∑ a, if f a = 1 then (0 : ℤ) else 1) := by
          rw [Finset.sum_sub_distrib]
    _ = _ := by rw [h1, h2]

/-- 非恒定 `±1` 函数的和严格小于立方体点数（绝对值）。 -/
theorem abs_sum_lt_card_of_pm_one_of_ne_const {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℤ) (hf : ∀ a, f a = 1 ∨ f a = -1)
    (hnc : ∃ a a', f a ≠ f a') :
    |∑ a, f a| < (Fintype.card α : ℤ) := by
  classical
  set A : Finset α := Finset.univ.filter (fun a => f a = 1) with hA
  set B : Finset α := Finset.univ.filter (fun a => ¬ f a = 1) with hB
  obtain ⟨x, y, hxy⟩ := hnc
  have hAne : A.Nonempty := by
    rcases hf x with hx | hx
    · exact ⟨x, by simp [hA, hx]⟩
    · rcases hf y with hy | hy
      · exact ⟨y, by simp [hA, hy]⟩
      · exact absurd (hx.trans hy.symm) hxy
  have hBne : B.Nonempty := by
    rcases hf x with hx | hx
    · rcases hf y with hy | hy
      · exact absurd (hx.trans hy.symm) hxy
      · exact ⟨y, by simp [hB, hy]⟩
    · exact ⟨x, by simp [hB, hx]⟩
  have hsplit : ∑ a, f a = (A.card : ℤ) - (B.card : ℤ) := by
    have h := sum_eq_card_filter_sub_card_filter_not f hf
    rw [hA, hB]
    exact h
  have hpart : A.card + B.card = Fintype.card α := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun a => f a = 1)
    rw [Finset.card_univ] at h
    rw [hA, hB]
    exact h
  have hA1 : (1 : ℤ) ≤ (A.card : ℤ) := by
    have := Finset.card_pos.mpr hAne
    exact_mod_cast this
  have hB1 : (1 : ℤ) ≤ (B.card : ℤ) := by
    have := Finset.card_pos.mpr hBne
    exact_mod_cast this
  have hcardZ : ((A.card + B.card : ℕ) : ℤ) = (Fintype.card α : ℤ) := by
    rw [hpart]
  rw [hsplit, abs_lt]
  constructor
  · rw [← hcardZ]
    push_cast
    omega
  · rw [← hcardZ]
    push_cast
    omega

/-- **平衡 `±1` 读数的公共双射**：若 `f, h : α → ℤ` 都取值 `±1` 且和为零，
则存在 `α` 的置换 `e` 使 `h (e a) = f a` 对所有 `a` 成立。

（关键点：非空支撑 Walsh 特征 `χ_S` 恰取 `2^{n-1}` 次 `±1`，故任意平衡
`±1` 读数都与它“逐纤维同构”；`SignedSource` 中的 `e` 正是这个自由置换，
不需要是坐标置换。） -/
theorem exists_perm_of_balanced_sign {α : Type*} [Fintype α] [DecidableEq α]
    (f h : α → ℤ) (hf : ∀ a, f a = 1 ∨ f a = -1) (hh : ∀ a, h a = 1 ∨ h a = -1)
    (hf0 : ∑ a, f a = 0) (hh0 : ∑ a, h a = 0) :
    ∃ e : Equiv.Perm α, ∀ a, h (e a) = f a := by
  classical
  set A : Finset α := Finset.univ.filter (fun a => f a = 1) with hA
  set B : Finset α := Finset.univ.filter (fun a => ¬ f a = 1) with hB
  set C : Finset α := Finset.univ.filter (fun a => h a = 1) with hC
  set D : Finset α := Finset.univ.filter (fun a => ¬ h a = 1) with hD
  have hf_split : ∑ a, f a = (A.card : ℤ) - (B.card : ℤ) := by
    have h := sum_eq_card_filter_sub_card_filter_not f hf
    rw [hA, hB]
    exact h
  have hh_split : ∑ a, h a = (C.card : ℤ) - (D.card : ℤ) := by
    have h := sum_eq_card_filter_sub_card_filter_not h hh
    rw [hC, hD]
    exact h
  have hf_part : A.card + B.card = Fintype.card α := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun a => f a = 1)
    rw [Finset.card_univ] at h
    rw [hA, hB]
    exact h
  have hh_part : C.card + D.card = Fintype.card α := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun a => h a = 1)
    rw [Finset.card_univ] at h
    rw [hC, hD]
    exact h
  have hAB : A.card = B.card := by
    have h : (A.card : ℤ) - (B.card : ℤ) = 0 := by rw [← hf_split, hf0]
    have h' : (A.card : ℤ) = (B.card : ℤ) := by linarith
    exact_mod_cast h'
  have hCD : C.card = D.card := by
    have h : (C.card : ℤ) - (D.card : ℤ) = 0 := by rw [← hh_split, hh0]
    have h' : (C.card : ℤ) = (D.card : ℤ) := by linarith
    exact_mod_cast h'
  have hAC : A.card = C.card := by omega
  -- 补集大小相等
  have hAc : Aᶜ.card = Cᶜ.card := by
    have hA' : Aᶜ.card = Fintype.card α - A.card := by
      rw [Finset.compl_eq_univ_sdiff,
        Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
    have hC' : Cᶜ.card = Fintype.card α - C.card := by
      rw [Finset.compl_eq_univ_sdiff,
        Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ]
    rw [hA', hC', hAC]
  -- 正纤维之间的双射
  let φ : ↥A ≃ ↥C := Finset.equivOfCardEq (s := A) (t := C) hAC
  -- 只在 `A` 上有定义的单射，像落在 `C`
  let f0 : α → α := fun x => if hx : x ∈ A then (φ ⟨x, hx⟩ : α) else x
  have hf0_memC : ∀ x ∈ A, f0 x ∈ C := by
    intro x hx
    simp only [f0]
    rw [dif_pos hx]
    exact (φ ⟨x, hx⟩).2
  have hf0_inj : Set.InjOn f0 (↑A : Set α) := by
    intro x hx y hy hxy
    simp only [f0] at hxy
    rw [dif_pos (show x ∈ A from hx), dif_pos (show y ∈ A from hy)] at hxy
    have hφ : φ ⟨x, hx⟩ = φ ⟨y, hy⟩ := Subtype.ext hxy
    exact congrArg Subtype.val (φ.injective hφ)
  -- 把 `A` 上的部分双射提升为 `α` 到 `univ` 的双射
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := Finset.univ)
    (s := A) (f := f0) (by simp) (Finset.subset_univ _) hf0_inj
  -- `g` 把 `A` 的像恰好送到 `C`
  have hg_img_eq : A.image (fun x => (g x : α)) = C := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [hg x hx]
      exact hf0_memC x hx
    · have hcardim : (A.image (fun x => (g x : α))).card = A.card :=
        Finset.card_image_of_injOn (fun x _ y _ hxy => g.injective (Subtype.ext hxy))
      have : (A.image (fun x => (g x : α))).card = C.card := by rw [hcardim, hAC]
      exact le_of_eq this.symm
  -- 不在 `A` 的点被送到 `C` 之外
  have hg_notC : ∀ x, x ∉ A → (g x : α) ∉ C := by
    intro x hx hmem
    rw [← hg_img_eq] at hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨y, hy, hgy⟩ := hmem
    have hyx : y = x := g.injective (Subtype.ext hgy)
    exact hx (hyx ▸ hy)
  -- 把 `↥univ` 与 `α` 认同
  let univEquiv : ↥(Finset.univ : Finset α) ≃ α :=
    Equiv.ofBijective (fun x => (x : α))
      ⟨fun a b hab => Subtype.ext hab,
        fun a => ⟨⟨a, Finset.mem_univ a⟩, rfl⟩⟩
  refine ⟨g.trans univEquiv, ?_⟩
  intro a
  show h (((g.trans univEquiv) a : α)) = f a
  have he_apply : ((g.trans univEquiv) a : α) = (g a : α) := rfl
  rw [he_apply]
  by_cases ha : a ∈ A
  · have hga : (g a : α) ∈ C := by
      rw [hg a ha]
      exact hf0_memC a ha
    have hha : h (g a) = 1 := (Finset.mem_filter.mp hga).2
    have hfa : f a = 1 := (Finset.mem_filter.mp ha).2
    rw [hha, hfa]
  · have hfaneq : f a = -1 := by
      rcases hf a with hfa | hfa
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hfa⟩) ha
      · exact hfa
    have hganC : (g a : α) ∉ C := hg_notC a ha
    have hganeq : h (g a) = -1 := by
      rcases hh (g a) with hga | hga
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ ((g a : α)), hga⟩) hganC
      · exact hga
    rw [hganeq, hfaneq]

/-! ## 3. m = 1 的完整刻画 -/

/-- `m = 1` 时，题书的乘积矩条件与其公共符号来源等价。

（右端若取非零值 `|∑ g| = 2^n`，则 `±1` 函数 `g` 必为常值，与非恒定假设
`hn` 矛盾；故右端等价于 `∑ g = 0`，即 `g` 平衡。此时由
`exists_perm_of_balanced_sign` 取 `h = χ_univ` 即得公共来源。） -/
theorem b1_iff_at_m_one {n : ℕ} (g : Cube n → ℤ)
    (hs : ∀ z, g z = 1 ∨ g z = -1) (hn : ∃ z z', g z ≠ g z') :
    SignedSource (fun _ : Fin 1 => g) ↔
      (∀ J : Finset (Fin 1), J.Nonempty →
        JointMoment (fun _ : Fin 1 => g) J = 0 ∨
          |JointMoment (fun _ : Fin 1 => g) J| = (2 : ℤ) ^ n) := by
  constructor
  · intro hsrc J hJ
    exact b1_product_necessary hsrc J hJ
  · intro hmom
    -- `n ≥ 1`：`Cube 0` 是单点集，与非恒定矛盾
    have hn1 : 1 ≤ n := by
      by_contra hlt
      push_neg at hlt
      have hn0 : n = 0 := by omega
      subst hn0
      obtain ⟨z, z', hzz⟩ := hn
      have hzz0 : z = z' := funext fun i => Fin.elim0 i
      exact hzz (by rw [hzz0])
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    -- 非空 `J` 只能是 `univ`，矩条件化为 `∑ g` 的条件
    have hm_univ : JointMoment (fun _ : Fin 1 => g) (Finset.univ : Finset (Fin 1)) =
        ∑ z : Cube n, g z := by
      simp [JointMoment]
    have hm := hmom Finset.univ Finset.univ_nonempty
    rw [hm_univ] at hm
    -- 非恒定时 `|∑ g|` 严格小于 `2^n`，故矩条件迫使 `∑ g = 0`
    have hsumg : ∑ z : Cube n, g z = 0 := by
      rcases hm with h0 | habs
      · exact h0
      · exfalso
        have hlt := abs_sum_lt_card_of_pm_one_of_ne_const g hs hn
        rw [habs] at hlt
        have hcard : (Fintype.card (Cube n) : ℤ) = (2 : ℤ) ^ n := by
          rw [card_cube]
          push_cast
          ring
        rw [hcard] at hlt
        exact absurd hlt (lt_irrefl _)
    -- 全支撑特征平衡
    have hchar0 : ∑ x : Cube n, character (Finset.univ : Finset (Fin n)) x = 0 :=
      sum_character_eq_zero (S := (Finset.univ : Finset (Fin n))) Finset.univ_nonempty
    have hchar_pm : ∀ x : Cube n,
        character (Finset.univ : Finset (Fin n)) x = 1 ∨
          character (Finset.univ : Finset (Fin n)) x = -1 :=
      fun x => character_eq_one_or_neg_one Finset.univ x
    -- 由平衡性取公共立方体双射
    obtain ⟨e, he⟩ := exists_perm_of_balanced_sign g
      (fun x => character (Finset.univ : Finset (Fin n)) x) hs hchar_pm hsumg hchar0
    refine ⟨e, fun _ => Finset.univ, fun _ => false, ?_, ?_, ?_⟩
    · intro i
      exact Finset.univ_nonempty
    · intro i j _
      exact Subsingleton.elim i j
    · intro i z
      show g z = signBit false * character (Finset.univ : Finset (Fin n)) (e z)
      rw [he z]
      simp

/-! ## 3b. `Maj₃`：预期的“反例”其实是合法来源（正面 witness） -/

/-- 三票多数读数：`Maj₃(z) = sgn (signBit z₀ + signBit z₁ + signBit z₂)`。
三票之和为奇数，永不为零，故取值恒为 `±1`。 -/
def maj3 : Cube 3 → ℤ :=
  fun z => sgn (signBit (z 0) + signBit (z 1) + signBit (z 2))

/-- `Maj₃` 的立方体点构造器（坐标顺序 `z 0, z 1, z 2`）。 -/
def cube3Pt (a b c : Bool) : Cube 3 :=
  fun i => if i = 0 then a else if i = 1 then b else c

/-- 显式立方体双射：对换 `100 ↔ 110`、`010 ↔ 101`、`001 ↔ 011`，其余点
（`000`、`111`）不动。它把 `Maj₃` 的 `+1` 纤维送到全支撑特征 `χ_univ`
的 `+1` 纤维。 -/
def maj3Perm : Equiv.Perm (Cube 3) :=
  Equiv.swap (cube3Pt true false false) (cube3Pt true true false) *
  Equiv.swap (cube3Pt false true false) (cube3Pt true false true) *
  Equiv.swap (cube3Pt false false true) (cube3Pt false true true)

/-- 显式置换的验证：`Maj₃ z = χ_{univ} (maj3Perm z)`（8 个点逐个检查）。 -/
theorem maj3_character_perm :
    ∀ z : Cube 3, maj3 z = character (Finset.univ : Finset (Fin 3)) (maj3Perm z) := by
  decide

/-- `Maj₃` 是平衡读数。 -/
theorem b1_maj3_balanced :
    ∑ z : Cube 3, maj3 z = 0 := by
  decide

/-- **关键更正**：任务书草稿预期的“反例”`Maj₃` 其实**是** `SignedSource`。
这与“它不是 `±` Walsh 特征”并不矛盾：`SignedSource` 允许任意立方体双射。 -/
theorem b1_maj3_signedSource : SignedSource (fun _ : Fin 1 => maj3) := by
  refine ⟨maj3Perm, fun _ => Finset.univ, fun _ => false, ?_, ?_, ?_⟩
  · intro i
    exact Finset.univ_nonempty
  · intro i j _
    exact Subsingleton.elim i j
  · intro i z
    simpa using maj3_character_perm z

/-- `Maj₃` 作为**恒等编码**下的函数确实不是 `±` 任何非空 Walsh 特征。
这个事实是正确的，但它不能用于否定 `SignedSource`（后者允许自由双射）。 -/
theorem b1_maj3_not_character :
    ∀ S : Finset (Fin 3), S.Nonempty →
      maj3 ≠ character S ∧ maj3 ≠ -character S := by
  decide

/-! ## 4. 部分结构结果（`m ≥ 2` 充分方向的局部） -/

/-- 在公共来源下，两两不同且不互为相反的读数强制其支撑集合两两不同：
若 `S i = S j`，则两行只差一个整体翻号，与 `PairwiseDistinctUpToSign` 矛盾。 -/
theorem b1_supports_distinct_of_pairwise_distinct {n m : ℕ}
    {g : Fin m → Cube n → ℤ} (e : Equiv.Perm (Cube n))
    (S : Fin m → Finset (Fin n)) (flip : Fin m → Bool)
    (hg : ∀ i z, g i z = signBit (flip i) * character (S i) (e z))
    (hd : PairwiseDistinctUpToSign g) {i j : Fin m} (hij : i ≠ j) :
    S i ≠ S j := by
  intro hS
  have hgi_eq : g i = g j ∨ g i = -g j := by
    rcases signBit_eq_one_or_neg_one (flip i) with hi | hi <;>
      rcases signBit_eq_one_or_neg_one (flip j) with hj | hj
    · left
      funext z
      rw [hg i z, hg j z, hS, hi, hj]
    · right
      funext z
      show g i z = -(g j z)
      rw [hg i z, hg j z, hS, hi, hj]
      ring
    · right
      funext z
      show g i z = -(g j z)
      rw [hg i z, hg j z, hS, hi, hj]
      ring
    · left
      funext z
      rw [hg i z, hg j z, hS, hi, hj]
  have hdij := hd i j hij
  rcases hgi_eq with h | h
  · exact hdij.1 h
  · exact hdij.2 h

/-- **`m = 1` 的平衡刻画**（题书 iff 在 `m = 1` 的简洁形式）：
在 `±1` 读数假设下，`SignedSource ⟨g⟩` 当且仅当 `g` 平衡（`∑ g = 0`）。

这正是“`m = 1` 反例”不存在的精确含义：唯一的障碍是整体平衡性，而它是
立方体双射可以自由实现的。 -/
theorem b1_signedSource_iff_balanced_at_one {n : ℕ} (g : Cube n → ℤ)
    (hs : ∀ z, g z = 1 ∨ g z = -1) :
    SignedSource (fun _ : Fin 1 => g) ↔ ∑ z : Cube n, g z = 0 := by
  constructor
  · intro hsrc
    obtain ⟨e, S, flip, hSne, -, hg⟩ := hsrc
    have h0 : ∑ z : Cube n, character (S 0) (e z) = 0 := by
      rw [Equiv.sum_comp e (fun x => character (S 0) x)]
      exact sum_character_eq_zero (S := S 0) (hSne 0)
    calc ∑ z : Cube n, g z
        = ∑ z : Cube n, signBit (flip 0) * character (S 0) (e z) := by
          exact Finset.sum_congr rfl fun z _ => hg 0 z
      _ = signBit (flip 0) * ∑ z : Cube n, character (S 0) (e z) := by
          rw [Finset.mul_sum]
      _ = 0 := by rw [h0, mul_zero]
  · intro hsum
    -- `∑ g = 0` 排除 `n = 0`（单点集上 `∑ g = ±1 ≠ 0`）
    have hn1 : 1 ≤ n := by
      by_contra hlt
      push_neg at hlt
      have hn0 : n = 0 := by omega
      subst hn0
      have hsingle : ∀ z : Cube 0, z = fun i => i.elim0 :=
        fun z => funext fun i => i.elim0
      have hsum_single : ∑ z : Cube 0, g z = g (fun i => i.elim0) := by
        rw [Finset.sum_eq_single (fun i => i.elim0)]
        · intro b _ hb
          exact absurd (hsingle b) hb
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hsum_single] at hsum
      rcases hs _ with h1 | h1 <;> rw [h1] at hsum <;> norm_num at hsum
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hchar0 : ∑ x : Cube n, character (Finset.univ : Finset (Fin n)) x = 0 :=
      sum_character_eq_zero (S := (Finset.univ : Finset (Fin n))) Finset.univ_nonempty
    have hchar_pm : ∀ x : Cube n,
        character (Finset.univ : Finset (Fin n)) x = 1 ∨
          character (Finset.univ : Finset (Fin n)) x = -1 :=
      fun x => character_eq_one_or_neg_one Finset.univ x
    obtain ⟨e, he⟩ := exists_perm_of_balanced_sign g
      (fun x => character (Finset.univ : Finset (Fin n)) x) hs hchar_pm hsum hchar0
    refine ⟨e, fun _ => Finset.univ, fun _ => false, ?_, ?_, ?_⟩
    · intro i
      exact Finset.univ_nonempty
    · intro i j _
      exact Subsingleton.elim i j
    · intro i z
      show g z = signBit false * character (Finset.univ : Finset (Fin n)) (e z)
      rw [he z]
      simp

end MathlibEnv.V4

