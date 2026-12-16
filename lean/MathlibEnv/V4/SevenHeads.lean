/-
# MathlibEnv.V4.SevenHeads

V4-B2：五维立方体上七个线性读数的显式见证（plan_v4 §B2
「五维七个线性读数，两两正交仍不够」）。

取 `M3 u v w = sgn(u+v+w)`（和为正取 `1`，否则取 `-1`；三投票和恒为奇数、
永不为零，故输出恒为 `±1`），记 `h = M3(a,b,c)`，其中 `a,b,c,d,e` 为五条
坐标符号，令

* `g1 = M3(a,b,-c)`，`g2 = M3(a,-b,c)`，`g3 = M3(-a,b,c)`；
* `g4 = M3(h,d,e)`，`g5 = M3(h,d,-e)`，`g6 = M3(h,-d,e)`，`g7 = M3(-h,d,e)`。

后四个看似嵌套，实为单层：如 `g4 = sgn(a+b+c+2d+2e)`，其余相应翻号。

本文件证明：七个头逐个平衡、两两乘积和为零、两两互不相同也不互为相反数，
但四重乘积 `∑_x g1·g2·g3·g4 = 16`，不属于 B1 必要条件允许的集合
`{0, ±2^5}`，故这七元组不存在公共符号来源（`SignedSource`）。
B1 的必要方向在本文件中本地重证（不依赖并发编写的 Compatibility 模块）。

**范围说明**：这是一个单独的见证七元组，用来否定「两两正交即可」这一判据；
它并不分类全部七元组，也不排除其他七元组可能有公共来源。两两正交只是
二阶矩条件，而公共来源要求每个非空子集的乘积矩取 `0` 或 `±2^5`；只查
两两正交会高估 A（共享编码容量）的容量，因为四重相关 `16` 已经越出
公共来源的允许范围。
-/
import MathlibEnv.V4.Core

open Finset
open scoped BigOperators

namespace MathlibEnv.V4

/-- 三投票多数函数：`M3 u v w = 1` 当且仅当 `u+v+w > 0`，否则为 `-1`。 -/
def M3 (u v w : ℤ) : ℤ := if 0 < u + v + w then 1 else -1

/-- `Cube 5` 的第 `i` 条坐标符号。 -/
def b2Sign (x : Cube 5) (i : Fin 5) : ℤ := signBit (x i)

/-- 前三个坐标的三投票多数 `h = M3(a,b,c)`。 -/
def h (x : Cube 5) : ℤ := M3 (b2Sign x 0) (b2Sign x 1) (b2Sign x 2)

/-- `g1 = M3(a,b,-c)`。 -/
def g1 (x : Cube 5) : ℤ := M3 (b2Sign x 0) (b2Sign x 1) (-b2Sign x 2)

/-- `g2 = M3(a,-b,c)`。 -/
def g2 (x : Cube 5) : ℤ := M3 (b2Sign x 0) (-b2Sign x 1) (b2Sign x 2)

/-- `g3 = M3(-a,b,c)`。 -/
def g3 (x : Cube 5) : ℤ := M3 (-b2Sign x 0) (b2Sign x 1) (b2Sign x 2)

/-- `g4 = M3(h,d,e) = sgn(a+b+c+2d+2e)`。 -/
def g4 (x : Cube 5) : ℤ := M3 (h x) (b2Sign x 3) (b2Sign x 4)

/-- `g5 = M3(h,d,-e)`。 -/
def g5 (x : Cube 5) : ℤ := M3 (h x) (b2Sign x 3) (-b2Sign x 4)

/-- `g6 = M3(h,-d,e)`。 -/
def g6 (x : Cube 5) : ℤ := M3 (h x) (-b2Sign x 3) (b2Sign x 4)

/-- `g7 = M3(-h,d,e)`。 -/
def g7 (x : Cube 5) : ℤ := M3 (-h x) (b2Sign x 3) (b2Sign x 4)

/-- 七个头按 `Fin 7` 索引组成的读数族。 -/
def gVec : Fin 7 → Cube 5 → ℤ := ![g1, g2, g3, g4, g5, g6, g7]

/-- `M3` 的输出恒为 `±1`（按三投票和是否为正分情形）。 -/
theorem M3_eq_one_or_neg_one (u v w : ℤ) : M3 u v w = 1 ∨ M3 u v w = -1 := by
  unfold M3
  split_ifs <;> simp

/-- `g1` 是符号读数。 -/
theorem g1_sign : IsSignReadout g1 := by
  intro z
  exact M3_eq_one_or_neg_one _ _ _

/-- `g2` 是符号读数。 -/
theorem g2_sign : IsSignReadout g2 := by
  intro z
  exact M3_eq_one_or_neg_one _ _ _

/-- `g3` 是符号读数。 -/
theorem g3_sign : IsSignReadout g3 := by
  intro z
  exact M3_eq_one_or_neg_one _ _ _

/-- `g4` 是符号读数。 -/
theorem g4_sign : IsSignReadout g4 := by
  intro z
  exact M3_eq_one_or_neg_one _ _ _

/-- `g5` 是符号读数。 -/
theorem g5_sign : IsSignReadout g5 := by
  intro z
  exact M3_eq_one_or_neg_one _ _ _

/-- `g6` 是符号读数。 -/
theorem g6_sign : IsSignReadout g6 := by
  intro z
  exact M3_eq_one_or_neg_one _ _ _

/-- `g7` 是符号读数。 -/
theorem g7_sign : IsSignReadout g7 := by
  intro z
  exact M3_eq_one_or_neg_one _ _ _

/-- 每个头都是符号读数。 -/
theorem b2_isSignReadout : ∀ i, IsSignReadout (gVec i) := by
  intro i
  fin_cases i
  · exact g1_sign
  · exact g2_sign
  · exact g3_sign
  · exact g4_sign
  · exact g5_sign
  · exact g6_sign
  · exact g7_sign

/-- 每个头都平衡：`∑_x g_i(x) = 0`。 -/
theorem b2_balanced : ∀ i : Fin 7, ∑ x : Cube 5, gVec i x = 0 := by
  decide

/-- 每个头非恒定：同时取到 `1` 与 `-1`。 -/
theorem b2_nonconstant :
    ∀ i : Fin 7, ∃ z1 z2 : Cube 5, gVec i z1 = 1 ∧ gVec i z2 = -1 := by
  decide

/-- 两两既不相等、也不互为相反数（分离点形式，闭合有限判定）。 -/
theorem b2_pairwise_ne :
    ∀ i j : Fin 7, i ≠ j →
      (∃ z : Cube 5, gVec i z ≠ gVec j z) ∧ ∃ z : Cube 5, gVec i z ≠ -(gVec j z) := by
  decide

/-- 两两不同且不互为相反数。 -/
theorem b2_pairwiseDistinctUpToSign : PairwiseDistinctUpToSign gVec := by
  intro i j hij
  obtain ⟨⟨z, hz⟩, ⟨w, hw⟩⟩ := b2_pairwise_ne i j hij
  constructor
  · intro heq
    exact hz (congrFun heq z)
  · intro heq
    apply hw
    have hw' := congrFun heq w
    simpa using hw'

/-- 两两正交：`∑_x g_i(x)·g_j(x) = 0`。 -/
theorem b2_pairwise_orthogonal :
    ∀ i j : Fin 7, i ≠ j → ∑ x : Cube 5, gVec i x * gVec j x = 0 := by
  decide

/-- 失败的四重乘积和：`∑_x g1·g2·g3·g4 = 16`。 -/
theorem b2_four_product_sum : ∑ x : Cube 5, g1 x * g2 x * g3 x * g4 x = 16 := by
  decide

/-- 前四头的联合矩：`JointMoment gVec {0,1,2,3} = 16`。 -/
theorem b2_jointMoment_0123 : JointMoment gVec ({0, 1, 2, 3} : Finset (Fin 7)) = 16 := by
  decide

/-! ## B1 必要方向的本地重证 -/

/-- 特征乘积律的集合版：`∏_{j∈J} χ_{S j}(x) = χ_{∑_{j∈J} suppZ (S j)}(x)`。 -/
theorem prod_character_eq_chi_sum_sh {n m : ℕ} (S : Fin m → Finset (Fin n))
    (J : Finset (Fin m)) (x : Cube n) :
    ∏ j ∈ J, character (S j) x = chi (∑ j ∈ J, suppZ (S j)) x := by
  induction J using Finset.induction with
  | empty => simp
  | insert a J ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
      unfold character
      rw [chi_mul]

/-- 有限个坐标符号的乘积仍是 `±1`。 -/
theorem prod_signBit_eq_one_or_neg_one_sh {m : ℕ} (flip : Fin m → Bool)
    (J : Finset (Fin m)) :
    (∏ j ∈ J, signBit (flip j)) = 1 ∨ (∏ j ∈ J, signBit (flip j)) = -1 := by
  induction J using Finset.induction with
  | empty => exact Or.inl (by simp)
  | insert a J ha ih =>
      rw [Finset.prod_insert ha]
      rcases ih with h | h <;>
        rcases signBit_eq_one_or_neg_one (flip a) with h2 | h2 <;>
        rw [h, h2] <;> simp

/-- B1 必要方向（本地版）：若 `g` 有公共符号来源，则每个非空子集 `J` 的
乘积矩 `JointMoment g J` 等于 `0`、`2^n` 或 `-2^n`。 -/
theorem signedSource_jointMoment_eq_zero_or {n m : ℕ} {g : Fin m → Cube n → ℤ}
    (hSS : SignedSource g) {J : Finset (Fin m)} (_hJ : J.Nonempty) :
    JointMoment g J = 0 ∨ JointMoment g J = (2 : ℤ) ^ n ∨
      JointMoment g J = -(2 : ℤ) ^ n := by
  obtain ⟨e, S, flip, -, -, hg⟩ := hSS
  have hJM : JointMoment g J =
      (∏ j ∈ J, signBit (flip j)) *
        ∑ z : Cube n, chi (∑ j ∈ J, suppZ (S j)) (e z) := by
    unfold JointMoment
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    calc ∏ j ∈ J, g j z
        = ∏ j ∈ J, (signBit (flip j) * character (S j) (e z)) :=
          Finset.prod_congr rfl fun j _ => hg j z
      _ = (∏ j ∈ J, signBit (flip j)) * ∏ j ∈ J, character (S j) (e z) :=
          Finset.prod_mul_distrib
      _ = (∏ j ∈ J, signBit (flip j)) *
            chi (∑ j ∈ J, suppZ (S j)) (e z) := by
          rw [prod_character_eq_chi_sum_sh]
  have hreindex : ∑ z : Cube n, chi (∑ j ∈ J, suppZ (S j)) (e z) =
      ∑ x : Cube n, chi (∑ j ∈ J, suppZ (S j)) x :=
    Equiv.sum_comp e _
  rw [hJM, hreindex, sum_chi]
  by_cases hc : (∑ j ∈ J, suppZ (S j)) = 0
  · rw [if_pos hc]
    rcases prod_signBit_eq_one_or_neg_one_sh flip J with he | he <;> rw [he]
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr (by ring))
  · rw [if_neg hc]
    exact Or.inl (by simp)

/-- B2 主结论：这七个读数逐个平衡、两两正交、两两不同且不互为相反数，
但没有公共符号来源。

这是一个单独的见证七元组，不是分类定理：它只否定「两两正交即足够」
这一判据，并不排除其他七元组可能有公共来源。两两正交只是二阶条件，
而 `SignedSource` 要求每个非空子集的乘积矩都落在 `{0, ±2^5}` 内；
四重乘积和 `16` 越出该范围，故只查两两正交会高估共享编码的容量（A）。 -/
theorem b2_seven_orthogonal_not_joint :
    (∀ i, IsSignReadout (gVec i)) ∧
    (∀ i : Fin 7, ∑ x : Cube 5, gVec i x = 0) ∧
    PairwiseDistinctUpToSign gVec ∧
    (∀ i : Fin 7, ∃ z1 z2 : Cube 5, gVec i z1 = 1 ∧ gVec i z2 = -1) ∧
    (∀ i j : Fin 7, i ≠ j → ∑ x : Cube 5, gVec i x * gVec j x = 0) ∧
    (∑ x : Cube 5, g1 x * g2 x * g3 x * g4 x = 16) ∧
    ¬ SignedSource gVec := by
  refine ⟨b2_isSignReadout, b2_balanced, b2_pairwiseDistinctUpToSign,
    b2_nonconstant, b2_pairwise_orthogonal, b2_four_product_sum, ?_⟩
  intro hSS
  have hne : ({0, 1, 2, 3} : Finset (Fin 7)).Nonempty := ⟨0, by simp⟩
  have hcase := signedSource_jointMoment_eq_zero_or hSS hne
  rw [b2_jointMoment_0123] at hcase
  norm_num at hcase

end MathlibEnv.V4
