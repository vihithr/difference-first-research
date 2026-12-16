/-
# MathlibEnv.V6R23.Cover

本文件负责 C1 的**有限贪心覆盖 + 满射构造**，并组装主出口 `cover_to_block`。

内容（全部无条件机检，公理仅白名单）：
1. 汉明球 `ball n D c = {x | hammingDist x c ≤ D}` 有 `V n D = ∑_{i≤D} C(n,i)` 个点；
   对剩余集 `U` 双计数得存在球覆盖至少 `|U| V / 2^n` 个未覆盖点。
2. 贪心序列 `greedyU` / `greedyC`：每批 `B = ⌈2^n / V⌉` 步至少减半（乘法势函数
   `M^t |U_t| ≤ (M−V)^t |U_0|` 与 `2 (M−V)^B ≤ M^B`，无实指数估计）；
   `n+1` 批后余集为空。全部中心收集在 `greedyC` 中，基数 ≤ `(n+1)B`。
3. 满射构造 `exists_surj_center_of_cover`：把每词分配给覆盖它的中心，取实际用到的中心像集
   `S`，用 `S ≃ Fin |S|` 定义 `f`；`k = |S| ≥ 2`（否则单球覆盖全空间，但中心补字距离 `n > D`）。
4. 得分引理 `BlockScore.blockW_ge_of_cover` 给 `blockW f ≥ n(1 − 2D/n)^2`。

主出口（全限定名）：
* `MathlibEnv.V6R23.cover_to_block`（根，规范名）
* `MathlibEnv.V6R23.Cover.cover_to_block`（同名 alias）

依赖：`Mathlib`、`MathlibEnv.V6R22.Rate`（`blockW`、`hammingDist`）、`MathlibEnv.V6R23.BlockScore`。
-/
import Mathlib
import MathlibEnv.V6R22.Rate
import MathlibEnv.V6R23.BlockScore

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R23.Cover

/-! ## 一、词、汉明球、球体积 -/

/-- `n` 位二元词。 -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- 半径 `D` 的汉明球体积 `V = ∑_{i=0}^{D} C(n,i)`。 -/
def V (n D : ℕ) : ℕ := ∑ i ∈ Finset.range (D + 1), Nat.choose n i

/-- 上取整 `B = ⌈2^n / V⌉ = (2^n + V − 1) / V`。 -/
def B (n D : ℕ) : ℕ := (2 ^ n + V n D - 1) / V n D

/-- 以 `c` 为中心、半径 `D` 的汉明球。 -/
def ball (n D : ℕ) (c : Word n) : Finset (Word n) :=
  Finset.univ.filter (fun x => hammingDist x c ≤ D)

lemma card_word (n : ℕ) : Fintype.card (Word n) = 2 ^ n := by
  unfold Word
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

/-- `x` 与 `c` 不同的坐标集合。 -/
def diffSet {n : ℕ} (x c : Word n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i ≠ c i)

lemma hammingDist_eq_card_diffSet {n : ℕ} (x c : Word n) :
    hammingDist x c = (diffSet x c).card := rfl

/-- 按集合 `S` 翻转 `c` 的坐标。 -/
def toggle {n : ℕ} (c : Word n) (S : Finset (Fin n)) : Word n :=
  fun i => if i ∈ S then !c i else c i

lemma diffSet_toggle {n : ℕ} (c : Word n) (S : Finset (Fin n)) :
    diffSet (toggle c S) c = S := by
  ext i
  by_cases h : i ∈ S
  · simp [diffSet, toggle, h]
  · simp [diffSet, toggle, h]

lemma toggle_diffSet {n : ℕ} (x c : Word n) : toggle c (diffSet x c) = x := by
  funext i
  by_cases h : x i ≠ c i
  · have hx : x i = !c i := by
      cases hx : x i <;> cases hc : c i <;> simp_all
    simp [toggle, diffSet, hx]
  · have hx : x i = c i := by simpa using h
    simp [toggle, diffSet, hx]

lemma toggle_injective {n : ℕ} (c : Word n) : Function.Injective (toggle c) := by
  intro S T h
  have h' := congrArg (fun x : Word n => diffSet x c) h
  simpa [diffSet_toggle] using h'

lemma ball_eq_image {n D : ℕ} (c : Word n) :
    ball n D c =
      (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ D)).image (toggle c) := by
  ext x
  simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hx
    refine ⟨diffSet x c, ?_, toggle_diffSet x c⟩
    rw [hammingDist_eq_card_diffSet] at hx
    exact hx
  · rintro ⟨S, hS, rfl⟩
    rw [hammingDist_eq_card_diffSet, diffSet_toggle]
    exact hS

lemma filter_card_le_eq_biUnion (n D : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ D))
      = (Finset.range (D + 1)).biUnion
          (fun k => (Finset.univ : Finset (Fin n)).powersetCard k) := by
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
    Finset.mem_range, Finset.mem_powersetCard_univ]
  constructor
  · intro h
    exact ⟨S.card, Nat.lt_succ_of_le h, rfl⟩
  · rintro ⟨k, hk, hcard⟩
    omega

lemma card_filter_card_le (n D : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ D)).card = V n D := by
  rw [filter_card_le_eq_biUnion]
  rw [Finset.card_biUnion]
  · calc (∑ k ∈ Finset.range (D + 1),
        ((Finset.univ : Finset (Fin n)).powersetCard k).card)
        = ∑ k ∈ Finset.range (D + 1), Nat.choose n k := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.card_powersetCard]
          simp
      _ = V n D := rfl
  · intro k _ k' _ hne
    show Disjoint ((Finset.univ : Finset (Fin n)).powersetCard k)
      ((Finset.univ : Finset (Fin n)).powersetCard k')
    rw [Finset.disjoint_left]
    intro S hS hS'
    rw [Finset.mem_powersetCard_univ] at hS hS'
    exact hne (hS.symm.trans hS')

lemma card_ball (n D : ℕ) (c : Word n) : (ball n D c).card = V n D := by
  rw [ball_eq_image, Finset.card_image_of_injective _ (toggle_injective c), card_filter_card_le]

/-- 球体积为正（`C(n,0) = 1`）。 -/
lemma V_pos (n D : ℕ) : 0 < V n D := by
  unfold V
  have h0 : 0 ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.succ_pos D)
  have hle : Nat.choose n 0 ≤ ∑ i ∈ Finset.range (D + 1), Nat.choose n i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le _) h0
  have h1 : Nat.choose n 0 = 1 := by simp
  rw [h1] at hle
  omega

/-- 球体积不超过全空间 `2^n`。 -/
lemma V_le_two_pow (n D : ℕ) : V n D ≤ 2 ^ n := by
  have h := card_ball n D (fun _ : Fin n => false)
  rw [← h]
  calc (ball n D (fun _ : Fin n => false)).card ≤ Fintype.card (Word n) :=
        Finset.card_le_univ _
    _ = 2 ^ n := card_word n

/-- `B = ⌈2^n/V⌉` 至少为 1。 -/
lemma one_le_B (n D : ℕ) : 1 ≤ B n D := by
  unfold B
  rw [Nat.le_div_iff_mul_le (V_pos n D), one_mul]
  have hM : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

/-- `B·V ≥ 2^n`（上取整的基本性质）。 -/
lemma M_le_B_mul_V (n D : ℕ) : 2 ^ n ≤ B n D * V n D := by
  unfold B
  have hV := V_pos n D
  have h := Nat.div_add_mod (2 ^ n + V n D - 1) (V n D)
  have hr := Nat.mod_lt (2 ^ n + V n D - 1) hV
  have hM : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [Nat.mul_comm ((2 ^ n + V n D - 1) / V n D) (V n D)]
  omega

/-! ## 二、双计数：存在球覆盖当前剩余集的至少 `|U|V/2^n` 个点 -/

lemma sum_inter_ball (n D : ℕ) (U : Finset (Word n)) :
    (∑ c : Word n, (U ∩ ball n D c).card) = U.card * V n D := by
  have h1 : ∀ c : Word n,
      (U ∩ ball n D c).card = ∑ x ∈ U, (if x ∈ ball n D c then (1 : ℕ) else 0) := by
    intro c
    rw [← Finset.card_filter]
    congr 1
  calc (∑ c : Word n, (U ∩ ball n D c).card)
      = ∑ c : Word n, ∑ x ∈ U, (if x ∈ ball n D c then (1 : ℕ) else 0) :=
        Finset.sum_congr rfl (fun c _ => h1 c)
    _ = ∑ x ∈ U, ∑ c : Word n, (if x ∈ ball n D c then (1 : ℕ) else 0) := Finset.sum_comm
    _ = ∑ x ∈ U, V n D := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        have hball : (Finset.univ.filter (fun c : Word n => x ∈ ball n D c)) = ball n D x := by
          ext c
          simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hammingDist_comm]
        rw [← Finset.card_filter, hball, card_ball]
    _ = U.card * V n D := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp

/-- 平均化：存在中心 `c` 使 `2^n · |U ∩ ball c| ≥ |U| · V`。 -/
lemma exists_center_ge_avg (n D : ℕ) (U : Finset (Word n)) :
    ∃ c : Word n, 2 ^ n * (U ∩ ball n D c).card ≥ U.card * V n D := by
  classical
  obtain ⟨c, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Word n))
    (fun c => (U ∩ ball n D c).card) ⟨fun _ => false, Finset.mem_univ _⟩
  refine ⟨c, ?_⟩
  have hsum := sum_inter_ball n D U
  have hle : (∑ c' : Word n, (U ∩ ball n D c').card) ≤
      (Finset.univ : Finset (Word n)).card * (U ∩ ball n D c).card := by
    calc (∑ c' : Word n, (U ∩ ball n D c').card)
        ≤ ∑ _c' : Word n, (U ∩ ball n D c).card :=
          Finset.sum_le_sum (fun c' _ => hmax c' (Finset.mem_univ c'))
      _ = (Finset.univ : Finset (Word n)).card * (U ∩ ball n D c).card := by
          rw [Finset.sum_const, nsmul_eq_mul]
          simp
  rw [Finset.card_univ, card_word] at hle
  rw [hsum] at hle
  exact hle

/-- 贪心选球所用的选择函数：总是选覆盖当前剩余集 `U` 至少平均数的球。 -/
noncomputable def chooseCenter (n D : ℕ) (U : Finset (Word n)) : Word n :=
  Classical.choose (exists_center_ge_avg n D U)

lemma chooseCenter_spec (n D : ℕ) (U : Finset (Word n)) :
    2 ^ n * (U ∩ ball n D (chooseCenter n D U)).card ≥ U.card * V n D :=
  Classical.choose_spec (exists_center_ge_avg n D U)

/-! ## 三、贪心序列与每批减半 -/

/-- 第 `t` 步后尚未被覆盖的词集。 -/
noncomputable def greedyU (n D : ℕ) : ℕ → Finset (Word n)
  | 0 => Finset.univ
  | t + 1 => greedyU n D t \ ball n D (chooseCenter n D (greedyU n D t))

/-- 前 `t` 步选出的中心集合。 -/
noncomputable def greedyC (n D : ℕ) : ℕ → Finset (Word n)
  | 0 => ∅
  | t + 1 => insert (chooseCenter n D (greedyU n D t)) (greedyC n D t)

@[simp] lemma greedyU_succ (n D t : ℕ) :
    greedyU n D (t + 1) =
      greedyU n D t \ ball n D (chooseCenter n D (greedyU n D t)) := rfl

@[simp] lemma greedyC_succ (n D t : ℕ) :
    greedyC n D (t + 1) =
      insert (chooseCenter n D (greedyU n D t)) (greedyC n D t) := rfl

lemma greedyU_subset_succ (n D t : ℕ) : greedyU n D (t + 1) ⊆ greedyU n D t := by
  rw [greedyU_succ]
  exact Finset.sdiff_subset

lemma greedyU_antitone (n D : ℕ) {a b : ℕ} (h : a ≤ b) :
    greedyU n D b ⊆ greedyU n D a := by
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst ha
      exact Finset.Subset.refl _
  | succ b ih =>
      rcases Nat.lt_or_eq_of_le h with hlt | heq
      · exact (greedyU_subset_succ n D b).trans (ih (by omega))
      · subst heq
        exact Finset.Subset.refl _

lemma card_greedyC (n D : ℕ) (t : ℕ) : (greedyC n D t).card ≤ t := by
  induction t with
  | zero => simp [greedyC]
  | succ t ih =>
      rw [greedyC_succ]
      have h := Finset.card_insert_le (chooseCenter n D (greedyU n D t)) (greedyC n D t)
      omega

/-- 覆盖不变量：`t` 步后，每个词要么仍未被覆盖，要么已被 `greedyC t` 中某个中心的球覆盖。 -/
lemma greedy_cover (n D : ℕ) : ∀ (T : ℕ) (x : Word n),
    x ∈ greedyU n D T ∨ ∃ c ∈ greedyC n D T, x ∈ ball n D c := by
  intro T
  induction T with
  | zero =>
      intro x
      left
      exact Finset.mem_univ x
  | succ T ih =>
      intro x
      rcases ih x with hx | ⟨c, hc, hxb⟩
      · by_cases hb : x ∈ ball n D (chooseCenter n D (greedyU n D T))
        · right
          refine ⟨chooseCenter n D (greedyU n D T), ?_, hb⟩
          rw [greedyC_succ]
          exact Finset.mem_insert_self _ _
        · left
          rw [greedyU_succ]
          exact Finset.mem_sdiff.mpr ⟨hx, hb⟩
      · right
        refine ⟨c, ?_, hxb⟩
        rw [greedyC_succ]
        exact Finset.mem_insert_of_mem hc

/-- 单步：`M·|U \ ball c| + |U|·V ≤ M·|U|`。 -/
lemma step_card_ineq (n D : ℕ) (U : Finset (Word n)) :
    2 ^ n * (U \ ball n D (chooseCenter n D U)).card + U.card * V n D ≤ 2 ^ n * U.card := by
  have hspec := chooseCenter_spec n D U
  have hpart := Finset.card_inter_add_card_sdiff U (ball n D (chooseCenter n D U))
  have hmul : 2 ^ n * U.card =
      2 ^ n * (U ∩ ball n D (chooseCenter n D U)).card +
      2 ^ n * (U \ ball n D (chooseCenter n D U)).card := by
    rw [← hpart, Nat.mul_add]
  omega

/-- 单步乘性界：`M·|U'| ≤ (M − V)·|U|`。 -/
lemma step_card_le (n D : ℕ) (U : Finset (Word n)) :
    2 ^ n * (U \ ball n D (chooseCenter n D U)).card ≤ (2 ^ n - V n D) * U.card := by
  have h := step_card_ineq n D U
  have hr : (U \ ball n D (chooseCenter n D U)).card ≤ U.card :=
    Finset.card_le_card Finset.sdiff_subset
  have hdecomp : 2 ^ n * U.card =
      2 ^ n * (U \ ball n D (chooseCenter n D U)).card +
      2 ^ n * (U.card - (U \ ball n D (chooseCenter n D U)).card) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hr]
  rw [Nat.sub_mul, Nat.mul_comm (V n D) U.card]
  omega

/-- 迭代乘性界：`M^t · |U_{m+t}| ≤ (M − V)^t · |U_m|`。 -/
lemma iter_card_le (n D m t : ℕ) :
    (2 ^ n) ^ t * (greedyU n D (m + t)).card ≤
      (2 ^ n - V n D) ^ t * (greedyU n D m).card := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hstep := step_card_le n D (greedyU n D (m + t))
      have hidx : m + (t + 1) = (m + t) + 1 := by omega
      rw [hidx, greedyU_succ]
      calc (2 ^ n) ^ (t + 1) *
            (greedyU n D (m + t) \
              ball n D (chooseCenter n D (greedyU n D (m + t)))).card
          = (2 ^ n) ^ t * (2 ^ n *
              (greedyU n D (m + t) \
                ball n D (chooseCenter n D (greedyU n D (m + t)))).card) := by
              rw [pow_succ, mul_assoc]
        _ ≤ (2 ^ n) ^ t * ((2 ^ n - V n D) * (greedyU n D (m + t)).card) :=
              Nat.mul_le_mul_left _ hstep
        _ = (2 ^ n - V n D) * ((2 ^ n) ^ t * (greedyU n D (m + t)).card) := by ring
        _ ≤ (2 ^ n - V n D) * ((2 ^ n - V n D) ^ t * (greedyU n D m).card) :=
              Nat.mul_le_mul_left _ ih
        _ = (2 ^ n - V n D) ^ (t + 1) * (greedyU n D m).card := by
              rw [pow_succ]; ring

/-- 纯算术：`0 < V ≤ M`、`M ≤ B·V` ⇒ `2·(M−V)^B ≤ M^B`。
证明：令 `x = V/M ∈ [0,1]`。由 Bernoulli `1 + Bx ≤ (1+x)^B` 与 `Bx ≥ 1` 得
`(1+x)^B ≥ 2`；又 `(1−x)^B (1+x)^B = (1−x²)^B ≤ 1`。 -/
lemma two_mul_sub_pow_le_aux {M V B : ℕ} (hVpos : 0 < V) (hVM : V ≤ M) (hB : M ≤ B * V) :
    2 * (M - V) ^ B ≤ M ^ B := by
  have hMpos : (0 : ℚ) < (M : ℚ) := by
    exact_mod_cast (lt_of_lt_of_le hVpos hVM)
  set x : ℚ := (V : ℚ) / (M : ℚ) with hx
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one hMpos]
    exact_mod_cast hVM
  have hMVq : (M : ℚ) ≤ (B : ℚ) * (V : ℚ) := by exact_mod_cast hB
  have hBx : (1 : ℚ) ≤ (B : ℚ) * x := by
    have h : (1 : ℚ) ≤ ((B : ℚ) * (V : ℚ)) / (M : ℚ) := by
      rw [le_div_iff₀ hMpos]
      simpa using hMVq
    calc (1 : ℚ) ≤ ((B : ℚ) * (V : ℚ)) / (M : ℚ) := h
      _ = (B : ℚ) * x := by rw [hx]; ring
  have hbern : 1 + (B : ℚ) * x ≤ (1 + x) ^ B := by
    simpa using one_add_mul_le_pow (R := ℚ) (a := x) (by linarith) B
  have htwo : (2 : ℚ) ≤ (1 + x) ^ B := by linarith
  have hsq0 : 0 ≤ 1 - x ^ 2 := by nlinarith [sq_nonneg x, hx0, hx1]
  have hsq1 : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
  have hsquare : (1 - x ^ 2) ^ B ≤ 1 := pow_le_one₀ hsq0 hsq1
  have hprod : (1 - x) ^ B * (1 + x) ^ B = (1 - x ^ 2) ^ B := by
    rw [← mul_pow]
    congr 1
    ring
  have hxpow : 0 ≤ (1 - x) ^ B := pow_nonneg (by linarith) B
  have h2 : 2 * (1 - x) ^ B ≤ 1 := by
    calc 2 * (1 - x) ^ B ≤ (1 + x) ^ B * (1 - x) ^ B :=
          mul_le_mul_of_nonneg_right htwo hxpow
      _ = (1 - x) ^ B * (1 + x) ^ B := by ring
      _ = (1 - x ^ 2) ^ B := hprod
      _ ≤ 1 := hsquare
  have hMx : (M : ℚ) * (1 - x) = (M : ℚ) - (V : ℚ) := by
    rw [hx, mul_sub, mul_one, mul_div_cancel₀ (V : ℚ) hMpos.ne']
  have hpowM : ((M : ℚ) - (V : ℚ)) ^ B = (M : ℚ) ^ B * (1 - x) ^ B := by
    rw [← hMx, mul_pow]
  have hMB : (0 : ℚ) ≤ (M : ℚ) ^ B := pow_nonneg (by positivity) B
  have hq : 2 * ((M : ℚ) - (V : ℚ)) ^ B ≤ (M : ℚ) ^ B := by
    rw [hpowM]
    calc 2 * ((M : ℚ) ^ B * (1 - x) ^ B) = (M : ℚ) ^ B * (2 * (1 - x) ^ B) := by ring
      _ ≤ (M : ℚ) ^ B * 1 := mul_le_mul_of_nonneg_left h2 hMB
      _ = (M : ℚ) ^ B := by ring
  have hq' : ((2 * (M - V) ^ B : ℕ) : ℚ) ≤ ((M ^ B : ℕ) : ℚ) := by
    push_cast
    rw [Nat.cast_sub hVM]
    exact hq
  exact_mod_cast hq'

lemma two_mul_sub_pow_le (n D : ℕ) :
    2 * (2 ^ n - V n D) ^ (B n D) ≤ (2 ^ n) ^ (B n D) :=
  two_mul_sub_pow_le_aux (V_pos n D) (V_le_two_pow n D) (M_le_B_mul_V n D)

/-- **每批减半**：从任意起点 `m` 出发，`B = ⌈2^n/V⌉` 步后剩余集大小至多减半。 -/
lemma greedyU_halve (n D m : ℕ) :
    2 * (greedyU n D (m + B n D)).card ≤ (greedyU n D m).card := by
  have hiter := iter_card_le n D m (B n D)
  have hpow : 2 * (2 ^ n - V n D) ^ (B n D) ≤ (2 ^ n) ^ (B n D) := two_mul_sub_pow_le n D
  have hMpos : 0 < (2 ^ n) ^ (B n D) := pow_pos (by norm_num) _
  have hle : (2 ^ n) ^ (B n D) * (2 * (greedyU n D (m + B n D)).card) ≤
      (2 ^ n) ^ (B n D) * (greedyU n D m).card := by
    calc (2 ^ n) ^ (B n D) * (2 * (greedyU n D (m + B n D)).card)
        = 2 * ((2 ^ n) ^ (B n D) * (greedyU n D (m + B n D)).card) := by ring
      _ ≤ 2 * ((2 ^ n - V n D) ^ (B n D) * (greedyU n D m).card) :=
            Nat.mul_le_mul_left 2 hiter
      _ = (2 * (2 ^ n - V n D) ^ (B n D)) * (greedyU n D m).card := by ring
      _ ≤ (2 ^ n) ^ (B n D) * (greedyU n D m).card :=
            Nat.mul_le_mul_right _ hpow
  exact Nat.le_of_mul_le_mul_left hle hMpos

/-- 批上界：`2^j · |U_{jB}| ≤ 2^n`。 -/
lemma greedyU_batch_bound (n D j : ℕ) :
    2 ^ j * (greedyU n D (j * B n D)).card ≤ 2 ^ n := by
  induction j with
  | zero =>
      simp only [zero_mul, Nat.pow_zero, one_mul, greedyU]
      rw [Finset.card_univ, card_word]
  | succ j ih =>
      have hhalve := greedyU_halve n D (j * B n D)
      have hidx : (j + 1) * B n D = j * B n D + B n D := by ring
      rw [hidx, pow_succ]
      calc 2 ^ j * 2 * (greedyU n D (j * B n D + B n D)).card
          = 2 ^ j * (2 * (greedyU n D (j * B n D + B n D)).card) := by ring
        _ ≤ 2 ^ j * (greedyU n D (j * B n D)).card := Nat.mul_le_mul_left _ hhalve
        _ ≤ 2 ^ n := ih

/-- **`n+1` 批后余集为空**。 -/
lemma greedyU_empty (n D : ℕ) : greedyU n D ((n + 1) * B n D) = ∅ := by
  have h := greedyU_batch_bound n D (n + 1)
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  rw [hpow] at h
  have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
  have hle : 2 * (greedyU n D ((n + 1) * B n D)).card ≤ 1 := by
    have h1 : 2 ^ n * (2 * (greedyU n D ((n + 1) * B n D)).card) ≤ 2 ^ n * 1 := by
      rw [mul_one]
      calc 2 ^ n * (2 * (greedyU n D ((n + 1) * B n D)).card)
          = 2 * 2 ^ n * (greedyU n D ((n + 1) * B n D)).card := by ring
        _ ≤ 2 ^ n := h
    exact Nat.le_of_mul_le_mul_left h1 hpos
  have hzero : (greedyU n D ((n + 1) * B n D)).card = 0 := by omega
  exact Finset.card_eq_zero.mp hzero

/-! ## 四、从覆盖到满射 `f : Word n → Fin k` -/

/-- 覆盖证据 ⇒ 满射、`k ≥ 2`、`k ≤ |C|`、且每个词距其标签中心 ≤ D。 -/
lemma exists_surj_center_of_cover (n D : ℕ) (hD : 2 * D < n)
    (C : Finset (Word n)) (hC : ∀ x : Word n, ∃ c ∈ C, hammingDist x c ≤ D) :
    ∃ (k : ℕ) (f : Word n → Fin k) (center : Fin k → Word n),
      2 ≤ k ∧ k ≤ C.card ∧ Function.Surjective f ∧
        (∀ x : Word n, hammingDist x (center (f x)) ≤ D) := by
  classical
  choose cent hcent using hC
  have hcent_mem : ∀ x, cent x ∈ C := fun x => (hcent x).1
  have hcent_dist : ∀ x, hammingDist x (cent x) ≤ D := fun x => (hcent x).2
  let S : Finset (Word n) := Finset.univ.image cent
  let k : ℕ := S.card
  have hSsub : S ⊆ C := by
    intro c hc
    rw [Finset.mem_image] at hc
    obtain ⟨x, -, rfl⟩ := hc
    exact hcent_mem x
  have hmemS : ∀ x : Word n, cent x ∈ S := fun x =>
    Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
  let e : S ≃ Fin k := Finset.equivFin S
  let center : Fin k → Word n := fun a => ((e.symm a : S) : Word n)
  let f : Word n → Fin k := fun x => e ⟨cent x, hmemS x⟩
  have hf : Function.Surjective f := by
    intro a
    let c : S := e.symm a
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp c.2
    refine ⟨x, ?_⟩
    have hsub : (⟨cent x, hmemS x⟩ : S) = c := Subtype.ext hx
    calc f x = e ⟨cent x, hmemS x⟩ := rfl
      _ = e c := by rw [hsub]
      _ = e (e.symm a) := rfl
      _ = a := e.apply_symm_apply a
  have hcenter : ∀ x : Word n, center (f x) = cent x := by
    intro x
    show ((e.symm (e ⟨cent x, hmemS x⟩) : S) : Word n) = cent x
    simp
  have hdist : ∀ x : Word n, hammingDist x (center (f x)) ≤ D := by
    intro x
    rw [hcenter x]
    exact hcent_dist x
  have hk2 : 2 ≤ k := by
    by_contra hk
    have hk1 : k ≤ 1 := by omega
    have hne : S.Nonempty :=
      ⟨cent (fun _ : Fin n => false),
        Finset.mem_image.mpr ⟨fun _ : Fin n => false, Finset.mem_univ _, rfl⟩⟩
    have hkpos : 0 < k := Finset.card_pos.mpr hne
    have hk_eq : S.card = 1 := by omega
    obtain ⟨c, hcS⟩ := Finset.card_eq_one.mp hk_eq
    have hall : ∀ x : Word n, cent x = c := by
      intro x
      have hx : cent x ∈ S := hmemS x
      rw [hcS] at hx
      exact Finset.mem_singleton.mp hx
    let x0 : Word n := fun i => !(c i)
    have hx0 : hammingDist x0 c = n := by
      unfold hammingDist
      have hfilter : Finset.univ.filter (fun i : Fin n => x0 i ≠ c i) = Finset.univ := by
        apply Finset.filter_true_of_mem
        intro i _
        show (!(c i)) ≠ c i
        cases c i <;> simp
      rw [hfilter, Finset.card_univ, Fintype.card_fin]
    have hdist0 := hcent_dist x0
    rw [hall x0] at hdist0
    omega
  refine ⟨k, f, center, hk2, ?_, hf, hdist⟩
  calc k = S.card := rfl
    _ ≤ C.card := Finset.card_le_card hSsub

end MathlibEnv.V6R23.Cover

namespace MathlibEnv.V6R23

open MathlibEnv.V6R23.Cover
open MathlibEnv.V6R22 (blockW)

/-- **C1 主出口**：存在满射 `f : (Fin n → Bool) → Fin k`，`k ≥ 2`，
`k ≤ (n+1)⌈2^n/V⌉`（`V = ∑_{i≤D} C(n,i)`），且 R22 分块得分
`blockW f ≥ n (1 − 2D/n)^2`。

量词：`n ≥ 1`、`2D < n` 给定；`k`、`f` 以及每个标签的中心均存在。
证明：`V`-球双计数 + 贪心覆盖 `n+1` 批 + 删空标签满射 + `BlockScore` 的纤维均值几何。 -/
theorem cover_to_block (n D : ℕ) (hn : 1 ≤ n) (hD : 2 * D < n) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ f : (Fin n → Bool) → Fin k, Function.Surjective f ∧
      k ≤ (n + 1) * ((2 ^ n + (∑ i ∈ Finset.range (D + 1), Nat.choose n i) - 1) /
                     (∑ i ∈ Finset.range (D + 1), Nat.choose n i)) ∧
      (blockW f : ℚ) ≥ (n : ℚ) * (1 - (2 * (D : ℚ)) / n) ^ 2 := by
  classical
  have hcover : ∀ x : Word n,
      ∃ c ∈ greedyC n D ((n + 1) * B n D), hammingDist x c ≤ D := by
    intro x
    have hx := greedy_cover n D ((n + 1) * B n D) x
    rw [greedyU_empty n D] at hx
    rcases hx with hx | ⟨c, hc, hxb⟩
    · simp at hx
    · exact ⟨c, hc, (Finset.mem_filter.mp hxb).2⟩
  obtain ⟨k, f, center, hk2, hkC, hsurj, hdist⟩ :=
    exists_surj_center_of_cover n D hD (greedyC n D ((n + 1) * B n D)) hcover
  refine ⟨k, hk2, f, hsurj, ?_, ?_⟩
  · calc k ≤ (greedyC n D ((n + 1) * B n D)).card := hkC
      _ ≤ (n + 1) * B n D := card_greedyC n D _
      _ = (n + 1) * ((2 ^ n + (∑ i ∈ Finset.range (D + 1), Nat.choose n i) - 1) /
                     (∑ i ∈ Finset.range (D + 1), Nat.choose n i)) := by
          unfold B V
          rfl
  · exact MathlibEnv.V6R23.BlockScore.blockW_ge_of_cover hn hD hsurj hdist

end MathlibEnv.V6R23

namespace MathlibEnv.V6R23.Cover

/-- 命名空间内的同名别名（与根 `MathlibEnv.V6R23.cover_to_block` 为同一常量）。 -/
alias cover_to_block := MathlibEnv.V6R23.cover_to_block

end MathlibEnv.V6R23.Cover
