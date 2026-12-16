/-
# MathlibEnv.V6R22.ReadoutJoint

R22 读出支线「联合双射」加试的抽象定理：**187 位联合双射的 `E_high ≥ 51/185` 上界**。

## 抽象设定

`n m d : ℕ`，`hn : 2 ≤ n`；`f : Fin m → (Fin n → Bool) → Bool` 是 `m` 个坐标函数
（输出位翻成 `±1`：`sgn b := if b then 1 else -1`）。记 `K_i x := flip i x` 为翻转输入
第 `i` 位。假设**距离条件**
`hdist : ∀ i x, d ≤ #{j : Fin m | f j x ≠ f j (K_i x)}`
（即每个输入位翻转至少改变 `d` 个坐标函数）。

定义 Walsh 特征 `char S x = ∏_{i∈S} sgn (x i)`，Fourier 系数
`fhat f S = 2^{-n} ∑_x f(x) char S x`，低阶/高阶能量
`lowEnergy f = ∑_{|S|≤2} fhat f S^2`，`highEnergy f = ∑_{|S|≥3} fhat f S^2`，
以及总高阶能量 `H = ∑_j highEnergy (sgn ∘ f j)`。

## 主要结果（均无占位证明，公理仅 `propext / Classical.choice / Quot.sound`）

1. `parseval_self`：Parseval 恒等式 `∑_S fhat f S^2 = 2^{-n} ∑_x f(x)^2`；
   `lowEnergy_add_highEnergy`：对 `±1` 函数 `lowEnergy + highEnergy = 1`。
2. `infAt_eq_sum_fhat`：影响度恒等式
   `2^{-n} ∑_x ((f(x) − f(x^i))/2)^2 = ∑_{S ∋ i} fhat f S^2`；
   以及 `sum_infAt_eq_degree`：`∑_i Inf_i(f) = ∑_S |S| fhat f S^2`。
3. `joint_energy_ineq`：`d·n ≤ 2m + (n−2)·H`；
   `joint_highEnergy_ge`：`H ≥ (d·n − 2m)/(n−2)`。
4. `joint_highEnergy_ge_187`：`n=187, m=255, d=3` 时 `H ≥ 51/185`；
   `joint_J2_le_187`：`J2Joint f ≤ 597989/2960`（`J2Joint = 7 + (49/64)·∑_j lowEnergy`）。

`J2Joint` 对应 17 个标签 × 15 个码字坐标 = 255 个坐标函数、187 位联合双射的读出得分。
第 1–4 节是**抽象上界**（只需 `n=187,m=255,d=3` 的实例化，不依赖具体码）；
第 5 节用 `Code15` 的 15 位 Hamming 码做**码级实例化**：
对任意联合双射 `Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)`，
定义 `jointBit Φ (b,r) x := coord (decode (Φ x b)) r`；由 `decode` 单射 + 码字最小距离 ≥ 3
证明距离条件 `hdist`（`d = 3`），从而无条件得到
`joint_bijection_highEnergy_ge`：`E_high ≥ 51/185`，
`joint_bijection_J2_le`：`J2Joint ≤ 597989/2960`。
-/
import Mathlib
import MathlibEnv.V6R22.Code15

set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R22

namespace ReadoutJoint

/-! ## 1. 布尔立方体上的 Walsh 字符 -/

/-- 单比特符号：`true ↦ 1`，`false ↦ -1`。 -/
def sgn (b : Bool) : ℚ := if b then 1 else -1

@[simp] lemma sgn_false : sgn false = -1 := rfl
@[simp] lemma sgn_true : sgn true = 1 := rfl

lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> norm_num [sgn]

lemma sgn_not (b : Bool) : sgn (!b) = - sgn b := by
  cases b <;> norm_num [sgn]

lemma sgn_mul_sgn (a b : Bool) : sgn a * sgn b = if a = b then 1 else -1 := by
  cases a <;> cases b <;> norm_num [sgn]

/-- Walsh 特征 `χ_S(x) = ∏_{i∈S} sgn (x i)`。 -/
def char (S : Finset (Fin n)) (x : Fin n → Bool) : ℚ :=
  ∏ i ∈ S, sgn (x i)

lemma char_eq_prod_univ (S : Finset (Fin n)) (x : Fin n → Bool) :
    char S x = ∏ i : Fin n, if i ∈ S then sgn (x i) else 1 := by
  rw [char, Finset.prod_ite_mem]
  simp

lemma char_empty (x : Fin n → Bool) : char ∅ x = 1 := by simp [char]

lemma char_singleton (i : Fin n) (x : Fin n → Bool) : char {i} x = sgn (x i) := by
  simp [char]

lemma char_mul_char (S T : Finset (Fin n)) (x : Fin n → Bool) :
    char S x * char T x =
      ∏ i : Fin n, (if i ∈ S then sgn (x i) else 1) * (if i ∈ T then sgn (x i) else 1) := by
  rw [char_eq_prod_univ, char_eq_prod_univ, ← Finset.prod_mul_distrib]

lemma fibre (S T : Finset (Fin n)) (i : Fin n) :
    (∑ b : Bool, (if i ∈ S then sgn b else 1) * (if i ∈ T then sgn b else 1)) =
      if (i ∈ S ↔ i ∈ T) then (2 : ℚ) else 0 := by
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T
  · simp [hS, hT, sgn]
    norm_num
  · simp [hS, hT]
  · simp [hS, hT]
  · simp [hS, hT]

/-- 立方体上的求和按坐标分解。 -/
lemma sum_pi_factor (g : Fin n → Bool → ℚ) :
    (∑ x : Fin n → Bool, ∏ i : Fin n, g i (x i)) = ∏ i : Fin n, ∑ b : Bool, g i b := by
  rw [← Finset.sum_prod_piFinset (s := (Finset.univ : Finset Bool)) (g := g)]
  rw [Fintype.piFinset_univ]

lemma prod_two_zero_of (P : Fin n → Prop) [DecidablePred P] (H : ∀ i : Fin n, P i) :
    ∏ i : Fin n, (if P i then (2 : ℚ) else 0) = (2 : ℚ) ^ n := by
  calc ∏ i : Fin n, (if P i then (2 : ℚ) else 0) = ∏ _i : Fin n, (2 : ℚ) :=
        Finset.prod_congr rfl fun i _ => by simp [H i]
    _ = (2 : ℚ) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma prod_two_zero_of_not (P : Fin n → Prop) [DecidablePred P]
    (H : ∃ i : Fin n, ¬ P i) :
    ∏ i : Fin n, (if P i then (2 : ℚ) else 0) = 0 := by
  obtain ⟨i, hi⟩ := H
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- 特征正交性：`∑_x χ_S(x) χ_T(x) = 2^n δ_{S,T}`。 -/
lemma chi_orthogonal (S T : Finset (Fin n)) :
    (∑ x : Fin n → Bool, char S x * char T x) =
      if S = T then (2 : ℚ) ^ n else 0 := by
  simp_rw [char_mul_char]
  rw [sum_pi_factor (fun i b => (if i ∈ S then sgn b else 1) * (if i ∈ T then sgn b else 1))]
  simp_rw [fibre]
  by_cases h : S = T
  · subst h
    have h2 : (if S = S then (2 : ℚ) ^ n else 0) = 2 ^ n := by simp
    rw [h2]
    exact prod_two_zero_of (fun i : Fin n => i ∈ S ↔ i ∈ S) (fun _ => Iff.rfl)
  · have hz : (if S = T then (2 : ℚ) ^ n else 0) = 0 := by simp [h]
    rw [hz]
    refine prod_two_zero_of_not (fun i : Fin n => i ∈ S ↔ i ∈ T) ?_
    exact not_forall.mp fun hall => h (Finset.ext_iff.mpr hall)

/-- 对偶正交性：`∑_S χ_S(x) χ_S(y) = 2^n δ_{x,y}`。 -/
lemma sum_char_mul_char (x y : Fin n → Bool) :
    (∑ S : Finset (Fin n), char S x * char S y) =
      if x = y then (2 : ℚ) ^ n else 0 := by
  have h1 : ∀ S : Finset (Fin n), char S x * char S y = ∏ i ∈ S, sgn (x i) * sgn (y i) := by
    intro S
    rw [char, char, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add (s := (Finset.univ : Finset (Fin n)))
    (f := fun i => sgn (x i) * sgn (y i))]
  have h2 : ∀ i : Fin n, (1 + sgn (x i) * sgn (y i)) =
      if x i = y i then (2 : ℚ) else 0 := by
    intro i
    rw [sgn_mul_sgn]
    split_ifs with h
    · norm_num
    · norm_num
  simp_rw [h2]
  by_cases h : x = y
  · subst h
    have h2 : (if x = x then (2 : ℚ) ^ n else 0) = 2 ^ n := by simp
    rw [h2]
    exact prod_two_zero_of (fun i : Fin n => x i = x i) (fun _ => rfl)
  · have hz : (if x = y then (2 : ℚ) ^ n else 0) = 0 := by simp [h]
    rw [hz]
    refine prod_two_zero_of_not (fun i : Fin n => x i = y i) ?_
    exact not_forall.mp fun hall => h (funext hall)

lemma sum_one_cube : (∑ _x : Fin n → Bool, (1 : ℚ)) = (2 : ℚ) ^ n := by
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by
    simp [Fintype.card_fin, Fintype.card_bool]
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one]
  push_cast
  rfl

/-! ## 2. Fourier 系数、Parseval 与能量分解 -/

/-- Walsh 系数 `f̂(S) = 2^{-n} ∑_x f(x) χ_S(x)`（`ℚ` 值）。 -/
def fhat (f : (Fin n → Bool) → ℚ) (S : Finset (Fin n)) : ℚ :=
  ((2 : ℚ) ^ n)⁻¹ * ∑ x : Fin n → Bool, f x * char S x

/-- 低阶能量 `∑_{|S|≤2} f̂(S)^2`。 -/
def lowEnergy (f : (Fin n → Bool) → ℚ) : ℚ :=
  ∑ S : Finset (Fin n), if S.card ≤ 2 then fhat f S ^ 2 else 0

/-- 高阶能量 `∑_{|S|≥3} f̂(S)^2`。 -/
def highEnergy (f : (Fin n → Bool) → ℚ) : ℚ :=
  ∑ S : Finset (Fin n), if 3 ≤ S.card then fhat f S ^ 2 else 0

/-- Parseval（自内积）：`∑_S f̂(S)^2 = 2^{-n} ∑_x f(x)^2`。 -/
lemma parseval_self (f : (Fin n → Bool) → ℚ) :
    (∑ S : Finset (Fin n), fhat f S ^ 2) =
      ((2 : ℚ) ^ n)⁻¹ * ∑ x : Fin n → Bool, f x ^ 2 := by
  have hN : ((2 : ℚ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  -- 第一步：展开平方为关于 `x, y` 的二重和
  have hstep1 : (∑ S : Finset (Fin n), fhat f S ^ 2)
      = ∑ S : Finset (Fin n), ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          (((2 : ℚ) ^ n)⁻¹) ^ 2 * ((f x * char S x) * (f y * char S y)) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [fhat, show (((2 : ℚ) ^ n)⁻¹ * ∑ x, f x * char S x) ^ 2
        = (((2 : ℚ) ^ n)⁻¹) ^ 2 * ((∑ x, f x * char S x) * (∑ y, f y * char S y)) from by ring]
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
  -- 第二步：交换求和次序
  have hstep2 : (∑ S : Finset (Fin n), ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        (((2 : ℚ) ^ n)⁻¹) ^ 2 * ((f x * char S x) * (f y * char S y)))
      = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ S : Finset (Fin n),
          (((2 : ℚ) ^ n)⁻¹) ^ 2 * ((f x * char S x) * (f y * char S y)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  -- 第三步：对 `S` 求和用对偶正交性
  have hstep3 : (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ S : Finset (Fin n),
        (((2 : ℚ) ^ n)⁻¹) ^ 2 * ((f x * char S x) * (f y * char S y)))
      = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          (((2 : ℚ) ^ n)⁻¹) ^ 2 * (f x * f y) * (∑ S : Finset (Fin n), char S x * char S y) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    calc (∑ S : Finset (Fin n), (((2 : ℚ) ^ n)⁻¹) ^ 2 * ((f x * char S x) * (f y * char S y)))
        = ∑ S : Finset (Fin n), (((2 : ℚ) ^ n)⁻¹) ^ 2 * (f x * f y) * (char S x * char S y) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          ring
      _ = (((2 : ℚ) ^ n)⁻¹) ^ 2 * (f x * f y) * (∑ S : Finset (Fin n), char S x * char S y) := by
          rw [Finset.mul_sum]
  have hstep4 : (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        (((2 : ℚ) ^ n)⁻¹) ^ 2 * (f x * f y) * (∑ S : Finset (Fin n), char S x * char S y))
      = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          (((2 : ℚ) ^ n)⁻¹) ^ 2 * (f x * f y) * (if x = y then (2 : ℚ) ^ n else 0) := by
    simp_rw [sum_char_mul_char]
  -- 第四步：对 `y` 求和只剩 `y = x`
  have hstep5 : (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        (((2 : ℚ) ^ n)⁻¹) ^ 2 * (f x * f y) * (if x = y then (2 : ℚ) ^ n else 0))
      = ∑ x : Fin n → Bool, (((2 : ℚ) ^ n)⁻¹) ^ 2 * (f x * f x) * (2 : ℚ) ^ n := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      have hxy : x ≠ y := fun h => hy h.symm
      have hz : (if x = y then (2 : ℚ) ^ n else 0) = 0 := by simp [hxy]
      rw [hz, mul_zero]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  -- 第五步：整理常数
  have hstep6 : (∑ x : Fin n → Bool, (((2 : ℚ) ^ n)⁻¹) ^ 2 * (f x * f x) * (2 : ℚ) ^ n)
      = ((2 : ℚ) ^ n)⁻¹ * ∑ x : Fin n → Bool, f x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sq]
    field_simp
  rw [hstep1, hstep2, hstep3, hstep4, hstep5, hstep6]

/-- 对 `±1` 值函数，低阶与高阶能量之和为 1。 -/
lemma lowEnergy_add_highEnergy (f : (Fin n → Bool) → ℚ) (hf : ∀ x, f x ^ 2 = 1) :
    lowEnergy f + highEnergy f = 1 := by
  unfold lowEnergy highEnergy
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ S : Finset (Fin n),
      (if S.card ≤ 2 then fhat f S ^ 2 else 0) + (if 3 ≤ S.card then fhat f S ^ 2 else 0)
        = fhat f S ^ 2 := by
    intro S
    by_cases h : S.card ≤ 2
    · have h3 : ¬ 3 ≤ S.card := by omega
      rw [ite_eq_left h, ite_eq_right h3]
      ring
    · have h3 : 3 ≤ S.card := by omega
      rw [ite_eq_right h, ite_eq_left h3]
      ring
  simp_rw [hterm]
  rw [parseval_self]
  have hsum : (∑ x : Fin n → Bool, f x ^ 2) = (2 : ℚ) ^ n := by
    simp_rw [hf]
    exact sum_one_cube
  rw [hsum]
  have hN : ((2 : ℚ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp

/-! ## 3. 翻转输入位、影响度恒等式 -/

/-- 翻转输入位 `i`。 -/
def flip (i : Fin n) (x : Fin n → Bool) : Fin n → Bool := Function.update x i (!x i)

@[simp] lemma flip_apply_same (i : Fin n) (x : Fin n → Bool) : flip i x i = !x i := by
  simp [flip]

lemma flip_apply_ne (i : Fin n) (x : Fin n → Bool) {j : Fin n} (h : j ≠ i) :
    flip i x j = x j := by
  simp [flip, h]

lemma flip_flip (i : Fin n) (x : Fin n → Bool) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i
  · subst h
    simp [flip, Function.update]
  · simp [flip, Function.update, h]

lemma flip_ne (i : Fin n) (x : Fin n → Bool) : flip i x ≠ x := by
  intro h
  have hi := congrFun h i
  rw [flip_apply_same] at hi
  cases hx : x i <;> simp [hx] at hi

/-- 翻转输入位对 Walsh 特征的作用：`χ_S(x^i) = (-1)^{i∈S} χ_S(x)`。 -/
lemma char_flip (S : Finset (Fin n)) (i : Fin n) (x : Fin n → Bool) :
    char S (flip i x) = if i ∈ S then -char S x else char S x := by
  rw [char_eq_prod_univ, char_eq_prod_univ]
  have hsplit : ∀ y : Fin n → Bool,
      (∏ j : Fin n, if j ∈ S then sgn (y j) else 1)
        = (if i ∈ S then sgn (y i) else 1) *
          ∏ j ∈ (Finset.univ.erase i), (if j ∈ S then sgn (y j) else 1) := by
    intro y
    exact (Finset.mul_prod_erase Finset.univ
      (fun j => if j ∈ S then sgn (y j) else 1) (a := i) (Finset.mem_univ i)).symm
  rw [hsplit (flip i x), hsplit x]
  have herase :
      (∏ j ∈ (Finset.univ.erase i), (if j ∈ S then sgn ((flip i x) j) else 1))
        = ∏ j ∈ (Finset.univ.erase i), (if j ∈ S then sgn (x j) else 1) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [flip_apply_ne i x (Finset.ne_of_mem_erase hj)]
  rw [herase]
  by_cases hi : i ∈ S
  · simp only [hi, ite_true, flip_apply_same, sgn_not]
    ring
  · simp only [hi, ite_false, one_mul]

/-- 翻转输入位是立方体上的对合置换。 -/
def flipEquiv (i : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := flip i
  invFun := flip i
  left_inv := flip_flip i
  right_inv := flip_flip i

/-- 复合翻转 `x ↦ f(x^i)` 的 Fourier 系数：`f̂_{f∘K_i}(S) = (-1)^{i∈S} f̂_f(S)`。 -/
lemma fhat_comp_flip (f : (Fin n → Bool) → ℚ) (i : Fin n) (S : Finset (Fin n)) :
    fhat (fun x => f (flip i x)) S =
      if i ∈ S then -fhat f S else fhat f S := by
  unfold fhat
  have hsum : (∑ x : Fin n → Bool, f (flip i x) * char S x)
      = ∑ y : Fin n → Bool, f y * char S (flip i y) := by
    refine Fintype.sum_equiv (flipEquiv i) (fun x => f (flip i x) * char S x)
      (fun y => f y * char S (flip i y)) ?_
    intro x
    simp [flipEquiv, flip_flip]
  rw [hsum]
  simp_rw [char_flip]
  by_cases hi : i ∈ S
  · simp only [hi, ite_true]
    rw [show (∑ y : Fin n → Bool, f y * -char S y)
        = - ∑ y : Fin n → Bool, f y * char S y from by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring]
    ring
  · simp only [hi, ite_false]

/-- 影响度 `Inf_i(f) = 2^{-n} ∑_x ((f(x) − f(x^i))/2)^2`。 -/
def infAt (f : (Fin n → Bool) → ℚ) (i : Fin n) : ℚ :=
  ((2 : ℚ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ((f x - f (flip i x)) / 2) ^ 2

/-- 差分函数 `g_i(x) = (f(x) − f(x^i))/2` 的 Fourier 系数。 -/
lemma fhat_half_sub (f : (Fin n → Bool) → ℚ) (i : Fin n) (S : Finset (Fin n)) :
    fhat (fun x => (f x - f (flip i x)) / 2) S =
      if i ∈ S then fhat f S else 0 := by
  have hN : ((2 : ℚ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  have hA : ∀ X : ℚ, ((2 : ℚ) ^ n) * (((2 : ℚ) ^ n)⁻¹ * X) = X := fun X => by field_simp
  unfold fhat
  have hlin : (∑ x : Fin n → Bool, ((f x - f (flip i x)) / 2) * char S x)
      = (1 / 2) * ((∑ x : Fin n → Bool, f x * char S x)
          - ∑ x : Fin n → Bool, f (flip i x) * char S x) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [hlin]
  have hB : (∑ x : Fin n → Bool, f (flip i x) * char S x)
      = if i ∈ S then - ∑ x : Fin n → Bool, f x * char S x
        else ∑ x : Fin n → Bool, f x * char S x := by
    have h1 := fhat_comp_flip f i S
    unfold fhat at h1
    have h2 := congrArg (fun t => ((2 : ℚ) ^ n) * t) h1
    simp only [mul_ite, mul_neg, hA] at h2
    exact h2
  rw [hB]
  by_cases hi : i ∈ S
  · simp only [hi, ite_true]
    have hhalf : (1 / 2 : ℚ) * ((∑ x : Fin n → Bool, f x * char S x)
        - - ∑ x : Fin n → Bool, f x * char S x) = ∑ x : Fin n → Bool, f x * char S x := by
      ring
    rw [hhalf]
  · simp only [hi, ite_false]
    ring

/-- 影响度恒等式：`Inf_i(f) = ∑_S [i ∈ S] f̂(S)^2`。 -/
lemma infAt_eq_sum_fhat (f : (Fin n → Bool) → ℚ) (i : Fin n) :
    infAt f i = ∑ S : Finset (Fin n), if i ∈ S then fhat f S ^ 2 else 0 := by
  have hparse := parseval_self (fun x => (f x - f (flip i x)) / 2)
  rw [infAt, ← hparse]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fhat_half_sub]
  by_cases hi : i ∈ S <;> simp [hi]

/-- 影响度恒等式的过滤集写法：`Inf_i(f) = ∑_{S ∋ i} f̂(S)^2`。 -/
lemma infAt_eq_sum_fhat_filter (f : (Fin n → Bool) → ℚ) (i : Fin n) :
    infAt f i = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), fhat f S ^ 2 := by
  rw [infAt_eq_sum_fhat, ← Finset.sum_filter]

/-- 影响度恒等式（按输入位求和的重述）：
`∑_j 2^{-n} ∑_x ((sgn(f_j(x)) − sgn(f_j(x^i)))/2)^2 = ∑_j ∑_{S ∋ i} f̂_j(S)^2`。 -/
theorem sum_infAt_eq_filter (f : Fin m → (Fin n → Bool) → Bool) (i : Fin n) :
    (∑ j : Fin m, ((2 : ℚ) ^ n)⁻¹ * ∑ x : Fin n → Bool,
        ((sgn (f j x) - sgn (f j (flip i x))) / 2) ^ 2)
      = ∑ j : Fin m, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
          fhat (fun x => sgn (f j x)) S ^ 2 := by
  change (∑ j : Fin m, infAt (fun x => sgn (f j x)) i) = _
  simp_rw [infAt_eq_sum_fhat_filter]

/-- `±1` 函数的差分平方指示翻转：`((sgn a − sgn b)/2)^2 = [a ≠ b]`。 -/
lemma sgn_diff_half_sq (a b : Bool) :
    ((sgn a - sgn b) / 2) ^ 2 = if a = b then (0 : ℚ) else 1 := by
  cases a <;> cases b <;> norm_num [sgn]

/-- 对 `±1` 值函数，影响度等于翻转概率。 -/
lemma infAt_sgn_eq (g : (Fin n → Bool) → Bool) (i : Fin n) :
    infAt (fun x => sgn (g x)) i
      = ((2 : ℚ) ^ n)⁻¹ * ∑ x : Fin n → Bool, if g x = g (flip i x) then 0 else 1 := by
  unfold infAt
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  exact sgn_diff_half_sq (g x) (g (flip i x))

lemma sum_indicator_eq_card (g : Fin m → (Fin n → Bool) → Bool) (i : Fin n) (x : Fin n → Bool) :
    (∑ j : Fin m, if g j x = g j (flip i x) then (0 : ℚ) else 1)
      = ((Finset.univ.filter (fun j : Fin m => g j x ≠ g j (flip i x))).card : ℚ) := by
  have hterm : ∀ j : Fin m, (if g j x = g j (flip i x) then (0 : ℚ) else 1)
      = if g j x ≠ g j (flip i x) then (1 : ℚ) else 0 := by
    intro j
    by_cases h : g j x = g j (flip i x) <;> simp [h]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- 单个输入位 `i` 上的总影响度至少为 `d`（由距离条件 `hdist`）。 -/
lemma sum_infAt_ge (f : Fin m → (Fin n → Bool) → Bool)
    (hdist : ∀ (i : Fin n) (x : Fin n → Bool),
      d ≤ (Finset.univ.filter (fun j : Fin m => f j x ≠ f j (flip i x))).card)
    (i : Fin n) :
    (d : ℚ) ≤ ∑ j : Fin m, infAt (fun x => sgn (f j x)) i := by
  have hsum : (∑ j : Fin m, infAt (fun x => sgn (f j x)) i)
      = ((2 : ℚ) ^ n)⁻¹ * ∑ x : Fin n → Bool,
          ((Finset.univ.filter (fun j : Fin m => f j x ≠ f j (flip i x))).card : ℚ) := by
    simp_rw [infAt_sgn_eq]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact sum_indicator_eq_card f i x
  rw [hsum]
  have hcard_ge : (d : ℚ) * (2 : ℚ) ^ n ≤
      ∑ x : Fin n → Bool,
        ((Finset.univ.filter (fun j : Fin m => f j x ≠ f j (flip i x))).card : ℚ) := by
    have hx : ∀ x : Fin n → Bool, (d : ℚ) ≤
        ((Finset.univ.filter (fun j : Fin m => f j x ≠ f j (flip i x))).card : ℚ) := by
      intro x
      exact_mod_cast hdist i x
    calc (d : ℚ) * (2 : ℚ) ^ n = (d : ℚ) * ∑ _x : Fin n → Bool, (1 : ℚ) := by
          rw [sum_one_cube]
      _ = ∑ _x : Fin n → Bool, (d : ℚ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ ∑ x : Fin n → Bool,
            ((Finset.univ.filter (fun j : Fin m => f j x ≠ f j (flip i x))).card : ℚ) :=
          Finset.sum_le_sum fun x _ => hx x
  calc (d : ℚ) = ((2 : ℚ) ^ n)⁻¹ * ((d : ℚ) * (2 : ℚ) ^ n) := by
        have hN : ((2 : ℚ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
        field_simp
    _ ≤ ((2 : ℚ) ^ n)⁻¹ * ∑ x : Fin n → Bool,
          ((Finset.univ.filter (fun j : Fin m => f j x ≠ f j (flip i x))).card : ℚ) :=
        mul_le_mul_of_nonneg_left hcard_ge (by positivity)

/-- 所有输入位、所有坐标函数的总影响度至少为 `d·n`。 -/
lemma total_influence_ge (f : Fin m → (Fin n → Bool) → Bool)
    (hdist : ∀ (i : Fin n) (x : Fin n → Bool),
      d ≤ (Finset.univ.filter (fun j : Fin m => f j x ≠ f j (flip i x))).card) :
    (d : ℚ) * n ≤ ∑ i : Fin n, ∑ j : Fin m, infAt (fun x => sgn (f j x)) i := by
  calc (d : ℚ) * n = ∑ _i : Fin n, (d : ℚ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ ∑ i : Fin n, ∑ j : Fin m, infAt (fun x => sgn (f j x)) i :=
        Finset.sum_le_sum fun i _ => sum_infAt_ge f hdist i

/-- 总影响度的 Fourier 度数写法：`∑_i Inf_i(f) = ∑_S |S| f̂(S)^2`。 -/
lemma sum_infAt_eq_degree (f : Fin m → (Fin n → Bool) → Bool) :
    (∑ i : Fin n, ∑ j : Fin m, infAt (fun x => sgn (f j x)) i)
      = ∑ j : Fin m, ∑ S : Finset (Fin n),
          (S.card : ℚ) * fhat (fun x => sgn (f j x)) S ^ 2 := by
  simp_rw [infAt_eq_sum_fhat]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter]
  have hfilter : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by
    ext i
    simp
  rw [hfilter, Finset.sum_const, nsmul_eq_mul]

/-! ## 4. 能量界、总高阶能量下界与 `J_2` 上界 -/

/-- 单函数的度数加权能量界：`∑_S |S| f̂(S)^2 ≤ 2·lowEnergy f + n·highEnergy f`。 -/
lemma sum_degree_mul_le (f : (Fin n → Bool) → ℚ) :
    (∑ S : Finset (Fin n), (S.card : ℚ) * fhat f S ^ 2)
      ≤ 2 * lowEnergy f + (n : ℚ) * highEnergy f := by
  have hpoint : ∀ S : Finset (Fin n),
      (S.card : ℚ) * fhat f S ^ 2
        ≤ (if S.card ≤ 2 then 2 * fhat f S ^ 2 else 0)
          + (if 3 ≤ S.card then (n : ℚ) * fhat f S ^ 2 else 0) := by
    intro S
    have hcard : S.card ≤ n := by
      have := Finset.card_le_univ S
      simpa using this
    have hsq : 0 ≤ fhat f S ^ 2 := sq_nonneg _
    by_cases h2 : S.card ≤ 2
    · have h3 : ¬ 3 ≤ S.card := by omega
      simp only [h2, h3, ite_true, ite_false, add_zero]
      have hc : (S.card : ℚ) ≤ 2 := by exact_mod_cast h2
      nlinarith
    · have h3 : 3 ≤ S.card := by omega
      simp only [h2, h3, ite_true, ite_false, zero_add]
      have hc : (S.card : ℚ) ≤ (n : ℚ) := by exact_mod_cast hcard
      nlinarith
  calc (∑ S : Finset (Fin n), (S.card : ℚ) * fhat f S ^ 2)
      ≤ ∑ S : Finset (Fin n),
          ((if S.card ≤ 2 then 2 * fhat f S ^ 2 else 0)
            + (if 3 ≤ S.card then (n : ℚ) * fhat f S ^ 2 else 0)) :=
        Finset.sum_le_sum fun S _ => hpoint S
    _ = 2 * lowEnergy f + (n : ℚ) * highEnergy f := by
        unfold lowEnergy highEnergy
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases h2 : S.card ≤ 2 <;> by_cases h3 : 3 ≤ S.card <;> simp [h2, h3]

/-- 关键能量不等式：`d·n ≤ 2m + (n−2)·H`。 -/
theorem joint_energy_ineq (f : Fin m → (Fin n → Bool) → Bool)
    (hdist : ∀ (i : Fin n) (x : Fin n → Bool),
      d ≤ (Finset.univ.filter (fun j : Fin m => f j x ≠ f j (flip i x))).card) :
    (d : ℚ) * n ≤ 2 * (m : ℚ)
      + ((n : ℚ) - 2) * (∑ j : Fin m, highEnergy (fun x => sgn (f j x))) := by
  set H : ℚ := ∑ j : Fin m, highEnergy (fun x => sgn (f j x)) with hH
  have h1 : (d : ℚ) * n ≤ ∑ j : Fin m, ∑ S : Finset (Fin n),
      (S.card : ℚ) * fhat (fun x => sgn (f j x)) S ^ 2 := by
    have h := total_influence_ge f hdist
    rwa [sum_infAt_eq_degree] at h
  have h2 : (∑ j : Fin m, ∑ S : Finset (Fin n),
      (S.card : ℚ) * fhat (fun x => sgn (f j x)) S ^ 2)
      ≤ ∑ j : Fin m, (2 * lowEnergy (fun x => sgn (f j x))
          + (n : ℚ) * highEnergy (fun x => sgn (f j x))) :=
    Finset.sum_le_sum fun j _ => sum_degree_mul_le (fun x => sgn (f j x))
  have h3 : (∑ j : Fin m, (2 * lowEnergy (fun x => sgn (f j x))
        + (n : ℚ) * highEnergy (fun x => sgn (f j x))))
      = 2 * (∑ j : Fin m, lowEnergy (fun x => sgn (f j x))) + (n : ℚ) * H := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hH]
  have hlow : (∑ j : Fin m, lowEnergy (fun x => sgn (f j x))) = (m : ℚ) - H := by
    have htot : (∑ j : Fin m,
        (lowEnergy (fun x => sgn (f j x)) + highEnergy (fun x => sgn (f j x)))) = (m : ℚ) := by
      have heps : ∀ j : Fin m, ∀ x : Fin n → Bool, (sgn (f j x)) ^ 2 = 1 := by
        intro j x
        cases f j x <;> norm_num [sgn]
      simp_rw [lowEnergy_add_highEnergy _ (fun x => heps _ x)]
      simp
    rw [Finset.sum_add_distrib] at htot
    rw [hH]
    linarith
  rw [h3, hlow] at h2
  rw [hH]
  have h4 : 2 * ((m : ℚ) - H) + (n : ℚ) * H = 2 * (m : ℚ) + ((n : ℚ) - 2) * H := by ring
  linarith

/-- 主定理：总高阶能量下界 `H ≥ (d·n − 2m)/(n−2)`。 -/
theorem joint_highEnergy_ge (hn : 2 ≤ n) (f : Fin m → (Fin n → Bool) → Bool)
    (hdist : ∀ (i : Fin n) (x : Fin n → Bool),
      d ≤ (Finset.univ.filter (fun j : Fin m => f j x ≠ f j (flip i x))).card) :
    ((d : ℚ) * n - 2 * (m : ℚ)) / ((n : ℚ) - 2)
      ≤ ∑ j : Fin m, highEnergy (fun x => sgn (f j x)) := by
  have h := joint_energy_ineq f hdist
  rcases Nat.eq_or_lt_of_le hn with h2 | h2
  · -- 边界情形 `n = 2`：分母为零，左边为 `0`；只需 `H ≥ 0`
    subst h2
    have hHnonneg : (0 : ℚ) ≤ ∑ j : Fin m, highEnergy (fun x => sgn (f j x)) := by
      refine Finset.sum_nonneg fun j _ => ?_
      unfold highEnergy
      refine Finset.sum_nonneg fun S _ => ?_
      by_cases hc : 3 ≤ S.card <;> simp [hc, sq_nonneg]
    have hz : ((2 : ℕ) : ℚ) - 2 = 0 := by norm_num
    rw [hz, div_zero]
    exact hHnonneg
  · have hden : (0 : ℚ) < (n : ℚ) - 2 := by
      have h2' : (2 : ℚ) < (n : ℚ) := by exact_mod_cast h2
      linarith
    rw [div_le_iff₀ hden, mul_comm]
    linarith

/-- 187 位联合双射版：`E_high ≥ 51/185`。 -/
theorem joint_highEnergy_ge_187
    (f : Fin 255 → (Fin 187 → Bool) → Bool)
    (hdist : ∀ (i : Fin 187) (x : Fin 187 → Bool),
      3 ≤ (Finset.univ.filter (fun j : Fin 255 => f j x ≠ f j (flip i x))).card) :
    (51 : ℚ) / 185 ≤ ∑ j : Fin 255, highEnergy (fun x => sgn (f j x)) := by
  have h := joint_highEnergy_ge (n := 187) (m := 255) (d := 3) (by norm_num) f hdist
  norm_num at h
  exact h

/-- 联合双射版 `J_2` 得分：`J2Joint = 7 + (49/64)·∑_j lowEnergy_j`。 -/
def J2Joint (n m : ℕ) (f : Fin m → (Fin n → Bool) → Bool) : ℚ :=
  7 + (49 / 64) * ∑ j : Fin m, lowEnergy (fun x => sgn (f j x))

/-- `J2Joint` 用总高阶能量表示：`J2Joint = 7 + (49/64)·(m − H)`。 -/
theorem J2Joint_eq (f : Fin m → (Fin n → Bool) → Bool) :
    J2Joint n m f
      = 7 + (49 / 64) * ((m : ℚ) - ∑ j : Fin m, highEnergy (fun x => sgn (f j x))) := by
  unfold J2Joint
  congr 1
  have htot : (∑ j : Fin m,
      (lowEnergy (fun x => sgn (f j x)) + highEnergy (fun x => sgn (f j x)))) = (m : ℚ) := by
    have heps : ∀ j : Fin m, ∀ x : Fin n → Bool, (sgn (f j x)) ^ 2 = 1 := by
      intro j x
      cases f j x <;> norm_num [sgn]
    simp_rw [lowEnergy_add_highEnergy _ (fun x => heps _ x)]
    simp
  rw [Finset.sum_add_distrib] at htot
  linarith

/-- 187 位联合双射的 `J_2` 上界：`J2Joint ≤ 597989/2960`。 -/
theorem joint_J2_le_187
    (f : Fin 255 → (Fin 187 → Bool) → Bool)
    (hdist : ∀ (i : Fin 187) (x : Fin 187 → Bool),
      3 ≤ (Finset.univ.filter (fun j : Fin 255 => f j x ≠ f j (flip i x))).card) :
    J2Joint 187 255 f ≤ 597989 / 2960 := by
  have hH := joint_highEnergy_ge_187 f hdist
  rw [J2Joint_eq (n := 187) (m := 255) f]
  have hcoef : (0 : ℚ) ≤ 49 / 64 := by norm_num
  have hinside : (255 : ℚ) - ∑ j : Fin 255, highEnergy (fun x => sgn (f j x)) ≤ 255 - 51 / 185 := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hinside hcoef
  have hval : (7 : ℚ) + 49 / 64 * (255 - 51 / 185) = 597989 / 2960 := by norm_num
  linarith

/-- 实例化常数核对：`(3·187 − 2·255)/(187−2) = 51/185`，`7 + (49/64)(255 − 51/185) = 597989/2960`。 -/
theorem joint_arithmetic :
    (3 * 187 - 2 * 255 : ℕ) = 51 ∧
    (187 - 2 : ℕ) = 185 ∧
    (7 : ℚ) + (49 / 64) * (255 - 51 / 185) = 597989 / 2960 ∧
    (597989 / 2960 : ℚ) = 202 + 69 / 2960 ∧
    (51 : ℚ) / 185 < 15 / 49 ∧
    (15 / 49 : ℚ) - 51 / 185 = 276 / 9065 := by
  norm_num

/-! ## 5. 码级实例化：Code15 的 15 位 Hamming 码 -/

/-- 两个 15 位字在坐标上的 Hamming 距离（`Code15.coord` 版本）。 -/
def wordDist (W W' : Word15) : ℕ :=
  (Finset.univ.filter (fun c : Fin 15 => coord W c ≠ coord W' c)).card

/-- 两个不同码字（`syndrome = 0`）的 Hamming 距离至少为 3。 -/
lemma code15_codeword_dist_ge3 (W W' : Word15) (hW : syn W = 0) (hW' : syn W' = 0)
    (hne : W ≠ W') : 3 ≤ wordDist W W' := by
  set T : Finset (Fin 15) := Finset.univ.filter (fun c => coord W c ≠ coord W' c) with hT
  by_contra hlt
  have hTle : T.card ≤ 2 := by
    have hlt' : wordDist W W' < 3 := not_le.mp hlt
    simp only [wordDist] at hlt'
    rw [← hT] at hlt'
    omega
  have hbit : ∀ a b : Bool, bitVal a + bitVal b = if a = b then (0 : ZMod 2) else 1 := by
    intro a b
    cases a <;> cases b <;> decide
  have hzero : ∀ i : Fin 4, (∑ c ∈ T, colVec c i) = 0 := by
    intro i
    have hx : synVec (bits W + bits W') = 0 := by
      rw [synVec_add]
      change syn W + syn W' = 0
      rw [hW, hW', add_zero]
    have hi := congrFun hx i
    simp only [synVec, Pi.zero_apply] at hi
    have hterm : ∀ c : Fin 15, (bits W + bits W') c * colVec c i
        = if c ∈ T then colVec c i else 0 := by
      intro c
      simp only [Pi.add_apply, bits]
      rw [hbit]
      by_cases hc : coord W c = coord W' c
      · have hcT : c ∉ T := by rw [hT]; simp [hc]
        rw [ite_eq_left hc, ite_eq_right hcT, zero_mul]
      · have hcT : c ∈ T := by rw [hT]; simp [hc]
        rw [ite_eq_right hc, ite_eq_left hcT, one_mul]
    simp_rw [hterm] at hi
    rw [Finset.sum_ite_mem] at hi
    simpa using hi
  have hempty : T = ∅ := by
    by_contra hneT
    have hpos : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hneT)
    have hcard : T.card = 1 ∨ T.card = 2 := by omega
    rcases hcard with h1 | h2
    · obtain ⟨c0, hc0⟩ := Finset.card_eq_one.mp h1
      have hne0 : colVec c0 ≠ 0 := colVec_ne_zero c0
      obtain ⟨i, hi⟩ : ∃ i : Fin 4, colVec c0 i ≠ 0 := by
        by_contra h
        have hall : ∀ i, colVec c0 i = 0 := by
          intro i
          by_contra hi
          exact h ⟨i, hi⟩
        exact hne0 (funext hall)
      have h0 := hzero i
      rw [hc0, Finset.sum_singleton] at h0
      exact hi h0
    · obtain ⟨c0, c1, hc01, hc01eq⟩ := Finset.card_eq_two.mp h2
      have heq : colVec c0 = colVec c1 := by
        funext i
        have h0 := hzero i
        rw [hc01eq, Finset.sum_pair hc01] at h0
        exact (add_eq_zero_iff_eq_zmod2 _ _).mp h0
      exact hc01 (colVec_inj heq)
  have hWW' : W = W' := by
    apply coord_ext
    intro c
    by_contra hc
    have hcT : c ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
    rw [hempty] at hcT
    simp at hcT
  exact hne hWW'

/-- 联合双射的 255 个坐标函数：把 `Fin 255` 拆成 `(标签 b, 坐标 r)`，
第 `(b, r)` 个坐标函数是 `x ↦ coord (decode (Φ x b)) r`。 -/
def jointBit (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) (j : Fin 255)
    (x : Fin 187 → Bool) : Bool :=
  let br : Fin 17 × Fin 15 := finProdFinEquiv.symm j
  coord (decode (Φ x br.1)) br.2

lemma jointBit_pair (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (b : Fin 17) (r : Fin 15) (x : Fin 187 → Bool) :
    jointBit Φ (finProdFinEquiv (b, r)) x = coord (decode (Φ x b)) r := by
  simp [jointBit]

/-- 翻转任一输入位至少改变 3 个坐标函数（距离条件 `hdist`，`d = 3`）。 -/
lemma jointBit_hdist (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) :
    ∀ (i : Fin 187) (x : Fin 187 → Bool),
      3 ≤ (Finset.univ.filter (fun j : Fin 255 => jointBit Φ j x ≠ jointBit Φ j (flip i x))).card := by
  intro i x
  have hxne : flip i x ≠ x := flip_ne i x
  have hΦne : Φ x ≠ Φ (flip i x) := fun h => hxne (Φ.injective h).symm
  obtain ⟨b, hb⟩ : ∃ b : Fin 17, Φ x b ≠ Φ (flip i x) b := by
    by_contra h
    have hall : ∀ b : Fin 17, Φ x b = Φ (flip i x) b := by
      intro b
      by_contra hb
      exact h ⟨b, hb⟩
    exact hΦne (funext hall)
  let a : Fin 2048 := Φ x b
  let a' : Fin 2048 := Φ (flip i x) b
  have hane : a ≠ a' := hb
  have hdec_ne : decode a ≠ decode a' := by
    intro h
    apply hane
    have h1 := congrArg labelOf h
    rw [labelOf_decode, labelOf_decode] at h1
    exact h1
  have h3 := code15_codeword_dist_ge3 (decode a) (decode a') (syn_decode a) (syn_decode a') hdec_ne
  let T : Finset (Fin 15) := Finset.univ.filter (fun r => coord (decode a) r ≠ coord (decode a') r)
  have hTcard : 3 ≤ T.card := by simpa [wordDist, T] using h3
  let g : Fin 15 → Fin 255 := fun r => finProdFinEquiv (b, r)
  have hg_inj : Function.Injective g := by
    intro r1 r2 h
    have h' := finProdFinEquiv.injective h
    exact congrArg Prod.snd h'
  have hsub : T.image g ⊆
      Finset.univ.filter (fun j : Fin 255 => jointBit Φ j x ≠ jointBit Φ j (flip i x)) := by
    intro j hj
    rw [Finset.mem_image] at hj
    obtain ⟨r, hr, rfl⟩ := hj
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [jointBit_pair, jointBit_pair]
    exact (Finset.mem_filter.mp hr).2
  calc 3 ≤ T.card := hTcard
    _ = (T.image g).card := (Finset.card_image_of_injective T hg_inj).symm
    _ ≤ (Finset.univ.filter (fun j : Fin 255 =>
          jointBit Φ j x ≠ jointBit Φ j (flip i x))).card := Finset.card_le_card hsub

/-- 任意 187 位联合双射：`E_high ≥ 51/185`（无条件机检）。 -/
theorem joint_bijection_highEnergy_ge
    (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) :
    (51 : ℚ) / 185 ≤ ∑ j : Fin 255, highEnergy (fun x => sgn (jointBit Φ j x)) :=
  joint_highEnergy_ge_187 (jointBit Φ) (jointBit_hdist Φ)

/-- 任意 187 位联合双射：`J_2 ≤ 597989/2960`（无条件机检）。 -/
theorem joint_bijection_J2_le
    (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) :
    J2Joint 187 255 (jointBit Φ) ≤ 597989 / 2960 :=
  joint_J2_le_187 (jointBit Φ) (jointBit_hdist Φ)

/-- 展开 `J2Joint` 的写法：`7 + (49/64)·∑_j lowEnergy_j ≤ 597989/2960`。 -/
theorem joint_bijection_J2_le_expanded
    (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) :
    (7 : ℚ) + (49 / 64) * ∑ j : Fin 255, lowEnergy (fun x => sgn (jointBit Φ j x)) ≤ 597989 / 2960 :=
  joint_bijection_J2_le Φ

end ReadoutJoint

/- 便于入口与审计直接以 `MathlibEnv.V6R22.<name>` 引用主声明。 -/
export ReadoutJoint (
  parseval_self lowEnergy_add_highEnergy infAt_eq_sum_fhat infAt_eq_sum_fhat_filter
  sum_infAt_eq_filter sum_infAt_eq_degree total_influence_ge sum_degree_mul_le
  joint_energy_ineq joint_highEnergy_ge joint_highEnergy_ge_187
  J2Joint J2Joint_eq joint_J2_le_187 joint_arithmetic
  code15_codeword_dist_ge3 jointBit jointBit_pair jointBit_hdist
  joint_bijection_highEnergy_ge joint_bijection_J2_le joint_bijection_J2_le_expanded)

end MathlibEnv.V6R22
