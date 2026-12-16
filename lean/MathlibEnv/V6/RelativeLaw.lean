/-
# MathlibEnv.V6.RelativeLaw

Q7（共用参照值）核心 Lean 内容（d = 2，精确 ℚ）。

模型：从同一分布独立有放回抽取 `X_i ∈ F_2^2`（状态用 `Side 2 = Fin 2 → Bool`
表示），只能读逐位异或差。两个世界
`P = (7,3,3,3)/16`、`Q = (1,5,5,5)/16`（按 `00,01,10,11` 排序）。

* `q7_single_edge_law`：两世界单边（一对样本的异或差）分布都是 `(19,15,15,15)/64`；
* `q7_independent_pairs_same`：独立抽样时任意多条边的联合分布两世界相同（含两条边的
  16 值联合表），即"独立抽样不可区分"；
* `q7_shared_reference_third_moment`：共用一份参照时两条边同时为 0 的概率
  `∑_x w(x)^3`，P 为 `53/512`、Q 为 `47/512`；
* `q7_shared_reference_separates`：由上一条给出精确判别准则：两世界的单组联合分布不同，
  且只给一次组抽样时任何检验的两侧误差之和至少 `247/256`（TV 距离 `9/256`），
  该下界由似然比检验达到。

## Q7b（第 7 节）：频谱条件的线性代数核心

`R = ker(c ↦ ∑ c_a·a)`、`R_{≤m}` = 重量 ≤ m 的关系张成的空间。已证：
`R_{≤m} = R` **当且仅当**"所有与 `D_m` 相容的符号扰动（`q7bSignsCompatible`）都是平移
（`b_a = a·t`）"；并给出 `R_{≤m} ≠ R` 时非平移符号扰动的存在性。
`D_m` 与"频域乘积条件"的等价性（Fourier 展开/补零/正概率实现）为纸面接口，见 RESULT.md。
-/
import MathlibEnv.V6.Core

set_option maxHeartbeats 2000000

open Finset
open scoped BigOperators

namespace MathlibEnv.V6

/-! ## 1. 状态空间：逐位异或与两个世界 -/

/-- `Side n` 上的逐位异或。 -/
def q7xor {n : ℕ} (x y : Side n) : Side n := fun i => Bool.xor (x i) (y i)

/-- `Side n` 的零向量（全 `false`）。 -/
def q7zero {n : ℕ} : Side n := fun _ => false

/-- `d = 2` 的状态按 `00,01,10,11` 排序的编码。 -/
def q7enc : Fin 4 → Side 2 :=
  ![![false, false], ![false, true], ![true, false], ![true, true]]

/-- `q7enc` 的逆编码（把任意状态映回 `0,1,2,3`）。 -/
def q7dec (x : Side 2) : Fin 4 :=
  if x 0 then (if x 1 then 3 else 2) else (if x 1 then 1 else 0)

theorem q7enc_injective : Function.Injective q7enc := by decide

theorem q7enc_surjective : Function.Surjective q7enc := by decide

theorem q7enc_bijective : Function.Bijective q7enc :=
  ⟨q7enc_injective, q7enc_surjective⟩

theorem q7dec_enc (k : Fin 4) : q7dec (q7enc k) = k := by
  revert k
  decide

theorem q7enc_zero : q7enc 0 = q7zero := by decide

/-- 把 `Side 2` 上的有限和改写成 `Fin 4` 上的和（`q7enc` 是双射）。 -/
theorem q7sum_side2 (f : Side 2 → ℚ) :
    (∑ x : Side 2, f x) = ∑ k : Fin 4, f (q7enc k) :=
  (q7enc_bijective.sum_comp f).symm

theorem q7xor_zero {n : ℕ} (x : Side n) : q7xor x (q7zero : Side n) = x := by
  funext i
  simp [q7xor, q7zero]

/-- 世界 `P = (7,3,3,3)/16`。 -/
def q7P (x : Side 2) : ℚ := if x 0 || x 1 then 3 / 16 else 7 / 16

/-- 世界 `Q = (1,5,5,5)/16`。 -/
def q7Q (x : Side 2) : ℚ := if x 0 || x 1 then 5 / 16 else 1 / 16

theorem q7P_nonneg (x : Side 2) : 0 ≤ q7P x := by
  unfold q7P
  split_ifs <;> norm_num

theorem q7Q_nonneg (x : Side 2) : 0 ≤ q7Q x := by
  unfold q7Q
  split_ifs <;> norm_num

theorem q7P_sum : (∑ x : Side 2, q7P x) = 1 := by
  rw [q7sum_side2, Fin.sum_univ_four]
  norm_num [q7P, q7enc]

theorem q7Q_sum : (∑ x : Side 2, q7Q x) = 1 := by
  rw [q7sum_side2, Fin.sum_univ_four]
  norm_num [q7Q, q7enc]

/-- 两世界的权重都是概率向量。（原始量词：非负 + 总质量 1。） -/
theorem q7_isPMF :
    ((∀ x : Side 2, 0 ≤ q7P x) ∧ (∑ x : Side 2, q7P x) = 1) ∧
    ((∀ x : Side 2, 0 ≤ q7Q x) ∧ (∑ x : Side 2, q7Q x) = 1) :=
  ⟨⟨q7P_nonneg, q7P_sum⟩, ⟨q7Q_nonneg, q7Q_sum⟩⟩

/-! ## 2. 单边读出（一对样本的异或差） -/

/-- 单边读出：两个独立同分布样本的异或差为 `z` 的概率。 -/
def q7Edge (w : Side 2 → ℚ) (z : Side 2) : ℚ :=
  ∑ x : Side 2, w x * w (q7xor x z)

theorem q7_edge_law_P (z : Side 2) :
    q7Edge q7P z = if q7dec z = 0 then 19 / 64 else 15 / 64 := by
  obtain ⟨k, rfl⟩ := q7enc_surjective z
  rw [q7dec_enc k]
  fin_cases k
  all_goals
    simp only [q7Edge, q7sum_side2, Fin.sum_univ_four]
    norm_num [q7P, q7enc, q7xor]

theorem q7_edge_law_Q (z : Side 2) :
    q7Edge q7Q z = if q7dec z = 0 then 19 / 64 else 15 / 64 := by
  obtain ⟨k, rfl⟩ := q7enc_surjective z
  rw [q7dec_enc k]
  fin_cases k
  all_goals
    simp only [q7Edge, q7sum_side2, Fin.sum_univ_four]
    norm_num [q7Q, q7enc, q7xor]

/-- **Q7a 单边分布**：两世界的单边读出分布都是 `(19,15,15,15)/64`。
（`q7dec z = 0` 当且仅当 `z` 是零差；`q7dec` 是 `q7enc` 的逆编码。） -/
theorem q7_single_edge_law :
    (∀ z : Side 2, q7Edge q7P z = if q7dec z = 0 then 19 / 64 else 15 / 64) ∧
    (∀ z : Side 2, q7Edge q7Q z = if q7dec z = 0 then 19 / 64 else 15 / 64) :=
  ⟨q7_edge_law_P, q7_edge_law_Q⟩

/-- **Q7a 单边分布的显式 4 值表**：`(19,15,15,15)/64`（两世界相同）。 -/
theorem q7_single_edge_law_table :
    q7Edge q7P (q7enc 0) = 19 / 64 ∧ q7Edge q7P (q7enc 1) = 15 / 64 ∧
    q7Edge q7P (q7enc 2) = 15 / 64 ∧ q7Edge q7P (q7enc 3) = 15 / 64 ∧
    q7Edge q7Q (q7enc 0) = 19 / 64 ∧ q7Edge q7Q (q7enc 1) = 15 / 64 ∧
    q7Edge q7Q (q7enc 2) = 15 / 64 ∧ q7Edge q7Q (q7enc 3) = 15 / 64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [q7Edge, q7sum_side2, Fin.sum_univ_four]
     norm_num [q7P, q7Q, q7enc, q7xor])

/-- 两世界的单边分布逐点相同。 -/
theorem q7_edge_same (z : Side 2) : q7Edge q7P z = q7Edge q7Q z := by
  rw [q7_edge_law_P z, q7_edge_law_Q z]

/-! ## 3. 独立抽样：两条边（乃至任意多条边）的联合分布两世界相同 -/

/-- 两条边（来自两组互不相交的独立样本）的联合分布：乘积。 -/
def q7Pair (w : Side 2 → ℚ) (a b : Side 2) : ℚ := q7Edge w a * q7Edge w b

/-- 任意有限多条边（每条来自一组独立样本）的联合分布：乘积。 -/
def q7EdgeVec (w : Side 2 → ℚ) : List (Side 2) → ℚ
  | [] => 1
  | z :: l => q7Edge w z * q7EdgeVec w l

/-- **Q7a 独立抽样不可区分**：对任意有限条独立边，两世界的联合分布相同；
两条边时给出 16 值联合表（`00` 边一处 `361/4096`、恰一条零边 `285/4096`、
其余 `225/4096`）。独立抽多少对都无法判断来自哪个世界。 -/
theorem q7_independent_pairs_same :
    (∀ l : List (Side 2), q7EdgeVec q7P l = q7EdgeVec q7Q l) ∧
    (∀ a b : Side 2, q7Pair q7P a b = q7Pair q7Q a b) ∧
    (∀ a b : Side 2, q7Pair q7P a b =
      if q7dec a = 0 then (if q7dec b = 0 then 361 / 4096 else 285 / 4096)
      else (if q7dec b = 0 then 285 / 4096 else 225 / 4096)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
        show q7Edge q7P a * q7EdgeVec q7P t = q7Edge q7Q a * q7EdgeVec q7Q t
        rw [q7_edge_same a, ih]
  · intro a b
    simp [q7Pair, q7_edge_same a, q7_edge_same b]
  · intro a b
    obtain ⟨ka, rfl⟩ := q7enc_surjective a
    obtain ⟨kb, rfl⟩ := q7enc_surjective b
    rw [q7dec_enc ka, q7dec_enc kb]
    fin_cases ka <;> fin_cases kb <;>
      (simp only [q7Pair, q7Edge, q7sum_side2, Fin.sum_univ_four]
       norm_num [q7P, q7enc, q7xor])

/-! ## 4. 共用一份参照：三条边（`X1⊕X2` 与 `X1⊕X3`） -/

/-- 共用参照：3 个独立样本，读 `(X1⊕X2, X1⊕X3)` 的联合分布。 -/
def q7Triple (w : Side 2 → ℚ) (z : Side 2 × Side 2) : ℚ :=
  ∑ x : Side 2, w x * w (q7xor x z.1) * w (q7xor x z.2)

/-- 共用参照时两条边同时为零的通道：对任意权重等于 `∑_x w(x)^3`。 -/
theorem q7Triple_zero (w : Side 2 → ℚ) :
    q7Triple w (q7enc 0, q7enc 0) = ∑ x : Side 2, w x ^ 3 := by
  rw [q7enc_zero]
  simp only [q7Triple]
  calc ∑ x : Side 2, w x * w (q7xor x q7zero) * w (q7xor x q7zero)
      = ∑ x : Side 2, w x * w x * w x := by
        apply Finset.sum_congr rfl
        intro x _
        rw [q7xor_zero]
    _ = ∑ x : Side 2, w x ^ 3 := by
        apply Finset.sum_congr rfl
        intro x _
        ring

/-- **Q7a 共参照三阶矩**：两条边同时为零的概率 `∑_x w(x)^3`，
P 为 `53/512`、Q 为 `47/512`。 -/
theorem q7_shared_reference_third_moment :
    q7Triple q7P (q7enc 0, q7enc 0) = 53 / 512 ∧
    q7Triple q7Q (q7enc 0, q7enc 0) = 47 / 512 ∧
    q7Triple q7P (q7enc 0, q7enc 0) = ∑ x : Side 2, q7P x ^ 3 ∧
    q7Triple q7Q (q7enc 0, q7enc 0) = ∑ x : Side 2, q7Q x ^ 3 := by
  have hP := q7Triple_zero q7P
  have hQ := q7Triple_zero q7Q
  refine ⟨?_, ?_, hP, hQ⟩
  · rw [hP, q7sum_side2, Fin.sum_univ_four]
    norm_num [q7P, q7enc]
  · rw [hQ, q7sum_side2, Fin.sum_univ_four]
    norm_num [q7Q, q7enc]

/-- 两世界的共参照边联合分布不同（见证：两条边同时为零，`53/512 ≠ 47/512`）。 -/
theorem q7_triple_law_distinct :
    q7Triple q7P (q7enc 0, q7enc 0) ≠ q7Triple q7Q (q7enc 0, q7enc 0) := by
  rw [q7_shared_reference_third_moment.1, q7_shared_reference_third_moment.2.1]
  norm_num

/-- 两世界共参照联合分布的逐点最小值之和 `∑_z min(P(z), Q(z)) = 1 - TV = 247/256`
（TV 距离 `9/256`）。 -/
theorem q7_min_law_sum :
    (∑ z : Side 2 × Side 2, min (q7Triple q7P z) (q7Triple q7Q z)) = 247 / 256 := by
  rw [Fintype.sum_prod_type]
  simp only [q7Triple, q7sum_side2, Fin.sum_univ_four]
  norm_num [q7P, q7Q, q7enc, q7xor]

/-- 逐点线性下界：`0 ≤ φ ≤ 1` 时 `min p q ≤ p(1-φ) + qφ`。 -/
theorem q7_pointwise_min_bound {p q φ : ℚ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) :
    min p q ≤ p * (1 - φ) + q * φ := by
  have h1' : 0 ≤ 1 - φ := by linarith
  calc min p q = min p q * (1 - φ) + min p q * φ := by ring
    _ ≤ p * (1 - φ) + q * φ := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (min_le_left p q) h1'
        · exact mul_le_mul_of_nonneg_right (min_le_right p q) h0

/-- 似然比检验：`P` 的似然不小于 `Q` 时接受 `P`（返回 1）。 -/
def q7LR (z : Side 2 × Side 2) : ℚ :=
  if q7Triple q7Q z < q7Triple q7P z then 1 else 0

/-- **Q7a 判别准则**：给定一次组抽样（一个共参照三元组），任何检验（把 16 值联合
分布映到 `[0,1]` 的随机化接受概率 `φ`）的两侧误差之和至少 `247/256`；似然比检验
达到该下界。即：单组抽样下两世界几乎不可区分（与独立抽样"完全不可区分"不同，
这里 TV 距离 `9/256 > 0`，重复抽组可分开）。 -/
theorem q7_shared_reference_separates :
    q7Triple q7P (q7enc 0, q7enc 0) ≠ q7Triple q7Q (q7enc 0, q7enc 0) ∧
    (∀ φ : Side 2 × Side 2 → ℚ, (∀ z, 0 ≤ φ z) → (∀ z, φ z ≤ 1) →
      (247 / 256 : ℚ) ≤ ∑ z : Side 2 × Side 2,
        (q7Triple q7P z * (1 - φ z) + q7Triple q7Q z * φ z)) ∧
    (∑ z : Side 2 × Side 2,
        (q7Triple q7P z * (1 - q7LR z) + q7Triple q7Q z * q7LR z)) = 247 / 256 := by
  refine ⟨q7_triple_law_distinct, ?_, ?_⟩
  · intro φ hφ0 hφ1
    calc (247 / 256 : ℚ)
        = ∑ z : Side 2 × Side 2, min (q7Triple q7P z) (q7Triple q7Q z) :=
          q7_min_law_sum.symm
      _ ≤ ∑ z : Side 2 × Side 2,
            (q7Triple q7P z * (1 - φ z) + q7Triple q7Q z * φ z) := by
          apply Finset.sum_le_sum
          intro z _
          exact q7_pointwise_min_bound (hφ0 z) (hφ1 z)
  · have hLR0 : ∀ z, 0 ≤ q7LR z := by
      intro z
      unfold q7LR
      split_ifs <;> norm_num
    have hLR1 : ∀ z, q7LR z ≤ 1 := by
      intro z
      unfold q7LR
      split_ifs <;> norm_num
    have hsum : (∑ z : Side 2 × Side 2,
          (q7Triple q7P z * (1 - q7LR z) + q7Triple q7Q z * q7LR z))
        = ∑ z : Side 2 × Side 2, min (q7Triple q7P z) (q7Triple q7Q z) := by
      apply Finset.sum_congr rfl
      intro z _
      unfold q7LR
      by_cases hz : q7Triple q7Q z < q7Triple q7P z
      · rw [ite_eq_left hz, min_eq_right (le_of_lt hz)]
        ring
      · rw [ite_eq_right hz, min_eq_left (not_lt.mp hz)]
        ring
    rw [hsum, q7_min_law_sum]

/-- **Q7a 存在性形式**：存在只用一次组抽样的检验，其两侧误差之和恰为下界 `247/256`
（即似然比检验 `.q7LR`）。 -/
theorem q7_shared_reference_test_exists :
    ∃ φ : Side 2 × Side 2 → ℚ, (∀ z, 0 ≤ φ z) ∧ (∀ z, φ z ≤ 1) ∧
      (∑ z : Side 2 × Side 2,
        (q7Triple q7P z * (1 - φ z) + q7Triple q7Q z * φ z)) = 247 / 256 := by
  refine ⟨q7LR, ?_, ?_, ?_⟩
  · intro z
    unfold q7LR
    split_ifs <;> norm_num
  · intro z
    unfold q7LR
    split_ifs <;> norm_num
  · exact q7_shared_reference_separates.2.2

/-! ## 5. 独立抽样联合分布的采样核验（四重样本和 = 乘积） -/

theorem q7xor_cancel {n : ℕ} (x y : Side n) : q7xor x (q7xor x y) = y := by
  funext i
  cases hx : x i <;> cases hy : y i <;> simp [q7xor, hx, hy]

theorem q7xor_eq_iff {n : ℕ} (x y a : Side n) : q7xor x y = a ↔ y = q7xor x a := by
  constructor
  · intro h
    calc y = q7xor x (q7xor x y) := (q7xor_cancel x y).symm
      _ = q7xor x a := by rw [h]
  · intro h
    rw [h, q7xor_cancel]

/-- 固定 `x` 后，条件 `q7xor x y = a` 在 `y = q7xor x a` 处唯一取真：
`∑_y [q7xor x y = a] f y = f (q7xor x a)`。 -/
theorem q7indicator_sum (x a : Side 2) (f : Side 2 → ℚ) :
    (∑ y : Side 2, (if q7xor x y = a then f y else 0)) = f (q7xor x a) := by
  rw [Finset.sum_eq_single (q7xor x a)]
  · rw [q7xor_cancel x a, ite_eq_left (by rfl : (a : Side 2) = a)]
  · intro b _ hb
    rw [ite_eq_right]
    intro h
    exact hb ((q7xor_eq_iff x b a).mp h)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- 一组两个独立样本的四重（这里二重）采样和等于单边分布 `q7Edge`。 -/
theorem q7double_sum (w : Side 2 → ℚ) (a : Side 2) :
    (∑ x1 : Side 2, ∑ x2 : Side 2,
      (if q7xor x1 x2 = a then w x1 * w x2 else 0)) = q7Edge w a := by
  calc (∑ x1 : Side 2, ∑ x2 : Side 2,
        (if q7xor x1 x2 = a then w x1 * w x2 else 0))
      = ∑ x1 : Side 2, w x1 * (∑ x2 : Side 2,
          (if q7xor x1 x2 = a then w x2 else 0)) := by
        apply Finset.sum_congr rfl
        intro x1 _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x2 _
        by_cases h : q7xor x1 x2 = a
        · rw [ite_eq_left h, ite_eq_left h]
        · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    _ = ∑ x1 : Side 2, w x1 * w (q7xor x1 a) := by
        apply Finset.sum_congr rfl
        intro x1 _
        rw [q7indicator_sum x1 a w]
    _ = q7Edge w a := rfl

/-- **Q7a 联合分布的采样核验**：四个独立样本的采样和（直接按四重和定义，
不预设两组独立）等于两条边分布的乘积 `q7Pair`。 -/
theorem q7_pair_law_of_samples (w : Side 2 → ℚ) (a b : Side 2) :
    (∑ x1 : Side 2, ∑ x2 : Side 2, ∑ x3 : Side 2, ∑ x4 : Side 2,
      (if q7xor x1 x2 = a ∧ q7xor x3 x4 = b
        then w x1 * w x2 * w x3 * w x4 else 0)) = q7Pair w a b := by
  have hfac : ∀ x1 x2 x3 x4 : Side 2,
      (if q7xor x1 x2 = a ∧ q7xor x3 x4 = b
        then w x1 * w x2 * w x3 * w x4 else 0)
      = (if q7xor x1 x2 = a then w x1 * w x2 else 0)
        * (if q7xor x3 x4 = b then w x3 * w x4 else 0) := by
    intro x1 x2 x3 x4
    by_cases h1 : q7xor x1 x2 = a
    · by_cases h2 : q7xor x3 x4 = b
      · simp [h1, h2]
        ring
      · simp [h1, h2]
    · simp [h1]
  simp only [hfac]
  calc (∑ x1 : Side 2, ∑ x2 : Side 2, ∑ x3 : Side 2, ∑ x4 : Side 2,
        (if q7xor x1 x2 = a then w x1 * w x2 else 0)
          * (if q7xor x3 x4 = b then w x3 * w x4 else 0))
      = ∑ x1 : Side 2, ∑ x2 : Side 2,
          ((if q7xor x1 x2 = a then w x1 * w x2 else 0)
            * (∑ x3 : Side 2, ∑ x4 : Side 2,
                (if q7xor x3 x4 = b then w x3 * w x4 else 0))) := by
        apply Finset.sum_congr rfl
        intro x1 _
        apply Finset.sum_congr rfl
        intro x2 _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x3 _
        rw [Finset.mul_sum]
    _ = (∑ x1 : Side 2, ∑ x2 : Side 2,
          (if q7xor x1 x2 = a then w x1 * w x2 else 0))
        * (∑ x3 : Side 2, ∑ x4 : Side 2,
            (if q7xor x3 x4 = b then w x3 * w x4 else 0)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x1 _
        rw [Finset.sum_mul]
    _ = q7Edge w a * q7Edge w b := by
        rw [q7double_sum w a, q7double_sum w b]
    _ = q7Pair w a b := rfl

/-- **Q7a 独立抽样不可区分（采样核验版）**：对任意两条边值 `(a,b)`，四个独立样本的
原始采样和在两世界完全相同（直接对四重和比较，不经过乘积假设）。 -/
theorem q7_pair_law_same_of_samples (a b : Side 2) :
    (∑ x1 : Side 2, ∑ x2 : Side 2, ∑ x3 : Side 2, ∑ x4 : Side 2,
      (if q7xor x1 x2 = a ∧ q7xor x3 x4 = b
        then q7P x1 * q7P x2 * q7P x3 * q7P x4 else 0))
      = ∑ x1 : Side 2, ∑ x2 : Side 2, ∑ x3 : Side 2, ∑ x4 : Side 2,
          (if q7xor x1 x2 = a ∧ q7xor x3 x4 = b
            then q7Q x1 * q7Q x2 * q7Q x3 * q7Q x4 else 0) := by
  rw [q7_pair_law_of_samples q7P a b, q7_pair_law_of_samples q7Q a b]
  exact q7_independent_pairs_same.2.1 a b

/-! ## 6. 三维例（`d = 3`，8 个状态）：3 个样本相同，4 个样本才分开 -/

/-- `Fin 8` 编号状态的最高位起第 `i` 位（`0 ≤ i < 3`）。 -/
def q7bit (k : Fin 8) (i : Fin 3) : ℤ := ((k.val / 2 ^ i.val) % 2 : ℤ)

/-- `F_2^3` 上的坐标符号 `s_i = (-1)^{x_i}`（位为 `0` 取 `+1`，为 `1` 取 `-1`）。 -/
def q7sgn3 (k : Fin 8) (i : Fin 3) : ℤ := 1 - 2 * q7bit k i

/-- 三维世界 P：计数 `8 + s1 + s2 + s3 + s1s2s3`（共 64，除以 64 得权重）。 -/
def q7P3 (k : Fin 8) : ℚ :=
  ((8 + q7sgn3 k 0 + q7sgn3 k 1 + q7sgn3 k 2
      + q7sgn3 k 0 * q7sgn3 k 1 * q7sgn3 k 2 : ℤ) : ℚ) / 64

/-- 三维世界 Q：计数 `8 + s1 + s2 + s3 - s1s2s3`（共 64，除以 64 得权重）。 -/
def q7Q3 (k : Fin 8) : ℚ :=
  ((8 + q7sgn3 k 0 + q7sgn3 k 1 + q7sgn3 k 2
      - q7sgn3 k 0 * q7sgn3 k 1 * q7sgn3 k 2 : ℤ) : ℚ) / 64

/-- 三维例：3 个样本时两世界的三阶矩（两条差同时为零的概率）相同。 -/
theorem q7_three_dim_three_sample_same :
    (∑ k : Fin 8, q7P3 k ^ 3) = ∑ k : Fin 8, q7Q3 k ^ 3 := by
  rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
  norm_num [q7P3, q7Q3, q7sgn3, q7bit]

/-- **Q7a 三维例（余力）**：`d = 3` 时共用一份参照需要 4 个样本：
4 个样本的"三条差同时为零"概率 `∑ w^4` 分别是 `89/32768` 与 `353/131072`，
两者不同；而 3 个样本时相同（上一条）。 -/
theorem q7_three_dim_fourth_moment :
    (∑ k : Fin 8, q7P3 k ^ 4) = 89 / 32768 ∧
    (∑ k : Fin 8, q7Q3 k ^ 4) = 353 / 131072 ∧
    (∑ k : Fin 8, q7P3 k ^ 4) ≠ ∑ k : Fin 8, q7Q3 k ^ 4 := by
  have hP : (∑ k : Fin 8, q7P3 k ^ 4) = 89 / 32768 := by
    rw [Fin.sum_univ_eight]
    norm_num [q7P3, q7sgn3, q7bit]
  have hQ : (∑ k : Fin 8, q7Q3 k ^ 4) = 353 / 131072 := by
    rw [Fin.sum_univ_eight]
    norm_num [q7Q3, q7sgn3, q7bit]
  refine ⟨hP, hQ, ?_⟩
  rw [hP, hQ]
  norm_num


/-! ## Q7b：频谱条件的线性代数核心（探针草稿） -/

/-- 频率空间 `F_2^d`（复用 `MathlibEnv.V4.F2`）。 -/
abbrev q7bV (d : ℕ) : Type := MathlibEnv.V4.F2 d

/-- 支撑集 `S` 上的系数点积 `∑_a c a * b a`。 -/
def q7bDotS (S : Finset (q7bV d)) (c b : S → ZMod 2) : ZMod 2 :=
  ∑ a, c a * b a

theorem q7bDotS_apply (S : Finset (q7bV d)) (c b : S → ZMod 2) :
    q7bDotS S c b = ∑ a, c a * b a := rfl

/-- 把 `b` 视为线性泛函 `c ↦ ∑_a c a * b a`。 -/
def q7bDotLin (S : Finset (q7bV d)) (b : S → ZMod 2) :
    (S → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun c := ∑ a, c a * b a
  map_add' c c' := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring

theorem q7bDotLin_apply (S : Finset (q7bV d)) (b c : S → ZMod 2) :
    q7bDotLin S b c = ∑ a, c a * b a := rfl

/-- 频率映射 `c ↦ ∑_a c a • a`。 -/
def q7bPhi (S : Finset (q7bV d)) : (S → ZMod 2) →ₗ[ZMod 2] q7bV d where
  toFun c := ∑ a : S, c a • (a : q7bV d)
  map_add' c c' := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
    rw [Finset.smul_sum]

theorem q7bPhi_apply (S : Finset (q7bV d)) (c : S → ZMod 2) :
    q7bPhi S c = ∑ a : S, c a • (a : q7bV d) := rfl

/-- 频率关系空间 `R = ker (c ↦ ∑ c_a a)`。 -/
abbrev q7bRel (S : Finset (q7bV d)) : Submodule (ZMod 2) (S → ZMod 2) :=
  LinearMap.ker (q7bPhi S)

/-- 关系的重量（非零系数个数）。 -/
def q7bWeight (S : Finset (q7bV d)) (c : S → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun a : S => c a ≠ 0)).card

/-- `R_{≤m}`：重量至多 `m` 的关系张成的空间。 -/
abbrev q7bRle (S : Finset (q7bV d)) (m : ℕ) : Submodule (ZMod 2) (S → ZMod 2) :=
  Submodule.span (ZMod 2) {c : S → ZMod 2 | c ∈ q7bRel S ∧ q7bWeight S c ≤ m}

/-- `D_m` 相同的显式符号条件：所有重量 ≤ m 的关系都正交于符号向量 `b`。 -/
def q7bSignsCompatible (S : Finset (q7bV d)) (m : ℕ) (b : S → ZMod 2) : Prop :=
  ∀ c : S → ZMod 2, q7bPhi S c = 0 → q7bWeight S c ≤ m → q7bDotS S c b = 0

/-- 标准坐标点积 `∑_i v i * t i`（用于把线性泛函写成"平移 `t`"）。 -/
def q7bDotV (v t : q7bV d) : ZMod 2 :=
  ∑ i, v i * t i

/-- `q7bDotVLin t`：`v ↦ v · t`。 -/
def q7bDotVLin (t : q7bV d) : q7bV d →ₗ[ZMod 2] ZMod 2 where
  toFun v := ∑ i, v i * t i
  map_add' v w := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem q7bDotVLin_apply (t v : q7bV d) : q7bDotVLin t v = q7bDotV v t := rfl

/-! ### 基本引理 -/

theorem q7bRle_le_rel (S : Finset (q7bV d)) (m : ℕ) : q7bRle S m ≤ q7bRel S := by
  rw [q7bRle, Submodule.span_le]
  rintro c ⟨hc, -⟩
  exact hc

theorem q7bDotS_single (S : Finset (q7bV d)) (a : S) (b : S → ZMod 2) :
    q7bDotS S (Pi.single a 1) b = b a := by
  rw [q7bDotS, Finset.sum_eq_single (s := Finset.univ) a]
  · rw [Pi.single_eq_same, one_mul]
  · intro a' _ hne
    rw [Pi.single_eq_of_ne hne, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem q7bPhi_single (S : Finset (q7bV d)) (a : S) :
    q7bPhi S (Pi.single a 1) = (a : q7bV d) := by
  rw [q7bPhi_apply, Finset.sum_eq_single (s := Finset.univ) a]
  · rw [Pi.single_eq_same, one_smul]
  · intro a' _ hne
    rw [Pi.single_eq_of_ne hne, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem q7b_sum_single (S : Finset (q7bV d)) (c : S → ZMod 2) :
    (∑ a : S, c a • Pi.single a (1 : ZMod 2)) = c := by
  funext a'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

theorem q7bDotLin_single (S : Finset (q7bV d)) (a : S) (b : S → ZMod 2) :
    q7bDotLin S b (Pi.single a 1) = b a :=
  q7bDotS_single S a b

theorem q7bDotLin_surjective (S : Finset (q7bV d)) :
    Function.Surjective (q7bDotLin S) := by
  intro ℓ
  refine ⟨fun a => ℓ (Pi.single a 1), ?_⟩
  refine LinearMap.ext (fun c => ?_)
  rw [q7bDotLin_apply]
  conv_rhs => rw [← q7b_sum_single S c]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul, smul_eq_mul]

theorem q7bSignsCompatible_iff (S : Finset (q7bV d)) (m : ℕ) (b : S → ZMod 2) :
    q7bSignsCompatible S m b ↔ ∀ c ∈ q7bRle S m, q7bDotS S c b = 0 := by
  constructor
  · intro h c hc
    change q7bDotLin S b c = 0
    induction hc using Submodule.span_induction with
    | mem x hx => exact h x hx.1 hx.2
    | zero => rw [map_zero]
    | add x y hx hy ihx ihy => rw [map_add, ihx, ihy, add_zero]
    | smul r x hx ih => rw [map_smul, ih, smul_zero]
  · intro h c hc hw
    exact h c (Submodule.subset_span ⟨hc, hw⟩)

theorem q7bRange_dualMap (S : Finset (q7bV d)) :
    LinearMap.range (q7bPhi S).dualMap = (q7bRel S).dualAnnihilator :=
  LinearMap.range_dualMap_eq_dualAnnihilator_ker _

/-! ### 唯一性方向（`R_{≤m} = R` 时符号扰动只能是平移） -/

theorem q7b_exists_char_of_compatible (S : Finset (q7bV d)) (m : ℕ) (b : S → ZMod 2)
    (hb : q7bSignsCompatible S m b) (hRQ : q7bRle S m = q7bRel S) :
    ∃ h : q7bV d →ₗ[ZMod 2] ZMod 2, ∀ a : S, b a = h (a : q7bV d) := by
  have hmem : q7bDotLin S b ∈ (q7bRle S m).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro c hc
    exact (q7bSignsCompatible_iff S m b).mp hb c hc
  rw [hRQ] at hmem
  rw [← q7bRange_dualMap S] at hmem
  obtain ⟨h, hh⟩ := hmem
  refine ⟨h, fun a => ?_⟩
  have h2 : ((q7bPhi S).dualMap h) (Pi.single a 1) = (q7bDotLin S b) (Pi.single a 1) := by
    rw [hh]
  rw [LinearMap.dualMap_apply, q7bPhi_single, q7bDotLin_single] at h2
  exact h2.symm

/-- **Q7b 线性代数核心（必要性/唯一性）**：若 `R_{≤m} = R`，则任何与 `D_m` 相容的
符号扰动（`∀ c ∈ R_{≤m}, ∑ c_a b_a = 0`）都来自一个平移，即 `b_a = h(a)` 对某个线性
泛函 `h : F_2^d → F_2`。 -/
theorem q7b_iff_core_suff (S : Finset (q7bV d)) (m : ℕ) (hRQ : q7bRle S m = q7bRel S)
    (b : S → ZMod 2) (hb : q7bSignsCompatible S m b) :
    ∃ h : q7bV d →ₗ[ZMod 2] ZMod 2, ∀ a : S, b a = h (a : q7bV d) :=
  q7b_exists_char_of_compatible S m b hb hRQ

/-! ### 反向：`R_{≤m} ≠ R` 时存在非平移符号扰动 -/

theorem q7bRle_eq_rel_of_all_compatible (S : Finset (q7bV d)) (m : ℕ)
    (hall : ∀ b : S → ZMod 2, q7bSignsCompatible S m b →
      ∃ h : q7bV d →ₗ[ZMod 2] ZMod 2, ∀ a : S, b a = h (a : q7bV d)) :
    q7bRle S m = q7bRel S := by
  apply Subspace.dualAnnihilator_inj.mp
  apply le_antisymm
  · intro ℓ hℓ
    rw [Submodule.mem_dualAnnihilator] at hℓ
    obtain ⟨b, rfl⟩ := q7bDotLin_surjective S ℓ
    have hcomp : q7bSignsCompatible S m b := by
      rw [q7bSignsCompatible_iff]
      intro c hc
      have hzero := hℓ c hc
      simpa [q7bDotS, q7bDotLin] using hzero
    obtain ⟨h, hh⟩ := hall b hcomp
    rw [← q7bRange_dualMap S]
    refine ⟨h, ?_⟩
    refine LinearMap.ext (fun c => ?_)
    rw [LinearMap.dualMap_apply, q7bDotLin_apply, q7bPhi_apply, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_smul, smul_eq_mul, ← hh a]
  · exact Subspace.dualAnnihilator_le_dualAnnihilator_iff.mpr (q7bRle_le_rel S m)

/-- **Q7b 双向核心**：`R_{≤m} = R` 当且仅当"与 `D_m` 相容的符号扰动恰为平移"。

这里 `q7bSignsCompatible` 是 `D_m` 相同的显式频域形式：所有重量 ≤ m 的零和频率关系
都正交于符号向量；`D_m` 相同 ⟺ 该条件（推导见 `RESULT.md` §Q7b，含"补零"与模长由
`m = 2` 给出的说明）。 -/
theorem q7b_iff_core (S : Finset (q7bV d)) (m : ℕ) :
    q7bRle S m = q7bRel S ↔
      ∀ b : S → ZMod 2, q7bSignsCompatible S m b →
        ∃ h : q7bV d →ₗ[ZMod 2] ZMod 2, ∀ a : S, b a = h (a : q7bV d) := by
  constructor
  · intro hRQ b hb
    exact q7b_exists_char_of_compatible S m b hb hRQ
  · intro hall
    exact q7bRle_eq_rel_of_all_compatible S m hall

/-- **Q7b 非平移扰动存在性**（必要性方向的显式形式）：若 `R_{≤m} ≠ R`，则存在与
`D_m` 相容但不对应任何平移的符号扰动。 -/
theorem q7b_perturbation_exists (S : Finset (q7bV d)) (m : ℕ)
    (hne : q7bRle S m ≠ q7bRel S) :
    ∃ b : S → ZMod 2, q7bSignsCompatible S m b ∧
      ¬ ∃ h : q7bV d →ₗ[ZMod 2] ZMod 2, ∀ a : S, b a = h (a : q7bV d) := by
  by_contra hall
  apply hne
  apply q7bRle_eq_rel_of_all_compatible S m
  intro b hb
  by_contra hno
  exact hall ⟨b, hb, hno⟩

/-! ### 线性泛函 ↔ 平移向量 -/

theorem q7b_sum_single_fin (v : q7bV d) :
    (∑ i : Fin d, v i • Pi.single i (1 : ZMod 2)) = v := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- 线性泛函 `h : F_2^d → F_2` 都等于与某个平移向量 `t` 的点积。 -/
theorem q7b_char_iff_dot (S : Finset (q7bV d)) (b : S → ZMod 2) :
    (∃ h : q7bV d →ₗ[ZMod 2] ZMod 2, ∀ a : S, b a = h (a : q7bV d)) ↔
      ∃ t : q7bV d, ∀ a : S, b a = q7bDotV (a : q7bV d) t := by
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨fun i => h (Pi.single i 1), fun a => ?_⟩
    rw [hh a, q7bDotV]
    conv_lhs => rw [← q7b_sum_single_fin (a : q7bV d)]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul]
  · rintro ⟨t, ht⟩
    refine ⟨q7bDotVLin t, fun a => ?_⟩
    rw [ht a]
    rfl

/-- **Q7b 线性代数核心（平移形式）**：`R_{≤m} = R` 当且仅当"与 `D_m` 相容的符号扰动
都等于某个平移 `t` 的特征 `a ↦ (-1)^{a·t}`"。 -/
theorem q7b_iff_core_translation (S : Finset (q7bV d)) (m : ℕ) :
    q7bRle S m = q7bRel S ↔
      ∀ b : S → ZMod 2, q7bSignsCompatible S m b →
        ∃ t : q7bV d, ∀ a : S, b a = q7bDotV (a : q7bV d) t := by
  constructor
  · intro hRQ b hb
    exact (q7b_char_iff_dot S b).mp (q7b_exists_char_of_compatible S m b hb hRQ)
  · intro hall
    apply q7bRle_eq_rel_of_all_compatible S m
    intro b hb
    exact (q7b_char_iff_dot S b).mpr (hall b hb)

/-! ### 平移总是保持 `D_m`（无论 `R_{≤m} = R` 与否） -/

theorem q7b_translation_compatible (S : Finset (q7bV d)) (m : ℕ) (t : q7bV d) :
    q7bSignsCompatible S m (fun a => q7bDotV (a : q7bV d) t) := by
  intro c hc _
  have hsum : q7bDotVLin t (q7bPhi S c) = ∑ a : S, c a * q7bDotV (a : q7bV d) t := by
    rw [q7bPhi_apply, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_smul, smul_eq_mul]
    rfl
  rw [hc] at hsum
  simp only [map_zero] at hsum
  rw [q7bDotS]
  rw [← hsum]

end MathlibEnv.V6
