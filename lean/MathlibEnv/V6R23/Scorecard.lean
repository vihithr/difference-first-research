/-
# MathlibEnv.V6R23.Scorecard

P0-B 阶段三：**固定同一项输入任务 `Y_k` 的成绩单**，并拼主出口
`rotating_scorecard_separation`。

任务只由输入定义（不引用机器/状态）：对末 `7k` 位输入，按余类 `j=0..k-1` 排成
`v : Fin k → Fin 128`（`v j` 的位 `i` 是滞后 `j+1+ki`，位 0 最新），
```
taskBit x := bitAt x ((hTab (wOf x)).val - 1)        -- x 的滞后 H(w) 位，H ∈ {5,6,7}
rotTaskY k v := fun j => taskBit (v j)               -- Y_k
```
其中 `w = v j % 16`（最近四位）、`Y_k(j) = B_{j+1+k(H(w_j)-1)}`，与 PLAN B.4 一致。
`rotTaskA k q := fun j => taskStateA (q j)` 是甲机由状态读出的同一任务。

用均匀 `v : Fin k → Fin 128`（等价于均匀末 `7k` 位输入）定义联合律
`rotJoint m k q y` 与条件概率 `rotCondProb m k q y`：
* 甲机：每个状态的纤维里 `Y = rotTaskA q` 确定，条件分布为 `δ_{taskA q}`；
* 乙机：每个状态纤维里 `Y` 条件均匀（`1/2^k`，先证纤维条件再算指标）。
由此 `H(Y)=k`、`H(Y|Q_A)=0`、`H(Y|Q_B)=k`、`I_A=k`、`I_B=0`；
整串最优命中率用每个纤维的最优解码器 `rotBestAcc`：甲 `1`、乙 `2^{-k}`
（`∀ d, rotDecoderAcc maskB k d = 2^{-k}`）。

最后 `rotating_scorecard_separation` 合入：机器好性质（40^k 态、单步强连通、7k 同步、
严格正乘积平稳）、∀ 正滞后集逐项同律、固定任务与准确率/熵/MI、Gram 负对照。
-/
import MathlibEnv.V6R23.Rotate

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R23

open MathlibEnv.V6R22
open MathlibEnv.V6R22.Copies

/-! ## 一、输入任务、状态纤维与联合计数 -/

/-- 输入任务位：七位词 `x` 的滞后 `H(w)` 位（`w = x % 16`）。 -/
def taskBitY (x : Fin 128) : Fin 2 := taskBit x

/-- `k` 位任务 `Y_k`：对 `k` 个交错的七位子流逐坐标取 `taskBitY`。 -/
def rotTaskY (k : ℕ) (v : Fin k → Fin 128) : Fin k → Fin 2 := fun j => taskBitY (v j)

/-- 由 `k` 个七位词给出的旋转机状态 `fun j => obs m (v j)`。 -/
def rotObs (m : Fin 16 → Fin 8) (k : ℕ) (v : Fin k → Fin 128) : RotSt m k :=
  fun j => obs m (v j)

/-- 甲机从状态读出的任务 `Y_k`。 -/
def rotTaskA (k : ℕ) (q : RotSt maskA k) : Fin k → Fin 2 := fun j => taskStateA (q j)

/-- 甲机状态纤维（`k` 个七位词，逐坐标落入 `fiberA`）。 -/
def histStateA (k : ℕ) (q : RotSt maskA k) : Finset (Fin k → Fin 128) :=
  Fintype.piFinset (fun j => fiberA (q j))

/-- 乙机状态纤维。 -/
def histStateB (k : ℕ) (q : RotSt maskB k) : Finset (Fin k → Fin 128) :=
  Fintype.piFinset (fun j => fiberB (q j))

/-- 乙机状态 + 任务联合纤维。 -/
def histJointB (k : ℕ) (q : RotSt maskB k) (y : Fin k → Fin 2) :
    Finset (Fin k → Fin 128) :=
  Fintype.piFinset (fun j => fiberBY (q j) (y j))

/-- 联合计数：`rotObs v = q` 且 `Y_k(v) = y` 的输入窗口数。 -/
def jointCount (m : Fin 16 → Fin 8) (k : ℕ) (q : RotSt m k) (y : Fin k → Fin 2) : ℕ :=
  (Finset.univ.filter (fun v : Fin k → Fin 128 =>
    rotObs m k v = q ∧ rotTaskY k v = y)).card

lemma rotTaskY_eq_taskA (k : ℕ) (v : Fin k → Fin 128) :
    rotTaskY k v = rotTaskA k (rotObs maskA k v) := by
  funext j
  exact taskBit_obs_A (v j)

lemma histStateA_eq_filter (k : ℕ) (q : RotSt maskA k) :
    histStateA k q
      = Finset.univ.filter (fun v : Fin k → Fin 128 => rotObs maskA k v = q) := by
  ext v
  simp only [histStateA, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    fiberA, rotObs]
  constructor
  · intro h; funext j; exact h j
  · intro h j; exact congrFun h j

lemma histStateB_eq_filter (k : ℕ) (q : RotSt maskB k) :
    histStateB k q
      = Finset.univ.filter (fun v : Fin k → Fin 128 => rotObs maskB k v = q) := by
  ext v
  simp only [histStateB, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    fiberB, rotObs]
  constructor
  · intro h; funext j; exact h j
  · intro h j; exact congrFun h j

lemma histJointB_eq_filter (k : ℕ) (q : RotSt maskB k) (y : Fin k → Fin 2) :
    histJointB k q y
      = Finset.univ.filter (fun v : Fin k → Fin 128 =>
          rotObs maskB k v = q ∧ rotTaskY k v = y) := by
  ext v
  simp only [histJointB, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    fiberBY, fiberB, rotObs, rotTaskY, taskBitY]
  constructor
  · intro h
    exact ⟨funext (fun j => (h j).1), funext (fun j => (h j).2)⟩
  · rintro ⟨hq, hy⟩ j
    exact ⟨congrFun hq j, congrFun hy j⟩

lemma histStateA_card (k : ℕ) (q : RotSt maskA k) :
    (histStateA k q).card = ∏ j : Fin k, fiberCard maskA (q j) := by
  rw [histStateA, Fintype.card_piFinset]
  rfl

lemma histStateB_card (k : ℕ) (q : RotSt maskB k) :
    (histStateB k q).card = ∏ j : Fin k, fiberCard maskB (q j) := by
  rw [histStateB, Fintype.card_piFinset]
  rfl

lemma histJointB_card (k : ℕ) (q : RotSt maskB k) (y : Fin k → Fin 2) :
    (histJointB k q y).card = ∏ j : Fin k, (fiberBY (q j) (y j)).card := by
  rw [histJointB, Fintype.card_piFinset]

lemma histStateA_card_pos (k : ℕ) (q : RotSt maskA k) : 0 < (histStateA k q).card := by
  rw [histStateA_card]
  exact Finset.prod_pos (fun j _ => fiberCard_pos maskA (q j))

lemma histStateB_card_pos (k : ℕ) (q : RotSt maskB k) : 0 < (histStateB k q).card := by
  rw [histStateB_card]
  exact Finset.prod_pos (fun j _ => fiberCard_pos maskB (q j))

/-- 甲机联合计数：任务由状态决定，故非零纤维只在 `y = rotTaskA q`。 -/
lemma jointCount_eq_histA (k : ℕ) (q : RotSt maskA k) (y : Fin k → Fin 2) :
    jointCount maskA k q y
      = if y = rotTaskA k q then (histStateA k q).card else 0 := by
  unfold jointCount
  by_cases hy : y = rotTaskA k q
  · rw [if_pos hy]
    congr 1
    rw [histStateA_eq_filter]
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact h.1
    · intro h
      refine ⟨h, ?_⟩
      rw [rotTaskY_eq_taskA, h, hy]
  · rw [if_neg hy, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ hv
    apply hy
    rw [← hv.2, rotTaskY_eq_taskA, hv.1]

/-- 乙机联合计数：恰为联合纤维的基数。 -/
lemma jointCount_eq_histB (k : ℕ) (q : RotSt maskB k) (y : Fin k → Fin 2) :
    jointCount maskB k q y = (histJointB k q y).card := by
  unfold jointCount
  rw [histJointB_eq_filter]

/-! ## 二、由计数到联合律、条件概率 -/

/-- 联合概率（输入窗口均匀）：`P(Q=q, Y=y)`。 -/
noncomputable def rotJoint (m : Fin 16 → Fin 8) (k : ℕ) (q : RotSt m k)
    (y : Fin k → Fin 2) : ℝ :=
  (jointCount m k q y : ℝ) / (128 : ℝ) ^ k

/-- 条件概率 `P(Y=y | Q=q)`。 -/
noncomputable def rotCondProb (m : Fin 16 → Fin 8) (k : ℕ) (q : RotSt m k)
    (y : Fin k → Fin 2) : ℝ :=
  rotJoint m k q y / (rotPi m k q : ℝ)

/-- `Y` 的边缘分布。 -/
noncomputable def rotMargY (m : Fin 16 → Fin 8) (k : ℕ) (y : Fin k → Fin 2) : ℝ :=
  ∑ q : RotSt m k, rotJoint m k q y

lemma rotPi_eq_prod_fiber (m : Fin 16 → Fin 8) (k : ℕ) (q : RotSt m k)
    (hpi : ∀ a : SpecSt m, specPi m a = (fiberCard m a : ℚ) / 128) :
    rotPi m k q = ((∏ j : Fin k, fiberCard m (q j) : ℕ) : ℚ) / (128 : ℚ) ^ k := by
  unfold rotPi
  have h : ∀ j : Fin k, specPi m (q j) = (fiberCard m (q j) : ℚ) / 128 :=
    fun j => hpi (q j)
  rw [Finset.prod_congr rfl (fun j _ => h j)]
  rw [Finset.prod_div_distrib]
  congr 1
  · push_cast
    ring
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma rotPi_eq_histA_card (k : ℕ) (q : RotSt maskA k) :
    rotPi maskA k q = ((histStateA k q).card : ℚ) / (128 : ℚ) ^ k := by
  rw [rotPi_eq_prod_fiber maskA k q spec40_pi_eq_fiber_A, histStateA_card]

lemma rotPi_eq_histB_card (k : ℕ) (q : RotSt maskB k) :
    rotPi maskB k q = ((histStateB k q).card : ℚ) / (128 : ℚ) ^ k := by
  rw [rotPi_eq_prod_fiber maskB k q spec40_pi_eq_fiber_B, histStateB_card]

lemma rotPiR_histA (k : ℕ) (q : RotSt maskA k) :
    (rotPi maskA k q : ℝ) = ((histStateA k q).card : ℝ) / (128 : ℝ) ^ k := by
  rw [rotPi_eq_histA_card]
  push_cast
  ring

lemma rotPiR_histB (k : ℕ) (q : RotSt maskB k) :
    (rotPi maskB k q : ℝ) = ((histStateB k q).card : ℝ) / (128 : ℝ) ^ k := by
  rw [rotPi_eq_histB_card]
  push_cast
  ring

lemma rotPiR_sum_A (k : ℕ) [NeZero k] :
    (∑ q : RotSt maskA k, (rotPi maskA k q : ℝ)) = 1 := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (rotPi_sum_A' k)
  simpa using h

lemma rotPiR_sum_B (k : ℕ) [NeZero k] :
    (∑ q : RotSt maskB k, (rotPi maskB k q : ℝ)) = 1 := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (rotPi_sum_B' k)
  simpa using h

lemma sum_y_joint_A (k : ℕ) (q : RotSt maskA k) :
    (∑ y : Fin k → Fin 2, rotJoint maskA k q y) = (rotPi maskA k q : ℝ) := by
  rw [rotPiR_histA]
  unfold rotJoint
  rw [← Finset.sum_div]
  congr 1
  have hsumy : (∑ y : Fin k → Fin 2, jointCount maskA k q y) = (histStateA k q).card := by
    rw [Finset.sum_congr rfl (fun y _ => jointCount_eq_histA k q y)]
    rw [Finset.sum_eq_single (rotTaskA k q)]
    · simp
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← Nat.cast_sum, hsumy]

lemma sum_jointCount_B_card (k : ℕ) [NeZero k] (q : RotSt maskB k) :
    (∑ y : Fin k → Fin 2, (histJointB k q y).card) = (histStateB k q).card := by
  have hrel : ∀ y : Fin k → Fin 2, (histJointB k q y).card * 2 ^ k = (histStateB k q).card := by
    intro y
    simpa only [histJointB, histStateB, histFiberBY, histFiberB] using histFiberBY_mul q y
  have hrelR : ∀ y : Fin k → Fin 2,
      ((histJointB k q y).card : ℝ) * (2 : ℝ) ^ k = ((histStateB k q).card : ℝ) := by
    intro y
    exact_mod_cast hrel y
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hcard : ∀ y : Fin k → Fin 2,
      ((histJointB k q y).card : ℝ) = ((histStateB k q).card : ℝ) / (2 : ℝ) ^ k := by
    intro y
    rw [eq_div_iff h2]
    exact hrelR y
  have hsumR : (∑ y : Fin k → Fin 2, ((histJointB k q y).card : ℝ))
      = ((histStateB k q).card : ℝ) := by
    rw [Finset.sum_congr rfl (fun y _ => hcard y)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ (by positivity)]
  exact_mod_cast hsumR

lemma sum_y_joint_B (k : ℕ) [NeZero k] (q : RotSt maskB k) :
    (∑ y : Fin k → Fin 2, rotJoint maskB k q y) = (rotPi maskB k q : ℝ) := by
  rw [rotPiR_histB]
  unfold rotJoint
  rw [← Finset.sum_div]
  congr 1
  have hsumy : (∑ y : Fin k → Fin 2, jointCount maskB k q y) = (histStateB k q).card := by
    rw [Finset.sum_congr rfl (fun y _ => jointCount_eq_histB k q y)]
    exact sum_jointCount_B_card k q
  rw [← Nat.cast_sum, hsumy]

/-- 甲机联合律：`Y` 由状态决定。 -/
lemma rotJoint_A (k : ℕ) (q : RotSt maskA k) (y : Fin k → Fin 2) :
    rotJoint maskA k q y
      = if y = rotTaskA k q then ((histStateA k q).card : ℝ) / (128 : ℝ) ^ k else 0 := by
  unfold rotJoint
  rw [jointCount_eq_histA]
  by_cases hy : y = rotTaskA k q <;> simp [hy]

/-- 甲机条件分布：在 `y = rotTaskA q` 取 1，其余 0。 -/
lemma rotCondProb_A (k : ℕ) (q : RotSt maskA k) (y : Fin k → Fin 2) :
    rotCondProb maskA k q y = if y = rotTaskA k q then 1 else 0 := by
  unfold rotCondProb
  rw [rotJoint_A, rotPiR_histA]
  have hcard : ((histStateA k q).card : ℝ) ≠ 0 := by
    exact_mod_cast (histStateA_card_pos k q).ne'
  have h128 : (128 : ℝ) ^ k ≠ 0 := by positivity
  by_cases hy : y = rotTaskA k q
  · rw [if_pos hy, if_pos hy]
    field_simp
  · rw [if_neg hy, if_neg hy]
    simp

/-- 乙机联合律。 -/
lemma rotJoint_B (k : ℕ) (q : RotSt maskB k) (y : Fin k → Fin 2) :
    rotJoint maskB k q y = ((histJointB k q y).card : ℝ) / (128 : ℝ) ^ k := by
  unfold rotJoint
  rw [jointCount_eq_histB]

/-- 乙机条件分布：给定状态，`Y` 在 `Fin k → Fin 2` 上条件均匀。 -/
lemma rotCondProb_B (k : ℕ) [NeZero k] (q : RotSt maskB k) (y : Fin k → Fin 2) :
    rotCondProb maskB k q y = 1 / (2 : ℝ) ^ k := by
  unfold rotCondProb
  rw [rotJoint_B, rotPiR_histB]
  have hrel : (histJointB k q y).card * 2 ^ k = (histStateB k q).card := by
    simpa only [histJointB, histStateB, histFiberBY, histFiberB] using histFiberBY_mul q y
  have hrelR : ((histJointB k q y).card : ℝ) * (2 : ℝ) ^ k
      = ((histStateB k q).card : ℝ) := by
    exact_mod_cast hrel
  have hBnz : ((histStateB k q).card : ℝ) ≠ 0 := by
    exact_mod_cast (histStateB_card_pos k q).ne'
  have h128 : (128 : ℝ) ^ k ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp
  linarith [hrelR]

/-! ## 三、`Y` 无条件均匀 -/

lemma taskBit_count (b : Fin 2) :
    (Finset.univ.filter (fun x : Fin 128 => taskBitY x = b)).card = 64 := by
  fin_cases b <;> decide

lemma taskCount (k : ℕ) (y : Fin k → Fin 2) :
    (Finset.univ.filter (fun v : Fin k → Fin 128 => rotTaskY k v = y)).card = 64 ^ k := by
  have hset : Finset.univ.filter (fun v : Fin k → Fin 128 => rotTaskY k v = y)
      = Fintype.piFinset (fun j : Fin k =>
          Finset.univ.filter (fun x : Fin 128 => taskBitY x = y j)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h j
      have := congrFun h j
      simpa [rotTaskY] using this
    · intro h
      funext j
      simpa [rotTaskY] using h j
  rw [hset, Fintype.card_piFinset]
  have h : ∀ j : Fin k,
      (Finset.univ.filter (fun x : Fin 128 => taskBitY x = y j)).card = 64 :=
    fun j => taskBit_count (y j)
  rw [Finset.prod_congr rfl (fun j _ => h j)]
  simp

lemma sum_jointCount (m : Fin 16 → Fin 8) (k : ℕ) (y : Fin k → Fin 2) :
    (∑ q : RotSt m k, jointCount m k q y)
      = (Finset.univ.filter (fun v : Fin k → Fin 128 => rotTaskY k v = y)).card := by
  unfold jointCount
  have h := Finset.sum_fiberwise
    (s := Finset.univ.filter (fun v : Fin k → Fin 128 => rotTaskY k v = y))
    (g := rotObs m k) (f := fun _ : Fin k → Fin 128 => (1 : ℕ))
  rw [Finset.card_eq_sum_ones, ← h]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hv, hq⟩; exact ⟨hq, hv⟩
  · rintro ⟨hq, hv⟩; exact ⟨hv, hq⟩

/-- `Y_k` 无条件均匀：对两机、对每个 `y` 均为 `2^{-k}`。 -/
lemma rotMargY_uniform (m : Fin 16 → Fin 8) (k : ℕ) (y : Fin k → Fin 2) :
    rotMargY m k y = (1 / (2 : ℝ)) ^ k := by
  unfold rotMargY rotJoint
  rw [← Finset.sum_div]
  have h1 : (∑ q : RotSt m k, (jointCount m k q y : ℝ))
      = ((Finset.univ.filter (fun v : Fin k → Fin 128 => rotTaskY k v = y)).card : ℝ) := by
    rw [← Nat.cast_sum, sum_jointCount]
  rw [h1, taskCount k y]
  push_cast
  rw [← div_pow]
  norm_num


/-! ## 四、条件熵、边缘熵、互信息 -/

/-- 给定状态后 `Y_k` 的条件熵（bit）。 -/
noncomputable def rotCondEntropy (m : Fin 16 → Fin 8) (k : ℕ) : ℝ :=
  MathlibEnv.condEntropy (rotJoint m k)

/-- `Y_k` 的边缘熵（bit）。 -/
noncomputable def rotHY (m : Fin 16 → Fin 8) (k : ℕ) : ℝ :=
  MathlibEnv.entropy (MathlibEnv.margY (rotJoint m k))

/-- 互信息（bit）：`I(Y_k; Q) = H(Y_k) - H(Y_k | Q)`。 -/
noncomputable def rotMI (m : Fin 16 → Fin 8) (k : ℕ) : ℝ :=
  rotHY m k - rotCondEntropy m k

lemma rotCondEntropy_A (k : ℕ) : rotCondEntropy maskA k = 0 := by
  unfold rotCondEntropy MathlibEnv.condEntropy
  have hterm : ∀ q : RotSt maskA k,
      (∑ y : Fin k → Fin 2, rotJoint maskA k q y *
          Real.logb 2 (rotJoint maskA k q y / (∑ y', rotJoint maskA k q y'))) = 0 := by
    intro q
    have hlog : ∀ y : Fin k → Fin 2,
        Real.logb 2 (rotJoint maskA k q y / (∑ y', rotJoint maskA k q y')) = 0 := by
      intro y
      rw [sum_y_joint_A k q]
      change Real.logb 2 (rotCondProb maskA k q y) = 0
      rw [rotCondProb_A]
      by_cases hy : y = rotTaskA k q <;> simp [hy, Real.logb_one, Real.logb_zero]
    apply Finset.sum_eq_zero
    intro y _
    rw [hlog y, mul_zero]
  have houter : (∑ q : RotSt maskA k,
      ∑ y : Fin k → Fin 2, rotJoint maskA k q y *
        Real.logb 2 (rotJoint maskA k q y / (∑ y', rotJoint maskA k q y'))) = 0 := by
    apply Finset.sum_eq_zero
    intro q _
    exact hterm q
  rw [houter, neg_zero]

lemma rotCondEntropy_B (k : ℕ) [NeZero k] : rotCondEntropy maskB k = k := by
  unfold rotCondEntropy MathlibEnv.condEntropy
  have hlog : ∀ (q : RotSt maskB k) (y : Fin k → Fin 2),
      Real.logb 2 (rotJoint maskB k q y / (∑ y', rotJoint maskB k q y')) = -(k : ℝ) := by
    intro q y
    rw [sum_y_joint_B k q]
    change Real.logb 2 (rotCondProb maskB k q y) = -(k : ℝ)
    rw [rotCondProb_B]
    exact logb_two_inv_pow k
  have hterm : ∀ q : RotSt maskB k,
      (∑ y : Fin k → Fin 2, rotJoint maskB k q y *
          Real.logb 2 (rotJoint maskB k q y / (∑ y', rotJoint maskB k q y')))
        = -(k : ℝ) * (rotPi maskB k q : ℝ) := by
    intro q
    rw [Finset.sum_congr rfl (fun y _ => by rw [hlog q y])]
    rw [← Finset.sum_mul, sum_y_joint_B k q]
    ring
  have houter : (∑ q : RotSt maskB k,
      ∑ y : Fin k → Fin 2, rotJoint maskB k q y *
        Real.logb 2 (rotJoint maskB k q y / (∑ y', rotJoint maskB k q y'))) = -(k : ℝ) := by
    calc (∑ q : RotSt maskB k,
          ∑ y : Fin k → Fin 2, rotJoint maskB k q y *
            Real.logb 2 (rotJoint maskB k q y / (∑ y', rotJoint maskB k q y')))
        = ∑ q : RotSt maskB k, (-(k : ℝ)) * (rotPi maskB k q : ℝ) := by
          apply Finset.sum_congr rfl
          intro q _
          exact hterm q
      _ = (-(k : ℝ)) * ∑ q : RotSt maskB k, (rotPi maskB k q : ℝ) := by
          rw [Finset.mul_sum]
      _ = (-(k : ℝ)) * 1 := by rw [rotPiR_sum_B]
      _ = -(k : ℝ) := by ring
  rw [houter, neg_neg]

lemma rotHY_uniform (m : Fin 16 → Fin 8) (k : ℕ) : rotHY m k = k := by
  unfold rotHY
  have hmarg : MathlibEnv.margY (rotJoint m k)
      = fun y : Fin k → Fin 2 => ((2 : ℝ) ^ k)⁻¹ := by
    funext y
    change rotMargY m k y = ((2 : ℝ) ^ k)⁻¹
    rw [rotMargY_uniform, one_div, inv_pow]
  rw [hmarg]
  exact entropy_uniform_bits k

lemma rotMI_A (k : ℕ) : rotMI maskA k = k := by
  unfold rotMI
  rw [rotHY_uniform, rotCondEntropy_A]
  ring

lemma rotMI_B (k : ℕ) [NeZero k] : rotMI maskB k = 0 := by
  unfold rotMI
  rw [rotHY_uniform, rotCondEntropy_B]
  ring

/-! ## 五、整串解码器与每个纤维的最优命中率 -/

/-- 解码器 `d : 状态 → k 位任务` 的整串命中率。 -/
noncomputable def rotDecoderAcc (m : Fin 16 → Fin 8) (k : ℕ)
    (d : RotSt m k → (Fin k → Fin 2)) : ℝ :=
  ∑ q : RotSt m k, (rotPi m k q : ℝ) * rotCondProb m k q (d q)

/-- 每个纤维取最优解码器的整串命中率：
`Σ_q π(q) · max_y P(Y=y | Q=q)`。 -/
noncomputable def rotBestAcc (m : Fin 16 → Fin 8) (k : ℕ) : ℝ :=
  ∑ q : RotSt m k, (rotPi m k q : ℝ) *
    (Finset.univ.sup' Finset.univ_nonempty
      (fun y : Fin k → Fin 2 => rotCondProb m k q y))

lemma rotBestAcc_A (k : ℕ) [NeZero k] : rotBestAcc maskA k = 1 := by
  unfold rotBestAcc
  have hsup : ∀ q : RotSt maskA k,
      Finset.univ.sup' Finset.univ_nonempty
        (fun y : Fin k → Fin 2 => rotCondProb maskA k q y) = 1 := by
    intro q
    apply le_antisymm
    · apply Finset.sup'_le
      intro y _
      rw [rotCondProb_A]
      split_ifs <;> norm_num
    · have h := Finset.le_sup' (s := (Finset.univ : Finset (Fin k → Fin 2)))
        (f := fun y : Fin k → Fin 2 => rotCondProb maskA k q y)
        (b := rotTaskA k q) (Finset.mem_univ _)
      rw [rotCondProb_A, if_pos rfl] at h
      exact h
  rw [Finset.sum_congr rfl (fun q _ => by rw [hsup q, mul_one])]
  exact rotPiR_sum_A k

lemma rotBestAcc_B (k : ℕ) [NeZero k] : rotBestAcc maskB k = 1 / (2 : ℝ) ^ k := by
  unfold rotBestAcc
  have hsup : ∀ q : RotSt maskB k,
      Finset.univ.sup' Finset.univ_nonempty
        (fun y : Fin k → Fin 2 => rotCondProb maskB k q y) = 1 / (2 : ℝ) ^ k := by
    intro q
    apply le_antisymm
    · apply Finset.sup'_le
      intro y _
      rw [rotCondProb_B]
    · have h := Finset.le_sup' (s := (Finset.univ : Finset (Fin k → Fin 2)))
        (f := fun y : Fin k → Fin 2 => rotCondProb maskB k q y)
        (b := fun _ : Fin k => (0 : Fin 2)) (Finset.mem_univ _)
      rwa [rotCondProb_B] at h
  rw [Finset.sum_congr rfl (fun q _ => by rw [hsup q])]
  rw [← Finset.sum_mul, rotPiR_sum_B]
  ring

lemma rotDecoderAcc_A_taskA (k : ℕ) [NeZero k] : rotDecoderAcc maskA k (rotTaskA k) = 1 := by
  unfold rotDecoderAcc
  have h : ∀ q : RotSt maskA k, rotCondProb maskA k q (rotTaskA k q) = 1 := by
    intro q; rw [rotCondProb_A, if_pos rfl]
  rw [Finset.sum_congr rfl (fun q _ => by rw [h q, mul_one])]
  exact rotPiR_sum_A k

lemma rotDecoderAcc_B_all (k : ℕ) [NeZero k]
    (d : RotSt maskB k → (Fin k → Fin 2)) :
    rotDecoderAcc maskB k d = 1 / (2 : ℝ) ^ k := by
  unfold rotDecoderAcc
  have h : ∀ q : RotSt maskB k, rotCondProb maskB k q (d q) = 1 / (2 : ℝ) ^ k :=
    fun q => rotCondProb_B k q (d q)
  rw [Finset.sum_congr rfl (fun q _ => by rw [h q])]
  rw [← Finset.sum_mul, rotPiR_sum_B]
  ring

/-- 任意整串解码器不超过逐纤维最优解码器。 -/
lemma rotDecoderAcc_le_best (m : Fin 16 → Fin 8) (k : ℕ)
    (d : RotSt m k → (Fin k → Fin 2)) :
    rotDecoderAcc m k d ≤ rotBestAcc m k := by
  unfold rotDecoderAcc rotBestAcc
  apply Finset.sum_le_sum
  intro q _
  have hπ : 0 ≤ (rotPi m k q : ℝ) := by
    exact_mod_cast le_of_lt (rotPi_pos m k q)
  apply mul_le_mul_of_nonneg_left _ hπ
  exact Finset.le_sup' (s := (Finset.univ : Finset (Fin k → Fin 2)))
    (f := fun y : Fin k → Fin 2 => rotCondProb m k q y) (b := d q) (Finset.mem_univ _)

/-! ## 六、固定任务与机器好性质的分项定理 -/

/-- 固定同一任务 `Y_k` 的整张成绩单（命题形式）。 -/
def RotatingFixedTask (k : ℕ) [NeZero k] : Prop :=
  (∀ y : Fin k → Fin 2,
      rotMargY maskA k y = (1 / (2 : ℝ)) ^ k ∧
      rotMargY maskB k y = (1 / (2 : ℝ)) ^ k) ∧
  (∀ q y, rotCondProb maskA k q y = if y = rotTaskA k q then 1 else 0) ∧
  (∀ q y, rotCondProb maskB k q y = 1 / (2 : ℝ) ^ k) ∧
  (rotCondEntropy maskA k = 0 ∧ rotCondEntropy maskB k = k) ∧
  (rotHY maskA k = k ∧ rotHY maskB k = k) ∧
  (rotMI maskA k = k ∧ rotMI maskB k = 0) ∧
  (rotBestAcc maskA k = 1 ∧ rotBestAcc maskB k = 1 / (2 : ℝ) ^ k) ∧
  (rotDecoderAcc maskA k (rotTaskA k) = 1 ∧
    ∀ d : RotSt maskB k → (Fin k → Fin 2),
      rotDecoderAcc maskB k d = 1 / (2 : ℝ) ^ k)

/-- 固定同一任务 `Y_k` 的整张成绩单。 -/
theorem rotating_fixed_task (k : ℕ) [NeZero k] : RotatingFixedTask k :=
  ⟨fun y => ⟨rotMargY_uniform maskA k y, rotMargY_uniform maskB k y⟩,
   rotCondProb_A k, rotCondProb_B k,
   ⟨rotCondEntropy_A k, rotCondEntropy_B k⟩,
   ⟨rotHY_uniform maskA k, rotHY_uniform maskB k⟩,
   ⟨rotMI_A k, rotMI_B k⟩,
   ⟨rotBestAcc_A k, rotBestAcc_B k⟩,
   ⟨rotDecoderAcc_A_taskA k, rotDecoderAcc_B_all k⟩⟩

/-- 机器好性质：恰 `40^k` 态、真单步强连通、`7k` 位公共同步词、严格正乘积平稳律。 -/
def RotatingMachinesGood (k : ℕ) [NeZero k] : Prop :=
  Fintype.card (RotSt maskA k) = 40 ^ k ∧
  Fintype.card (RotSt maskB k) = 40 ^ k ∧
  QStronglyConnected (rotStep0 maskA (k := k)) (rotStep1 maskA (k := k)) ∧
  QStronglyConnected (rotStep0 maskB (k := k)) (rotStep1 maskB (k := k)) ∧
  (∀ q : RotSt maskA k, ∃ w : List (Fin 2), w.length = 7 * k ∧
      ∀ p : RotSt maskA k, rotRun maskA w p = q) ∧
  (∀ q : RotSt maskB k, ∃ w : List (Fin 2), w.length = 7 * k ∧
      ∀ p : RotSt maskB k, rotRun maskB w p = q) ∧
  (∀ q : RotSt maskA k, 0 < rotPi maskA k q) ∧
  (∀ q : RotSt maskB k, 0 < rotPi maskB k q) ∧
  (∑ q : RotSt maskA k, rotPi maskA k q) = 1 ∧
  (∑ q : RotSt maskB k, rotPi maskB k q) = 1 ∧
  QIsStationary (rotStep0 maskA (k := k)) (rotStep1 maskA (k := k)) (rotPi maskA k) ∧
  QIsStationary (rotStep0 maskB (k := k)) (rotStep1 maskB (k := k)) (rotPi maskB k)

theorem rotating_machines_good (k : ℕ) [NeZero k] : RotatingMachinesGood k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := NeZero.ne k; omega⟩
  refine ⟨rot_card_A (n + 1), rot_card_B (n + 1),
    rot_stronglyConnected_A n, rot_stronglyConnected_B n,
    ?_, ?_, fun q => rotPi_pos _ _ q, fun q => rotPi_pos _ _ q,
    rotPi_sum_A' (n + 1), rotPi_sum_B' (n + 1),
    rotPi_stationary_A n, rotPi_stationary_B n⟩
  · intro q
    exact rot_sync maskA (fun q x => spec40_sync_A q x) n q
  · intro q
    exact rot_sync maskB (fun q x => spec40_sync_B q x) n q

/-- 全部有限正滞后集逐项同律（含空集约定 `Z_∅ = 1`）。 -/
def RotatingParityLaws (k : ℕ) [NeZero k] : Prop :=
  (∀ q : RotSt maskA k, rotZ maskA k ∅ q = 1) ∧
  (∀ q : RotSt maskB k, rotZ maskB k ∅ q = 1) ∧
  (∀ U : Finset ℕ, (∀ m ∈ U, 1 ≤ m) → ∀ v : ℚ,
      rotLaw maskA k U v = rotLaw maskB k U v)

theorem rotating_parity_laws (k : ℕ) [NeZero k] : RotatingParityLaws k :=
  ⟨rotZ_empty maskA k, rotZ_empty maskB k, fun U _ v => rotLaw_eq k U v⟩

/-! ## 七、主出口 -/

/-- **P0-B 主出口**：对每个 `k ≥ 1`（`[NeZero k]`），同一对旋转机 `A_k,B_k` 与同一项
输入任务 `Y_k` 同时满足：
1. 机器好性质（各恰 `40^k` 态、真单步强连通、`7k` 位公共同步词、严格正乘积平稳律）；
2. 所有有限正滞后集 `U` 的逐项边缘律相同（`Z_∅ = 1`；不声称向量联合同律）；
3. 固定任务 `Y_k`：无条件均匀，`A` 确定、`B` 条件均匀，条件熵 `0` vs `k`，
   互信息 `k` vs `0`，整串最优命中率 `1` vs `2^{-k}`；
4. Gram 负对照：`E[Z_U Z_V]` 在子流提升后仍为 `1/8` vs `0`。
量词：先定 `k`、同一对机器和任务，再对 `∀ U` 断言；`U` 可为空（非空为推论）。 -/
theorem rotating_scorecard_separation (k : ℕ) [NeZero k] :
    RotatingMachinesGood k ∧
    RotatingParityLaws k ∧
    RotatingFixedTask k ∧
    (rotGram maskA k = 1 / 8 ∧ rotGram maskB k = 0) :=
  ⟨rotating_machines_good k, rotating_parity_laws k,
   rotating_fixed_task k, rotGram_separation k⟩

/-! ## 八、补充：`rotMI` 与 `MathlibEnv.mutualInfo` 字面一致 -/

lemma sum_mul_log_eq {κ : Type*} [Fintype κ] (f : κ → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (∑ y, f y * Real.log (f y))
      = (∑ y, f y) * Real.log (∑ y, f y)
        + ∑ y, f y * Real.log (f y / ∑ y, f y) := by
  set M : ℝ := ∑ y, f y with hMdef
  by_cases hM : M = 0
  · have hf0 : ∀ y, f y = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hf y)).mp hM
      exact fun y => h y (Finset.mem_univ y)
    have hsum : (∑ y, f y * Real.log (f y)) = 0 := by
      apply Finset.sum_eq_zero; intro y _; rw [hf0 y]; simp
    have hsum2 : (∑ y, f y * Real.log (f y / ∑ y, f y)) = 0 := by
      apply Finset.sum_eq_zero; intro y _; rw [hf0 y]; simp
    rw [hMdef] at hM ⊢
    rw [hM]
    simp [hsum]
  · have hterm : ∀ y, f y * Real.log (f y / M) = f y * Real.log (f y) - f y * Real.log M := by
      intro y
      by_cases hy : f y = 0
      · simp [hy, Real.log_zero]
      · rw [Real.log_div hy hM]; ring
    rw [hMdef, Finset.sum_congr rfl (fun y _ => hterm y), Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    ring

lemma entropy_eq_neg_mul_sum_log {ι : Type*} [Fintype ι] (q : ι → ℝ) :
    MathlibEnv.entropy q = -(1 / Real.log 2) * ∑ i, q i * Real.log (q i) := by
  unfold MathlibEnv.entropy
  have h : ∀ i, q i * Real.logb 2 (q i) = (1 / Real.log 2) * (q i * Real.log (q i)) := by
    intro i; rw [Real.logb]; ring
  rw [Finset.sum_congr rfl (fun i _ => h i), ← Finset.mul_sum]
  ring

lemma condEntropy_eq_neg_mul_sum_log {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → κ → ℝ) :
    MathlibEnv.condEntropy p = -(1 / Real.log 2) *
      ∑ x, ∑ y, p x y * Real.log (p x y / (∑ y', p x y')) := by
  unfold MathlibEnv.condEntropy
  have h : ∀ x y, p x y * Real.logb 2 (p x y / (∑ y', p x y'))
      = (1 / Real.log 2) * (p x y * Real.log (p x y / (∑ y', p x y'))) := by
    intro x y; rw [Real.logb]; ring
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => h x y))]
  rw [Finset.sum_congr rfl (fun x _ => by rw [← Finset.mul_sum])]
  rw [← Finset.mul_sum]
  ring

lemma jointEntropy_eq_neg_mul_sum_log {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → κ → ℝ) :
    MathlibEnv.jointEntropy p = -(1 / Real.log 2) * ∑ x, ∑ y, p x y * Real.log (p x y) := by
  unfold MathlibEnv.jointEntropy
  rw [entropy_eq_neg_mul_sum_log]
  congr 1
  rw [Fintype.sum_prod_type]

/-- 有限联合分布的链式法则：`H(X,Y) = H(X) + H(Y|X)`。 -/
theorem jointEntropy_eq_entropy_margX_add_condEntropy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → κ → ℝ) (hp : MathlibEnv.IsJointPMF p) :
    MathlibEnv.jointEntropy p = MathlibEnv.entropy (MathlibEnv.margX p)
      + MathlibEnv.condEntropy p := by
  rw [jointEntropy_eq_neg_mul_sum_log, entropy_eq_neg_mul_sum_log,
    condEntropy_eq_neg_mul_sum_log]
  have hA : (∑ x, ∑ y, p x y * Real.log (p x y))
      = (∑ x, (∑ y, p x y) * Real.log (∑ y, p x y))
        + ∑ x, ∑ y, p x y * Real.log (p x y / (∑ y', p x y')) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    exact sum_mul_log_eq (fun y => p x y) (fun y => hp.nonneg x y)
  rw [hA]
  unfold MathlibEnv.margX
  ring

lemma sum_y_jointCount (m : Fin 16 → Fin 8) (k : ℕ) (q : RotSt m k) :
    (∑ y : Fin k → Fin 2, jointCount m k q y)
      = (Finset.univ.filter (fun v : Fin k → Fin 128 => rotObs m k v = q)).card := by
  unfold jointCount
  have h := Finset.sum_fiberwise
    (s := Finset.univ.filter (fun v : Fin k → Fin 128 => rotObs m k v = q))
    (g := fun v : Fin k → Fin 128 => rotTaskY k v) (f := fun _ : Fin k → Fin 128 => (1 : ℕ))
  rw [Finset.card_eq_sum_ones, ← h]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma sum_jointCount_total (m : Fin 16 → Fin 8) (k : ℕ) :
    (∑ q : RotSt m k, ∑ y : Fin k → Fin 2, jointCount m k q y) = 128 ^ k := by
  rw [Finset.sum_congr rfl (fun q _ => sum_y_jointCount m k q)]
  have h := Finset.sum_fiberwise
    (s := (Finset.univ : Finset (Fin k → Fin 128))) (g := rotObs m k)
    (f := fun _ : Fin k → Fin 128 => (1 : ℕ))
  have hcard : (Finset.univ : Finset (Fin k → Fin 128)).card = 128 ^ k := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [Finset.sum_congr rfl (fun q _ => Finset.card_eq_sum_ones _)]
  rw [← hcard, Finset.card_eq_sum_ones]
  exact h

lemma rotJoint_isPMF (m : Fin 16 → Fin 8) (k : ℕ) :
    MathlibEnv.IsJointPMF (rotJoint m k) := by
  constructor
  · intro q y
    unfold rotJoint
    positivity
  · unfold rotJoint
    have hnat : (∑ q : RotSt m k, ∑ y : Fin k → Fin 2, jointCount m k q y) = 128 ^ k :=
      sum_jointCount_total m k
    have hcast : (∑ q : RotSt m k, ∑ y : Fin k → Fin 2, (jointCount m k q y : ℝ))
        = (128 : ℝ) ^ k := by
      exact_mod_cast hnat
    have hsplit : (∑ q : RotSt m k, ∑ y : Fin k → Fin 2, (jointCount m k q y : ℝ) / (128 : ℝ) ^ k)
        = (∑ q : RotSt m k, ∑ y : Fin k → Fin 2, (jointCount m k q y : ℝ)) / (128 : ℝ) ^ k := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.sum_div]
    rw [hsplit, hcast]
    exact div_self (by positivity)

/-- `rotMI = H(Y) - H(Y|Q)` 与 `MathlibEnv.mutualInfo` 字面一致。 -/
theorem rotMI_eq_mutualInfo (m : Fin 16 → Fin 8) (k : ℕ) :
    rotMI m k = MathlibEnv.mutualInfo (rotJoint m k) := by
  unfold rotMI MathlibEnv.mutualInfo
  rw [jointEntropy_eq_entropy_margX_add_condEntropy (rotJoint m k) (rotJoint_isPMF m k)]
  unfold rotHY rotCondEntropy
  ring


end MathlibEnv.V6R23
