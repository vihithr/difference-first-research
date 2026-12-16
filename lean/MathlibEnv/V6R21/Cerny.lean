/-
# MathlibEnv.V6R21.Cerny

R21（题书 21 号）§S4：**Černý 族**。状态 `Fin r`（`r ≥ 2`），`z = r−1`，`L = 2r−1`：

* 动作 0（`cernyStep0`）：固定除 `z` 外的所有状态，只把 `z` 送到 `0`；
* 动作 1（`cernyStep1`）：循环右移（在 `val` 坐标上是 `+1 (mod r)`，`z ↦ 0`）；
* `π = (2,…,2,1)/L`（前 `r−1` 个 `2/L`，`z` 处 `1/L`），`u = (e_z − e_0)/L`，`Λ(1) = 3/(2L)`；
* 同步词 `0 (1^{r−1} 0)^{r−2}`（长度 `1 + r(r−2)`，把全部状态送到 `0`）。

本文件只 `import MathlibEnv.V6R21.Basic`；跨组定义不在此重复。所有结论的量词都是
`∀ r, 2 ≤ r → …`，矩阵量（`Tmat/Pmat/Dmat/uVec/wNormSq/lamM/firstLag`）全部来自冻结接口。
-/
import MathlibEnv.V6R21.Basic

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R21.Cerny

variable {r : ℕ}

/-! ## 1. 机器与基本字面引理 -/

/-- `L = 2r − 1`（题书 §S4 的长度参数）。 -/
def cernyL (r : ℕ) : ℕ := 2 * r - 1

/-- `L` 视为有理数。 -/
def cernyLQ (r : ℕ) : ℚ := ((2 * r - 1 : ℕ) : ℚ)

/-- 输入 0 的后继：固定除 `z = r−1` 外的所有状态，只把 `z` 送到 `0`。 -/
def cernyStep0 {r : ℕ} (i : Fin r) : Fin r :=
  ⟨if i.val + 1 = r then 0 else i.val, by split <;> omega⟩

/-- 输入 1 的后继：循环右移，即 `val` 加一再模 `r`（`z ↦ 0`，`i ↦ i+1`）。 -/
def cernyStep1 {r : ℕ} (i : Fin r) : Fin r :=
  ⟨if i.val + 1 = r then 0 else i.val + 1, by split <;> omega⟩

/-- `cernyStep1` 的逆（前驱）：`0 ↦ z`，`i ↦ i−1`。 -/
def cernyPred {r : ℕ} (j : Fin r) : Fin r :=
  ⟨if j.val = 0 then r - 1 else j.val - 1, by split <;> omega⟩

/-- 零点 `z = r−1`（`r ≥ 2`）。 -/
def cernyZ (hr : 2 ≤ r) : Fin r := ⟨r - 1, by omega⟩

/-- 状态 `0`（`r ≥ 2`）。 -/
def cernyZero (hr : 2 ≤ r) : Fin r := ⟨0, by omega⟩

/-- Černý 族机器：`step0 = cernyStep0`，`step1 = cernyStep1`。 -/
def cernyMachine (r : ℕ) : Machine r :=
  ⟨fun i => cernyStep0 i, fun i => cernyStep1 i⟩

@[simp] lemma cernyMachine_step0 (i : Fin r) : (cernyMachine r).step0 i = cernyStep0 i := rfl

@[simp] lemma cernyMachine_step1 (i : Fin r) : (cernyMachine r).step1 i = cernyStep1 i := rfl

@[simp] lemma cernyStep0_val (i : Fin r) :
    (cernyStep0 i).val = if i.val + 1 = r then 0 else i.val := rfl

@[simp] lemma cernyStep1_val (i : Fin r) :
    (cernyStep1 i).val = if i.val + 1 = r then 0 else i.val + 1 := rfl

@[simp] lemma cernyPred_val (j : Fin r) :
    (cernyPred j).val = if j.val = 0 then r - 1 else j.val - 1 := rfl

@[simp] lemma cernyZ_val (hr : 2 ≤ r) : (cernyZ hr).val = r - 1 := rfl

@[simp] lemma cernyZero_val (hr : 2 ≤ r) : (cernyZero hr).val = 0 := rfl

/-- 不在末位时动作 0 不动。 -/
lemma cernyStep0_eq_self (i : Fin r) (h : i.val + 1 ≠ r) : cernyStep0 i = i := by
  apply Fin.ext
  simp [h]

/-- 末位 `z` 被动作 0 送到 `0`。 -/
lemma cernyStep0_of_last (i : Fin r) (h : i.val + 1 = r) (hr : 2 ≤ r) :
    cernyStep0 i = cernyZero hr := by
  apply Fin.ext
  simp [h]

/-- 末位 `z` 被动作 1 送到 `0`（循环移位经过 `z` 时归零）。 -/
lemma cernyStep1_of_last (i : Fin r) (h : i.val + 1 = r) (hr : 2 ≤ r) :
    cernyStep1 i = cernyZero hr := by
  apply Fin.ext
  simp [h]

/-- 不在末位时动作 1 的 `val` 就是 `+1`。 -/
lemma cernyStep1_of_not_last (i : Fin r) (h : i.val + 1 ≠ r) :
    (cernyStep1 i).val = i.val + 1 := by
  simp [h]

/-- 动作 0 的原像刻画：`step0 i = 0 ↔ i = 0 或 i = z`。 -/
lemma cernyStep0_eq_zero_iff (hr : 2 ≤ r) (i : Fin r) :
    cernyStep0 i = cernyZero hr ↔ i = cernyZero hr ∨ i = cernyZ hr := by
  constructor
  · intro h
    by_cases hi : i.val + 1 = r
    · right
      apply Fin.ext
      simp [cernyZ]
      omega
    · left
      have h2 := cernyStep0_eq_self i hi
      rwa [h2] at h
  · intro h
    rcases h with h | h
    · rw [h]
      apply Fin.ext
      simp
    · rw [h]
      apply Fin.ext
      simp [cernyZ]
      omega

/-- 前驱是动作 1 的左逆。 -/
@[simp] lemma cernyPred_cernyStep1 (i : Fin r) : cernyPred (cernyStep1 i) = i := by
  apply Fin.ext
  by_cases h : i.val + 1 = r
  · have h1 : (cernyStep1 i).val = 0 := by simp [h]
    rw [cernyPred_val, h1]
    simp
    omega
  · have h1 : (cernyStep1 i).val = i.val + 1 := by simp [h]
    rw [cernyPred_val, h1]
    simp

/-- 前驱是动作 1 的右逆。 -/
@[simp] lemma cernyStep1_cernyPred (j : Fin r) : cernyStep1 (cernyPred j) = j := by
  apply Fin.ext
  by_cases h : j.val = 0
  · have hv : (cernyPred j).val = r - 1 := by simp [h]
    have hsub : (cernyPred j).val + 1 = r := by rw [hv]; omega
    rw [cernyStep1_val, if_pos hsub]
    simp [h]
  · have hv : (cernyPred j).val = j.val - 1 := by simp [h]
    have hne : (cernyPred j).val + 1 ≠ r := by rw [hv]; omega
    rw [cernyStep1_val, if_neg hne, hv]
    omega

/-- 动作 1 作为置换。 -/
def cernyCyc (r : ℕ) : Equiv.Perm (Fin r) where
  toFun := cernyStep1
  invFun := cernyPred
  left_inv := cernyPred_cernyStep1
  right_inv := cernyStep1_cernyPred

/-- 动作 0 把前驱压成“减一”（在 `0` 处截断）：块 `1^{r−1} 0` 的作用。 -/
def cernyDec {r : ℕ} (i : Fin r) : Fin r := ⟨i.val - 1, by omega⟩

@[simp] lemma cernyDec_val (i : Fin r) : (cernyDec i).val = i.val - 1 := rfl

lemma cernyZero_ne_z (hr : 2 ≤ r) : cernyZero hr ≠ cernyZ hr := by
  intro h
  have h1 := congrArg Fin.val h
  simp at h1
  omega

lemma cernyPred_zero (hr : 2 ≤ r) : cernyPred (cernyZero hr) = cernyZ hr := by
  apply Fin.ext
  simp [cernyPred, cernyZ, cernyZero]

/-- 非零状态下前驱仍不是 `z`。 -/
lemma cernyPred_ne_z (hr : 2 ≤ r) (j : Fin r) (hj : j ≠ cernyZero hr) :
    cernyPred j ≠ cernyZ hr := by
  intro h
  have h1 := congrArg Fin.val h
  have hj0 : j.val ≠ 0 := by
    intro hh
    exact hj (by apply Fin.ext; simpa [cernyZero] using hh)
  simp [cernyPred, cernyZ, hj0] at h1
  omega

/-- `step0` 作用在前驱上等于 `cernyDec`。 -/
lemma cernyStep0_cernyPred (hr : 2 ≤ r) (i : Fin r) :
    cernyStep0 (cernyPred i) = cernyDec i := by
  apply Fin.ext
  by_cases h : i.val = 0
  · have hv : (cernyPred i).val = r - 1 := by simp [h]
    have hsub : (cernyPred i).val + 1 = r := by rw [hv]; omega
    rw [cernyStep0_val, if_pos hsub]
    simp [cernyDec, h]
  · have hv : (cernyPred i).val = i.val - 1 := by simp [h]
    have hne : (cernyPred i).val + 1 ≠ r := by rw [hv]; omega
    rw [cernyStep0_val, if_neg hne, hv]
    simp [cernyDec]

/-! ## 2. 平稳分布 `π = (2,…,2,1)/L` -/

/-- 平稳分布的候选：`i = z` 处 `1/L`，其余 `2/L`。 -/
def cernyPi (r : ℕ) : Fin r → ℚ :=
  fun i => if i.val + 1 = r then 1 / cernyLQ r else 2 / cernyLQ r

lemma cernyLQ_pos (hr : 2 ≤ r) : 0 < cernyLQ r := by
  have h : 2 * r - 1 ≠ 0 := by omega
  simp only [cernyLQ]
  exact_mod_cast Nat.pos_of_ne_zero h

lemma cernyLQ_ne_zero (hr : 2 ≤ r) : cernyLQ r ≠ 0 := ne_of_gt (cernyLQ_pos hr)

/-- `π_z = 1/L`。 -/
lemma cernyPi_z (hr : 2 ≤ r) : cernyPi r (cernyZ hr) = 1 / cernyLQ r := by
  have h : r - 1 + 1 = r := by omega
  simp [cernyPi, h]

/-- `i ≠ z` 时 `π_i = 2/L`。 -/
lemma cernyPi_of_ne (hr : 2 ≤ r) (i : Fin r) (hi : i ≠ cernyZ hr) :
    cernyPi r i = 2 / cernyLQ r := by
  have h : i.val + 1 ≠ r := by
    intro h
    exact hi (by apply Fin.ext; simp [cernyZ]; omega)
  simp [cernyPi, h]

lemma cernyPi_zero (hr : 2 ≤ r) : cernyPi r (cernyZero hr) = 2 / cernyLQ r :=
  cernyPi_of_ne hr _ (cernyZero_ne_z hr)

lemma cernyPi_pred_of_ne (hr : 2 ≤ r) (j : Fin r) (hj : j ≠ cernyZero hr) :
    cernyPi r (cernyPred j) = 2 / cernyLQ r :=
  cernyPi_of_ne hr _ (cernyPred_ne_z hr j hj)

/-! ## 3. 两个像求和恒等式（供 `πP = π` 与 `u = πD` 使用） -/

/-- 支撑只有两点的求和。 -/
lemma sum_two {a b : Fin r} (hab : a ≠ b) (f : Fin r → ℚ)
    (hf : ∀ i, i ≠ a → i ≠ b → f i = 0) : ∑ i, f i = f a + f b := by
  have h1 : ∑ i, f i = f a + (Finset.univ.erase a).sum f := by
    rw [← Finset.add_sum_erase (Finset.univ) f (Finset.mem_univ a)]
  rw [h1]
  have h2 : (Finset.univ.erase a).sum f = f b := by
    refine Finset.sum_eq_single b ?_ ?_
    · intro c hc hcb
      exact hf c (Finset.mem_erase.mp hc).1 hcb
    · intro hb
      exact absurd (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩) hb
  rw [h2]

/-- 支撑只有一点的求和。 -/
lemma sum_single_supp (a : Fin r) (f : Fin r → ℚ) (hf : ∀ i, i ≠ a → f i = 0) :
    ∑ i, f i = f a :=
  Finset.sum_eq_single a (s := Finset.univ) (fun b _ hb => hf b hb)
    (fun h => absurd (Finset.mem_univ a) h)

/-- 动作 0 在 `j = 0` 处的像求和：原像为 `{0, z}`。 -/
lemma sum_pi_mul_step0_zero (hr : 2 ≤ r) (g : Fin r → ℚ) :
    (∑ i, cernyPi r i * g i * (if cernyStep0 i = cernyZero hr then (1 : ℚ) else 0))
      = cernyPi r (cernyZero hr) * g (cernyZero hr)
        + cernyPi r (cernyZ hr) * g (cernyZ hr) := by
  have hz : cernyZero hr ≠ cernyZ hr := cernyZero_ne_z hr
  rw [sum_two hz (fun i => cernyPi r i * g i *
    (if cernyStep0 i = cernyZero hr then (1 : ℚ) else 0)) ?_]
  · rw [show cernyStep0 (cernyZero hr) = cernyZero hr from by
      apply Fin.ext; simp,
      show cernyStep0 (cernyZ hr) = cernyZero hr from by
      apply Fin.ext; simp [cernyZ]; omega]
    simp
  · intro i hi0 hiz
    have hne : cernyStep0 i ≠ cernyZero hr := by
      intro h
      rcases (cernyStep0_eq_zero_iff hr i).mp h with h' | h'
      · exact hi0 h'
      · exact hiz h'
    simp [hne]

/-- 动作 0 在 `j = z` 处的像求和：没有原像。 -/
lemma sum_pi_mul_step0_z (hr : 2 ≤ r) (g : Fin r → ℚ) :
    (∑ i, cernyPi r i * g i * (if cernyStep0 i = cernyZ hr then (1 : ℚ) else 0)) = 0 := by
  have hzz : cernyStep0 (cernyZ hr) ≠ cernyZ hr := by
    rw [show cernyStep0 (cernyZ hr) = cernyZero hr from by
      apply Fin.ext; simp [cernyZ]; omega]
    exact cernyZero_ne_z hr
  rw [sum_single_supp (cernyZ hr) (fun i => cernyPi r i * g i *
    (if cernyStep0 i = cernyZ hr then (1 : ℚ) else 0)) ?_]
  · simp [hzz]
  · intro i hi
    have hne : cernyStep0 i ≠ cernyZ hr := by
      by_cases hil : i.val + 1 = r
      · rw [cernyStep0_of_last i hil hr]
        exact cernyZero_ne_z hr
      · rw [cernyStep0_eq_self i hil]
        exact hi
    simp [hne]

/-- 动作 0 在其余 `j` 处的像求和：原像只有 `j` 自身。 -/
lemma sum_pi_mul_step0_other (hr : 2 ≤ r) (g : Fin r → ℚ) (j : Fin r)
    (h0 : j ≠ cernyZero hr) (hz : j ≠ cernyZ hr) :
    (∑ i, cernyPi r i * g i * (if cernyStep0 i = j then (1 : ℚ) else 0))
      = cernyPi r j * g j := by
  have hjj : cernyStep0 j = j := by
    apply cernyStep0_eq_self
    intro h
    exact hz (by apply Fin.ext; simp [cernyZ]; omega)
  rw [sum_single_supp j (fun i => cernyPi r i * g i *
    (if cernyStep0 i = j then (1 : ℚ) else 0)) ?_]
  · simp [hjj]
  · intro i hi
    have hne : cernyStep0 i ≠ j := by
      by_cases hil : i.val + 1 = r
      · rw [cernyStep0_of_last i hil hr]
        exact h0.symm
      · rw [cernyStep0_eq_self i hil]
        exact hi
    simp [hne]

/-- 动作 1 的像求和（动作 1 是置换，原像唯一：`cernyPred j`）。 -/
lemma sum_pi_mul_step1 (_hr : 2 ≤ r) (g : Fin r → ℚ) (j : Fin r) :
    (∑ i, cernyPi r i * g i * (if cernyStep1 i = j then (1 : ℚ) else 0))
      = cernyPi r (cernyPred j) * g (cernyPred j) := by
  set F : Fin r → ℚ :=
    fun i => cernyPi r i * g i * (if cernyStep1 i = j then (1 : ℚ) else 0) with hF
  have hreindex : (∑ i, F i) = ∑ k, F (cernyPred k) :=
    (Equiv.sum_comp (cernyCyc r).symm F).symm
  rw [hreindex]
  rw [Finset.sum_eq_single j
    (fun c _ hc => by simp [F, hc])
    (fun h => absurd (Finset.mem_univ j) h)]
  simp [F]

/-- 上一条的 `g = 1` 特例（`πP = π` 与 `u = πD` 直接用）。 -/
lemma sum_pi_step0_zero (hr : 2 ≤ r) :
    (∑ i, cernyPi r i * (if cernyStep0 i = cernyZero hr then (1 : ℚ) else 0))
      = cernyPi r (cernyZero hr) + cernyPi r (cernyZ hr) := by
  simpa using sum_pi_mul_step0_zero hr (fun _ => 1)

lemma sum_pi_step0_z (hr : 2 ≤ r) :
    (∑ i, cernyPi r i * (if cernyStep0 i = cernyZ hr then (1 : ℚ) else 0)) = 0 := by
  simpa using sum_pi_mul_step0_z hr (fun _ => 1)

lemma sum_pi_step0_other (hr : 2 ≤ r) (j : Fin r)
    (h0 : j ≠ cernyZero hr) (hz : j ≠ cernyZ hr) :
    (∑ i, cernyPi r i * (if cernyStep0 i = j then (1 : ℚ) else 0)) = cernyPi r j := by
  simpa using sum_pi_mul_step0_other hr (fun _ => 1) j h0 hz

lemma sum_pi_step1 (hr : 2 ≤ r) (j : Fin r) :
    (∑ i, cernyPi r i * (if cernyStep1 i = j then (1 : ℚ) else 0))
      = cernyPi r (cernyPred j) := by
  simpa using sum_pi_mul_step1 hr (fun _ => 1) j

/-! ## 4. `π` 平稳 -/

/-- `π = (2,…,2,1)/L` 是 Černý 族机器的平稳分布（行向量约定）。 -/
theorem cerny_stationary (hr : 2 ≤ r) :
    (cernyMachine r).IsStationary (cernyPi r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [cernyPi]
    split
    · exact div_nonneg (by norm_num) (le_of_lt (cernyLQ_pos hr))
    · exact div_nonneg (by norm_num) (le_of_lt (cernyLQ_pos hr))
  · have hpt : ∀ i : Fin r, cernyPi r i
        = 2 / cernyLQ r - (1 / cernyLQ r) * (if i.val + 1 = r then (1 : ℚ) else 0) := by
      intro i
      by_cases h : i.val + 1 = r
      · simp [cernyPi, h] <;> try ring
      · simp [cernyPi, h] <;> try ring
    have h1 : (∑ i : Fin r, (if i.val + 1 = r then (1 : ℚ) else 0)) = 1 := by
      have hf : ∀ i : Fin r, i ≠ cernyZ hr →
          (if i.val + 1 = r then (1 : ℚ) else 0) = 0 := by
        intro i hi
        have h : i.val + 1 ≠ r := by
          intro hh
          exact hi (by apply Fin.ext; simp [cernyZ]; omega)
        simp [h]
      rw [sum_single_supp (cernyZ hr) _ hf]
      have hz : r - 1 + 1 = r := by omega
      simp [cernyZ, hz]
    have hmain : (∑ i, cernyPi r i)
        = (r : ℚ) * (2 / cernyLQ r) - (1 / cernyLQ r) * 1 := by
      rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_sub_distrib,
        ← Finset.mul_sum, h1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp [nsmul_eq_mul]
    rw [hmain]
    have hLq : cernyLQ r = 2 * (r : ℚ) - 1 := by
      unfold cernyLQ
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]
      push_cast
      ring
    have hne : cernyLQ r ≠ 0 := cernyLQ_ne_zero hr
    field_simp
    rw [hLq]
    ring
  · intro j
    have hP : ∀ i, (cernyMachine r).Pmat i j
        = ((if cernyStep0 i = j then (1 : ℚ) else 0)
            + (if cernyStep1 i = j then (1 : ℚ) else 0)) / 2 := by
      intro i
      rw [Machine.Pmat_unfold, Machine.Tmat_unfold, Machine.Tmat_unfold]
      simp [cernyMachine]
    have hsplit : (∑ i, cernyPi r i * (cernyMachine r).Pmat i j)
        = (1 / 2) * (∑ i, cernyPi r i * (if cernyStep0 i = j then (1 : ℚ) else 0))
          + (1 / 2) * (∑ i, cernyPi r i * (if cernyStep1 i = j then (1 : ℚ) else 0)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by rw [hP i]; ring)
    rw [hsplit]
    by_cases h0 : j = cernyZero hr
    · subst h0
      rw [sum_pi_step0_zero hr, sum_pi_step1 hr, cernyPred_zero hr,
        cernyPi_zero hr, cernyPi_z hr]
      have hL : cernyLQ r ≠ 0 := cernyLQ_ne_zero hr
      field_simp
      ring
    · by_cases hz : j = cernyZ hr
      · subst hz
        rw [sum_pi_step0_z hr, sum_pi_step1 hr]
        have hpz : cernyPi r (cernyPred (cernyZ hr)) = 2 / cernyLQ r :=
          cernyPi_pred_of_ne hr _ (cernyZero_ne_z hr).symm
        rw [hpz, cernyPi_z hr]
        have hL : cernyLQ r ≠ 0 := cernyLQ_ne_zero hr
        field_simp
        ring
      · rw [sum_pi_step0_other hr j h0 hz, sum_pi_step1 hr,
          cernyPi_pred_of_ne hr j h0, cernyPi_of_ne hr j hz]
        have hL : cernyLQ r ≠ 0 := cernyLQ_ne_zero hr
        field_simp
        ring

/-! ## 5. `u = (e_z − e_0)/L` 与 `Λ(1) = 3/(2L)` -/

/-- 坐标指示 `δ_a(b) = 1[b = a]`。 -/
def cernyDelta {r : ℕ} (a : Fin r) : Fin r → ℚ := fun b => if b = a then 1 else 0

/-- `u = πD = (e_z − e_0)/L`（逐分量）。 -/
theorem cerny_uVec (hr : 2 ≤ r) (j : Fin r) :
    (cernyMachine r).uVec (cernyPi r) j
      = (cernyDelta (cernyZ hr) j - cernyDelta (cernyZero hr) j) / cernyLQ r := by
  have hD : ∀ i, (cernyMachine r).Dmat i j
      = ((if cernyStep1 i = j then (1 : ℚ) else 0)
          - (if cernyStep0 i = j then (1 : ℚ) else 0)) / 2 := by
    intro i
    rw [Machine.Dmat_unfold, Machine.Tmat_unfold, Machine.Tmat_unfold]
    simp [cernyMachine]
  have hkey : ∀ i, cernyPi r i * (cernyMachine r).Dmat i j
      = (1 / 2) * (cernyPi r i * (if cernyStep1 i = j then (1 : ℚ) else 0))
        - (1 / 2) * (cernyPi r i * (if cernyStep0 i = j then (1 : ℚ) else 0)) := by
    intro i
    rw [hD i]; ring
  have hsum : (cernyMachine r).uVec (cernyPi r) j
      = (1 / 2) * (∑ i, cernyPi r i * (if cernyStep1 i = j then (1 : ℚ) else 0))
        - (1 / 2) * (∑ i, cernyPi r i * (if cernyStep0 i = j then (1 : ℚ) else 0)) := by
    rw [Machine.uVec_unfold, Finset.sum_congr rfl (fun i _ => hkey i),
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum]
  by_cases h0 : j = cernyZero hr
  · subst h0
    rw [sum_pi_step0_zero hr, sum_pi_step1 hr, cernyPred_zero hr,
      cernyPi_zero hr, cernyPi_z hr]
    simp [cernyDelta, cernyZero_ne_z hr] <;> ring
  · by_cases hz : j = cernyZ hr
    · subst hz
      rw [sum_pi_step0_z hr, sum_pi_step1 hr]
      have hpz : cernyPi r (cernyPred (cernyZ hr)) = 2 / cernyLQ r :=
        cernyPi_pred_of_ne hr _ (cernyZero_ne_z hr).symm
      rw [hpz]
      simp [cernyDelta, cernyZero_ne_z hr, (cernyZero_ne_z hr).symm] <;> ring
    · rw [sum_pi_step0_other hr j h0 hz, sum_pi_step1 hr,
        cernyPi_pred_of_ne hr j h0, cernyPi_of_ne hr j hz]
      simp [cernyDelta, h0, hz] <;> ring

/-- `u` 的分段取值：`u_0 = −1/L`、`u_z = 1/L`、其余 `0`。 -/
theorem cerny_uVec_piecewise (hr : 2 ≤ r) (j : Fin r) :
    (cernyMachine r).uVec (cernyPi r) j
      = if j = cernyZero hr then -(1 / cernyLQ r)
        else if j = cernyZ hr then 1 / cernyLQ r else 0 := by
  rw [cerny_uVec hr j]
  by_cases h0 : j = cernyZero hr
  · subst h0
    simp [cernyDelta, cernyZero_ne_z hr] <;> try ring
  · by_cases hz : j = cernyZ hr
    · subst hz
      simp [cernyDelta, cernyZero_ne_z hr, (cernyZero_ne_z hr).symm] <;> try ring
    · simp [cernyDelta, h0, hz] <;> try ring

/-- `Λ(1) = ‖u‖²_{π⁻¹} = 3/(2L)`。 -/
theorem cerny_first_lag (hr : 2 ≤ r) :
    (cernyMachine r).firstLag (cernyPi r) = 3 / (2 * cernyLQ r) := by
  have hz : cernyZero hr ≠ cernyZ hr := cernyZero_ne_z hr
  have hu : ∀ j, (cernyMachine r).uVec (cernyPi r) j
      = if j = cernyZero hr then -(1 / cernyLQ r)
        else if j = cernyZ hr then 1 / cernyLQ r else 0 := cerny_uVec_piecewise hr
  have hFL : (cernyMachine r).firstLag (cernyPi r)
      = ∑ j, ((cernyMachine r).uVec (cernyPi r) j) ^ 2 / cernyPi r j := rfl
  rw [hFL]
  have hf : ∀ i : Fin r, i ≠ cernyZero hr → i ≠ cernyZ hr →
      ((cernyMachine r).uVec (cernyPi r) i) ^ 2 / cernyPi r i = 0 := by
    intro i hi0 hiz
    rw [hu i, if_neg hi0, if_neg hiz]
    simp
  rw [sum_two hz (fun j => ((cernyMachine r).uVec (cernyPi r) j) ^ 2 / cernyPi r j) hf]
  rw [hu (cernyZero hr), hu (cernyZ hr)]
  rw [if_pos rfl]
  rw [if_neg (cernyZero_ne_z hr).symm, if_pos rfl]
  rw [cernyPi_zero hr, cernyPi_z hr]
  have hL : cernyLQ r ≠ 0 := cernyLQ_ne_zero hr
  field_simp
  ring

/-- `Λ(1) = lamM 1 = 3/(2L)`（与接口的 `lamM` 对齐）。 -/
theorem cerny_first_lag_lamM (hr : 2 ≤ r) :
    (cernyMachine r).lamM (cernyPi r) 1 = 3 / (2 * cernyLQ r) := by
  rw [← Machine.firstLag_eq_lamM_one]
  exact cerny_first_lag hr

/-! ## 6. 同步词 `0 (1^{r−1} 0)^{r−2}` -/

/-- 按词作用：从左到右读词。 -/
def runWord {r : ℕ} (M : Machine r) : List Bool → Fin r → Fin r
  | [], i => i
  | a :: w, i => runWord M w (if a then M.step1 i else M.step0 i)

@[simp] lemma runWord_nil (M : Machine r) (i : Fin r) : runWord M [] i = i := rfl

@[simp] lemma runWord_cons (M : Machine r) (a : Bool) (w : List Bool) (i : Fin r) :
    runWord M (a :: w) i = runWord M w (if a then M.step1 i else M.step0 i) := rfl

@[simp] lemma runWord_cons_false (M : Machine r) (w : List Bool) (i : Fin r) :
    runWord M (false :: w) i = runWord M w (M.step0 i) := rfl

@[simp] lemma runWord_cons_true (M : Machine r) (w : List Bool) (i : Fin r) :
    runWord M (true :: w) i = runWord M w (M.step1 i) := rfl

lemma runWord_append (M : Machine r) (w₁ w₂ : List Bool) (i : Fin r) :
    runWord M (w₁ ++ w₂) i = runWord M w₂ (runWord M w₁ i) := by
  induction w₁ generalizing i with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp [ih]

lemma runWord_replicate_true (M : Machine r) (n : ℕ) (i : Fin r) :
    runWord M (List.replicate n true) i = M.step1^[n] i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, runWord_cons_true, ih]
    exact (Function.iterate_succ_apply M.step1 n i).symm

lemma runWord_singleton_false (M : Machine r) (i : Fin r) :
    runWord M [false] i = M.step0 i := by
  simp

lemma runWord_replicate_flatten (M : Machine r) (n : ℕ) (b : List Bool) (i : Fin r) :
    runWord M (List.replicate n b).flatten i = (runWord M b)^[n] i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, runWord_append, ih]
    rfl

/-- 动作 1 迭代 `k` 次的 `val`：`(i + k) mod r`。 -/
lemma cernyStep1_iterate_val (hr : 2 ≤ r) (k : ℕ) (i : Fin r) :
    (cernyStep1^[k] i).val = (i.val + k) % r := by
  induction k with
  | zero => rw [Function.iterate_zero_apply, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', cernyStep1_val, ih]
    have hmod : ((i.val + k) % r + 1) % r = ((i.val + k) + 1) % r := by
      have h := Nat.add_mod (i.val + k) 1 r
      rw [Nat.mod_eq_of_lt (show 1 < r by omega)] at h
      exact h.symm
    have harg : i.val + k.succ = (i.val + k) + 1 := by
      rw [Nat.succ_eq_add_one, Nat.add_assoc]
    rw [harg]
    by_cases hlast : (i.val + k) % r + 1 = r
    · rw [if_pos hlast, ← hmod, hlast, Nat.mod_self]
    · have hlt : (i.val + k) % r + 1 < r := by
        have hle : (i.val + k) % r + 1 ≤ r := by
          have h := Nat.mod_lt (i.val + k) (show 0 < r by omega)
          omega
        exact lt_of_le_of_ne hle hlast
      rw [if_neg hlast, ← hmod, Nat.mod_eq_of_lt hlt]

/-- 动作 1 迭代 `r` 次回到原状态。 -/
lemma cernyStep1_iterate_r (hr : 2 ≤ r) (i : Fin r) : cernyStep1^[r] i = i := by
  apply Fin.ext
  rw [cernyStep1_iterate_val hr r i, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- 动作 1 迭代 `r−1` 次等于前驱。 -/
lemma cernyStep1_iterate_pred (hr : 2 ≤ r) (i : Fin r) :
    cernyStep1^[r - 1] i = cernyPred i := by
  have h1 : cernyStep1 (cernyStep1^[r - 1] i) = i := by
    rw [← Function.iterate_succ_apply' cernyStep1 (r - 1) i]
    have hs : (r - 1).succ = r := by omega
    rw [hs, cernyStep1_iterate_r hr i]
  have h2 := congrArg cernyPred h1
  simpa using h2

/-- 块 `1^{r−1} 0` 作用在任意状态上得到 `cernyDec`。 -/
lemma runWord_cernyBlock (hr : 2 ≤ r) (i : Fin r) :
    runWord (cernyMachine r) (List.replicate (r - 1) true ++ [false]) i = cernyDec i := by
  rw [runWord_append]
  have hstep : runWord (cernyMachine r) (List.replicate (r - 1) true) i = cernyPred i := by
    rw [runWord_replicate_true]
    exact cernyStep1_iterate_pred hr i
  rw [hstep, runWord_singleton_false]
  exact cernyStep0_cernyPred hr i

/-- `cernyDec` 迭代 `k` 次把 `val` 减 `k`（在 `0` 处截断）。 -/
lemma cernyDec_iterate_val (k : ℕ) (i : Fin r) :
    (cernyDec^[k] i).val = i.val - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (cernyDec^[k] i).val - 1 = i.val - (k + 1)
    rw [ih, Nat.sub_sub]

/-- 同步词 `0 (1^{r−1} 0)^{r−2}`。 -/
def cernyWord (r : ℕ) : List Bool :=
  false :: (List.replicate (r - 2) (List.replicate (r - 1) true ++ [false])).flatten

/-- 同步词的长度 `1 + r(r−2)`。 -/
lemma cernyWord_length (hr : 2 ≤ r) : (cernyWord r).length = 1 + r * (r - 2) := by
  have hblk : (List.replicate (r - 1) true ++ [false] : List Bool).length = r := by
    simp [List.length_append]
    omega
  have hrep : (List.replicate (r - 2) (List.replicate (r - 1) true ++ [false])).flatten.length
      = (r - 2) * r := by
    rw [List.length_flatten]
    have hmap : (List.map List.length
        (List.replicate (r - 2) (List.replicate (r - 1) true ++ [false])))
        = List.replicate (r - 2) r := by
      rw [List.map_replicate, hblk]
    rw [hmap, List.sum_replicate]
    simp [nsmul_eq_mul]
  simp only [cernyWord, List.length_cons]
  rw [hrep, Nat.mul_comm]
  omega

/-- **同步性**：词 `0 (1^{r−1} 0)^{r−2}` 把每个状态送到 `0`。 -/
theorem cerny_reset (hr : 2 ≤ r) :
    (∀ i : Fin r, runWord (cernyMachine r) (cernyWord r) i = cernyZero hr)
      ∧ (cernyWord r).length = 1 + r * (r - 2) := by
  constructor
  · intro i
    have hfun : runWord (cernyMachine r)
        (List.replicate (r - 1) true ++ [false]) = cernyDec := by
      funext x
      exact runWord_cernyBlock hr x
    rw [cernyWord, runWord_cons_false, runWord_replicate_flatten, hfun]
    apply Fin.ext
    rw [cernyDec_iterate_val, cernyZero_val]
    change (cernyStep0 i).val - (r - 2) = 0
    have hstep : (cernyStep0 i).val ≤ r - 2 := by
      rw [cernyStep0_val]
      split
      · omega
      · omega
    omega
  · exact cernyWord_length hr

/-! ## 7. 纸面界 `M_1 ≤ (5L−3)/(2L²)` 的有限截断版

题书 §S4 的三步纸面证明在 Lean 里落地为：`v_k = e_z P^k`、`g_k = Π⁻¹ v_k`、
方差差 `B_k = ∑_{i≠z} π_i (g_k i − g_{k+1} i)²`、漏项 `Z_k = π_z (g_k z − g_{k+1} z)²`，
`Λ(k+1) = (B_k + Z_k)/L²`，`∑_{k<N} B_k = ‖g_0‖² − ‖g_N‖² ≤ L − 1`，
`Z_0 = L`、`k ≥ 1` 时 `Z_k ≤ B_{k−1}/2`。截断到任意有限 `N` 都得上界；
无穷和只是再取单调有界极限（本文件只做有限截断，不声称已完成无穷和）。 -/

/-- `δ_a ᵥ* M` 的第 `j` 分量就是 `M a j`。 -/
lemma cerny_vecMul_delta (a : Fin r) (M : Matrix (Fin r) (Fin r) ℚ) (j : Fin r) :
    (Matrix.vecMul (cernyDelta a) M) j = M a j := by
  calc (Matrix.vecMul (cernyDelta a) M) j = ∑ i, cernyDelta a i * M i j := rfl
    _ = cernyDelta a a * M a j :=
        Finset.sum_eq_single a (fun b _ hb => by simp [cernyDelta, hb])
          (fun h => absurd (Finset.mem_univ a) h)
    _ = M a j := by simp [cernyDelta]

/-- 单字母矩阵按列求和为 `1`。 -/
lemma cerny_col_sum (a : Fin r) : (∑ j, (if a = j then (1 : ℚ) else 0)) = 1 := by
  rw [Finset.sum_ite_eq Finset.univ a (fun _ => (1 : ℚ))]
  simp

/-- `P` 的行和为 `1`。 -/
lemma cerny_Pmat_row_sum (hr : 2 ≤ r) (i : Fin r) :
    ∑ j, (cernyMachine r).Pmat i j = 1 := by
  have h : ∀ j, (cernyMachine r).Pmat i j
      = ((if cernyStep0 i = j then (1 : ℚ) else 0)
          + (if cernyStep1 i = j then (1 : ℚ) else 0)) / 2 := by
    intro j
    rw [Machine.Pmat_unfold, Machine.Tmat_unfold, Machine.Tmat_unfold]
    simp [cernyMachine]
  rw [Finset.sum_congr rfl (fun j _ => h j), ← Finset.sum_div, Finset.sum_add_distrib,
    cerny_col_sum (cernyStep0 i), cerny_col_sum (cernyStep1 i)]
  norm_num

/-- `P^k` 的行和仍为 `1`。 -/
lemma cerny_pow_row_sum (hr : 2 ≤ r) (k : ℕ) (i : Fin r) :
    ∑ j, ((cernyMachine r).Pmat ^ k) i j = 1 := by
  induction k with
  | zero =>
    simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl (fun l _ => ?_)) ih
    rw [← Finset.mul_sum, cerny_Pmat_row_sum hr l, mul_one]

/-- `Pmat` 的逐点展开（`step0`/`step1` 指示）。 -/
lemma cernyPmat_unfold (i j : Fin r) :
    (cernyMachine r).Pmat i j
      = ((if cernyStep0 i = j then (1 : ℚ) else 0)
          + (if cernyStep1 i = j then (1 : ℚ) else 0)) / 2 := by
  rw [Machine.Pmat_unfold, Machine.Tmat_unfold, Machine.Tmat_unfold]
  simp [cernyMachine]

/-- `π` 每项为正。 -/
lemma cernyPi_pos (hr : 2 ≤ r) (j : Fin r) : 0 < cernyPi r j := by
  unfold cernyPi
  split
  · exact div_pos one_pos (cernyLQ_pos hr)
  · exact div_pos (by norm_num) (cernyLQ_pos hr)

/-- `π` 每项非零。 -/
lemma cernyPi_ne_zero (hr : 2 ≤ r) (j : Fin r) : cernyPi r j ≠ 0 :=
  ne_of_gt (cernyPi_pos hr j)

/-- `π` 求和为 `1`。 -/
lemma cernyPi_sum (hr : 2 ≤ r) : ∑ j, cernyPi r j = 1 := by
  have hpt : ∀ i : Fin r, cernyPi r i
      = 2 / cernyLQ r - (1 / cernyLQ r) * (if i.val + 1 = r then (1 : ℚ) else 0) := by
    intro i
    by_cases h : i.val + 1 = r
    · simp [cernyPi, h] <;> try ring
    · simp [cernyPi, h] <;> try ring
  have h1 : (∑ i : Fin r, (if i.val + 1 = r then (1 : ℚ) else 0)) = 1 := by
    have hf : ∀ i : Fin r, i ≠ cernyZ hr →
        (if i.val + 1 = r then (1 : ℚ) else 0) = 0 := by
      intro i hi
      have h : i.val + 1 ≠ r := by
        intro hh
        exact hi (by apply Fin.ext; simp [cernyZ]; omega)
      simp [h]
    rw [sum_single_supp (cernyZ hr) _ hf]
    have hz : r - 1 + 1 = r := by omega
    simp [cernyZ, hz]
  have hmain : (∑ i, cernyPi r i)
      = (r : ℚ) * (2 / cernyLQ r) - (1 / cernyLQ r) * 1 := by
    rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_sub_distrib,
      ← Finset.mul_sum, h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp [nsmul_eq_mul]
  rw [hmain]
  have hLq : cernyLQ r = 2 * (r : ℚ) - 1 := by
    unfold cernyLQ
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]
    push_cast
    ring
  have hne : cernyLQ r ≠ 0 := cernyLQ_ne_zero hr
  field_simp
  rw [hLq]
  ring

/-- `v_k = e_z P^k`：从 `z` 出发走 `k` 步的概率行向量。 -/
def cernyV (hr : 2 ≤ r) (k : ℕ) : Fin r → ℚ :=
  Matrix.vecMul (cernyDelta (cernyZ hr)) ((cernyMachine r).Pmat ^ k)

lemma cernyV_apply (hr : 2 ≤ r) (k : ℕ) (j : Fin r) :
    cernyV hr k j = ((cernyMachine r).Pmat ^ k) (cernyZ hr) j :=
  cerny_vecMul_delta (cernyZ hr) _ j

lemma cernyV_zero (hr : 2 ≤ r) : cernyV hr 0 = cernyDelta (cernyZ hr) := by
  unfold cernyV
  rw [pow_zero, Matrix.vecMul_one]

lemma cernyV_succ (hr : 2 ≤ r) (k : ℕ) :
    cernyV hr (k + 1) = Matrix.vecMul (cernyV hr k) ((cernyMachine r).Pmat) := by
  unfold cernyV
  rw [pow_succ, ← Matrix.vecMul_vecMul]

/-- `v_k` 的总质量为 `1`。 -/
lemma cernyV_sum (hr : 2 ≤ r) (k : ℕ) : ∑ j, cernyV hr k j = 1 := by
  rw [show (∑ j, cernyV hr k j)
      = ∑ j, ((cernyMachine r).Pmat ^ k) (cernyZ hr) j from
    Finset.sum_congr rfl (fun j _ => cernyV_apply hr k j)]
  exact cerny_pow_row_sum hr k (cernyZ hr)

/-- `‖g_k‖²_π` 的 `v` 坐标算法：`∑_j v_k(j)²/π_j`。 -/
def cernyNV (hr : 2 ≤ r) (k : ℕ) : ℚ := ∑ j, (cernyV hr k j) ^ 2 / cernyPi r j

/-- `g_k = Π⁻¹ v_k`（题书 §S4 的 `g_k = Π⁻¹(e_z P^k)ᵀ`）。 -/
def cernyG (hr : 2 ≤ r) (k : ℕ) : Fin r → ℚ := fun j => cernyV hr k j / cernyPi r j

lemma cernyG_mul_pi (hr : 2 ≤ r) (k : ℕ) (j : Fin r) :
    cernyPi r j * cernyG hr k j = cernyV hr k j := by
  unfold cernyG
  have h : cernyPi r j ≠ 0 := cernyPi_ne_zero hr j
  field_simp

/-- `‖g_k‖²_π = ∑_j π_j g_k(j)²`。 -/
lemma cernyNV_eq_pi_sq (hr : 2 ≤ r) (k : ℕ) :
    cernyNV hr k = ∑ i, cernyPi r i * (cernyG hr k i) ^ 2 := by
  rw [cernyNV]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h1 : cernyPi r i * (cernyG hr k i) ^ 2 = cernyV hr k i * cernyG hr k i := by
    rw [sq, ← mul_assoc, cernyG_mul_pi hr k i]
  rw [h1]
  have h2 : cernyV hr k i * cernyG hr k i = (cernyV hr k i) ^ 2 / cernyPi r i := by
    unfold cernyG
    have hp : cernyPi r i ≠ 0 := cernyPi_ne_zero hr i
    field_simp
  exact h2.symm

/-- `v_0 = e_z`，故 `‖g_0‖²_π = L`。 -/
lemma cernyNV_zero (hr : 2 ≤ r) : cernyNV hr 0 = cernyLQ r := by
  have hf : ∀ j : Fin r, j ≠ cernyZ hr → (cernyV hr 0 j) ^ 2 / cernyPi r j = 0 := by
    intro j hj
    have h : cernyV hr 0 j = 0 := by
      rw [cernyV_zero]
      simp [cernyDelta, hj]
    rw [h]
    simp
  rw [cernyNV, sum_single_supp (cernyZ hr) _ hf, cernyV_zero]
  simp only [cernyDelta, if_true, one_pow, cernyPi_z hr]
  have hL : cernyLQ r ≠ 0 := cernyLQ_ne_zero hr
  field_simp

/-- `∑_i π_i g_k(i) P(i,j)` 拆成两个字母的像求和。 -/
lemma sum_pi_mul_Pmat (hr : 2 ≤ r) (g : Fin r → ℚ) (j : Fin r) :
    (∑ i, cernyPi r i * g i * (cernyMachine r).Pmat i j)
      = (1 / 2) * ((∑ i, cernyPi r i * g i * (if cernyStep0 i = j then (1 : ℚ) else 0))
          + (∑ i, cernyPi r i * g i * (if cernyStep1 i = j then (1 : ℚ) else 0))) := by
  rw [Finset.sum_congr rfl (fun i _ => by rw [cernyPmat_unfold i j])]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- 反向转移的伴随恒等式：`π_j g_{k+1}(j) = ∑_i π_i g_k(i) P(i,j)`。 -/
lemma cernyG_adj (hr : 2 ≤ r) (k : ℕ) (j : Fin r) :
    cernyPi r j * cernyG hr (k + 1) j
      = ∑ i, cernyPi r i * cernyG hr k i * (cernyMachine r).Pmat i j := by
  rw [cernyG_mul_pi]
  rw [show cernyV hr (k + 1) j
      = ∑ i, cernyV hr k i * (cernyMachine r).Pmat i j from by
    rw [cernyV_succ]; rfl]
  exact Finset.sum_congr rfl (fun i _ => by rw [cernyG_mul_pi hr k i])

/-- 反向转移在 `j ≠ z` 处是两点等权平均。 -/
lemma cernyG_succ_ne_z (hr : 2 ≤ r) (k : ℕ) (j : Fin r) (hj : j ≠ cernyZ hr) :
    cernyG hr (k + 1) j = (cernyG hr k j + cernyG hr k (cernyPred j)) / 2 := by
  have hadj := cernyG_adj hr k j
  rw [sum_pi_mul_Pmat hr (cernyG hr k) j] at hadj
  by_cases h0 : j = cernyZero hr
  · subst h0
    have hs0 := sum_pi_mul_step0_zero hr (cernyG hr k)
    have hs1 := sum_pi_mul_step1 hr (cernyG hr k) (cernyZero hr)
    rw [hs0, hs1, cernyPred_zero hr] at hadj
    have hpi : cernyPi r (cernyZero hr) = 2 * cernyPi r (cernyZ hr) := by
      rw [cernyPi_zero hr, cernyPi_z hr]
      have hL : cernyLQ r ≠ 0 := cernyLQ_ne_zero hr
      field_simp
    have hkey : cernyPi r (cernyZero hr)
          * ((cernyG hr k (cernyZero hr) + cernyG hr k (cernyZ hr)) / 2)
        = (1 / 2) * ((cernyPi r (cernyZero hr) * cernyG hr k (cernyZero hr)
              + cernyPi r (cernyZ hr) * cernyG hr k (cernyZ hr))
            + cernyPi r (cernyZ hr) * cernyG hr k (cernyZ hr)) := by
      rw [hpi]; ring
    rw [← hkey] at hadj
    exact mul_left_cancel₀ (cernyPi_ne_zero hr _) hadj
  · have hs0 := sum_pi_mul_step0_other hr (cernyG hr k) j h0 hj
    have hs1 := sum_pi_mul_step1 hr (cernyG hr k) j
    rw [hs0, hs1] at hadj
    have hpj : cernyPi r (cernyPred j) = cernyPi r j := by
      rw [cernyPi_pred_of_ne hr j h0, cernyPi_of_ne hr j hj]
    have hkey : cernyPi r j * ((cernyG hr k j + cernyG hr k (cernyPred j)) / 2)
        = (1 / 2) * (cernyPi r j * cernyG hr k j
            + cernyPi r (cernyPred j) * cernyG hr k (cernyPred j)) := by
      rw [hpj]; ring
    rw [← hkey] at hadj
    exact mul_left_cancel₀ (cernyPi_ne_zero hr _) hadj

/-- 反向转移在 `z` 处确定取值 `g_k(z−1)`。 -/
lemma cernyG_succ_z (hr : 2 ≤ r) (k : ℕ) :
    cernyG hr (k + 1) (cernyZ hr) = cernyG hr k (cernyPred (cernyZ hr)) := by
  have hadj := cernyG_adj hr k (cernyZ hr)
  rw [sum_pi_mul_Pmat hr (cernyG hr k) (cernyZ hr)] at hadj
  have hs0 := sum_pi_mul_step0_z hr (cernyG hr k)
  have hs1 := sum_pi_mul_step1 hr (cernyG hr k) (cernyZ hr)
  rw [hs0, hs1] at hadj
  have hpi : cernyPi r (cernyPred (cernyZ hr)) = 2 * cernyPi r (cernyZ hr) := by
    rw [cernyPi_pred_of_ne hr _ (cernyZero_ne_z hr).symm, cernyPi_z hr]
    have hL : cernyLQ r ≠ 0 := cernyLQ_ne_zero hr
    field_simp
  rw [show (1 / 2) * (0 + cernyPi r (cernyPred (cernyZ hr))
        * cernyG hr k (cernyPred (cernyZ hr)))
      = cernyPi r (cernyZ hr) * cernyG hr k (cernyPred (cernyZ hr)) from by
    rw [hpi]; ring] at hadj
  exact mul_left_cancel₀ (cernyPi_ne_zero hr _) hadj

/-- 方差差 `B_k = ∑_{i≠z} π_i (g_k i − g_{k+1} i)²`。 -/
def cernyB (hr : 2 ≤ r) (k : ℕ) : ℚ :=
  (Finset.univ.erase (cernyZ hr)).sum
    (fun i => cernyPi r i * (cernyG hr k i - cernyG hr (k + 1) i) ^ 2)

/-- 漏项 `Z_k = π_z (g_k z − g_{k+1} z)²`。 -/
def cernyZt (hr : 2 ≤ r) (k : ℕ) : ℚ :=
  cernyPi r (cernyZ hr) * (cernyG hr k (cernyZ hr) - cernyG hr (k + 1) (cernyZ hr)) ^ 2

/-- **方差恒等式**：`‖g_k‖²_π − ‖g_{k+1}‖²_π = B_k`。 -/
lemma cernyNV_diff (hr : 2 ≤ r) (k : ℕ) :
    cernyNV hr k - cernyNV hr (k + 1) = cernyB hr k := by
  rw [cernyNV_eq_pi_sq hr k, cernyNV_eq_pi_sq hr (k + 1), ← Finset.sum_sub_distrib]
  have hterm : ∀ i, i ≠ cernyZ hr →
      (cernyPi r i * (cernyG hr k i) ^ 2 - cernyPi r i * (cernyG hr (k + 1) i) ^ 2)
        = cernyPi r i * (cernyG hr k i - cernyG hr (k + 1) i) ^ 2
          + (1 / cernyLQ r)
            * ((cernyG hr k i) ^ 2 - (cernyG hr k (cernyPred i)) ^ 2) := by
    intro i hi
    have hpi : cernyPi r i = 2 / cernyLQ r := cernyPi_of_ne hr i hi
    rw [cernyG_succ_ne_z hr k i hi, hpi]
    have hL : cernyLQ r ≠ 0 := cernyLQ_ne_zero hr
    field_simp
    ring
  have htermz : (cernyPi r (cernyZ hr) * (cernyG hr k (cernyZ hr)) ^ 2
        - cernyPi r (cernyZ hr) * (cernyG hr (k + 1) (cernyZ hr)) ^ 2)
      = (1 / cernyLQ r)
        * ((cernyG hr k (cernyZ hr)) ^ 2 - (cernyG hr k (cernyPred (cernyZ hr))) ^ 2) := by
    rw [cernyG_succ_z hr k, cernyPi_z hr]
    have hL : cernyLQ r ≠ 0 := cernyLQ_ne_zero hr
    field_simp
  have hsplit : (∑ i, (cernyPi r i * (cernyG hr k i) ^ 2
        - cernyPi r i * (cernyG hr (k + 1) i) ^ 2))
      = (Finset.univ.erase (cernyZ hr)).sum
          (fun i => cernyPi r i * (cernyG hr k i) ^ 2
            - cernyPi r i * (cernyG hr (k + 1) i) ^ 2)
        + (cernyPi r (cernyZ hr) * (cernyG hr k (cernyZ hr)) ^ 2
            - cernyPi r (cernyZ hr) * (cernyG hr (k + 1) (cernyZ hr)) ^ 2) := by
    rw [← Finset.add_sum_erase (Finset.univ) _ (Finset.mem_univ (cernyZ hr))]
    ring
  have herase : (Finset.univ.erase (cernyZ hr)).sum
        (fun i => cernyPi r i * (cernyG hr k i) ^ 2
          - cernyPi r i * (cernyG hr (k + 1) i) ^ 2)
      = (Finset.univ.erase (cernyZ hr)).sum (fun i => cernyPi r i
            * (cernyG hr k i - cernyG hr (k + 1) i) ^ 2)
        + (Finset.univ.erase (cernyZ hr)).sum (fun i => (1 / cernyLQ r)
            * ((cernyG hr k i) ^ 2 - (cernyG hr k (cernyPred i)) ^ 2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => hterm i (Finset.mem_erase.mp hi).1)
  have hextra : (Finset.univ.erase (cernyZ hr)).sum (fun i => (1 / cernyLQ r)
        * ((cernyG hr k i) ^ 2 - (cernyG hr k (cernyPred i)) ^ 2))
      + (1 / cernyLQ r)
        * ((cernyG hr k (cernyZ hr)) ^ 2 - (cernyG hr k (cernyPred (cernyZ hr))) ^ 2) = 0 := by
    rw [← Finset.mul_sum, ← mul_add]
    have h2 : (Finset.univ.erase (cernyZ hr)).sum
          (fun i => (cernyG hr k i) ^ 2 - (cernyG hr k (cernyPred i)) ^ 2)
        + ((cernyG hr k (cernyZ hr)) ^ 2 - (cernyG hr k (cernyPred (cernyZ hr))) ^ 2)
        = ∑ i, ((cernyG hr k i) ^ 2 - (cernyG hr k (cernyPred i)) ^ 2) := by
      rw [← Finset.add_sum_erase (Finset.univ) _ (Finset.mem_univ (cernyZ hr))]
      ring
    rw [h2]
    have hbij : (∑ i, (cernyG hr k (cernyPred i)) ^ 2) = ∑ i, (cernyG hr k i) ^ 2 :=
      Equiv.sum_comp (cernyCyc r).symm (fun i => (cernyG hr k i) ^ 2)
    rw [Finset.sum_sub_distrib, hbij, sub_self, mul_zero]
  rw [hsplit, herase, htermz]
  rw [add_assoc, hextra, add_zero]
  rfl

/-- `B_k ≥ 0`。 -/
lemma cernyB_nonneg (hr : 2 ≤ r) (k : ℕ) : 0 ≤ cernyB hr k :=
  Finset.sum_nonneg
    (fun i _ => mul_nonneg (le_of_lt (cernyPi_pos hr i)) (sq_nonneg _))

/-- 均值恒为 `1` 且范数用 `π` 加权 ⇒ `‖g_k‖²_π ≥ 1`。 -/
lemma cernyNV_ge_one (hr : 2 ≤ r) (k : ℕ) : 1 ≤ cernyNV hr k := by
  have hvar : (∑ i, cernyPi r i * (cernyG hr k i - 1) ^ 2) = cernyNV hr k - 1 := by
    rw [cernyNV_eq_pi_sq hr k]
    have hterm : ∀ i, cernyPi r i * (cernyG hr k i - 1) ^ 2
        = cernyPi r i * (cernyG hr k i) ^ 2
          - 2 * (cernyPi r i * cernyG hr k i) + cernyPi r i := by
      intro i; ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    have hv : (∑ i, cernyPi r i * cernyG hr k i) = 1 := by
      rw [show (∑ i, cernyPi r i * cernyG hr k i) = ∑ i, cernyV hr k i from
        Finset.sum_congr rfl (fun i _ => cernyG_mul_pi hr k i)]
      exact cernyV_sum hr k
    rw [show (∑ i, 2 * (cernyPi r i * cernyG hr k i))
        = 2 * ∑ i, cernyPi r i * cernyG hr k i from by rw [Finset.mul_sum]]
    rw [hv, cernyPi_sum hr]
    ring
  have hnn : 0 ≤ ∑ i, cernyPi r i * (cernyG hr k i - 1) ^ 2 :=
    Finset.sum_nonneg
      (fun i _ => mul_nonneg (le_of_lt (cernyPi_pos hr i)) (sq_nonneg _))
  linarith

/-- 望远镜：`∑_{k<N} B_k = ‖g_0‖²_π − ‖g_N‖²_π`。 -/
lemma cernyB_telescope (hr : 2 ≤ r) (N : ℕ) :
    (∑ k ∈ Finset.range N, cernyB hr k) = cernyNV hr 0 - cernyNV hr N := by
  rw [show (∑ k ∈ Finset.range N, cernyB hr k)
      = ∑ k ∈ Finset.range N, (cernyNV hr k - cernyNV hr (k + 1)) from
    Finset.sum_congr rfl (fun k _ => (cernyNV_diff hr k).symm)]
  rw [show (∑ k ∈ Finset.range N, (cernyNV hr k - cernyNV hr (k + 1)))
      = -∑ k ∈ Finset.range N, (cernyNV hr (k + 1) - cernyNV hr k) from by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)]
  rw [Finset.sum_range_sub]
  ring

/-- 有限部分和的上界：`∑_{k<N} B_k ≤ L − 1`（`‖g_0‖² = L`、`‖g_N‖² ≥ 1`）。 -/
lemma cernyB_sum_le (hr : 2 ≤ r) (N : ℕ) :
    (∑ k ∈ Finset.range N, cernyB hr k) ≤ cernyLQ r - 1 := by
  rw [cernyB_telescope hr N, cernyNV_zero hr]
  have h1 : 1 ≤ cernyNV hr N := cernyNV_ge_one hr N
  linarith

/-- `P(z,z) = 0`：两个字母都把 `z` 送到 `0`。 -/
lemma cernyPmat_z_z (hr : 2 ≤ r) :
    (cernyMachine r).Pmat (cernyZ hr) (cernyZ hr) = 0 := by
  rw [cernyPmat_unfold,
    show cernyStep0 (cernyZ hr) = cernyZero hr from by
      apply Fin.ext; simp [cernyZ]; omega,
    show cernyStep1 (cernyZ hr) = cernyZero hr from by
      apply Fin.ext; simp [cernyZ]; omega]
  simp [cernyZero_ne_z hr]

/-- `e_z P = e_0`。 -/
lemma cerny_e0_eq (hr : 2 ≤ r) :
    Matrix.vecMul (cernyDelta (cernyZ hr)) ((cernyMachine r).Pmat) = cernyDelta (cernyZero hr) := by
  funext j
  rw [cerny_vecMul_delta, cernyPmat_unfold,
    show cernyStep0 (cernyZ hr) = cernyZero hr from by
      apply Fin.ext; simp [cernyZ]; omega,
    show cernyStep1 (cernyZ hr) = cernyZero hr from by
      apply Fin.ext; simp [cernyZ]; omega]
  unfold cernyDelta
  by_cases h : j = cernyZero hr
  · subst h
    norm_num
  · have h' : cernyZero hr ≠ j := fun hh => h hh.symm
    simp [h, h']

/-- `e_0 P^k = e_z P^{k+1}`。 -/
lemma cernyV_shift (hr : 2 ≤ r) (k : ℕ) (j : Fin r) :
    Matrix.vecMul (cernyDelta (cernyZero hr)) ((cernyMachine r).Pmat ^ k) j
      = cernyV hr (k + 1) j := by
  have hδ : Matrix.vecMul (cernyDelta (cernyZero hr)) ((cernyMachine r).Pmat ^ k)
      = Matrix.vecMul (cernyDelta (cernyZ hr))
          (((cernyMachine r).Pmat) * ((cernyMachine r).Pmat ^ k)) := by
    rw [← cerny_e0_eq hr, Matrix.vecMul_vecMul]
  rw [hδ, ← pow_succ']
  rfl

/-- `u P^k = (v_k − v_{k+1})/L`。 -/
lemma cernyW_eq (hr : 2 ≤ r) (k : ℕ) (j : Fin r) :
    Matrix.vecMul ((cernyMachine r).uVec (cernyPi r)) ((cernyMachine r).Pmat ^ k) j
      = (cernyV hr k j - cernyV hr (k + 1) j) / cernyLQ r := by
  have h1 : ∀ i, (cernyMachine r).uVec (cernyPi r) i
      = (cernyDelta (cernyZ hr) i - cernyDelta (cernyZero hr) i) / cernyLQ r :=
    cerny_uVec hr
  have h2 : (Matrix.vecMul ((cernyMachine r).uVec (cernyPi r))
        ((cernyMachine r).Pmat ^ k)) j
      = ∑ i, (cernyMachine r).uVec (cernyPi r) i * ((cernyMachine r).Pmat ^ k) i j := rfl
  rw [h2, Finset.sum_congr rfl (fun i _ => by rw [h1 i])]
  have hstep : ∀ i, ((cernyDelta (cernyZ hr) i - cernyDelta (cernyZero hr) i)
          / cernyLQ r) * ((cernyMachine r).Pmat ^ k) i j
      = (1 / cernyLQ r) * (cernyDelta (cernyZ hr) i * ((cernyMachine r).Pmat ^ k) i j)
        - (1 / cernyLQ r)
          * (cernyDelta (cernyZero hr) i * ((cernyMachine r).Pmat ^ k) i j) :=
    fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => hstep i), Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have hv1 : (∑ i, cernyDelta (cernyZ hr) i * ((cernyMachine r).Pmat ^ k) i j)
      = cernyV hr k j := rfl
  have hv2 : (∑ i, cernyDelta (cernyZero hr) i * ((cernyMachine r).Pmat ^ k) i j)
      = cernyV hr (k + 1) j := cernyV_shift hr k j
  rw [hv1, hv2]
  ring

/-- `(v_k(j) − v_{k+1}(j))²/π_j = π_j (g_k(j) − g_{k+1}(j))²`（换坐标）。 -/
lemma cernyV_diff_sq_div (hr : 2 ≤ r) (k : ℕ) (j : Fin r) :
    (cernyV hr k j - cernyV hr (k + 1) j) ^ 2 / cernyPi r j
      = cernyPi r j * (cernyG hr k j - cernyG hr (k + 1) j) ^ 2 := by
  have h1 := cernyG_mul_pi hr k j
  have h2 := cernyG_mul_pi hr (k + 1) j
  have hp : cernyPi r j ≠ 0 := cernyPi_ne_zero hr j
  rw [← h1, ← h2]
  field_simp

/-- **`Λ(k+1) = (B_k + Z_k)/L²`**。 -/
lemma cerny_lamM_eq (hr : 2 ≤ r) (k : ℕ) :
    (cernyMachine r).lamM (cernyPi r) (k + 1)
      = (cernyB hr k + cernyZt hr k) / cernyLQ r ^ 2 := by
  have hW : ∀ j, Matrix.vecMul ((cernyMachine r).uVec (cernyPi r))
        ((cernyMachine r).Pmat ^ k) j
      = (cernyV hr k j - cernyV hr (k + 1) j) / cernyLQ r := cernyW_eq hr k
  rw [Machine.lamM, Nat.add_sub_cancel, Machine.wNormSq_unfold]
  rw [Finset.sum_congr rfl (fun j _ => by rw [hW j])]
  have hterm : ∀ j, ((cernyV hr k j - cernyV hr (k + 1) j) / cernyLQ r) ^ 2 / cernyPi r j
      = (1 / cernyLQ r ^ 2)
        * ((cernyV hr k j - cernyV hr (k + 1) j) ^ 2 / cernyPi r j) := by
    intro j
    have hL : cernyLQ r ≠ 0 := cernyLQ_ne_zero hr
    field_simp
  rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum]
  have hX : (∑ j, (cernyV hr k j - cernyV hr (k + 1) j) ^ 2 / cernyPi r j)
      = cernyB hr k + cernyZt hr k := by
    have hsplit : (∑ j, (cernyV hr k j - cernyV hr (k + 1) j) ^ 2 / cernyPi r j)
        = (Finset.univ.erase (cernyZ hr)).sum
            (fun i => (cernyV hr k i - cernyV hr (k + 1) i) ^ 2 / cernyPi r i)
          + (cernyV hr k (cernyZ hr) - cernyV hr (k + 1) (cernyZ hr)) ^ 2
              / cernyPi r (cernyZ hr) := by
      rw [← Finset.add_sum_erase (Finset.univ) _ (Finset.mem_univ (cernyZ hr))]
      ring
    rw [hsplit]
    have hB : (Finset.univ.erase (cernyZ hr)).sum
          (fun i => (cernyV hr k i - cernyV hr (k + 1) i) ^ 2 / cernyPi r i)
        = cernyB hr k :=
      Finset.sum_congr rfl (fun i _ => cernyV_diff_sq_div hr k i)
    have hZ : (cernyV hr k (cernyZ hr) - cernyV hr (k + 1) (cernyZ hr)) ^ 2
          / cernyPi r (cernyZ hr) = cernyZt hr k :=
      cernyV_diff_sq_div hr k (cernyZ hr)
    rw [hB, hZ]
  rw [hX]
  ring

/-- 漏项 `Z_0 = L`。 -/
lemma cernyZt_zero (hr : 2 ≤ r) : cernyZt hr 0 = cernyLQ r := by
  have hG0 : cernyG hr 0 (cernyZ hr) = cernyLQ r := by
    unfold cernyG
    rw [cernyV_zero, cernyPi_z hr]
    simp [cernyDelta]
  have hG1 : cernyG hr 1 (cernyZ hr) = 0 := by
    unfold cernyG
    have hv : cernyV hr 1 (cernyZ hr) = 0 := by
      rw [cernyV_apply, pow_one]
      exact cernyPmat_z_z hr
    rw [hv, zero_div]
  unfold cernyZt
  rw [hG0, hG1, cernyPi_z hr]
  have hL : cernyLQ r ≠ 0 := cernyLQ_ne_zero hr
  field_simp
  ring

/-- 前驱的 `z` 也不是 `z`。 -/
lemma cernyPred_z_ne_z (hr : 2 ≤ r) : cernyPred (cernyZ hr) ≠ cernyZ hr := by
  intro h
  have h1 := congrArg Fin.val h
  rw [cernyPred_val, cernyZ_val] at h1
  have hz0 : r - 1 ≠ 0 := by omega
  simp [hz0] at h1
  omega

/-- **漏项界**：`k ≥ 1` 时 `Z_k ≤ B_{k−1}/2`。 -/
lemma cernyZt_le (hr : 2 ≤ r) (k : ℕ) :
    cernyZt hr (k + 1) ≤ cernyB hr k / 2 := by
  have hmem : cernyPred (cernyZ hr) ∈ Finset.univ.erase (cernyZ hr) := by
    rw [Finset.mem_erase]
    exact ⟨cernyPred_z_ne_z hr, Finset.mem_univ _⟩
  have hsingle : cernyPi r (cernyPred (cernyZ hr))
        * (cernyG hr k (cernyPred (cernyZ hr))
            - cernyG hr (k + 1) (cernyPred (cernyZ hr))) ^ 2 ≤ cernyB hr k :=
    Finset.single_le_sum
      (f := fun i => cernyPi r i * (cernyG hr k i - cernyG hr (k + 1) i) ^ 2)
      (fun i _ => mul_nonneg (le_of_lt (cernyPi_pos hr i)) (sq_nonneg _)) hmem
  have hpi : cernyPi r (cernyZ hr) = cernyPi r (cernyPred (cernyZ hr)) / 2 := by
    rw [cernyPi_z hr, cernyPi_pred_of_ne hr _ (cernyZero_ne_z hr).symm]
    have hL : cernyLQ r ≠ 0 := cernyLQ_ne_zero hr
    field_simp
  rw [cernyZt, cernyG_succ_z hr k, cernyG_succ_z hr (k + 1), hpi]
  linarith

/-- 有限截断部分和 `∑_{m=1}^{N} Λ(m)`。 -/
def cernyPartial (hr : 2 ≤ r) (N : ℕ) : ℚ :=
  ∑ k ∈ Finset.range N, (cernyMachine r).lamM (cernyPi r) (k + 1)

lemma cernyPartial_eq (hr : 2 ≤ r) (N : ℕ) :
    cernyPartial hr N
      = (1 / cernyLQ r ^ 2)
        * (∑ k ∈ Finset.range N, (cernyB hr k + cernyZt hr k)) := by
  unfold cernyPartial
  rw [Finset.sum_congr rfl (fun k _ => cerny_lamM_eq hr k)]
  rw [← Finset.sum_div]
  ring

/-- **纸面界的 Lean 有限版**：对**每个**截断长度 `N`，
`∑_{m=1}^{N} Λ(m) ≤ (5L−3)/(2L²)`。（`M_1` 本身是 `N → ∞` 的极限，本文件不声称已完成该极限。） -/
theorem cerny_partial_sum_upper (hr : 2 ≤ r) (N : ℕ) :
    cernyPartial hr N ≤ (5 * cernyLQ r - 3) / (2 * cernyLQ r ^ 2) := by
  have hL : 0 < cernyLQ r := cernyLQ_pos hr
  have hL3 : 3 ≤ cernyLQ r := by
    unfold cernyLQ
    have h : 3 ≤ 2 * r - 1 := by omega
    exact_mod_cast h
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    rw [cernyPartial, Finset.range_zero, Finset.sum_empty]
    have : 0 < (5 * cernyLQ r - 3) / (2 * cernyLQ r ^ 2) := by
      apply div_pos
      · linarith
      · positivity
    linarith
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    set S : ℚ := ∑ k ∈ Finset.range (M + 1), cernyB hr k with hS
    set T : ℚ := ∑ k ∈ Finset.range M, cernyZt hr (k + 1) with hT
    have hSle : S ≤ cernyLQ r - 1 := by
      rw [hS]; exact cernyB_sum_le hr (M + 1)
    have hTle : T ≤ S / 2 := by
      have h1 : T ≤ ∑ k ∈ Finset.range M, cernyB hr k / 2 := by
        rw [hT]
        exact Finset.sum_le_sum (fun k _ => cernyZt_le hr k)
      have h2 : (∑ k ∈ Finset.range M, cernyB hr k / 2)
          = (∑ k ∈ Finset.range M, cernyB hr k) / 2 := by
        rw [Finset.sum_div]
      have h3 : (∑ k ∈ Finset.range M, cernyB hr k) ≤ S := by
        rw [hS]
        have h := Finset.sum_range_succ (fun k => cernyB hr k) M
        have hbM : 0 ≤ cernyB hr M := cernyB_nonneg hr M
        linarith
      rw [h2] at h1
      linarith
    have hsum : (∑ k ∈ Finset.range (M + 1), (cernyB hr k + cernyZt hr k))
        = cernyLQ r + S + T := by
      rw [Finset.sum_range_succ', Finset.sum_add_distrib, cernyZt_zero hr]
      have hS' : (∑ k ∈ Finset.range M, cernyB hr (k + 1)) = S - cernyB hr 0 := by
        rw [hS]
        have h := Finset.sum_range_succ' (fun k => cernyB hr k) M
        linarith
      rw [hS', hT]
      ring
    have hkey : cernyLQ r + S + T ≤ (5 * cernyLQ r - 3) / 2 := by
      linarith
    calc cernyPartial hr (M + 1)
        = (1 / cernyLQ r ^ 2) * (cernyLQ r + S + T) := by rw [cernyPartial_eq, hsum]
      _ ≤ (1 / cernyLQ r ^ 2) * ((5 * cernyLQ r - 3) / 2) := by
          apply mul_le_mul_of_nonneg_left hkey
          positivity
      _ = (5 * cernyLQ r - 3) / (2 * cernyLQ r ^ 2) := by ring

/-- 与上一条同义、直接用 `lamM` 求和陈述的截断上界：
`∑_{m=1}^{N} Λ(m) ≤ (5L−3)/(2L²)`，对每个有限 `N`。 -/
theorem cerny_partial_sum_upper_lamM (hr : 2 ≤ r) (N : ℕ) :
    (∑ k ∈ Finset.range N, (cernyMachine r).lamM (cernyPi r) (k + 1))
      ≤ (5 * cernyLQ r - 3) / (2 * cernyLQ r ^ 2) :=
  cerny_partial_sum_upper hr N

/-! ## 8. §S4 的无穷和版 `M_1 ≤ (5L−3)/(2L²)`（NEW）

`ℚ` 不完备（有理数单调有界序列不必在 `ℚ` 内收敛），故级数在 **`ℝ`** 上取：
`cernyLamR hr m = ((Λ(m) : ℚ) : ℝ)`。边界条件只有 `hr : 2 ≤ r`：
它保证 `π_j > 0`（从而 `Λ ≥ 0`）以及 `L = 2r−1 ≥ 3 > 0`（常数分母非零、非负）。
路线：非负 + 有限截断上界 ⇒ `summable_of_sum_le` 收敛；`Summable.tsum_le_of_sum_le`
给出**真正的无穷和**上界；`Summable.tendsto_atTop_zero` 顺带得到 `Λ(m) → 0`。
**不声称** `M_1·r → 1` 一类的精细渐近。 -/

/-- `wNormSq` 非负（每个 `π_j > 0`）。 -/
lemma cerny_wNormSq_nonneg (hr : 2 ≤ r) (v : Fin r → ℚ) :
    0 ≤ Machine.wNormSq (cernyPi r) v := by
  unfold Machine.wNormSq
  exact Finset.sum_nonneg (fun j _ => div_nonneg (sq_nonneg _) (le_of_lt (cernyPi_pos hr j)))

/-- `Λ(m) ≥ 0`（一切 `m`，含 `m = 0`）。 -/
lemma cerny_lamM_nonneg (hr : 2 ≤ r) (m : ℕ) :
    0 ≤ (cernyMachine r).lamM (cernyPi r) m := by
  unfold Machine.lamM
  exact cerny_wNormSq_nonneg hr _

/-- `Λ` 的实数版（`M_1` 的无穷和在此域取）。 -/
noncomputable def cernyLamR (hr : 2 ≤ r) (m : ℕ) : ℝ :=
  ((cernyMachine r).lamM (cernyPi r) m : ℝ)

lemma cernyLamR_nonneg (hr : 2 ≤ r) (m : ℕ) : 0 ≤ cernyLamR hr m := by
  unfold cernyLamR
  exact_mod_cast cerny_lamM_nonneg hr m

/-- 截断上界的实数版（对 `range N`）。 -/
lemma cerny_lamR_range_le (hr : 2 ≤ r) (N : ℕ) :
    (∑ k ∈ Finset.range N, cernyLamR hr (k + 1))
      ≤ (((5 * cernyLQ r - 3) / (2 * cernyLQ r ^ 2) : ℚ) : ℝ) := by
  have hcast : ((∑ k ∈ Finset.range N, (cernyMachine r).lamM (cernyPi r) (k + 1) : ℚ) : ℝ)
      = ∑ k ∈ Finset.range N, cernyLamR hr (k + 1) := by
    rw [Rat.cast_sum]
    rfl
  rw [← hcast]
  have hb : cernyPartial hr N ≤ (5 * cernyLQ r - 3) / (2 * cernyLQ r ^ 2) :=
    cerny_partial_sum_upper hr N
  unfold cernyPartial at hb
  exact_mod_cast hb

/-- 任意有限集上的部分和也受同一常数控制（把 `u` 扩进某个 `range N`，用 `Λ ≥ 0`）。 -/
lemma cerny_lamR_finset_le (hr : 2 ≤ r) (u : Finset ℕ) :
    (∑ k ∈ u, cernyLamR hr (k + 1))
      ≤ (((5 * cernyLQ r - 3) / (2 * cernyLQ r ^ 2) : ℚ) : ℝ) := by
  obtain ⟨N, hN⟩ : ∃ N, u ⊆ Finset.range N := by
    refine ⟨u.sum (fun x => x + 1) + 1, fun x hx => ?_⟩
    rw [Finset.mem_range]
    have h1 : x + 1 ≤ u.sum (fun y => y + 1) :=
      Finset.single_le_sum (f := fun y => y + 1) (fun i _ => Nat.zero_le _) hx
    omega
  exact le_trans
    (Finset.sum_le_sum_of_subset_of_nonneg hN (fun i _ _ => cernyLamR_nonneg hr (i + 1)))
    (cerny_lamR_range_le hr N)

/-- **NEW**：`M_1 = ∑_{m≥1} Λ(m)` 作为非负项级数在 `ℝ` 上收敛。 -/
theorem cerny_summable (hr : 2 ≤ r) : Summable (fun k => cernyLamR hr (k + 1)) :=
  summable_of_sum_le (fun k => cernyLamR_nonneg hr (k + 1))
    (fun u => cerny_lamR_finset_le hr u)

/-- **NEW**：题书 §S4 的 `M_1` 上界，**真正的无穷和**（`ℝ` 上）：
`M_1 = ∑_{m≥1} Λ(m) ≤ (5L−3)/(2L²)`。 -/
theorem cerny_M1_le (hr : 2 ≤ r) :
    (∑' k, cernyLamR hr (k + 1))
      ≤ (((5 * cernyLQ r - 3) / (2 * cernyLQ r ^ 2) : ℚ) : ℝ) :=
  (cerny_summable hr).tsum_le_of_sum_le (fun u => cerny_lamR_finset_le hr u)

/-- **NEW**：由非负项级数收敛得 `Λ(m) → 0`（`m → ∞`）。 -/
theorem cerny_lam_tendsto_zero (hr : 2 ≤ r) :
    Filter.Tendsto (fun k => cernyLamR hr (k + 1)) Filter.atTop (nhds 0) :=
  (cerny_summable hr).tendsto_atTop_zero

end MathlibEnv.V6R21.Cerny
