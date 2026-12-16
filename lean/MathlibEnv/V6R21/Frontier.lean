/-
# MathlibEnv.V6R21.Frontier

R21 附包 frontier 组（题书 21 号 §S5 精确算例、§S4+ 复核任务）。
只 `import MathlibEnv.V6R21.Basic`，只用冻结接口 `Machine / Pmat / Dmat / IsStationary / lamM`。

## 内容

* §S5 三态饱和计数器（行 `(读0后继, 读1后继)` 为 `(0,1) (0,2) (1,2)`）：
  平稳分布 `π=(1,1,1)/3`、`u=(-1/3,0,1/3)`、`Λ(m)=(2/3)(1/4)^{m-1}`、`M_1=8/9`；
  并给出显式 `C_1,C_2` 作为两个受约束 Lyapunov 方程的解，`tr(Π⁻¹C_1)=tr(Π⁻¹C_2)=8/9`。
* §S5 两态：一般结构定理（`u=0 ↔ 两字母皆双射`；`u=0 → M_1=0`；`M_1>0 → 某字母常值 → 同步）
  与两个极值见证（`M_1=2/3,M_2=2/9`；`M_1=1,M_2=0`），均满足 `M_2=M_1(1-M_1)`。
* §S4+ `pair_reward_step`：Černý 族（`L=2r-1`，`z=r-1`）配对奖励的逐步恒等式。
* §S4+ `window_mass_pair_sum`：窗口质量递推 `W_{k+1}-W_k=E c`（有限步、初始分布 `(z,0):1`）。

本文件不使用占位证明、不自设公理、不使用原生逃逸特性；每步都是对有限有理数的精确计算。
-/
import MathlibEnv.V6R21.Basic

open Finset
open scoped BigOperators Matrix

namespace MathlibEnv.V6R21.Frontier

set_option maxHeartbeats 1000000

/-! ## 记忆量：一阶总量与二阶证书的迹读出 -/

/-- `M_1 = ∑_{m≥1} Λ(m)`（题书 §S0 的一阶总量；`Λ(m)` 由冻结接口 `Machine.lamM` 给出）。 -/
noncomputable def memoryM1 {r : ℕ} (M : Machine r) (π : Fin r → ℚ) : ℝ :=
  ∑' m : ℕ, (M.lamM π (m + 1) : ℝ)

/-- 二阶证书的迹读出：`M_2 = tr(Π⁻¹ C_2) = ∑_j C_2(j,j)/π_j`。 -/
def traceM2 {r : ℕ} (π : Fin r → ℚ) (C : Matrix (Fin r) (Fin r) ℚ) : ℚ :=
  ∑ j, C j j / π j

/-- 二阶受约束 Lyapunov 证书：`C` 对称、行和为零、且 `C − PᵀCP = DᵀC_prevD`。

题书 §S2 的递推 `C_s − PᵀC_sP = DᵀC_{s−1}D`（周期 1 时还有逐行零和约束）。 -/
def IsLyapunovCert {r : ℕ} (M : Machine r)
    (Cprev C : Matrix (Fin r) (Fin r) ℚ) : Prop :=
  Cᵀ = C ∧ (∀ i, ∑ j, C i j = 0) ∧
    C - M.Pmatᵀ * C * M.Pmat = M.Dmatᵀ * Cprev * M.Dmat

/-- 词的确定性作用：从状态 `i` 出发按词 `w` 逐位更新。 -/
def stepWord {r : ℕ} (M : Machine r) : List Bool → Fin r → Fin r
  | [], i => i
  | a :: w, i => stepWord M w (if a then M.step1 i else M.step0 i)

/-- 同步：存在一个词把全部状态送到同一点。 -/
def Synchronizing {r : ℕ} (M : Machine r) : Prop :=
  ∃ w : List Bool, ∀ i j, stepWord M w i = stepWord M w j

/-- 单字母词的作用就是该字母的后继。 -/
theorem stepWord_eq {r : ℕ} (M : Machine r) (a : Bool) (i : Fin r) :
    stepWord M [a] i = (if a then M.step1 i else M.step0 i) := rfl

/-! ## §S5　三态饱和计数器 -/

/-- 三态饱和计数器：行 `(读0后继, 读1后继)` 为 `(0,1) (0,2) (1,2)`。 -/
def counterM : Machine 3 where
  step0 := ![0, 0, 1]
  step1 := ![1, 2, 2]

/-- 三态饱和计数器的平稳分布 `π = (1,1,1)/3`。 -/
def counterPi : Fin 3 → ℚ := fun _ => 1 / 3

/-- 三态饱和计数器的 `P = (T_0+T_1)/2`。 -/
def counterP : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1 / 2, 1 / 2, 0; 1 / 2, 0, 1 / 2; 0, 1 / 2, 1 / 2]

/-- 三态饱和计数器的 `D = (T_1−T_0)/2`。 -/
def counterD : Matrix (Fin 3) (Fin 3) ℚ :=
  !![-1 / 2, 1 / 2, 0; -1 / 2, 0, 1 / 2; 0, -1 / 2, 1 / 2]

/-- 三态饱和计数器的 `u = πD`。 -/
def counterU : Fin 3 → ℚ
  | 0 => -1 / 3
  | 1 => 0
  | 2 => 1 / 3

/-- `C_0 = πᵀπ`。 -/
def counterC0 : Matrix (Fin 3) (Fin 3) ℚ := fun i j => counterPi i * counterPi j

/-- 一阶证书 `C_1`（`C_1 − PᵀC_1P = DᵀC_0D` 的解）。 -/
def counterC1 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![4 / 27, 0, -4 / 27; 0, 0, 0; -4 / 27, 0, 4 / 27]

/-- 二阶证书 `C_2`（`C_2 − PᵀC_2P = DᵀC_1D` 的解）。 -/
def counterC2 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![4 / 81, -8 / 81, 4 / 81; -8 / 81, 16 / 81, -8 / 81; 4 / 81, -8 / 81, 4 / 81]

/-- 字面钉：计数器的 `P` 就是 `counterP`。 -/
theorem counter_Pmat : counterM.Pmat = counterP := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Machine.Pmat, Machine.Tmat, counterM, counterP]

/-- 字面钉：计数器的 `D` 就是 `counterD`。 -/
theorem counter_Dmat : counterM.Dmat = counterD := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Machine.Dmat, Machine.Tmat, counterM, counterD]

/-- 计数器的平稳性：`π=(1,1,1)/3` 满足 `πP=π`。 -/
theorem counter_stationary : counterM.IsStationary counterPi := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [counterPi]
  · norm_num [counterPi, Fin.sum_univ_three]
  · intro j
    fin_cases j <;> norm_num [Machine.Pmat, Machine.Tmat, counterM, counterPi, Fin.sum_univ_three]

/-- 计数器的 `u = πD = (-1/3, 0, 1/3)`。 -/
theorem counter_uVec : counterM.uVec counterPi = counterU := by
  funext j
  fin_cases j <;>
    simp [Machine.uVec, Machine.Dmat, Machine.Tmat, counterM, counterPi, counterU,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> norm_num

/-- `uP = u/2`。 -/
theorem counter_uVec_mul_Pmat : counterU ᵥ* counterP = fun j => (1 / 2) * counterU j := by
  funext j
  fin_cases j <;>
    simp [Matrix.vecMul_apply_eq_sum, counterU, counterP, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_succ] <;> norm_num

/-- `u P^k = 2^{−k} u`：一阶谱的等比结构。 -/
theorem counter_vecMul_pow (k : ℕ) :
    counterU ᵥ* (counterP ^ k) = fun j => ((1 / 2 : ℚ) ^ k) * counterU j := by
  induction k with
  | zero => funext j; simp
  | succ n ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul, ih]
      calc (fun j => ((1 / 2 : ℚ) ^ n) * counterU j) ᵥ* counterP
          = fun j => ((1 / 2 : ℚ) ^ n) * (counterU ᵥ* counterP) j := by
            funext j
            rw [Matrix.vecMul_apply_eq_sum, Matrix.vecMul_apply_eq_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
        _ = fun j => ((1 / 2 : ℚ) ^ n) * ((1 / 2) * counterU j) := by
            rw [counter_uVec_mul_Pmat]
        _ = fun j => ((1 / 2 : ℚ) ^ (n + 1)) * counterU j := by
            funext j; rw [pow_succ]; ring

/-- 一阶量 `Λ(1) = 2/3`。 -/
theorem counter_firstLag : counterM.firstLag counterPi = 2 / 3 := by
  unfold Machine.firstLag Machine.wNormSq
  rw [counter_uVec]
  simp [counterU, counterPi, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num

/-- 逐拍公式：`Λ(m) = (2/3)(1/4)^{m−1}`。 -/
theorem counter_lamM (k : ℕ) : counterM.lamM counterPi (k + 1) = (2 / 3) * (1 / 4) ^ k := by
  unfold Machine.lamM Machine.wNormSq
  rw [Nat.succ_sub_one, counter_uVec, counter_Pmat, counter_vecMul_pow]
  have hsq : ((1 / 2 : ℚ) ^ k) ^ 2 = (1 / 4) ^ k := by
    have h4 : (1 / 4 : ℚ) = (1 / 2) ^ 2 := by norm_num
    rw [h4, ← pow_mul, ← pow_mul, mul_comm]
  have hpt : ∀ c : ℚ, (c * (-1 / 3)) ^ 2 / (1 / 3) + (c * 0) ^ 2 / (1 / 3) +
      (c * (1 / 3)) ^ 2 / (1 / 3) = (2 / 3) * c ^ 2 := by
    intro c; ring
  simp only [counterU, counterPi, Fin.sum_univ_three]
  rw [hpt, hsq]

/-- `M_1 = 8/9`：用冻结接口的 `lamM` 直接对无穷和取值（等比级数）。 -/
theorem counter_M1 : memoryM1 counterM counterPi = 8 / 9 := by
  have hterm : (fun m : ℕ => (counterM.lamM counterPi (m + 1) : ℝ)) =
      fun m => (2 / 3 : ℝ) * (1 / 4 : ℝ) ^ m := by
    funext m
    rw [counter_lamM m]
    push_cast
    ring
  have hg : HasSum (fun m : ℕ => (1 / 4 : ℝ) ^ m) (1 - 1 / 4)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hmain : HasSum (fun m : ℕ => (2 / 3 : ℝ) * (1 / 4 : ℝ) ^ m) (8 / 9) := by
    have h := hg.mul_left (2 / 3 : ℝ)
    have hval : (2 / 3 : ℝ) * (1 - 1 / 4)⁻¹ = 8 / 9 := by norm_num
    rwa [hval] at h
  rw [memoryM1, hterm]
  exact hmain.tsum_eq

/-- `C_0 = πᵀπ = (1/9)·全 1 矩阵`。 -/
theorem counter_C0_apply (i j : Fin 3) : counterC0 i j = 1 / 9 := by
  simp only [counterC0, counterPi]
  norm_num

/-- 一阶受约束 Lyapunov 方程：`C_1 − PᵀC_1P = DᵀC_0D`。 -/
theorem counter_C1_lyapunov :
    counterC1 - counterPᵀ * counterC1 * counterP = counterDᵀ * counterC0 * counterD := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [counterC1, counterC0, counterP, counterD, Matrix.mul_apply, Fin.sum_univ_three,
      counterPi] <;> norm_num

/-- 二阶受约束 Lyapunov 方程：`C_2 − PᵀC_2P = DᵀC_1D`。 -/
theorem counter_C2_lyapunov :
    counterC2 - counterPᵀ * counterC2 * counterP = counterDᵀ * counterC1 * counterD := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [counterC1, counterC2, counterP, counterD, Matrix.mul_apply, Fin.sum_univ_three] <;>
      norm_num

/-- 一阶证书的迹读出 `tr(Π⁻¹C_1) = 8/9 = M_1`。 -/
theorem counter_C1_trace : traceM2 counterPi counterC1 = 8 / 9 := by
  unfold traceM2
  rw [Fin.sum_univ_three]
  simp [counterC1, counterPi, Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num

/-- 二阶证书的迹读出 `tr(Π⁻¹C_2) = 8/9 = M_2`。 -/
theorem counter_C2_trace : traceM2 counterPi counterC2 = 8 / 9 := by
  unfold traceM2
  rw [Fin.sum_univ_three]
  simp [counterC2, counterPi, Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num

/-- **§S5 主定理（三态）**：饱和计数器的二阶精确矩阵见证，`M_2 = 8/9`。

`M_1 = M_2 = 8/9`：一阶总量由 `Λ(m)=(2/3)(1/4)^{m−1}` 的无穷和给出；
二阶由显式 `C_2` 满足受约束 Lyapunov 方程 `C_2 − PᵀC_2P = DᵀC_1D` 且行和为零、对称，迹读出为 `8/9`。
（全局最大另需完备枚举证书，不在本定理范围。） -/
theorem counter_three_m2 :
    counterM.uVec counterPi = counterU ∧
    counterM.IsStationary counterPi ∧
    (∀ m : ℕ, counterM.lamM counterPi (m + 1) = (2 / 3) * (1 / 4) ^ m) ∧
    memoryM1 counterM counterPi = 8 / 9 ∧
    IsLyapunovCert counterM counterC0 counterC1 ∧
    IsLyapunovCert counterM counterC1 counterC2 ∧
    traceM2 counterPi counterC1 = 8 / 9 ∧
    traceM2 counterPi counterC2 = 8 / 9 := by
  refine ⟨counter_uVec, counter_stationary, counter_lamM, counter_M1, ?_, ?_,
    counter_C1_trace, counter_C2_trace⟩
  · refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [counterC1, Matrix.transpose_apply] <;> norm_num
    · intro i
      fin_cases i <;>
        simp [counterC1, Fin.sum_univ_three] <;> norm_num
    · rw [counter_Pmat, counter_Dmat]
      exact counter_C1_lyapunov
  · refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [counterC2, Matrix.transpose_apply] <;> norm_num
    · intro i
      fin_cases i <;>
        simp [counterC2, Fin.sum_univ_three] <;> norm_num
    · rw [counter_Pmat, counter_Dmat]
      exact counter_C2_lyapunov

/-! ## §S5　两态：`u=0 ↔ 双射`、`M_1=0` 的置换机、同步判据 -/

/-- 把映射 `f` 的像质量（以 `π` 加权）放在状态 `j` 上。 -/
def probMass {r : ℕ} (π : Fin r → ℚ) (f : Fin r → Fin r) (j : Fin r) : ℚ :=
  ∑ i, π i * (if f i = j then 1 else 0)

/-- `P` 的逐点展开（两字母平均）。 -/
theorem pmat_unfold_ite {r : ℕ} (M : Machine r) (i j : Fin r) :
    M.Pmat i j =
      ((if M.step0 i = j then 1 else 0) + (if M.step1 i = j then 1 else 0)) / 2 := by
  rw [Machine.Pmat_unfold, Machine.Tmat_unfold, Machine.Tmat_unfold]
  simp

/-- `D` 的逐点展开。 -/
theorem dmat_unfold_ite {r : ℕ} (M : Machine r) (i j : Fin r) :
    M.Dmat i j =
      ((if M.step1 i = j then 1 else 0) - (if M.step0 i = j then 1 else 0)) / 2 := by
  rw [Machine.Dmat_unfold, Machine.Tmat_unfold, Machine.Tmat_unfold]
  simp

/-- `u_j` 是两个字母像质量之差的一半。 -/
theorem uVec_apply_eq {r : ℕ} (M : Machine r) (π : Fin r → ℚ) (j : Fin r) :
    M.uVec π j = (probMass π M.step1 j - probMass π M.step0 j) / 2 := by
  unfold Machine.uVec probMass
  have hterm : ∀ i, π i * M.Dmat i j =
      (π i * (if M.step1 i = j then 1 else 0) -
        π i * (if M.step0 i = j then 1 else 0)) / 2 := by
    intro i
    rw [dmat_unfold_ite]
    ring
  rw [show (∑ i, π i * M.Dmat i j) =
      ∑ i, (π i * (if M.step1 i = j then 1 else 0) -
        π i * (if M.step0 i = j then 1 else 0)) / 2 from
      Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]

/-- 平稳性给出两字母像质量的平均等于 `π`。 -/
theorem stationary_probMass {r : ℕ} (M : Machine r) (π : Fin r → ℚ)
    (hstat : M.IsStationary π) (j : Fin r) :
    (probMass π M.step0 j + probMass π M.step1 j) / 2 = π j := by
  have h := hstat.2.2 j
  unfold probMass
  have hterm : ∀ i, π i * M.Pmat i j =
      (π i * (if M.step0 i = j then 1 else 0) +
        π i * (if M.step1 i = j then 1 else 0)) / 2 := by
    intro i
    rw [pmat_unfold_ite]
    ring
  rw [show (∑ i, π i * M.Pmat i j) =
      ∑ i, (π i * (if M.step0 i = j then 1 else 0) +
        π i * (if M.step1 i = j then 1 else 0)) / 2 from
      Finset.sum_congr rfl (fun i _ => hterm i)] at h
  rw [← Finset.sum_div, Finset.sum_add_distrib] at h
  exact h

/-- 恒等映射的像质量就是 `π`。 -/
theorem probMass_id {r : ℕ} (π : Fin r → ℚ) (j : Fin r) :
    probMass π id j = π j := by
  simp [probMass]

/-- `Fin 2` 的元素只有 `0` 与 `1`。 -/
theorem fin2_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

/-- 两态交换映射。 -/
def swap2 : Fin 2 → Fin 2 := fun i => if i = 0 then 1 else 0

/-- 两态交换映射的像质量。 -/
theorem probMass_swap2 (π : Fin 2 → ℚ) (j : Fin 2) :
    probMass π swap2 j = if j = 0 then π 1 else π 0 := by
  unfold probMass swap2
  rw [Fin.sum_univ_two]
  fin_cases j <;> simp

/-- 两态双射只有恒等与交换两种。 -/
theorem two_state_bij_cases (f : Fin 2 → Fin 2) (h : Function.Bijective f) :
    f = id ∨ f = swap2 := by
  have hne01 : f 0 ≠ f 1 := by
    intro hh
    have h01 := h.1 hh
    exact absurd h01 (by decide)
  rcases fin2_zero_or_one (f 0) with h0 | h0
  · left
    have h1 : f 1 = 1 := by
      rcases fin2_zero_or_one (f 1) with h1 | h1
      · exact absurd (h0.trans h1.symm) hne01
      · exact h1
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · right
    have h1 : f 1 = 0 := by
      rcases fin2_zero_or_one (f 1) with h1 | h1
      · exact h1
      · exact absurd (h0.trans h1.symm) hne01
    funext i
    fin_cases i
    · show f 0 = swap2 0
      rw [h0]
      simp [swap2]
    · show f 1 = swap2 1
      rw [h1]
      simp [swap2]

/-- 两态双射的像质量只有两种可能：`π` 或交换后的 `π`。 -/
theorem two_state_bijective_probMass (π : Fin 2 → ℚ) (f : Fin 2 → Fin 2)
    (h : Function.Bijective f) :
    (∀ j, probMass π f j = π j) ∨
      (∀ j, probMass π f j = if j = 0 then π 1 else π 0) := by
  rcases two_state_bij_cases f h with hf | hf
  · left
    intro j
    rw [hf]
    exact probMass_id π j
  · right
    intro j
    rw [hf]
    exact probMass_swap2 π j

/-- 两态非单射映射必为常值。 -/
theorem two_state_not_injective_const (f : Fin 2 → Fin 2)
    (h : ¬ Function.Injective f) : ∃ c, ∀ i, f i = c := by
  rw [Function.not_injective_iff] at h
  obtain ⟨a, b, hab, hne⟩ := h
  refine ⟨f a, ?_⟩
  intro i
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all

/-- 保持 `π` 质量的映射必为双射（两态版本）。 -/
theorem prob_map_bijective (π : Fin 2 → ℚ) (hpos : ∀ i, 0 < π i)
    (hsum : ∑ i, π i = 1) (f : Fin 2 → Fin 2)
    (h : ∀ j, probMass π f j = π j) : Function.Bijective f := by
  have hs : π 0 + π 1 = 1 := by
    rw [← Fin.sum_univ_two]
    exact hsum
  have hne01 : f 0 ≠ f 1 := by
    intro hab
    have hc : probMass π f (f 0) = π (f 0) := h (f 0)
    have hc1 : probMass π f (f 0) = 1 := by
      unfold probMass
      rw [Fin.sum_univ_two, hab]
      simp
      linarith
    have hone : π (f 0) = 1 := hc.symm.trans hc1
    rcases fin2_zero_or_one (f 0) with hf0 | hf0
    · rw [hf0] at hone
      linarith [hpos 0, hpos 1]
    · rw [hf0] at hone
      linarith [hpos 0, hpos 1]
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    fin_cases a <;> fin_cases b <;> simp_all
  exact Finite.injective_iff_bijective.mp hinj

/-- **两态结构定理**：`u = 0` 当且仅当两个字母都是双射（置换机）。 -/
theorem two_state_uVec_zero_iff (M : Machine 2) (π : Fin 2 → ℚ)
    (hstat : M.IsStationary π) (hpos : ∀ i, 0 < π i) :
    M.uVec π = 0 ↔ (Function.Bijective M.step0 ∧ Function.Bijective M.step1) := by
  constructor
  · intro h
    have hD : ∀ j, probMass π M.step1 j = probMass π M.step0 j := by
      intro j
      have h1 : M.uVec π j = 0 := by rw [h]; rfl
      rw [uVec_apply_eq] at h1
      linarith
    have hP0 : ∀ j, probMass π M.step0 j = π j := by
      intro j
      have hs := stationary_probMass M π hstat j
      rw [hD j] at hs
      linarith
    have hP1 : ∀ j, probMass π M.step1 j = π j := fun j => (hD j).trans (hP0 j)
    exact ⟨prob_map_bijective π hpos hstat.2.1 M.step0 hP0,
      prob_map_bijective π hpos hstat.2.1 M.step1 hP1⟩
  · rintro ⟨hb0, hb1⟩
    funext j
    rw [uVec_apply_eq]
    have hS := stationary_probMass M π hstat j
    have hS0 := stationary_probMass M π hstat 0
    have hs : π 0 + π 1 = 1 := by
      rw [← Fin.sum_univ_two]
      exact hstat.2.1
    rcases two_state_bijective_probMass π M.step0 hb0 with h0 | h0 <;>
      rcases two_state_bijective_probMass π M.step1 hb1 with h1 | h1
    · simp [h0 j, h1 j]
    · rw [h0 0, h1 0] at hS0
      simp at hS0
      have h01 : π 1 = π 0 := by linarith
      rw [h0 j, h1 j]
      fin_cases j <;> simp [h01]
    · rw [h0 0, h1 0] at hS0
      simp at hS0
      have h01 : π 1 = π 0 := by linarith
      rw [h0 j, h1 j]
      fin_cases j <;> simp [h01]
    · simp [h0 j, h1 j]

/-- `u = 0` 时一阶总量为零：`M_1` 的每一项都消失。 -/
theorem two_state_M1_zero_of_uVec_zero {r : ℕ} (M : Machine r) (π : Fin r → ℚ)
    (h : M.uVec π = 0) : memoryM1 M π = 0 := by
  have hterm : ∀ m : ℕ, M.lamM π (m + 1) = 0 := by
    intro m
    unfold Machine.lamM Machine.wNormSq
    rw [h, Matrix.zero_vecMul]
    simp
  have hfun : (fun m : ℕ => (M.lamM π (m + 1) : ℝ)) = fun _ => 0 := by
    funext m
    rw [hterm m]
    simp
  rw [memoryM1, hfun]
  exact tsum_zero

/-- 单字母常值即一长词同步：`stepWord [a]` 把一切状态送到常值点。 -/
theorem sync_of_const_left {r : ℕ} (M : Machine r) (c : Fin r)
    (h : ∀ i, M.step0 i = c) : Synchronizing M := by
  refine ⟨[false], ?_⟩
  intro i j
  simp [stepWord_eq, h i, h j]

/-- 右字母常值时同步。 -/
theorem sync_of_const_right {r : ℕ} (M : Machine r) (c : Fin r)
    (h : ∀ i, M.step1 i = c) : Synchronizing M := by
  refine ⟨[true], ?_⟩
  intro i j
  simp [stepWord_eq, h i, h j]

/-- **§S5 两态谱定理（结构部分）**：

* `u=0 ⟺ 两字母皆双射`（完整分类里的置换机：`M_1=0` 的那一支）；
* `u=0 ⟹ M_1=0`（`Λ(m)` 全为零，于是无穷和为零）；
* `M_1>0 ⟹ 至少一个字母为常值映射 ⟹ 同步`（两态时非双射即常值）。

完备的 `M_2` 全局最大值 `2/9` 由本文件的两台极值见证机（`twoM` 达到 `2/9`，`copyM` 达到 `0`）
与 `plan_v6/runs/R21/frontier/sub_enum/` 的独立完备枚举证书共同覆盖（论文范围；Lean 只做取值见证）。 -/
theorem two_state_spectrum (M : Machine 2) (π : Fin 2 → ℚ)
    (hstat : M.IsStationary π) (hpos : ∀ i, 0 < π i) :
    (M.uVec π = 0 ↔ (Function.Bijective M.step0 ∧ Function.Bijective M.step1)) ∧
    (M.uVec π = 0 → memoryM1 M π = 0) ∧
    (0 < memoryM1 M π → Synchronizing M) := by
  refine ⟨two_state_uVec_zero_iff M π hstat hpos, two_state_M1_zero_of_uVec_zero M π, ?_⟩
  intro hM1
  have hu : M.uVec π ≠ 0 := by
    intro h
    have h0 := two_state_M1_zero_of_uVec_zero M π h
    linarith
  have hnot : ¬ (Function.Bijective M.step0 ∧ Function.Bijective M.step1) :=
    fun hb => hu ((two_state_uVec_zero_iff M π hstat hpos).mpr hb)
  have hconst : (∃ c, ∀ i, M.step0 i = c) ∨ (∃ c, ∀ i, M.step1 i = c) := by
    by_cases hb0 : Function.Bijective M.step0
    · right
      refine two_state_not_injective_const M.step1 ?_
      intro hinj
      exact hnot ⟨hb0, Finite.injective_iff_bijective.mp hinj⟩
    · left
      refine two_state_not_injective_const M.step0 ?_
      intro hinj
      exact hb0 (Finite.injective_iff_bijective.mp hinj)
  rcases hconst with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact sync_of_const_left M c hc
  · exact sync_of_const_right M c hc

/-! ### 两态极值见证机 `(0,1) (0,0)`：`M_1 = 2/3`、`M_2 = 2/9` -/

/-- 两态极值见证机：行 `(0,1) (0,0)`。 -/
def twoM : Machine 2 where
  step0 := ![0, 0]
  step1 := ![1, 0]

/-- 见证机的平稳分布 `π = (2/3,1/3)`。 -/
def twoPi : Fin 2 → ℚ
  | 0 => 2 / 3
  | 1 => 1 / 3

/-- 见证机的 `P`。 -/
def twoP : Matrix (Fin 2) (Fin 2) ℚ := !![1 / 2, 1 / 2; 1, 0]

/-- 见证机的 `D`。 -/
def twoD : Matrix (Fin 2) (Fin 2) ℚ := !![-1 / 2, 1 / 2; 0, 0]

/-- 见证机的 `u`。 -/
def twoU : Fin 2 → ℚ
  | 0 => -1 / 3
  | 1 => 1 / 3

/-- `C_0 = πᵀπ`（见证机）。 -/
def twoC0 : Matrix (Fin 2) (Fin 2) ℚ := fun i j => twoPi i * twoPi j

/-- 见证机的一阶证书 `C_1`。 -/
def twoC1 : Matrix (Fin 2) (Fin 2) ℚ := !![4 / 27, -4 / 27; -4 / 27, 4 / 27]

/-- 见证机的二阶证书 `C_2`。 -/
def twoC2 : Matrix (Fin 2) (Fin 2) ℚ := !![4 / 81, -4 / 81; -4 / 81, 4 / 81]

theorem two_Pmat : twoM.Pmat = twoP := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Machine.Pmat, Machine.Tmat, twoM, twoP]

theorem two_Dmat : twoM.Dmat = twoD := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Machine.Dmat, Machine.Tmat, twoM, twoD]

/-- 见证机的平稳性。 -/
theorem two_stationary : twoM.IsStationary twoPi := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [twoPi]
  · norm_num [twoPi, Fin.sum_univ_two]
  · intro j
    fin_cases j <;>
      norm_num [Machine.Pmat, Machine.Tmat, twoM, twoPi, Fin.sum_univ_two]

/-- 见证机的 `u`。 -/
theorem two_uVec : twoM.uVec twoPi = twoU := by
  funext j
  fin_cases j <;>
    simp [Machine.uVec, Machine.Dmat, Machine.Tmat, twoM, twoPi, twoU, Fin.sum_univ_two]
  all_goals norm_num

/-- `uP = −u/2`。 -/
theorem two_uVec_mul_Pmat : twoU ᵥ* twoP = fun j => (-1 / 2) * twoU j := by
  funext j
  fin_cases j <;>
    simp [Matrix.vecMul_apply_eq_sum, twoU, twoP, Fin.sum_univ_two] <;> norm_num

/-- `u P^k = (−1/2)^k u`。 -/
theorem two_vecMul_pow (k : ℕ) :
    twoU ᵥ* (twoP ^ k) = fun j => ((-1 / 2 : ℚ) ^ k) * twoU j := by
  induction k with
  | zero => funext j; simp
  | succ n ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul, ih]
      calc (fun j => ((-1 / 2 : ℚ) ^ n) * twoU j) ᵥ* twoP
          = fun j => ((-1 / 2 : ℚ) ^ n) * (twoU ᵥ* twoP) j := by
            funext j
            rw [Matrix.vecMul_apply_eq_sum, Matrix.vecMul_apply_eq_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
        _ = fun j => ((-1 / 2 : ℚ) ^ n) * ((-1 / 2) * twoU j) := by
            rw [two_uVec_mul_Pmat]
        _ = fun j => ((-1 / 2 : ℚ) ^ (n + 1)) * twoU j := by
            funext j; rw [pow_succ]; ring

/-- 见证机的逐拍公式 `Λ(m) = (1/2)(1/4)^{m−1}`。 -/
theorem two_lamM (k : ℕ) : twoM.lamM twoPi (k + 1) = (1 / 2) * (1 / 4) ^ k := by
  unfold Machine.lamM Machine.wNormSq
  rw [Nat.succ_sub_one, two_uVec, two_Pmat, two_vecMul_pow]
  have hsq : ((-1 / 2 : ℚ) ^ k) ^ 2 = (1 / 4) ^ k := by
    have h4 : (1 / 4 : ℚ) = (-1 / 2) ^ 2 := by norm_num
    rw [h4, ← pow_mul, ← pow_mul, mul_comm]
  have hpt : ∀ c : ℚ, (c * (-1 / 3)) ^ 2 / (2 / 3) + (c * (1 / 3)) ^ 2 / (1 / 3) =
      (1 / 2) * c ^ 2 := by
    intro c; ring
  simp only [twoU, twoPi, Fin.sum_univ_two]
  rw [hpt, hsq]

/-- 见证机 `M_1 = 2/3`。 -/
theorem two_M1 : memoryM1 twoM twoPi = 2 / 3 := by
  have hterm : (fun m : ℕ => (twoM.lamM twoPi (m + 1) : ℝ)) =
      fun m => (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ m := by
    funext m
    rw [two_lamM m]
    push_cast
    ring
  have hg : HasSum (fun m : ℕ => (1 / 4 : ℝ) ^ m) (1 - 1 / 4)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hmain : HasSum (fun m : ℕ => (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ m) (2 / 3) := by
    have h := hg.mul_left (1 / 2 : ℝ)
    have hval : (1 / 2 : ℝ) * (1 - 1 / 4)⁻¹ = 2 / 3 := by norm_num
    rwa [hval] at h
  rw [memoryM1, hterm]
  exact hmain.tsum_eq

/-- 见证机的一阶 Lyapunov 方程。 -/
theorem two_C1_lyapunov :
    twoC1 - twoPᵀ * twoC1 * twoP = twoDᵀ * twoC0 * twoD := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoC1, twoC0, twoP, twoD, twoPi, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- 见证机的二阶 Lyapunov 方程。 -/
theorem two_C2_lyapunov :
    twoC2 - twoPᵀ * twoC2 * twoP = twoDᵀ * twoC1 * twoD := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoC1, twoC2, twoP, twoD, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- 见证机 `tr(Π⁻¹C_1) = 2/3 = M_1`。 -/
theorem two_C1_trace : traceM2 twoPi twoC1 = 2 / 3 := by
  unfold traceM2
  rw [Fin.sum_univ_two]
  simp [twoC1, twoPi]
  norm_num

/-- 见证机 `tr(Π⁻¹C_2) = 2/9 = M_2`。 -/
theorem two_C2_trace : traceM2 twoPi twoC2 = 2 / 9 := by
  unfold traceM2
  rw [Fin.sum_univ_two]
  simp [twoC2, twoPi]
  norm_num

/-- **两态极值见证**：`M_1 = 2/3`、`M_2 = 2/9`，且 `M_2 = M_1(1−M_1)`。

连续放松给出 `M_2 ≤ 1/4`；确定性公平输入把它压到 `2/9`（`M_1=1/2` 不可达）。 -/
theorem two_state_extremal_witness :
    twoM.IsStationary twoPi ∧
    twoM.uVec twoPi = twoU ∧
    (∀ m : ℕ, twoM.lamM twoPi (m + 1) = (1 / 2) * (1 / 4) ^ m) ∧
    memoryM1 twoM twoPi = 2 / 3 ∧
    IsLyapunovCert twoM twoC0 twoC1 ∧
    IsLyapunovCert twoM twoC1 twoC2 ∧
    traceM2 twoPi twoC1 = 2 / 3 ∧
    traceM2 twoPi twoC2 = 2 / 9 ∧
    traceM2 twoPi twoC2 = traceM2 twoPi twoC1 * (1 - traceM2 twoPi twoC1) := by
  refine ⟨two_stationary, two_uVec, two_lamM, two_M1, ?_, ?_, two_C1_trace, two_C2_trace, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [twoC1, Matrix.transpose_apply] <;> norm_num
    · intro i
      fin_cases i <;> simp [twoC1, Fin.sum_univ_two] <;> norm_num
    · rw [two_Pmat, two_Dmat]
      exact two_C1_lyapunov
  · refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [twoC2, Matrix.transpose_apply] <;> norm_num
    · intro i
      fin_cases i <;> simp [twoC2, Fin.sum_univ_two] <;> norm_num
    · rw [two_Pmat, two_Dmat]
      exact two_C2_lyapunov
  · rw [two_C2_trace, two_C1_trace]
    norm_num

/-! ### 两态另一极值：复制机 `M_1 = 1`、`M_2 = 0` -/

/-- 复制机：状态就是最新输入位。 -/
def copyM : Machine 2 where
  step0 := ![0, 0]
  step1 := ![1, 1]

/-- 复制机的平稳分布：均匀。 -/
def copyPi : Fin 2 → ℚ := fun _ => 1 / 2

/-- 复制机的 `u`。 -/
def copyU : Fin 2 → ℚ
  | 0 => -1 / 2
  | 1 => 1 / 2

/-- 复制机的一阶证书 `C_1`。 -/
def copyC1 : Matrix (Fin 2) (Fin 2) ℚ := !![1 / 4, -1 / 4; -1 / 4, 1 / 4]

/-- 复制机的 `C_0`。 -/
def copyC0 : Matrix (Fin 2) (Fin 2) ℚ := fun i j => copyPi i * copyPi j

/-- `C_2 = 0`（复制机二阶证书）。 -/
def copyC2 : Matrix (Fin 2) (Fin 2) ℚ := 0

theorem copy_stationary : copyM.IsStationary copyPi := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [copyPi]
  · norm_num [copyPi, Fin.sum_univ_two]
  · intro j
    fin_cases j <;> norm_num [Machine.Pmat, Machine.Tmat, copyM, copyPi, Fin.sum_univ_two]

/-- 复制机的 `u`。 -/
theorem copy_uVec : copyM.uVec copyPi = copyU := by
  funext j
  fin_cases j <;>
    simp [Machine.uVec, Machine.Dmat, Machine.Tmat, copyM, copyPi, copyU, Fin.sum_univ_two]
  all_goals norm_num

/-- 复制机的 `Λ(1) = 1`（`uP = 0`）。 -/
theorem copy_firstLag : copyM.firstLag copyPi = 1 := by
  unfold Machine.firstLag Machine.wNormSq
  rw [copy_uVec]
  simp [copyU, copyPi, Fin.sum_univ_two]
  norm_num

/-- 复制机的一阶 Lyapunov 方程。 -/
theorem copy_C1_lyapunov :
    copyC1 - copyM.Pmatᵀ * copyC1 * copyM.Pmat = copyM.Dmatᵀ * copyC0 * copyM.Dmat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [copyC1, copyC0, copyPi, Machine.Pmat, Machine.Dmat, Machine.Tmat, copyM,
      Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- 复制机 `M_2 = 0`（`C_2 = 0` 满足二阶方程）。 -/
theorem copy_C2_lyapunov :
    copyC2 - copyM.Pmatᵀ * copyC2 * copyM.Pmat = copyM.Dmatᵀ * copyC1 * copyM.Dmat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [copyC1, copyC2, copyPi, Machine.Pmat, Machine.Dmat, Machine.Tmat, copyM,
      Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- 复制机 `M_1` 的证书迹读出 `= 1`。 -/
theorem copy_C1_trace : traceM2 copyPi copyC1 = 1 := by
  unfold traceM2
  rw [Fin.sum_univ_two]
  simp [copyC1, copyPi]
  norm_num

/-- 复制机 `M_2 = 0`，仍满足 `M_2 = M_1(1−M_1)`。 -/
theorem copy_M2_zero :
    traceM2 copyPi copyC2 = 0 ∧
    traceM2 copyPi copyC2 = traceM2 copyPi copyC1 * (1 - traceM2 copyPi copyC1) := by
  have h0 : traceM2 copyPi copyC2 = 0 := by
    unfold traceM2 copyC2
    simp
  refine ⟨h0, ?_⟩
  rw [h0, copy_C1_trace]
  norm_num

/-! ## §S4+　Černý 族：配对奖励 `R` 与单步费用 `c` -/

/-- Černý 族的归一化常数 `L = 2r−1`。 -/
def cernyL (r : ℕ) : ℕ := 2 * r - 1

/-- Černý 族的特殊状态 `z = r−1`。 -/
def cernyZ (r : ℕ) : ℕ := r - 1

/-- Černý 动作 0：除 `z` 外固定，`z ↦ 0`。 -/
def cernyA0 (r x : ℕ) : ℕ := if x = r - 1 then 0 else x

/-- Černý 动作 1：循环右移一位。 -/
def cernyA1 (r x : ℕ) : ℕ := (x + 1) % r

/-- 配对距离 `a = (2j−2i) mod L` 的 `[0,L)` 代表。 -/
def pairDist (r i j : ℕ) : ℕ := if i ≤ j then 2 * (j - i) else cernyL r - 2 * (i - j)

/-- 配对奖励 `R(i,j)`（对角线上置 0）。 -/
def pairReward (r i j : ℕ) : ℚ :=
  if i = j then 0
  else (((cernyL r : ℚ) + 1) * (pairDist r i j : ℚ) *
        ((cernyL r : ℚ) - (pairDist r i j : ℚ)) - 2 * ((i : ℚ) + (j : ℚ))) /
      (2 * (cernyL r : ℚ))

/-- 单步费用 `c(i,j)`（对角线上置 0）。 -/
def pairCost (r i j : ℕ) : ℚ :=
  if i = j then 0
  else (2 + (if i = cernyZ r then 1 else 0) + (if j = cernyZ r then 1 else 0)) /
    (2 * (cernyL r : ℚ))

theorem cernyL_pos {r : ℕ} (hr : 1 ≤ r) : 0 < cernyL r := by
  unfold cernyL; omega

theorem cernyL_ne {r : ℕ} (hr : 1 ≤ r) : (cernyL r : ℚ) ≠ 0 := by
  have h : (0 : ℚ) < (cernyL r : ℚ) := by exact_mod_cast cernyL_pos hr
  linarith

theorem cernyA0_of_ne {r x : ℕ} (h : x ≠ r - 1) : cernyA0 r x = x := by
  unfold cernyA0; rw [if_neg h]

theorem cernyA0_z (r : ℕ) : cernyA0 r (r - 1) = 0 := by
  unfold cernyA0; simp

theorem cernyA1_of_lt {r x : ℕ} (hx : x < r - 1) : cernyA1 r x = x + 1 := by
  unfold cernyA1
  rw [Nat.mod_eq_of_lt]
  omega

theorem cernyA1_z {r : ℕ} (hr : 1 ≤ r) : cernyA1 r (r - 1) = 0 := by
  unfold cernyA1
  rw [show r - 1 + 1 = r by omega, Nat.mod_self]

theorem pairDist_lt {r i j : ℕ} (hi : i < r) (hj : j < r) :
    pairDist r i j < cernyL r := by
  unfold pairDist cernyL
  split_ifs <;> omega

theorem pairDist_pos {r i j : ℕ} (hi : i < r) (hj : j < r) (hij : i ≠ j) :
    0 < pairDist r i j := by
  unfold pairDist cernyL
  split_ifs <;> omega

theorem pairDist_zero_left {r i : ℕ} (hi : 0 < i) :
    pairDist r i 0 = cernyL r - 2 * i := by
  unfold pairDist
  rw [if_neg (by omega)]
  omega

theorem pairDist_zero_right (r j : ℕ) : pairDist r 0 j = 2 * j := by
  unfold pairDist
  rw [if_pos (Nat.zero_le j)]
  omega

theorem pairDist_z_left {r j : ℕ} (hj : j < r - 1) :
    pairDist r (r - 1) j = 2 * j + 1 := by
  unfold pairDist cernyL
  rw [if_neg (by omega)]
  omega

theorem pairDist_z_right {r i : ℕ} (hi : i < r - 1) :
    pairDist r i (r - 1) = 2 * r - 2 - 2 * i := by
  unfold pairDist cernyL
  rw [if_pos (by omega)]
  omega

theorem pairDist_succ_succ {r i j : ℕ} (hi : i < r - 1) (hj : j < r - 1) :
    pairDist r (i + 1) (j + 1) = pairDist r i j := by
  unfold pairDist cernyL
  split_ifs <;> omega

theorem pairDist_comm_add {r i j : ℕ} (hi : i < r) (hj : j < r) (hij : i ≠ j) :
    pairDist r j i = cernyL r - pairDist r i j := by
  unfold pairDist cernyL
  by_cases h : i ≤ j
  · have hji : ¬ j ≤ i := by omega
    rw [if_pos h, if_neg hji]
  · have hji : j ≤ i := by omega
    rw [if_neg h, if_pos hji]
    omega

/-- 非对角线上 `R` 的展开式。 -/
theorem pairReward_of_ne {r i j : ℕ} (hij : i ≠ j) :
    pairReward r i j =
      (((cernyL r : ℚ) + 1) * (pairDist r i j : ℚ) *
          ((cernyL r : ℚ) - (pairDist r i j : ℚ)) - 2 * ((i : ℚ) + (j : ℚ))) /
        (2 * (cernyL r : ℚ)) := by
  unfold pairReward
  rw [if_neg hij]

/-- 对角线上 `R = 0`。 -/
theorem pairReward_diag (r i : ℕ) : pairReward r i i = 0 := by
  unfold pairReward
  rw [if_pos rfl]

/-- `R` 关于两个状态对称。 -/
theorem pairReward_comm {r i j : ℕ} (hi : i < r) (hj : j < r) :
    pairReward r i j = pairReward r j i := by
  by_cases hij : i = j
  · subst hij
    rfl
  · have hji : ¬ j = i := by omega
    rw [pairReward_of_ne hij, pairReward_of_ne hji]
    have hd : (pairDist r j i : ℚ) = (cernyL r : ℚ) - (pairDist r i j : ℚ) := by
      rw [pairDist_comm_add hi hj hij,
        Nat.cast_sub (le_of_lt (pairDist_lt hi hj))]
    rw [hd]
    field_simp
    ring

/-- `c` 关于两个状态对称。 -/
theorem pairCost_comm (r i j : ℕ) : pairCost r i j = pairCost r j i := by
  unfold pairCost
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij.symm]
  · rw [if_neg hij, if_neg (by omega : ¬ j = i)]
    ring

/-- `i = z` 一侧的费用 `= 3/(2L)`。 -/
theorem pairCost_left_z {r j : ℕ} (hj : j < r - 1) :
    pairCost r (r - 1) j = 3 / (2 * (cernyL r : ℚ)) := by
  unfold pairCost cernyZ
  rw [if_neg (by omega : ¬ r - 1 = j),
    if_pos (by omega : r - 1 = r - 1),
    if_neg (by omega : ¬ j = r - 1)]
  norm_num

/-- 两字母都不在 `z` 时的费用 `= 1/L`。 -/
theorem pairCost_mid {r i j : ℕ} (hij : i ≠ j) (hi : i < r - 1) (hj : j < r - 1) :
    pairCost r i j = 2 / (2 * (cernyL r : ℚ)) := by
  unfold pairCost cernyZ
  rw [if_neg hij, if_neg (by omega : ¬ i = r - 1),
    if_neg (by omega : ¬ j = r - 1)]
  norm_num

/-- **§S4+ 复核（`i = z` 一侧）**：`R(z,j) − (R(0,j)+R(0,j+1))/2 = c(z,j)`。 -/
theorem pair_reward_step_z (r : ℕ) (hr : 9 ≤ r) (j : ℕ) (hj : j < r - 1) :
    pairReward r (r - 1) j - (pairReward r 0 j + pairReward r 0 (j + 1)) / 2 =
      pairCost r (r - 1) j := by
  have hr1 : 1 ≤ r := by omega
  have hL := cernyL_ne hr1
  have hcost := pairCost_left_z (r := r) hj
  have hLr : (cernyL r : ℚ) = 2 * (r : ℚ) - 1 := by
    unfold cernyL
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]
    push_cast
    ring
  have hrcast : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := by
    rw [Nat.cast_sub hr1]
    push_cast
    ring
  by_cases hj0 : j = 0
  · subst hj0
    have hd1 : pairDist r (r - 1) 0 = 1 := by
      unfold pairDist cernyL
      rw [if_neg (by omega : ¬ (r - 1) ≤ 0)]
      omega
    have hd3 : pairDist r 0 (0 + 1) = 2 := by
      unfold pairDist cernyL
      rw [if_pos (by omega : (0:ℕ) ≤ 0 + 1)]
    rw [pairReward_of_ne (r := r) (i := r - 1) (j := 0) (by omega), hd1,
      pairReward_diag r 0,
      pairReward_of_ne (r := r) (i := 0) (j := 0 + 1) (by omega), hd3, hcost]
    push_cast
    field_simp
    rw [hLr, hrcast]
    ring
  · have hd1 : pairDist r (r - 1) j = 2 * j + 1 := pairDist_z_left hj
    have hd2 : pairDist r 0 j = 2 * j := pairDist_zero_right r j
    have hd3 : pairDist r 0 (j + 1) = 2 * (j + 1) := pairDist_zero_right r (j + 1)
    rw [pairReward_of_ne (r := r) (i := r - 1) (j := j) (by omega), hd1,
      pairReward_of_ne (r := r) (i := 0) (j := j) (by omega), hd2,
      pairReward_of_ne (r := r) (i := 0) (j := j + 1) (by omega), hd3, hcost]
    push_cast
    field_simp
    rw [hLr, hrcast]
    ring

/-- **§S4+ 复核（两字母都不在 `z`）**：`R(i,j) − (R(i,j)+R(i+1,j+1))/2 = c(i,j)`。 -/
theorem pair_reward_step_mid (r : ℕ) (hr : 9 ≤ r) (i j : ℕ)
    (hi : i < r - 1) (hj : j < r - 1) (hij : i ≠ j) :
    pairReward r i j - (pairReward r i j + pairReward r (i + 1) (j + 1)) / 2 =
      pairCost r i j := by
  have hr1 : 1 ≤ r := by omega
  have hL := cernyL_ne hr1
  have hd : pairDist r (i + 1) (j + 1) = pairDist r i j := pairDist_succ_succ hi hj
  have hr1' : 1 ≤ r := by omega
  have hLr : (cernyL r : ℚ) = 2 * (r : ℚ) - 1 := by
    unfold cernyL
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]
    push_cast
    ring
  rw [pairReward_of_ne hij, pairReward_of_ne (by omega : ¬ i + 1 = j + 1),
    pairCost_mid hij hi hj, hd]
  push_cast
  field_simp
  rw [hLr]
  ring

/-- **§S4+ 主定理 `pair_reward_step`**：Černý 族（`r≥9`，`L=2r−1`，`z=r−1`）上，
逐对逐动作核查 `R(i,j) − (R(α₀i,α₀j)+R(α₁i,α₁j))/2 = c(i,j)`，
其中 `c(i,j)=(2+1_{i=z}+1_{j=z})/(2L)`，相遇（对角）时两端均为零。 -/
theorem pair_reward_step (r : ℕ) (hr : 9 ≤ r) (i j : ℕ) (hi : i < r) (hj : j < r) :
    pairReward r i j -
        (pairReward r (cernyA0 r i) (cernyA0 r j) +
          pairReward r (cernyA1 r i) (cernyA1 r j)) / 2 =
      pairCost r i j := by
  have hr1 : 1 ≤ r := by omega
  by_cases hij : i = j
  · subst hij
    have h1 : pairReward r (cernyA0 r i) (cernyA0 r i) = 0 := pairReward_diag r _
    have h2 : pairReward r (cernyA1 r i) (cernyA1 r i) = 0 := pairReward_diag r _
    rw [pairReward_diag, h1, h2]
    simp [pairCost]
  · by_cases hiz : i = r - 1
    · subst hiz
      have hj' : j < r - 1 := by omega
      rw [cernyA0_z, cernyA1_z hr1,
        cernyA0_of_ne (r := r) (x := j) (by omega : j ≠ r - 1),
        cernyA1_of_lt hj']
      exact pair_reward_step_z r hr j hj'
    · by_cases hjz : j = r - 1
      · subst hjz
        have hi' : i < r - 1 := by omega
        rw [cernyA0_of_ne (r := r) (x := i) (by omega : i ≠ r - 1),
          cernyA1_of_lt hi', cernyA0_z, cernyA1_z hr1,
          pairReward_comm (i := i) (j := r - 1) (by omega) (by omega),
          pairReward_comm (i := i) (j := 0) (by omega) (by omega),
          pairReward_comm (i := i + 1) (j := 0) (by omega) (by omega),
          pairCost_comm r i (r - 1)]
        exact pair_reward_step_z r hr i hi'
      · have hi' : i < r - 1 := by omega
        have hj' : j < r - 1 := by omega
        rw [cernyA0_of_ne (r := r) (x := i) (by omega : i ≠ r - 1),
          cernyA0_of_ne (r := r) (x := j) (by omega : j ≠ r - 1),
          cernyA1_of_lt hi', cernyA1_of_lt hj']
        exact pair_reward_step_mid r hr i j hi' hj' hij

/-! ## §S4+　窗口质量递推（有限步，初始分布 `(z,0):1`） -/

/-- `Fin r` 上的动作 0。 -/
def cernyFin0 (r : ℕ) (hr0 : 0 < r) : Fin r → Fin r :=
  fun x => if x.val = r - 1 then ⟨0, hr0⟩ else ⟨x.val, x.isLt⟩

/-- `Fin r` 上的动作 1。 -/
def cernyFin1 (r : ℕ) (hr0 : 0 < r) : Fin r → Fin r :=
  fun x => ⟨(x.val + 1) % r, Nat.mod_lt _ hr0⟩

theorem cernyFin0_val (r : ℕ) (hr0 : 0 < r) (x : Fin r) :
    (cernyFin0 r hr0 x).val = cernyA0 r x.val := by
  by_cases h : x.val = r - 1 <;> simp [cernyFin0, cernyA0, h]

theorem cernyFin1_val (r : ℕ) (hr0 : 0 < r) (x : Fin r) :
    (cernyFin1 r hr0 x).val = cernyA1 r x.val := rfl

/-- `Fin r` 版的配对奖励。 -/
def pairRewardF (r : ℕ) (i j : Fin r) : ℚ := pairReward r i.val j.val

/-- `Fin r` 版的单步费用。 -/
def pairCostF (r : ℕ) (i j : Fin r) : ℚ := pairCost r i.val j.val

/-- 配对链一步期望算子（两动作等权，即分布各送一半）。 -/
def pairStepOpF (r : ℕ) (hr0 : 0 < r) :
    (Fin r → Fin r → ℚ) → Fin r → Fin r → ℚ :=
  fun f i j =>
    (f (cernyFin0 r hr0 i) (cernyFin0 r hr0 j) +
      f (cernyFin1 r hr0 i) (cernyFin1 r hr0 j)) / 2

/-- 从 `(z,0)` 出发的 `k` 步期望（初始分布 `(z,0):1`）。 -/
def pairExpF (r : ℕ) (hr0 : 0 < r) (k : ℕ) (f : Fin r → Fin r → ℚ) : ℚ :=
  ((pairStepOpF r hr0)^[k] f) ⟨r - 1, by omega⟩ ⟨0, hr0⟩

/-- 窗口质量 `W_k = (r−1) − E R(X_k,Y_k)`。 -/
def pairWindowF (r : ℕ) (hr0 : 0 < r) (k : ℕ) : ℚ :=
  ((r : ℚ) - 1) - pairExpF r hr0 k (pairRewardF r)

/-- 逐步恒等式（`Fin r` 版）。 -/
theorem pair_reward_step_fin (r : ℕ) (hr : 9 ≤ r) (hr0 : 0 < r) (i j : Fin r) :
    pairRewardF r i j - pairStepOpF r hr0 (pairRewardF r) i j = pairCostF r i j := by
  simp only [pairRewardF, pairCostF, pairStepOpF, cernyFin0_val, cernyFin1_val]
  exact pair_reward_step r hr i.val j.val i.isLt j.isLt

/-- 一步算子对函数减法线性。 -/
theorem pairStepOpF_sub (r : ℕ) (hr0 : 0 < r) (f g : Fin r → Fin r → ℚ) :
    pairStepOpF r hr0 (f - g) = pairStepOpF r hr0 f - pairStepOpF r hr0 g := by
  funext i j
  simp only [pairStepOpF, Pi.sub_apply]
  ring

/-- 迭代保持函数减法。 -/
theorem pairIterF_sub (r : ℕ) (hr0 : 0 < r) (k : ℕ) (f g : Fin r → Fin r → ℚ) :
    ((pairStepOpF r hr0)^[k]) (f - g) =
      ((pairStepOpF r hr0)^[k]) f - ((pairStepOpF r hr0)^[k]) g := by
  induction k with
  | zero => rfl
  | succ n ih =>
      simp only [Function.iterate_succ', Function.comp_apply]
      rw [ih, pairStepOpF_sub]

/-- 期望对函数减法线性。 -/
theorem pairExpF_sub (r : ℕ) (hr0 : 0 < r) (k : ℕ) (f g : Fin r → Fin r → ℚ) :
    pairExpF r hr0 k (f - g) = pairExpF r hr0 k f - pairExpF r hr0 k g := by
  unfold pairExpF
  rw [pairIterF_sub]
  simp only [Pi.sub_apply]

/-- 递推：`E_{k+1} = E_k ∘ 一步算子`。 -/
theorem pairExpF_succ (r : ℕ) (hr0 : 0 < r) (k : ℕ) (f : Fin r → Fin r → ℚ) :
    pairExpF r hr0 (k + 1) f = pairExpF r hr0 k (pairStepOpF r hr0 f) := by
  unfold pairExpF
  simp only [Function.iterate_succ, Function.comp_apply]

/-- **§S4+ 主定理 `window_mass_pair_sum`**：窗口质量递推（有限步、初始分布 `(z,0):1`）
`W_{k+1} − W_k = E c(X_k,Y_k)`，其中 `W_k = r−1 − E R(X_k,Y_k)`，`E c` 是同一配对链上 `c` 的期望。 -/
theorem window_mass_pair_sum (r : ℕ) (hr : 9 ≤ r) (hr0 : 0 < r) (k : ℕ) :
    pairWindowF r hr0 (k + 1) - pairWindowF r hr0 k =
      pairExpF r hr0 k (pairCostF r) := by
  have hc : pairRewardF r - pairStepOpF r hr0 (pairRewardF r) = pairCostF r := by
    funext i j
    exact pair_reward_step_fin r hr hr0 i j
  have hE := pairExpF_sub r hr0 k (pairRewardF r) (pairStepOpF r hr0 (pairRewardF r))
  rw [hc] at hE
  unfold pairWindowF
  rw [pairExpF_succ]
  rw [hE]
  ring

def twoV : Fin 2 → ℚ
  | 0 => 1
  | 1 => -1

def twoVV : Matrix (Fin 2) (Fin 2) ℚ := fun i j => twoV i * twoV j

def twoDelta (M : Machine 2) : ℚ := M.Pmat 0 0 - M.Pmat 1 0
def twoEps (M : Machine 2) : ℚ := M.Dmat 0 0 - M.Dmat 1 0
def twoSig (M : Machine 2) (π : Fin 2 → ℚ) : ℚ := M.uVec π 0

theorem tmat_row_sum {r : ℕ} (M : Machine r) (a : Bool) (i : Fin r) :
    ∑ j, M.Tmat a i j = 1 := by
  unfold Machine.Tmat
  rw [Finset.sum_eq_single (if a then M.step1 i else M.step0 i)]
  · simp
  · intro b _ hb
    rw [if_neg (fun h => hb h.symm)]
  · intro hg
    simp at hg

theorem pmat_row_sum {n : ℕ} (M : Machine n) (i : Fin n) : ∑ j, M.Pmat i j = 1 := by
  unfold Machine.Pmat
  rw [← Finset.sum_div, Finset.sum_add_distrib, tmat_row_sum, tmat_row_sum]
  norm_num

theorem pmat_row_two (M : Machine 2) (i : Fin 2) : M.Pmat i 0 + M.Pmat i 1 = 1 := by
  have h := pmat_row_sum M i
  rw [Fin.sum_univ_two] at h
  exact h

theorem dmat_row_two (M : Machine 2) (i : Fin 2) : M.Dmat i 0 + M.Dmat i 1 = 0 := by
  have h0 := tmat_row_sum M false i
  have h1 := tmat_row_sum M true i
  rw [Fin.sum_univ_two] at h0 h1
  unfold Machine.Dmat
  linarith

theorem twoV_mul_Pmat (M : Machine 2) :
    twoV ᵥ* M.Pmat = fun j => twoDelta M * twoV j := by
  have h0 := pmat_row_two M 0
  have h1 := pmat_row_two M 1
  funext j
  fin_cases j <;>
    simp [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two, twoV, twoDelta] <;> linarith

theorem twoV_mul_Dmat (M : Machine 2) :
    twoV ᵥ* M.Dmat = fun j => twoEps M * twoV j := by
  have h0 := dmat_row_two M 0
  have h1 := dmat_row_two M 1
  funext j
  fin_cases j <;>
    simp [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two, twoV, twoEps] <;> linarith

theorem uVec_one_eq_neg (M : Machine 2) (π : Fin 2 → ℚ) :
    M.uVec π (1 : Fin 2) = - M.uVec π 0 := by
  have hD : ∀ i, M.Dmat i 1 = - M.Dmat i 0 := fun i => by
    have := dmat_row_two M i
    linarith
  simp only [Machine.uVec_unfold]
  rw [show (∑ i : Fin 2, π i * M.Dmat i (1 : Fin 2)) = ∑ i : Fin 2, -(π i * M.Dmat i 0) from
    Finset.sum_congr rfl (fun i _ => by rw [hD i]; ring)]
  rw [Finset.sum_neg_distrib]

theorem uVec_eq_sig (M : Machine 2) (π : Fin 2 → ℚ) :
    M.uVec π = fun j => twoSig M π * twoV j := by
  have h1 := uVec_one_eq_neg M π
  funext j
  fin_cases j
  · simp [Machine.uVec_unfold, twoSig, twoV]
  · change M.uVec π (1 : Fin 2) = twoSig M π * twoV (1 : Fin 2)
    rw [h1]
    simp [twoSig, twoV]

theorem wNormSq_smul_twoV (π : Fin 2 → ℚ) (c : ℚ) :
    Machine.wNormSq π (fun j => c * twoV j) = c ^ 2 * (1 / π 0 + 1 / π 1) := by
  unfold Machine.wNormSq
  rw [Fin.sum_univ_two]
  simp [twoV]
  ring

theorem pmat_sandwich (M : Machine 2) :
    M.Pmatᵀ * twoVV * M.Pmat = twoDelta M ^ 2 • twoVV := by
  have h0 := pmat_row_two M 0
  have h1 := pmat_row_two M 1
  have hP : M.Pmat = !![M.Pmat 0 0, M.Pmat 0 1; M.Pmat 1 0, M.Pmat 1 1] :=
    Matrix.eta_fin_two M.Pmat
  rw [hP, show M.Pmat 0 1 = 1 - M.Pmat 0 0 from by linarith,
    show M.Pmat 1 1 = 1 - M.Pmat 1 0 from by linarith]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoVV, twoV, twoDelta, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem dmat_sandwich (M : Machine 2) :
    M.Dmatᵀ * twoVV * M.Dmat = twoEps M ^ 2 • twoVV := by
  have h0 := dmat_row_two M 0
  have h1 := dmat_row_two M 1
  have hD : M.Dmat = !![M.Dmat 0 0, M.Dmat 0 1; M.Dmat 1 0, M.Dmat 1 1] :=
    Matrix.eta_fin_two M.Dmat
  rw [hD, show M.Dmat 0 1 = - M.Dmat 0 0 from by linarith,
    show M.Dmat 1 1 = - M.Dmat 1 0 from by linarith]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoVV, twoV, twoEps, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem dmat_C0_sandwich (M : Machine 2) (π : Fin 2 → ℚ) :
    M.Dmatᵀ * Matrix.of (fun i j => π i * π j) * M.Dmat =
      twoSig M π ^ 2 • twoVV := by
  have hR : twoSig M π ^ 2 • twoVV = fun i j => M.uVec π i * M.uVec π j := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [twoSig, twoVV, twoV, uVec_one_eq_neg] <;> ring
  rw [hR]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Machine.uVec_unfold, Matrix.transpose_apply,
    Matrix.of_apply]
  ring

theorem two_uVec_pow (M : Machine 2) (π : Fin 2 → ℚ) (k : ℕ) :
    M.uVec π ᵥ* (M.Pmat ^ k) = fun j => (twoDelta M) ^ k * M.uVec π j := by
  have hsig := uVec_eq_sig M π
  have hstep : M.uVec π ᵥ* M.Pmat = fun j => twoDelta M * M.uVec π j := by
    rw [hsig]
    have h1 : (fun j => twoSig M π * twoV j) = twoSig M π • twoV := rfl
    rw [h1, Matrix.smul_vecMul, twoV_mul_Pmat]
    funext j
    simp [Pi.smul_apply]
    ring
  induction k with
  | zero => funext j; simp
  | succ n ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul, ih]
      calc (fun j => (twoDelta M) ^ n * M.uVec π j) ᵥ* M.Pmat
          = fun j => (twoDelta M) ^ n * (M.uVec π ᵥ* M.Pmat) j := by
            funext j
            rw [Matrix.vecMul_apply_eq_sum, Matrix.vecMul_apply_eq_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
        _ = fun j => (twoDelta M) ^ n * (twoDelta M * M.uVec π j) := by rw [hstep]
        _ = fun j => (twoDelta M) ^ (n + 1) * M.uVec π j := by
            funext j; rw [pow_succ]; ring

theorem two_lamM_formula (M : Machine 2) (π : Fin 2 → ℚ) (m : ℕ) :
    M.lamM π (m + 1) = (1 / π 0 + 1 / π 1) * twoSig M π ^ 2 * (twoDelta M ^ 2) ^ m := by
  unfold Machine.lamM
  rw [Nat.succ_sub_one]
  have hfun : M.uVec π ᵥ* (M.Pmat ^ m) =
      fun j => ((twoDelta M) ^ m * twoSig M π) * twoV j := by
    rw [two_uVec_pow, uVec_eq_sig]
    funext j
    ring
  rw [hfun]
  rw [show Machine.wNormSq π (fun j => ((twoDelta M) ^ m * twoSig M π) * twoV j) =
      ((twoDelta M) ^ m * twoSig M π) ^ 2 * (1 / π 0 + 1 / π 1) from
    wNormSq_smul_twoV π ((twoDelta M) ^ m * twoSig M π)]
  have hsq : ((twoDelta M) ^ m * twoSig M π) ^ 2 = (twoDelta M ^ 2) ^ m * twoSig M π ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
  rw [hsq]
  ring


/-- `Fin 2` 的元素只有 `0` 与 `1`。 -/
theorem two_energy_identity (M : Machine 2) (π : Fin 2 → ℚ)
    (hstat : M.IsStationary π) (hpos : ∀ i, 0 < π i) :
    twoSig M π ^ 2 / (π 0 * π 1) + twoDelta M ^ 2 + twoEps M ^ 2 = 1 := by
  have h0 : π 0 ≠ 0 := by linarith [hpos 0]
  have h1 : π 1 ≠ 0 := by linarith [hpos 1]
  have hsum : π 0 + π 1 = 1 := by
    rw [← Fin.sum_univ_two]
    exact hstat.2.1
  have hs0 : ∑ i, π i * M.Pmat i 0 = π 0 := hstat.2.2 0
  have hs1 : ∑ i, π i * M.Pmat i 1 = π 1 := hstat.2.2 1
  rcases fin2_zero_or_one (M.step0 0) with ha | ha <;>
    rcases fin2_zero_or_one (M.step0 1) with hb | hb <;>
    rcases fin2_zero_or_one (M.step1 0) with hc | hc <;>
    rcases fin2_zero_or_one (M.step1 1) with hd | hd
  all_goals
    simp [Machine.Pmat, Machine.Tmat, Fin.sum_univ_two, ha, hb, hc, hd] at hs0 hs1
    have hmul : π 0 * π 1 ≠ 0 := mul_ne_zero h0 h1
    have hkey : twoSig M π ^ 2 = (1 - twoDelta M ^ 2 - twoEps M ^ 2) * (π 0 * π 1) := by
      simp [twoSig, twoDelta, twoEps, Machine.uVec_unfold, Machine.Pmat, Machine.Dmat,
        Machine.Tmat, Fin.sum_univ_two, ha, hb, hc, hd]
      try nlinarith [hsum, hs0, hs1, hpos 0, hpos 1]
    have hdiv : twoSig M π ^ 2 / (π 0 * π 1) = 1 - twoDelta M ^ 2 - twoEps M ^ 2 := by
      rw [div_eq_iff hmul]
      exact hkey
    rw [hdiv]
    ring

/-- `1/π₀+1/π₁ = 1/(π₀π₁)`（`π₀+π₁=1`）。 -/
theorem inv_add_inv (π : Fin 2 → ℚ) (h0 : π 0 ≠ 0) (h1 : π 1 ≠ 0)
    (hsum : π 0 + π 1 = 1) : 1 / π 0 + 1 / π 1 = 1 / (π 0 * π 1) := by
  field_simp
  linarith

/-- 两态 `M_1` 的几何级数公式。 -/
theorem two_M1_formula (M : Machine 2) (π : Fin 2 → ℚ) (hd : twoDelta M ^ 2 < 1) :
    memoryM1 M π = (1 / π 0 + 1 / π 1) * twoSig M π ^ 2 / (1 - twoDelta M ^ 2) := by
  let c : ℚ := (1 / π 0 + 1 / π 1) * twoSig M π ^ 2
  let r : ℚ := twoDelta M ^ 2
  have hterm : (fun m : ℕ => (M.lamM π (m + 1) : ℝ)) = fun m => (c : ℝ) * (r : ℝ) ^ m := by
    funext m
    rw [two_lamM_formula]
    push_cast [c, r]
    ring
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
  have hr1 : (r : ℝ) < 1 := by exact_mod_cast hd
  have hg : HasSum (fun m : ℕ => (r : ℝ) ^ m) (1 - (r : ℝ))⁻¹ :=
    hasSum_geometric_of_lt_one hr0 hr1
  have hmain := hg.mul_left (c : ℝ)
  rw [memoryM1, hterm, hmain.tsum_eq]
  have hval : (c : ℝ) * (1 - (r : ℝ))⁻¹ = ((c / (1 - r) : ℚ) : ℝ) := by
    push_cast
    ring
  rw [hval]
  push_cast [c, r]
  ring

/-- 两态一阶证书标量 `κ_s`（`C_s = κ_s vvᵀ`）。 -/
def twoKappa (M : Machine 2) (π : Fin 2 → ℚ) (s : ℕ) : ℚ :=
  if twoSig M π = 0 then 0
  else (twoSig M π ^ 2 / (1 - twoDelta M ^ 2)) *
       (twoEps M ^ 2 / (1 - twoDelta M ^ 2)) ^ (s - 1)

/-- 两态 `C_s`：`C_0 = πᵀπ`，`C_{s+1} = κ_{s+1} vvᵀ`。 -/
def twoCs (M : Machine 2) (π : Fin 2 → ℚ) : ℕ → Matrix (Fin 2) (Fin 2) ℚ
  | 0 => fun i j => π i * π j
  | s + 1 => twoKappa M π (s + 1) • twoVV

/-- 两态 `M_s = tr(Π⁻¹ C_s)`。 -/
def twoMem (M : Machine 2) (π : Fin 2 → ℚ) (s : ℕ) : ℚ := traceM2 π (twoCs M π s)

theorem twoMem_zero (M : Machine 2) (π : Fin 2 → ℚ) (hsum : π 0 + π 1 = 1) :
    twoMem M π 0 = 1 := by
  have hsq : ∀ x : ℚ, x * x / x = x := by
    intro x
    by_cases h : x = 0 <;> field_simp [h]
  unfold twoMem traceM2 twoCs
  rw [Fin.sum_univ_two]
  simp only [hsq]
  linarith

theorem twoMem_succ (M : Machine 2) (π : Fin 2 → ℚ) (s : ℕ) :
    twoMem M π (s + 1) = twoKappa M π (s + 1) * (1 / π 0 + 1 / π 1) := by
  unfold twoMem traceM2 twoCs
  rw [Fin.sum_univ_two]
  simp [Matrix.smul_apply, twoVV, twoV]
  ring


/-- `σ ≠ 0` 时 `d² < 1`（由能量恒等式）。 -/
theorem twoDelta_sq_lt_one (M : Machine 2) (π : Fin 2 → ℚ)
    (hstat : M.IsStationary π) (hpos : ∀ i, 0 < π i) (hσ : twoSig M π ≠ 0) :
    twoDelta M ^ 2 < 1 := by
  have hid := two_energy_identity M π hstat hpos
  have hp : 0 < π 0 * π 1 := mul_pos (hpos 0) (hpos 1)
  have hσ2 : 0 < twoSig M π ^ 2 := by
    have h := sq_pos_iff.mpr hσ
    exact h
  have hfrac : 0 < twoSig M π ^ 2 / (π 0 * π 1) := div_pos hσ2 hp
  have he2 : 0 ≤ twoEps M ^ 2 := sq_nonneg _
  nlinarith

/-- 两态 `M_1` 的 `C_1` 迹读出：`M_1 = σ²/(π₀π₁(1−d²))`（含 `σ=0` 分支）。 -/
theorem twoMem_one_eq (M : Machine 2) (π : Fin 2 → ℚ) (hsum : π 0 + π 1 = 1)
    (h0 : π 0 ≠ 0) (h1 : π 1 ≠ 0) :
    twoMem M π 1 = twoSig M π ^ 2 / (π 0 * π 1 * (1 - twoDelta M ^ 2)) := by
  change twoMem M π (0 + 1) = twoSig M π ^ 2 / (π 0 * π 1 * (1 - twoDelta M ^ 2))
  rw [twoMem_succ]
  by_cases hσ : twoSig M π = 0
  · simp [twoKappa, hσ]
  · have hinv := inv_add_inv π h0 h1 hsum
    have hk : twoKappa M π (0 + 1) = twoSig M π ^ 2 / (1 - twoDelta M ^ 2) := by
      simp [twoKappa, hσ]
    rw [hk, hinv]
    by_cases hd : 1 - twoDelta M ^ 2 = 0
    · simp [hd]
    · field_simp
      try ring

/-- 两态 `C_s` 的等比结构：`M_{s+1} = M_1 · (e²/(1−d²))^s`。 -/
theorem twoMem_geom (M : Machine 2) (π : Fin 2 → ℚ) (hsum : π 0 + π 1 = 1)
    (h0 : π 0 ≠ 0) (h1 : π 1 ≠ 0) (s : ℕ) :
    twoMem M π (s + 1) = twoMem M π 1 * (twoEps M ^ 2 / (1 - twoDelta M ^ 2)) ^ s := by
  by_cases hσ : twoSig M π = 0
  · have ht : twoMem M π (s + 1) = 0 := by
      rw [twoMem_succ]
      simp [twoKappa, hσ]
    have h1' : twoMem M π 1 = 0 := by
      change twoMem M π (0 + 1) = 0
      rw [twoMem_succ]
      simp [twoKappa, hσ]
    rw [ht, h1']
    ring
  · have hinv := inv_add_inv π h0 h1 hsum
    have hk : twoKappa M π (s + 1) =
        twoSig M π ^ 2 / (1 - twoDelta M ^ 2) *
          (twoEps M ^ 2 / (1 - twoDelta M ^ 2)) ^ s := by
      simp [twoKappa, hσ]
    rw [twoMem_succ, hk, twoMem_one_eq M π hsum h0 h1, hinv]
    by_cases hd : 1 - twoDelta M ^ 2 = 0
    · simp [hd]
    · field_simp
      try ring

/-- 两态 `M_1` 的冻结接口值与 `C_1` 迹读出相等。 -/
theorem memoryM1_eq_twoMem_one (M : Machine 2) (π : Fin 2 → ℚ)
    (hstat : M.IsStationary π) (hpos : ∀ i, 0 < π i) :
    memoryM1 M π = twoMem M π 1 := by
  have hsum : π 0 + π 1 = 1 := by
    rw [← Fin.sum_univ_two]
    exact hstat.2.1
  have h0 : π 0 ≠ 0 := by linarith [hpos 0]
  have h1 : π 1 ≠ 0 := by linarith [hpos 1]
  by_cases hσ : twoSig M π = 0
  · have hu : M.uVec π = 0 := by
      rw [uVec_eq_sig]
      funext j
      simp [hσ]
    rw [two_state_M1_zero_of_uVec_zero M π hu, twoMem_one_eq M π hsum h0 h1, hσ]
    simp
  · have hdlt := twoDelta_sq_lt_one M π hstat hpos hσ
    have hd : 1 - twoDelta M ^ 2 ≠ 0 := by linarith
    rw [two_M1_formula M π hdlt, twoMem_one_eq M π hsum h0 h1]
    have hQ : (1 / π 0 + 1 / π 1) * twoSig M π ^ 2 / (1 - twoDelta M ^ 2) =
        twoSig M π ^ 2 / (π 0 * π 1 * (1 - twoDelta M ^ 2)) := by
      rw [inv_add_inv π h0 h1 hsum]
      field_simp
      try ring
    exact_mod_cast hQ

/-- **§S5 两态谱的等比律（对所有 `s ≥ 1`）**：
`M_s = M_1(1−M_1)^{s−1}`，`M_1 = memoryM1 M π` 为冻结接口的一阶总量。

证明：两态一维化给出 `M_{s+1} = M_1 (e²/(1−d²))^s`；能量恒等式给出
`1 − M_1 = e²/(1−d²)`。 -/
theorem two_state_Ms (M : Machine 2) (π : Fin 2 → ℚ)
    (hstat : M.IsStationary π) (hpos : ∀ i, 0 < π i) :
    ∀ s : ℕ, 1 ≤ s → twoMem M π s = memoryM1 M π * (1 - memoryM1 M π) ^ (s - 1) := by
  intro s hs
  have hsum : π 0 + π 1 = 1 := by
    rw [← Fin.sum_univ_two]
    exact hstat.2.1
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have hmem := memoryM1_eq_twoMem_one M π hstat hpos
  by_cases hσ : twoSig M π = 0
  · have ht : twoMem M π (t + 1) = 0 := by
      rw [twoMem_succ]
      simp [twoKappa, hσ]
    have hu : M.uVec π = 0 := by
      rw [uVec_eq_sig]
      funext j
      simp [hσ]
    have hm0 : memoryM1 M π = 0 := two_state_M1_zero_of_uVec_zero M π hu
    rw [ht, hm0]
    simp
  · have hdlt := twoDelta_sq_lt_one M π hstat hpos hσ
    have h0 : π 0 ≠ 0 := by linarith [hpos 0]
    have h1 : π 1 ≠ 0 := by linarith [hpos 1]
    have hd : 1 - twoDelta M ^ 2 ≠ 0 := by linarith
    have hq : 1 - twoMem M π 1 = twoEps M ^ 2 / (1 - twoDelta M ^ 2) := by
      have hmul : π 0 * π 1 ≠ 0 := mul_ne_zero h0 h1
      have hid := two_energy_identity M π hstat hpos
      have hkey : twoSig M π ^ 2 = (1 - twoDelta M ^ 2 - twoEps M ^ 2) * (π 0 * π 1) := by
        have h1' : twoSig M π ^ 2 / (π 0 * π 1) =
            1 - twoDelta M ^ 2 - twoEps M ^ 2 := by linarith
        rw [div_eq_iff hmul] at h1'
        linarith
      rw [twoMem_one_eq M π hsum h0 h1]
      field_simp
      nlinarith [hkey]
    rw [twoMem_geom M π hsum h0 h1 t, hmem]
    push_cast
    have hqR : ((↑(twoEps M) : ℝ) ^ 2 / (1 - (↑(twoDelta M) : ℝ) ^ 2)) =
        (1 : ℝ) - (twoMem M π 1 : ℝ) := by
      have h := congrArg (fun q : ℚ => (q : ℝ)) hq
      push_cast at h
      linarith
    rw [hqR]


/-- **§S5 两态 `M_2 = M_1(1−M_1)`**（对所有两态机与正平稳分布；由 `two_state_Ms` 取 `s=2`）。 -/
theorem two_state_M2_eq (M : Machine 2) (π : Fin 2 → ℚ)
    (hstat : M.IsStationary π) (hpos : ∀ i, 0 < π i) :
    twoMem M π 2 = memoryM1 M π * (1 - memoryM1 M π) := by
  have h := two_state_Ms M π hstat hpos 2 (by norm_num)
  simpa using h


/-- `d − e = T₀(0,0) − T₀(1,0)`（两字母确定性结构）。 -/
theorem twoDelta_sub_eps (M : Machine 2) :
    twoDelta M - twoEps M =
      (if M.step0 0 = 0 then 1 else 0) - (if M.step0 1 = 0 then 1 else 0) := by
  unfold twoDelta twoEps Machine.Pmat Machine.Dmat Machine.Tmat
  simp
  ring

/-- `d + e = T₁(0,0) − T₁(1,0)`。 -/
theorem twoDelta_add_eps (M : Machine 2) :
    twoDelta M + twoEps M =
      (if M.step1 0 = 0 then 1 else 0) - (if M.step1 1 = 0 then 1 else 0) := by
  unfold twoDelta twoEps Machine.Pmat Machine.Dmat Machine.Tmat
  simp
  ring

/-- 两个比特之差只取 `−1, 0, 1`。 -/
theorem bit_diff_mem (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then 1 else 0) - (if q then 1 else 0) : ℚ) = -1 ∨
      ((if p then 1 else 0) - (if q then 1 else 0) : ℚ) = 0 ∨
      ((if p then 1 else 0) - (if q then 1 else 0) : ℚ) = 1 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]


/-- 纯数值：`A,C ∈ {−1,0,1}` 时 `(C−A)²/4 / (1−(A+C)²/4) ∈ {0, 1/3, 1}`。 -/
theorem ratio_of_bits (A C : ℚ)
    (hA : A = -1 ∨ A = 0 ∨ A = 1) (hC : C = -1 ∨ C = 0 ∨ C = 1) :
    (C - A) ^ 2 / 4 / (1 - (A + C) ^ 2 / 4) = 0 ∨
      (C - A) ^ 2 / 4 / (1 - (A + C) ^ 2 / 4) = 1 / 3 ∨
      (C - A) ^ 2 / 4 / (1 - (A + C) ^ 2 / 4) = 1 := by
  rcases hA with rfl | rfl | rfl <;> rcases hC with rfl | rfl | rfl <;> norm_num

/-- **§S5 两态 `M_2 ≤ 2/9`**：全部 2 态机（16 张表）结构分析，对任意正平稳分布
`M_2 ≤ 2/9`（精确有理数）。

证明：`M_2 = M_1(1−M_1)`；`M_1 = 1 − e²/(1−d²)`；`A=d−e`、`C=d+e` 是两个比特之差，
故 `A,C ∈ {−1,0,1}`，九种组合给 `e²/(1−d²) ∈ {0,1/3,1}`，
于是 `M_1 ∈ {0,2/3,1}`、`M_2 ∈ {0,2/9}`（`M_1=1/2` 不可达，故 `1/4` 达不到）。 -/
theorem two_state_M2_le (M : Machine 2) (π : Fin 2 → ℚ)
    (hstat : M.IsStationary π) (hpos : ∀ i, 0 < π i) :
    twoMem M π 2 ≤ 2 / 9 := by
  have hsum : π 0 + π 1 = 1 := by
    rw [← Fin.sum_univ_two]
    exact hstat.2.1
  have h0 : π 0 ≠ 0 := by linarith [hpos 0]
  have h1 : π 1 ≠ 0 := by linarith [hpos 1]
  have hmul : π 0 * π 1 ≠ 0 := mul_ne_zero h0 h1
  by_cases hσ : twoSig M π = 0
  · have hk : twoKappa M π (1 + 1) = 0 := by
      simp [twoKappa, hσ]
    rw [show (2 : ℕ) = 1 + 1 from rfl, twoMem_succ, hk]
    norm_num
  · have hid := two_energy_identity M π hstat hpos
    have hkey : twoSig M π ^ 2 = (1 - twoDelta M ^ 2 - twoEps M ^ 2) * (π 0 * π 1) := by
      have h1' : twoSig M π ^ 2 / (π 0 * π 1) = 1 - twoDelta M ^ 2 - twoEps M ^ 2 := by
        linarith
      rw [div_eq_iff hmul] at h1'
      linarith
    have hA : twoDelta M - twoEps M = -1 ∨ twoDelta M - twoEps M = 0 ∨
        twoDelta M - twoEps M = 1 := by
      have h := bit_diff_mem (M.step0 0 = 0) (M.step0 1 = 0)
      rw [← twoDelta_sub_eps M] at h
      exact h
    have hC : twoDelta M + twoEps M = -1 ∨ twoDelta M + twoEps M = 0 ∨
        twoDelta M + twoEps M = 1 := by
      have h := bit_diff_mem (M.step1 0 = 0) (M.step1 1 = 0)
      rw [← twoDelta_add_eps M] at h
      exact h
    have hratioQ : twoEps M ^ 2 / (1 - twoDelta M ^ 2) =
        ((twoDelta M + twoEps M) - (twoDelta M - twoEps M)) ^ 2 / 4 /
          (1 - ((twoDelta M - twoEps M) + (twoDelta M + twoEps M)) ^ 2 / 4) := by
      ring_nf
    have hr : twoEps M ^ 2 / (1 - twoDelta M ^ 2) = 0 ∨
        twoEps M ^ 2 / (1 - twoDelta M ^ 2) = 1 / 3 ∨
        twoEps M ^ 2 / (1 - twoDelta M ^ 2) = 1 := by
      have hbits := ratio_of_bits (twoDelta M - twoEps M) (twoDelta M + twoEps M) hA hC
      rw [← hratioQ] at hbits
      exact hbits
    have hdne : 1 - twoDelta M ^ 2 ≠ 0 := by
      intro hz
      linarith [twoDelta_sq_lt_one M π hstat hpos hσ]
    have hM1q : twoMem M π 1 = 1 - twoEps M ^ 2 / (1 - twoDelta M ^ 2) := by
      rw [twoMem_one_eq M π hsum h0 h1]
      field_simp
      nlinarith [hkey]
    rw [show (2 : ℕ) = 1 + 1 from rfl, twoMem_geom M π hsum h0 h1 1, hM1q]
    rcases hr with hr | hr | hr <;> rw [hr] <;> norm_num

end MathlibEnv.V6R21.Frontier
