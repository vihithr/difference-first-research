/-
# MathlibEnv.V6R22.Readout

R22 读出支线：同一台 202 位分块机，只换 11 位标签编码，并把读头限制为
次数不超过 `d` 的实多线性多项式（相位选择器不计次数）。

本文件独立于 `plan_v6/R22/r22_readout_seed.py`，只使用 `ℚ` 上的 Walsh–Fourier 代数。

主要内容：
* `Label := Fin 11 → Bool`，`Word15 := Fin 15 → Bool`；
* 15 位 Hamming 码的 syndrome 映射 `syn`（坐标 1..15 视作四位非零向量）；
* 系统码 `sysMask` / `sysWord`：11 个数据坐标 3,5,6,7,9,10,11,12,13,14,15，
  4 个校验坐标 1,2,4,8；坐标为 11 位标签的 Walsh 特征（数据坐标 1 次，校验坐标 7 次）；
* 三元生成码 `triMask` / `triWord`：列序 `(1,2,4,8,3,6,12,11,5,10,7,14,15,13,9)`，
  生成元 `i=0..10` 支撑 `{i,i+1,i+4}`（列序下标，0-based，按字面 0..14，不模 11）；
  坐标次数 `[1,2,3,2,3,3,3,2,1,3,3,3,1,2,1]`；
* 两码字集相同，且都等于 `{w | syn w = 0}`（2048 个码字）；
* 读出得分 `Jd_block φ d`；系统码的 `J_1=…=J_6=9611/64`、`J_7=12943/64`；
  三元码的 `J_1=945/16`、`J_2=889/8`、`J_3=12943/64`；
* 任意逐块双射下界（Fourier 影响度论证）：
  `E_high ≥ 1/3` 且 `J_2 ≤ 9499/48 < 202`；
* 187 位联合双射总影响度法的精确算术（纸面推导的常数机检）：
  `E_high ≥ 51/185`、`J_2 ≤ 597989/2960`、差额 `15/49 − 51/185 = 276/9065`；
  联合版量词与公开加试分析见 `plan_v6/runs/R22/readout/REPORT.md`。

本文件不使用占位证明，也不使用任何非安全特性；所有有限计算均由 `decide`
在核内完成。
-/
import Mathlib

set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R22

namespace Readout

/-! ## 1. 布尔立方体上的 Walsh–Fourier 代数（`ℚ` 值） -/

/-- 11 位标签。 -/
abbrev Label := Fin 11 → Bool

/-- 15 位字（坐标 `c : Fin 15` 对应 1-based 坐标 `c.val + 1`）。 -/
abbrev Word15 := Fin 15 → Bool

/-- 位 `b` 的符号：`false ↦ +1`，`true ↦ -1`。 -/
def eps (b : Bool) : ℚ := if b then -1 else 1

@[simp] lemma eps_false : eps false = 1 := rfl
@[simp] lemma eps_true : eps true = -1 := rfl

lemma eps_mul_self (b : Bool) : eps b * eps b = 1 := by
  cases b <;> norm_num [eps]

lemma eps_mul_eps (a b : Bool) : eps a * eps b = if a = b then (1 : ℚ) else -1 := by
  cases a <;> cases b <;> norm_num [eps]

lemma eps_not (b : Bool) : eps (!b) = -eps b := by
  cases b <;> norm_num [eps]

/-- Walsh 特征 `χ_S(x) = ∏_{i∈S} (-1)^{x_i}`。 -/
def chi (S : Finset (Fin 11)) (x : Label) : ℚ :=
  ∏ i : Fin 11, if i ∈ S then eps (x i) else 1

lemma chi_eq_prod (S : Finset (Fin 11)) (x : Label) :
    chi S x = ∏ i ∈ S, eps (x i) := by
  rw [chi, Finset.prod_ite_mem]
  simp

lemma chi_empty (x : Label) : chi ∅ x = 1 := by
  simp [chi_eq_prod]

lemma chi_singleton (i : Fin 11) (x : Label) : chi {i} x = eps (x i) := by
  rw [chi_eq_prod, Finset.prod_singleton]

/-- 内积 `⟨f, g⟩ = ∑_x f(x) g(x)`。 -/
def innerP (f g : Label → ℚ) : ℚ := ∑ x, f x * g x

/-- Walsh 系数 `f̂(S) = 2^{-11} ⟨f, χ_S⟩`。 -/
def fhat (f : Label → ℚ) (S : Finset (Fin 11)) : ℚ :=
  ((2 : ℚ) ^ 11)⁻¹ * innerP f (chi S)

/-- 立方体上求和按坐标分解。 -/
lemma sum_pi_factor (g : Fin 11 → Bool → ℚ) :
    (∑ x : Label, ∏ i : Fin 11, g i (x i)) = ∏ i : Fin 11, ∑ b : Bool, g i b := by
  rw [← Finset.sum_prod_piFinset (s := (Finset.univ : Finset Bool)) (g := g)]
  rw [Fintype.piFinset_univ]

lemma chi_mul_chi (S T : Finset (Fin 11)) (x : Label) :
    chi S x * chi T x =
      ∏ i : Fin 11, (if i ∈ S then eps (x i) else 1) * (if i ∈ T then eps (x i) else 1) := by
  rw [chi, chi, ← Finset.prod_mul_distrib]

lemma fibre (S T : Finset (Fin 11)) (i : Fin 11) :
    (∑ b : Bool, (if i ∈ S then eps b else 1) * (if i ∈ T then eps b else 1)) =
      if i ∈ S ↔ i ∈ T then (2 : ℚ) else 0 := by
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T
  · simp [hS, hT, eps]
    norm_num
  · simp [hS, hT]
  · simp [hS, hT]
  · simp [hS, hT]

lemma prod_two_zero_of (P : Fin 11 → Prop) [DecidablePred P] (H : ∀ i : Fin 11, P i) :
    ∏ i : Fin 11, (if P i then (2 : ℚ) else 0) = (2 : ℚ) ^ 11 := by
  have h1 : ∀ i : Fin 11, (if P i then (2 : ℚ) else 0) = 2 := fun i => by simp [H i]
  calc ∏ i : Fin 11, (if P i then (2 : ℚ) else 0) = ∏ _i : Fin 11, (2 : ℚ) :=
        Finset.prod_congr rfl fun i _ => h1 i
    _ = (2 : ℚ) ^ 11 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma prod_two_zero_of_not (P : Fin 11 → Prop) [DecidablePred P]
    (H : ∃ i : Fin 11, ¬ P i) :
    ∏ i : Fin 11, (if P i then (2 : ℚ) else 0) = 0 := by
  obtain ⟨i, hi⟩ := H
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- 特征正交性：`⟨χ_S, χ_T⟩ = 2^11 δ_{S,T}`。 -/
lemma chi_orthogonal (S T : Finset (Fin 11)) :
    innerP (chi S) (chi T) = if S = T then (2 : ℚ) ^ 11 else 0 := by
  rw [innerP]
  simp_rw [chi_mul_chi]
  rw [sum_pi_factor (fun i b => (if i ∈ S then eps b else 1) * (if i ∈ T then eps b else 1))]
  simp_rw [fibre]
  by_cases h : S = T
  · subst h
    have h2 : (if S = S then (2 : ℚ) ^ 11 else 0) = 2 ^ 11 := by simp
    rw [h2]
    exact prod_two_zero_of (fun i : Fin 11 => i ∈ S ↔ i ∈ S) (fun _ => Iff.rfl)
  · have hz : (if S = T then (2 : ℚ) ^ 11 else 0) = 0 := by simp [h]
    rw [hz]
    refine prod_two_zero_of_not (fun i : Fin 11 => i ∈ S ↔ i ∈ T) ?_
    exact not_forall.mp fun hall => h (Finset.ext_iff.mpr hall)

lemma sum_chi_mul_chi (x y : Label) :
    (∑ S : Finset (Fin 11), chi S x * chi S y) =
      if x = y then (2 : ℚ) ^ 11 else 0 := by
  have h1 : ∀ S : Finset (Fin 11), chi S x * chi S y = ∏ i ∈ S, eps (x i) * eps (y i) := by
    intro S
    rw [chi_eq_prod, chi_eq_prod, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add (s := (Finset.univ : Finset (Fin 11)))
    (f := fun i => eps (x i) * eps (y i))]
  have h2 : ∀ i : Fin 11, (1 + eps (x i) * eps (y i)) =
      if x i = y i then (2 : ℚ) else 0 := by
    intro i
    rw [eps_mul_eps]
    split_ifs with h
    · norm_num
    · norm_num
  simp_rw [h2]
  by_cases h : x = y
  · subst h
    have h2 : (if x = x then (2 : ℚ) ^ 11 else 0) = 2 ^ 11 := by simp
    rw [h2]
    exact prod_two_zero_of (fun i : Fin 11 => x i = x i) (fun _ => rfl)
  · have hz : (if x = y then (2 : ℚ) ^ 11 else 0) = 0 := by simp [h]
    rw [hz]
    refine prod_two_zero_of_not (fun i : Fin 11 => x i = y i) ?_
    exact not_forall.mp fun hall => h (funext hall)

lemma sum_chi_mul_chi_orth (S T : Finset (Fin 11)) :
    (∑ x : Label, chi S x * chi T x) = if S = T then (2 : ℚ) ^ 11 else 0 := by
  have h : innerP (chi S) (chi T) = ∑ x : Label, chi S x * chi T x := rfl
  rw [← h]
  exact chi_orthogonal S T

lemma fourier_expansion (f : Label → ℚ) (x : Label) :
    f x = ∑ S : Finset (Fin 11), fhat f S * chi S x := by
  rw [eq_comm]
  have step : (∑ S : Finset (Fin 11), innerP f (chi S) * chi S x)
      = ∑ y : Label, f y * ∑ S : Finset (Fin 11), chi S y * chi S x := by
    simp only [innerP]
    rw [show (∑ S : Finset (Fin 11), (∑ y : Label, f y * chi S y) * chi S x)
          = ∑ S : Finset (Fin 11), ∑ y : Label, (f y * chi S y) * chi S x from by
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_mul]]
    rw [Finset.sum_comm]
    rw [show (∑ y : Label, ∑ S : Finset (Fin 11), (f y * chi S y) * chi S x)
          = ∑ y : Label, f y * ∑ S : Finset (Fin 11), chi S y * chi S x from by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by ring]
  have hsum : (∑ y : Label, f y * (if y = x then (2 : ℚ) ^ 11 else 0))
      = f x * (2 : ℚ) ^ 11 := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb
      have hz : (if b = x then (2 : ℚ) ^ 11 else 0) = 0 := by simp [hb]
      rw [hz, mul_zero]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  have h1 : ∀ S : Finset (Fin 11), fhat f S * chi S x
      = ((2 : ℚ) ^ 11)⁻¹ * (innerP f (chi S) * chi S x) := by
    intro S
    rw [fhat]
    ring
  simp_rw [h1]
  rw [← Finset.mul_sum, step]
  simp_rw [sum_chi_mul_chi]
  rw [hsum]
  have hN : ((2 : ℚ) ^ 11) ≠ 0 := pow_ne_zero 11 (by norm_num)
  field_simp

lemma sum_chi_mul_eq (g : Label → ℚ) (S : Finset (Fin 11)) :
    (∑ x : Label, chi S x * g x) = (2 : ℚ) ^ 11 * fhat g S := by
  have hN : ((2 : ℚ) ^ 11) ≠ 0 := pow_ne_zero 11 (by norm_num)
  rw [fhat, innerP]
  rw [show (∑ x : Label, chi S x * g x) = ∑ x : Label, g x * chi S x from
    Finset.sum_congr rfl fun x _ => by ring]
  field_simp

lemma parseval (f g : Label → ℚ) :
    innerP f g = (2 : ℚ) ^ 11 * ∑ S : Finset (Fin 11), fhat f S * fhat g S := by
  have h1 : innerP f g
      = ∑ S : Finset (Fin 11), fhat f S * (∑ x : Label, chi S x * g x) := by
    simp only [innerP]
    rw [show (∑ x : Label, f x * g x)
          = ∑ x : Label, (∑ S : Finset (Fin 11), fhat f S * chi S x) * g x from by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [fourier_expansion f x]]
    rw [show (∑ x : Label, (∑ S : Finset (Fin 11), fhat f S * chi S x) * g x)
          = ∑ x : Label, ∑ S : Finset (Fin 11), (fhat f S * chi S x) * g x from by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1]
  simp_rw [sum_chi_mul_eq g]
  rw [show (∑ S : Finset (Fin 11), fhat f S * ((2 : ℚ) ^ 11 * fhat g S))
        = (2 : ℚ) ^ 11 * ∑ S : Finset (Fin 11), fhat f S * fhat g S from by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring]

lemma parseval_self (f : Label → ℚ) :
    (∑ S : Finset (Fin 11), fhat f S ^ 2) =
      ((2 : ℚ) ^ 11)⁻¹ * ∑ x : Label, f x ^ 2 := by
  have h := parseval f f
  have h2 : innerP f f = ∑ x : Label, f x ^ 2 := by
    unfold innerP
    exact Finset.sum_congr rfl fun x _ => by ring
  have h3 : (∑ S : Finset (Fin 11), fhat f S * fhat f S)
      = ∑ S : Finset (Fin 11), fhat f S ^ 2 := by
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [h2, h3] at h
  have hN : ((2 : ℚ) ^ 11) ≠ 0 := pow_ne_zero 11 (by norm_num)
  rw [h]
  field_simp

lemma fhat_chi (S T : Finset (Fin 11)) :
    fhat (chi S) T = if S = T then 1 else 0 := by
  unfold fhat
  rw [chi_orthogonal]
  have hN : ((2 : ℚ) ^ 11) ≠ 0 := pow_ne_zero 11 (by norm_num)
  by_cases h : S = T
  · subst h; simp [hN]
  · simp [h]

/-- 翻转输入位 `i`。 -/
def toggle (i : Fin 11) (x : Label) : Label := Function.update x i (!x i)

lemma toggle_apply_same (i : Fin 11) (x : Label) : toggle i x i = !x i := by
  simp [toggle]

lemma toggle_apply_ne (i : Fin 11) (x : Label) {j : Fin 11} (h : j ≠ i) :
    toggle i x j = x j := by
  simp [toggle, h]

lemma toggle_toggle (i : Fin 11) (x : Label) : toggle i (toggle i x) = x := by
  funext j
  by_cases h : j = i
  · subst h
    simp [toggle, Function.update]
  · simp [toggle, Function.update, h]

lemma chi_toggle (S : Finset (Fin 11)) (i : Fin 11) (x : Label) :
    chi S (toggle i x) = if i ∈ S then -chi S x else chi S x := by
  have hsplit : ∀ y : Label,
      (∏ j : Fin 11, if j ∈ S then eps (y j) else 1)
        = (if i ∈ S then eps (y i) else 1) *
          ∏ j ∈ (Finset.univ.erase i), (if j ∈ S then eps (y j) else 1) := by
    intro y
    exact (Finset.mul_prod_erase Finset.univ
      (fun j => if j ∈ S then eps (y j) else 1) (a := i) (Finset.mem_univ i)).symm
  rw [chi, chi, hsplit (toggle i x), hsplit x]
  have herase :
      (∏ j ∈ (Finset.univ.erase i), (if j ∈ S then eps ((toggle i x) j) else 1))
        = ∏ j ∈ (Finset.univ.erase i), (if j ∈ S then eps (x j) else 1) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [toggle_apply_ne i x (Finset.ne_of_mem_erase hj)]
  rw [herase]
  by_cases hi : i ∈ S
  · simp only [hi, if_true, toggle_apply_same, eps_not]
    ring
  · simp only [hi, if_false, one_mul]

/-- 影响度（`f` 在输入位 `i` 上的 Fourier 影响度）：
`Inf_i(f) = 1/4 · E_x[(f(x) - f(x^i))^2]`。对 `±1` 函数等于翻转概率。 -/
def infAt (f : Label → ℚ) (i : Fin 11) : ℚ :=
  (1 / 4) * ((2 : ℚ) ^ 11)⁻¹ * ∑ x : Label, (f x - f (toggle i x)) ^ 2

lemma infAt_eq_sum_fhat (f : Label → ℚ) (i : Fin 11) :
    infAt f i = ∑ S : Finset (Fin 11), if i ∈ S then fhat f S ^ 2 else 0 := by
  -- 先写出 f(x) - f(x^i) = 2 * sum_{S ∋ i} fhat(S) chi_S(x)
  have hdiff : ∀ x : Label,
      f x - f (toggle i x) =
        2 * ∑ S : Finset (Fin 11), (if i ∈ S then fhat f S else 0) * chi S x := by
    intro x
    conv_lhs => rw [fourier_expansion f x, fourier_expansion f (toggle i x)]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hi : i ∈ S
    · rw [if_pos hi, chi_toggle, if_pos hi]
      ring
    · rw [if_neg hi, chi_toggle, if_neg hi]
      ring
  -- 平方并求和
  let g : Finset (Fin 11) → ℚ := fun S => if i ∈ S then fhat f S else 0
  have hsq : (∑ x : Label, (f x - f (toggle i x)) ^ 2)
      = 4 * ((2 : ℚ) ^ 11) * ∑ S : Finset (Fin 11), g S ^ 2 := by
    simp_rw [hdiff]
    calc (∑ x : Label, (2 * ∑ S : Finset (Fin 11), g S * chi S x) ^ 2)
        = ∑ x : Label, ∑ S : Finset (Fin 11), ∑ T : Finset (Fin 11),
            4 * (g S * g T) * (chi S x * chi T x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have h2 : (2 * ∑ S : Finset (Fin 11), g S * chi S x) ^ 2
              = 4 * ((∑ S : Finset (Fin 11), g S * chi S x) *
                  (∑ T : Finset (Fin 11), g T * chi T x)) := by ring
          rw [h2, Finset.sum_mul_sum]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
          ring
      _ = ∑ S : Finset (Fin 11), ∑ T : Finset (Fin 11), ∑ x : Label,
            4 * (g S * g T) * (chi S x * chi T x) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ S : Finset (Fin 11), ∑ T : Finset (Fin 11),
            4 * (g S * g T) * (∑ x : Label, chi S x * chi T x) := by
          refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
          rw [← Finset.mul_sum]
      _ = ∑ S : Finset (Fin 11), ∑ T : Finset (Fin 11),
            4 * (g S * g T) * (if S = T then (2 : ℚ) ^ 11 else 0) := by
          simp_rw [sum_chi_mul_chi_orth]
      _ = 4 * ((2 : ℚ) ^ 11) * ∑ S : Finset (Fin 11), g S ^ 2 := by
          have hinner : ∀ S : Finset (Fin 11),
              (∑ T : Finset (Fin 11), 4 * (g S * g T) * (if S = T then (2 : ℚ) ^ 11 else 0))
                = 4 * ((2 : ℚ) ^ 11) * g S ^ 2 := by
            intro S
            rw [Finset.sum_eq_single S]
            · simp
              ring
            · intro T _ hTS
              have hne : S ≠ T := fun h => hTS h.symm
              have hz : (if S = T then (2 : ℚ) ^ 11 else 0) = 0 := by simp [hne]
              rw [hz]
              ring
            · intro hS
              exact absurd (Finset.mem_univ S) hS
          simp_rw [hinner]
          rw [Finset.mul_sum]
  have hg : (∑ S : Finset (Fin 11), g S ^ 2)
      = ∑ S : Finset (Fin 11), if i ∈ S then fhat f S ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hi : i ∈ S <;> simp [g, hi]
  rw [infAt, hsq, hg]
  have hN : ((2 : ℚ) ^ 11) ≠ 0 := pow_ne_zero 11 (by norm_num)
  field_simp

/-! ## 2. 15 位 Hamming 码：syndrome、系统码与三元生成码 -/

/-- 坐标 `c` 的 4 位列向量：坐标编号 `c.val + 1` 的二进制展开。 -/
def colVec (c : Fin 15) (b : Fin 4) : ZMod 2 := ((c.val + 1) / 2 ^ b.val % 2 : ℕ)

/-- 15 位字的 syndrome：所有为 1 的坐标编号的异或（4 位向量）。 -/
def syn (w : Word15) : Fin 4 → ZMod 2 := fun b =>
  ∑ c : Fin 15, if w c then colVec c b else 0

/-- 全零 15 位字。 -/
def zeroWord : Word15 := fun _ => false

/-- 0/1 位提升为 `ZMod 2`。 -/
def ind (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] lemma ind_false : ind false = 0 := rfl
@[simp] lemma ind_true : ind true = 1 := rfl

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h := ZMod.val_lt a
  have h2 : a.val = 0 ∨ a.val = 1 := by omega
  rcases h2 with h0 | h1
  · left; exact (ZMod.val_eq_zero a).mp h0
  · right; exact (ZMod.val_eq_one (by norm_num) a).mp h1

lemma zmod2_ind_eq (a b : Bool) : (ind a = ind b) ↔ a = b := by
  cases a <;> cases b <;> decide

lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

lemma zmod2_if (a : ZMod 2) : ind (decide (a = 1)) = a := by
  rcases zmod2_cases a with h | h <;> simp [ind, h]

lemma zmod2_ind_add (a b : Bool) : ind (a != b) = ind a + ind b := by
  cases a <;> cases b <;> decide

lemma eps_decide_zero : eps (decide ((0 : ZMod 2) = 1)) = 1 := by decide
lemma eps_decide_one : eps (decide ((1 : ZMod 2) = 1)) = -1 := by decide

lemma sum_eq_sum_ite_mem {α : Type*} [Fintype α] [DecidableEq α] {M : Type*} [AddCommMonoid M]
    (S : Finset α) (f : α → M) :
    (∑ i ∈ S, f i) = ∑ i : α, if i ∈ S then f i else 0 := by
  conv_lhs => rw [show S = Finset.univ.filter (fun i => i ∈ S) by ext i; simp]
  rw [Finset.sum_filter]

/-- 标签在坐标集合 `S` 上的奇偶（`ZMod 2` 值）。 -/
def parityZ (S : Finset (Fin 11)) (z : Label) : ZMod 2 :=
  ∑ i ∈ S, ind (z i)

lemma parityZ_singleton (i : Fin 11) (z : Label) : parityZ {i} z = ind (z i) := by
  simp [parityZ]

/-- 用 15 个掩码定义的码字：坐标 `c` 取标签在 `M c` 上的奇偶。 -/
def wordOf (M : Fin 15 → Finset (Fin 11)) (z : Label) : Word15 :=
  fun c => decide (parityZ (M c) z = 1)

lemma ind_wordOf (M : Fin 15 → Finset (Fin 11)) (z : Label) (c : Fin 15) :
    ind (wordOf M z c) = parityZ (M c) z := zmod2_if _

lemma eps_decide_parityZ (S : Finset (Fin 11)) (z : Label) :
    eps (decide (parityZ S z = 1)) = ∏ i ∈ S, eps (z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [parityZ]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hsum : parityZ (insert a s) z = ind (z a) + parityZ s z := by
      simp [parityZ, Finset.sum_insert ha, add_comm]
    rw [hsum]
    rcases zmod2_cases (parityZ s z) with hs | hs
    · rw [hs] at ih ⊢
      rw [eps_decide_zero] at ih
      cases z a
      · simpa [ind, eps] using ih
      · rw [show ind true = 1 from rfl, add_zero, eps_decide_one, ← ih]
        simp [eps]
    · rw [hs] at ih ⊢
      rw [eps_decide_one] at ih
      cases z a
      · simpa [ind, eps] using ih
      · rw [show ind true = 1 from rfl, zmod2_one_add_one, eps_decide_zero, ← ih]
        simp [eps]

/-- 掩码坐标函数正是 Walsh 特征。 -/
lemma eps_wordOf (M : Fin 15 → Finset (Fin 11)) (z : Label) (c : Fin 15) :
    eps (wordOf M z c) = chi (M c) z := by
  unfold wordOf
  rw [eps_decide_parityZ, chi_eq_prod]

/-! ### 2.1 系统码 -/

/-- 系统码的 15 个标签掩码（坐标 `c : Fin 15` 对应 1-based 坐标 `c.val + 1`）。

* 数据坐标 `3,5,6,7,9,10,11,12,13,14,15`（0-based `2,4,5,6,8,9,10,11,12,13,14`）是单点掩码；
* 校验坐标 `1,2,4,8`（0-based `0,1,3,7`）的掩码分别是 7 个数据位的异或，
  由 `syndrome = 0` 唯一解出。 -/
def sysMask : Fin 15 → Finset (Fin 11) :=
  ![{0, 1, 3, 4, 6, 8, 10}, {0, 2, 3, 5, 6, 9, 10}, {0}, {1, 2, 3, 7, 8, 9, 10}, {1},
    {2}, {3}, {4, 5, 6, 7, 8, 9, 10}, {4}, {5}, {6}, {7}, {8}, {9}, {10}]

/-- 系统码的 11 个数据坐标（0-based）。 -/
def sysData : Fin 11 → Fin 15 := ![2, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14]

/-- 系统码码字：11 位标签直接放在数据坐标上，校验坐标由 syndrome=0 补出。 -/
def sysWord : Label → Word15 := wordOf sysMask

/-- 三元生成码的 15 个标签掩码。

列序（0-based）`colOrder = (0,1,3,7,2,5,11,10,4,9,6,13,14,12,8)`；
生成元 `i=0..10` 的支撑为 `{i, i+1, i+4}`（列序下标，直接取 0..14，不模 11）。
本表是逐坐标转置后的结果：坐标 `c` 的掩码 = `{i : c ∈ {i,i+1,i+4}}`。 -/
def triMask : Fin 15 → Finset (Fin 11) :=
  ![{0}, {0, 1}, {0, 3, 4}, {1, 2}, {4, 7, 8}, {1, 4, 5}, {6, 9, 10}, {2, 3}, {10},
    {5, 8, 9}, {3, 6, 7}, {2, 5, 6}, {9}, {7, 10}, {8}]

/-- 三元生成码码字：坐标 `c` 取对应生成元系数（标签位）的异或。 -/
def triWord : Label → Word15 := wordOf triMask

/-- 列序（0-based）：`1,2,4,8,3,6,12,11,5,10,7,14,15,13,9`。 -/
def colOrder : Fin 15 → Fin 15 := ![0, 1, 3, 7, 2, 5, 11, 10, 4, 9, 6, 13, 14, 12, 8]

/-- 生成元 `i : Fin 11` 的支撑（列序下标 `i, i+1, i+4`，0-based）。 -/
def genSupp (i : Fin 11) : Finset (Fin 15) :=
  {colOrder ⟨i.val, by omega⟩, colOrder ⟨i.val + 1, by omega⟩, colOrder ⟨i.val + 4, by omega⟩}

/-- 三元生成码的掩码表确实等于生成元支撑的转置。 -/
theorem readout_triple_masks_match_generators :
    ∀ c : Fin 15, ∀ i : Fin 11, i ∈ triMask c ↔ c ∈ genSupp i := by
  decide

/-- 三元生成码的 11 个生成元都在 `syndrome = 0` 的核中：
`cols[i] ⊕ cols[i+1] ⊕ cols[i+4] = 0`（4 位向量异或）。 -/
theorem readout_triple_generators_syndrome_zero :
    ∀ i : Fin 11, ∀ b : Fin 4,
      (∑ c : Fin 15, if c ∈ genSupp i then colVec c b else 0) = 0 := by
  decide

/-- 系统码的 4 个校验列满足：每一列的 syndrome 贡献为零。 -/
theorem readout_systematic_columns_zero :
    ∀ i : Fin 11, ∀ b : Fin 4,
      (∑ c : Fin 15, if i ∈ sysMask c then colVec c b else 0) = 0 := by
  decide

/-- 若掩码表的每一列 syndrome 贡献为零，则 `wordOf M` 的 syndrome 恒为零。 -/
lemma syn_wordOf (M : Fin 15 → Finset (Fin 11))
    (hM : ∀ i : Fin 11, ∀ b : Fin 4,
      (∑ c : Fin 15, if i ∈ M c then colVec c b else 0) = 0)
    (z : Label) : syn (wordOf M z) = 0 := by
  funext b
  unfold syn
  have hterm : ∀ c : Fin 15,
      (if wordOf M z c then colVec c b else 0) = parityZ (M c) z * colVec c b := by
    intro c
    have h := ind_wordOf M z c
    -- ind (wordOf M z c) = parityZ (M c) z
    have h2 : (if wordOf M z c then (1 : ZMod 2) else 0) = parityZ (M c) z := h
    rw [← h2]
    by_cases hw : wordOf M z c <;> simp [hw]
  simp_rw [hterm]
  unfold parityZ
  have hswap : (∑ c : Fin 15, (∑ i ∈ M c, ind (z i)) * colVec c b)
      = ∑ i : Fin 11, ind (z i) * (∑ c : Fin 15, if i ∈ M c then colVec c b else 0) := by
    calc (∑ c : Fin 15, (∑ i ∈ M c, ind (z i)) * colVec c b)
        = ∑ c : Fin 15, ∑ i ∈ M c, ind (z i) * colVec c b := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul]
      _ = ∑ c : Fin 15, ∑ i : Fin 11, (if i ∈ M c then ind (z i) * colVec c b else 0) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [sum_eq_sum_ite_mem (M c) (fun i => ind (z i) * colVec c b)]
      _ = ∑ i : Fin 11, ∑ c : Fin 15, (if i ∈ M c then ind (z i) * colVec c b else 0) := by
          rw [Finset.sum_comm]
      _ = ∑ i : Fin 11, ind (z i) * (∑ c : Fin 15, if i ∈ M c then colVec c b else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          split_ifs <;> ring
  rw [hswap]
  simp [hM]

theorem syn_sysWord (z : Label) : syn (sysWord z) = 0 :=
  syn_wordOf sysMask readout_systematic_columns_zero z

theorem syn_triWord (z : Label) : syn (triWord z) = 0 := by
  refine syn_wordOf triMask ?_ z
  intro i b
  have hcongr : (∑ c : Fin 15, if i ∈ triMask c then colVec c b else 0)
      = ∑ c : Fin 15, if c ∈ genSupp i then colVec c b else 0 := by
    refine Finset.sum_congr rfl fun c _ => ?_
    have h := readout_triple_masks_match_generators c i
    by_cases hc : c ∈ genSupp i
    · have hi : i ∈ triMask c := h.mpr hc
      simp [hc, hi]
    · have hi : i ∉ triMask c := fun hh => hc (h.mp hh)
      simp [hc, hi]
  rw [hcongr]
  exact readout_triple_generators_syndrome_zero i b

/-- 系统码在数据坐标 `sysData i` 上读出标签第 `i` 位。 -/
lemma sysWord_data (z : Label) (i : Fin 11) : sysWord z (sysData i) = z i := by
  have hmask : sysMask (sysData i) = {i} := by
    fin_cases i <;> decide
  unfold sysWord wordOf
  rw [hmask, parityZ_singleton]
  cases z i <;> decide

theorem sysWord_injective : Function.Injective sysWord := by
  intro z z' h
  funext i
  have hc := congrFun h (sysData i)
  rw [sysWord_data, sysWord_data] at hc
  exact hc

/-! ### 2.2 码字集相等：`sysWord`、`triWord` 的像都等于 syndrome 核 -/

/-- 4 个校验坐标（0-based）：`0,1,3,7` 对应 1-based 坐标 `1,2,4,8`。 -/
def parityCoord : Fin 4 → Fin 15 := ![0, 1, 3, 7]

lemma sysData_injective : Function.Injective sysData := by decide
lemma parityCoord_injective : Function.Injective parityCoord := by decide

lemma sysData_parityCoord_disjoint :
    Disjoint (Finset.univ.image sysData) (Finset.univ.image parityCoord) := by decide

lemma sysData_union_parityCoord :
    Finset.univ.image sysData ∪ Finset.univ.image parityCoord = Finset.univ := by decide

lemma colVec_parityCoord :
    ∀ q b : Fin 4, colVec (parityCoord q) b = if q = b then 1 else 0 := by decide

lemma sysMask_parityCoord_mem :
    ∀ (i : Fin 11) (b : Fin 4), i ∈ sysMask (parityCoord b) ↔ colVec (sysData i) b = 1 := by
  decide

/-- 把 syndrome 的一个分量拆成校验坐标与 11 个数据坐标。 -/
lemma syn_split (d : Word15) (b : Fin 4) :
    syn d b = (if d (parityCoord b) then (1 : ZMod 2) else 0)
      + ∑ i : Fin 11, (if d (sysData i) then colVec (sysData i) b else 0) := by
  unfold syn
  have hsplit : (∑ c : Fin 15, if d c then colVec c b else 0)
      = (∑ c ∈ Finset.univ.image sysData, if d c then colVec c b else 0)
        + (∑ c ∈ Finset.univ.image parityCoord, if d c then colVec c b else 0) := by
    rw [← Finset.sum_union sysData_parityCoord_disjoint, sysData_union_parityCoord]
  have hP : (∑ c ∈ Finset.univ.image parityCoord, if d c then colVec c b else 0)
      = (if d (parityCoord b) then (1 : ZMod 2) else 0) := by
    rw [Finset.sum_image (fun x _ y _ h => parityCoord_injective h)]
    simp_rw [colVec_parityCoord]
    rw [Finset.sum_eq_single b]
    · simp
    · intro q _ hqb
      have hne : q ≠ b := hqb
      simp [hne]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  have hD : (∑ c ∈ Finset.univ.image sysData, if d c then colVec c b else 0)
      = ∑ i : Fin 11, (if d (sysData i) then colVec (sysData i) b else 0) := by
    rw [Finset.sum_image (fun x _ y _ h => sysData_injective h)]
  rw [hsplit, hD, hP, add_comm]

/-- 校验坐标上，系统码的奇偶等于 syndrome 分量中数据坐标部分的和。 -/
lemma parityZ_sysMask_parityCoord (w : Word15) (b : Fin 4) :
    parityZ (sysMask (parityCoord b)) (fun i => w (sysData i))
      = ∑ i : Fin 11, (if w (sysData i) then colVec (sysData i) b else 0) := by
  unfold parityZ
  rw [sum_eq_sum_ite_mem (sysMask (parityCoord b)) (fun i => ind (w (sysData i)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := sysMask_parityCoord_mem i b
  by_cases hc : colVec (sysData i) b = 1
  · have hi : i ∈ sysMask (parityCoord b) := h.mpr hc
    simp [ind, hi, hc]
  · have hi : i ∉ sysMask (parityCoord b) := fun hh => hc (h.mp hh)
    have hc0 : colVec (sysData i) b = 0 := by
      rcases zmod2_cases (colVec (sysData i) b) with h0 | h1
      · exact h0
      · exact absurd h1 hc
    simp [hi, hc0]

lemma sysWord_parityCoord (w : Word15) (b : Fin 4) (hsyn : syn w = 0) :
    sysWord (fun i => w (sysData i)) (parityCoord b) = w (parityCoord b) := by
  have hsplit := syn_split w b
  have hb : syn w b = 0 := congrFun hsyn b
  rw [hb] at hsplit
  have hpar := parityZ_sysMask_parityCoord w b
  have hsum : (∑ i : Fin 11, (if w (sysData i) then colVec (sysData i) b else 0))
      = parityZ (sysMask (parityCoord b)) (fun i => w (sysData i)) := hpar.symm
  rw [hsum] at hsplit
  have hZ : ind (w (parityCoord b))
      = parityZ (sysMask (parityCoord b)) (fun i => w (sysData i)) := by
    have hzero : (if w (parityCoord b) then (1 : ZMod 2) else 0) +
        parityZ (sysMask (parityCoord b)) (fun i => w (sysData i)) = 0 := hsplit.symm
    have hneg : (if w (parityCoord b) then (1 : ZMod 2) else 0) =
        -parityZ (sysMask (parityCoord b)) (fun i => w (sysData i)) :=
      eq_neg_of_add_eq_zero_left hzero
    simpa [ind, ZMod.neg_eq_self_mod_two] using hneg
  have hL : ind (sysWord (fun i => w (sysData i)) (parityCoord b))
      = parityZ (sysMask (parityCoord b)) (fun i => w (sysData i)) :=
    ind_wordOf sysMask _ _
  have hEq : ind (sysWord (fun i => w (sysData i)) (parityCoord b)) = ind (w (parityCoord b)) := by
    rw [hL, hZ]
  exact (zmod2_ind_eq _ _).mp hEq

/-- 每个 syndrome 为零的字都是系统码码字（取它的 11 个数据位作为标签）。 -/
theorem sysWord_surj (w : Word15) (hsyn : syn w = 0) :
    ∃ z : Label, sysWord z = w := by
  refine ⟨fun i => w (sysData i), ?_⟩
  funext c
  have hc_mem : c ∈ Finset.univ.image sysData ∪ Finset.univ.image parityCoord := by
    rw [sysData_union_parityCoord]
    exact Finset.mem_univ c
  rcases Finset.mem_union.mp hc_mem with hc | hc
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    rw [sysWord_data]
  · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hc
    exact sysWord_parityCoord w b hsyn

/-! ### 2.3 三元生成码的坐标次数与单射性 -/

lemma parityZ_pair (a b : Fin 11) (hab : a ≠ b) (z : Label) :
    parityZ ({a, b} : Finset (Fin 11)) z = ind (z a) + ind (z b) := by
  unfold parityZ
  rw [Finset.sum_pair hab]

lemma parityZ_triple (a b c : Fin 11) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (z : Label) :
    parityZ ({a, b, c} : Finset (Fin 11)) z = ind (z a) + ind (z b) + ind (z c) := by
  unfold parityZ
  have hset : ({a, b, c} : Finset (Fin 11)) = insert a (insert b (insert c ∅)) := rfl
  rw [hset, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_insert (by simp)]
  simp [add_assoc]

lemma ind_triWord_0 (z : Label) : ind (triWord z 0) = ind (z 0) := by
  have h := ind_wordOf triMask z 0
  rw [show triMask 0 = ({0} : Finset (Fin 11)) from rfl, parityZ_singleton] at h
  exact h

lemma ind_triWord_1 (z : Label) : ind (triWord z 1) = ind (z 0) + ind (z 1) := by
  have h := ind_wordOf triMask z 1
  rw [show triMask 1 = ({0, 1} : Finset (Fin 11)) from rfl,
    parityZ_pair (0 : Fin 11) (1 : Fin 11) (by decide) z] at h
  exact h

lemma ind_triWord_3 (z : Label) : ind (triWord z 3) = ind (z 1) + ind (z 2) := by
  have h := ind_wordOf triMask z 3
  rw [show triMask 3 = ({1, 2} : Finset (Fin 11)) from rfl,
    parityZ_pair (1 : Fin 11) (2 : Fin 11) (by decide) z] at h
  exact h

lemma ind_triWord_7 (z : Label) : ind (triWord z 7) = ind (z 2) + ind (z 3) := by
  have h := ind_wordOf triMask z 7
  rw [show triMask 7 = ({2, 3} : Finset (Fin 11)) from rfl,
    parityZ_pair (2 : Fin 11) (3 : Fin 11) (by decide) z] at h
  exact h

lemma ind_triWord_2 (z : Label) :
    ind (triWord z 2) = ind (z 0) + ind (z 3) + ind (z 4) := by
  have h := ind_wordOf triMask z 2
  rw [show triMask 2 = ({0, 3, 4} : Finset (Fin 11)) from rfl,
    parityZ_triple (0 : Fin 11) (3 : Fin 11) (4 : Fin 11) (by decide) (by decide) (by decide) z] at h
  exact h

lemma ind_triWord_8 (z : Label) : ind (triWord z 8) = ind (z 10) := by
  have h := ind_wordOf triMask z 8
  rw [show triMask 8 = ({10} : Finset (Fin 11)) from rfl, parityZ_singleton (10 : Fin 11)] at h
  exact h

lemma ind_triWord_13 (z : Label) : ind (triWord z 13) = ind (z 7) + ind (z 10) := by
  have h := ind_wordOf triMask z 13
  rw [show triMask 13 = ({7, 10} : Finset (Fin 11)) from rfl,
    parityZ_pair (7 : Fin 11) (10 : Fin 11) (by decide) z] at h
  exact h

lemma ind_triWord_14 (z : Label) : ind (triWord z 14) = ind (z 8) := by
  have h := ind_wordOf triMask z 14
  rw [show triMask 14 = ({8} : Finset (Fin 11)) from rfl, parityZ_singleton (8 : Fin 11)] at h
  exact h

lemma ind_triWord_12 (z : Label) : ind (triWord z 12) = ind (z 9) := by
  have h := ind_wordOf triMask z 12
  rw [show triMask 12 = ({9} : Finset (Fin 11)) from rfl, parityZ_singleton (9 : Fin 11)] at h
  exact h

lemma ind_triWord_6 (z : Label) :
    ind (triWord z 6) = ind (z 6) + ind (z 9) + ind (z 10) := by
  have h := ind_wordOf triMask z 6
  rw [show triMask 6 = ({6, 9, 10} : Finset (Fin 11)) from rfl,
    parityZ_triple (6 : Fin 11) (9 : Fin 11) (10 : Fin 11) (by decide) (by decide) (by decide) z] at h
  exact h

lemma ind_triWord_11 (z : Label) :
    ind (triWord z 11) = ind (z 2) + ind (z 5) + ind (z 6) := by
  have h := ind_wordOf triMask z 11
  rw [show triMask 11 = ({2, 5, 6} : Finset (Fin 11)) from rfl,
    parityZ_triple (2 : Fin 11) (5 : Fin 11) (6 : Fin 11) (by decide) (by decide) (by decide) z] at h
  exact h

/-- 三元生成码编码是单射（沿列序的三角恢复）。 -/
theorem triWord_injective : Function.Injective triWord := by
  intro z z' h
  have e0 : z 0 = z' 0 := by
    have hc : ind (triWord z 0) = ind (triWord z' 0) := congrArg ind (congrFun h 0)
    rw [ind_triWord_0, ind_triWord_0] at hc
    exact (zmod2_ind_eq _ _).mp hc
  have e1 : z 1 = z' 1 := by
    have hc : ind (triWord z 1) = ind (triWord z' 1) := congrArg ind (congrFun h 1)
    rw [ind_triWord_1, ind_triWord_1, e0] at hc
    exact (zmod2_ind_eq _ _).mp (add_left_cancel hc)
  have e2 : z 2 = z' 2 := by
    have hc : ind (triWord z 3) = ind (triWord z' 3) := congrArg ind (congrFun h 3)
    rw [ind_triWord_3, ind_triWord_3, e1] at hc
    exact (zmod2_ind_eq _ _).mp (add_left_cancel hc)
  have e3 : z 3 = z' 3 := by
    have hc : ind (triWord z 7) = ind (triWord z' 7) := congrArg ind (congrFun h 7)
    rw [ind_triWord_7, ind_triWord_7, e2] at hc
    exact (zmod2_ind_eq _ _).mp (add_left_cancel hc)
  have e4 : z 4 = z' 4 := by
    have hc : ind (triWord z 2) = ind (triWord z' 2) := congrArg ind (congrFun h 2)
    rw [ind_triWord_2, ind_triWord_2, e0, e3] at hc
    exact (zmod2_ind_eq _ _).mp (add_left_cancel hc)
  have e10 : z 10 = z' 10 := by
    have hc : ind (triWord z 8) = ind (triWord z' 8) := congrArg ind (congrFun h 8)
    rw [ind_triWord_8, ind_triWord_8] at hc
    exact (zmod2_ind_eq _ _).mp hc
  have e7 : z 7 = z' 7 := by
    have hc : ind (triWord z 13) = ind (triWord z' 13) := congrArg ind (congrFun h 13)
    rw [ind_triWord_13, ind_triWord_13, e10] at hc
    exact (zmod2_ind_eq _ _).mp (add_right_cancel hc)
  have e8 : z 8 = z' 8 := by
    have hc : ind (triWord z 14) = ind (triWord z' 14) := congrArg ind (congrFun h 14)
    rw [ind_triWord_14, ind_triWord_14] at hc
    exact (zmod2_ind_eq _ _).mp hc
  have e9 : z 9 = z' 9 := by
    have hc : ind (triWord z 12) = ind (triWord z' 12) := congrArg ind (congrFun h 12)
    rw [ind_triWord_12, ind_triWord_12] at hc
    exact (zmod2_ind_eq _ _).mp hc
  have e6 : z 6 = z' 6 := by
    have hc : ind (triWord z 6) = ind (triWord z' 6) := congrArg ind (congrFun h 6)
    rw [ind_triWord_6, ind_triWord_6, e9, e10] at hc
    exact (zmod2_ind_eq _ _).mp (add_right_cancel (add_right_cancel hc))
  have e5 : z 5 = z' 5 := by
    have hc : ind (triWord z 11) = ind (triWord z' 11) := congrArg ind (congrFun h 11)
    rw [ind_triWord_11, ind_triWord_11, e2, e6] at hc
    exact (zmod2_ind_eq _ _).mp (add_left_cancel (add_right_cancel hc))
  funext j
  fin_cases j <;> assumption

/-- 系统码字集 = syndrome 核。 -/
theorem sysWord_image_eq_kernel :
    Finset.univ.image sysWord = Finset.univ.filter (fun w : Word15 => syn w = 0) := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨z, rfl⟩
    exact syn_sysWord z
  · intro hw
    obtain ⟨z, hz⟩ := sysWord_surj w hw
    exact ⟨z, hz⟩

/-- 三元生成码字集 = 系统码字集。 -/
theorem triWord_image_eq_sysWord_image :
    Finset.univ.image triWord = Finset.univ.image sysWord := by
  have hsub : Finset.univ.image triWord ⊆ Finset.univ.image sysWord := by
    intro w hw
    rw [Finset.mem_image] at hw ⊢
    obtain ⟨z, _, rfl⟩ := hw
    obtain ⟨z', hz'⟩ := sysWord_surj (triWord z) (syn_triWord z)
    exact ⟨z', Finset.mem_univ _, hz'⟩
  have hcard : (Finset.univ.image triWord).card = (Finset.univ.image sysWord).card := by
    rw [Finset.card_image_of_injective _ triWord_injective,
      Finset.card_image_of_injective _ sysWord_injective]
  exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)

/-- 三元生成码字集 = syndrome 核。 -/
theorem triWord_image_eq_kernel :
    Finset.univ.image triWord = Finset.univ.filter (fun w : Word15 => syn w = 0) := by
  rw [triWord_image_eq_sysWord_image, sysWord_image_eq_kernel]

/-- 两码字集相同，且都等于 syndrome=0 的 2048 个码字。 -/
theorem readout_code_eq :
    Finset.univ.image sysWord = Finset.univ.image triWord ∧
    Finset.univ.image sysWord = Finset.univ.filter (fun w : Word15 => syn w = 0) ∧
    (Finset.univ.filter (fun w : Word15 => syn w = 0)).card = 2048 := by
  refine ⟨?_, sysWord_image_eq_kernel, ?_⟩
  · rw [triWord_image_eq_sysWord_image]
  · rw [← sysWord_image_eq_kernel, Finset.card_image_of_injective _ sysWord_injective]
    simp [Label]

/-! ### 2.4 次数与 `J_d` -/

/-- 一个坐标的 Walsh 支撑 `S` 在次数不超过 `d` 时的能量（对 Walsh 特征）。 -/
def recoverable (M : Fin 15 → Finset (Fin 11)) (d : ℕ) : ℕ :=
  (Finset.univ.filter (fun c : Fin 15 => (M c).card ≤ d)).card

/-- 逐块读出得分：`J_d = 7 + 17 * (49/64) * #{c : deg f_c ≤ d}`。 -/
def JdMask (M : Fin 15 → Finset (Fin 11)) (d : ℕ) : ℚ :=
  7 + 17 * ((recoverable M d : ℚ) * (49 / 64))

theorem readout_systematic_degrees :
    (∀ c : Fin 15, c ∈ ({0, 1, 3, 7} : Finset (Fin 15)) → (sysMask c).card = 7) ∧
    (∀ c : Fin 15, c ∉ ({0, 1, 3, 7} : Finset (Fin 15)) → (sysMask c).card = 1) := by
  decide

theorem readout_systematic_support :
    sysMask 0 = {0, 1, 3, 4, 6, 8, 10} ∧
    sysMask 1 = {0, 2, 3, 5, 6, 9, 10} ∧
    sysMask 3 = {1, 2, 3, 7, 8, 9, 10} ∧
    sysMask 7 = {4, 5, 6, 7, 8, 9, 10} := by
  decide

theorem readout_systematic_recoverable :
    recoverable sysMask 1 = 11 ∧ recoverable sysMask 6 = 11 ∧ recoverable sysMask 7 = 15 := by
  decide

theorem readout_systematic_J_mask :
    JdMask sysMask 1 = 9611 / 64 ∧ JdMask sysMask 6 = 9611 / 64 ∧
    JdMask sysMask 7 = 12943 / 64 := by
  rcases readout_systematic_recoverable with ⟨h1, h6, h7⟩
  refine ⟨?_, ?_, ?_⟩ <;> simp [JdMask, h1, h6, h7] <;> norm_num

theorem readout_systematic_J_mask_low (d : ℕ) (hd1 : 1 ≤ d) (hd6 : d ≤ 6) :
    JdMask sysMask d = 9611 / 64 := by
  have hrec : recoverable sysMask d = 11 := by
    have h1 := (readout_systematic_degrees).1
    have h2 := (readout_systematic_degrees).2
    unfold recoverable
    -- 恰好 11 个数据坐标满足 card ≤ d；4 个校验坐标 card=7>d
    have hset : (Finset.univ.filter (fun c : Fin 15 => (sysMask c).card ≤ d))
        = Finset.univ.filter (fun c : Fin 15 => c ∉ ({0, 1, 3, 7} : Finset (Fin 15))) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hc
        intro hp
        rw [h1 c hp] at hc
        omega
      · intro hc
        rw [h2 c hc]
        omega
    rw [hset]
    decide
  simp [JdMask, hrec]
  norm_num

theorem readout_triple_degrees :
    (triMask 0).card = 1 ∧ (triMask 1).card = 2 ∧ (triMask 2).card = 3 ∧
    (triMask 3).card = 2 ∧ (triMask 4).card = 3 ∧ (triMask 5).card = 3 ∧
    (triMask 6).card = 3 ∧ (triMask 7).card = 2 ∧ (triMask 8).card = 1 ∧
    (triMask 9).card = 3 ∧ (triMask 10).card = 3 ∧ (triMask 11).card = 3 ∧
    (triMask 12).card = 1 ∧ (triMask 13).card = 2 ∧ (triMask 14).card = 1 := by
  decide

theorem readout_triple_recoverable :
    recoverable triMask 1 = 4 ∧ recoverable triMask 2 = 8 ∧ recoverable triMask 3 = 15 := by
  decide

theorem readout_triple_J_mask :
    JdMask triMask 1 = 945 / 16 ∧ JdMask triMask 2 = 889 / 8 ∧
    JdMask triMask 3 = 12943 / 64 := by
  rcases readout_triple_recoverable with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩ <;> simp [JdMask, h1, h2, h3] <;> norm_num

theorem readout_triple_J_mask_ge3 (d : ℕ) (hd : 3 ≤ d) :
    JdMask triMask d = 12943 / 64 := by
  have hrec : recoverable triMask d = 15 := by
    unfold recoverable
    have hset : (Finset.univ.filter (fun c : Fin 15 => (triMask c).card ≤ d))
        = Finset.univ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hle : (triMask c).card ≤ 3 := by
        fin_cases c <;> decide
      omega
    rw [hset]
    decide
  simp [JdMask, hrec]
  norm_num

/-! ## 3. 任意逐块双射的 Fourier 影响度下界 -/

/-- 不超过 `d` 阶的 Walsh 能量 `∑_{|S|≤d} f̂(S)^2`。 -/
def lowEnergy (f : Label → ℚ) (d : ℕ) : ℚ :=
  ∑ S : Finset (Fin 11), if S.card ≤ d then fhat f S ^ 2 else 0

/-- 三阶及以上的 Walsh 能量 `H(f) = ∑_{|S|≥3} f̂(S)^2`。 -/
def highEnergy (f : Label → ℚ) : ℚ :=
  ∑ S : Finset (Fin 11), if 3 ≤ S.card then fhat f S ^ 2 else 0

/-- 逐块编码 `φ : Label → Word15` 的相位门控读出得分：
`J_d(φ) = 7 + 17 · (49/64) · ∑_c E_{≤d}(f_c)`，其中 `f_c(z) = eps(φ(z)(c))`。 -/
def JdBlock (φ : Label → Word15) (d : ℕ) : ℚ :=
  7 + 17 * (49 / 64) * ∑ c : Fin 15, lowEnergy (fun z => eps (φ z c)) d

lemma lowEnergy_chi (S : Finset (Fin 11)) (d : ℕ) :
    lowEnergy (chi S) d = if S.card ≤ d then 1 else 0 := by
  unfold lowEnergy
  have hterm : ∀ T : Finset (Fin 11),
      (if T.card ≤ d then fhat (chi S) T ^ 2 else 0)
        = if S = T then (if S.card ≤ d then 1 else 0) else 0 := by
    intro T
    by_cases hST : S = T
    · subst hST
      rw [fhat_chi]
      by_cases hc : S.card ≤ d <;> simp [hc]
    · rw [fhat_chi]
      simp [hST]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq]
  simp

lemma highEnergy_chi (S : Finset (Fin 11)) :
    highEnergy (chi S) = if 3 ≤ S.card then 1 else 0 := by
  unfold highEnergy
  have hterm : ∀ T : Finset (Fin 11),
      (if 3 ≤ T.card then fhat (chi S) T ^ 2 else 0)
        = if S = T then (if 3 ≤ S.card then 1 else 0) else 0 := by
    intro T
    by_cases hST : S = T
    · subst hST
      rw [fhat_chi]
      by_cases hc : 3 ≤ S.card <;> simp [hc]
    · rw [fhat_chi]
      simp [hST]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq]
  simp

lemma lowEnergy_wordOf (M : Fin 15 → Finset (Fin 11)) (d : ℕ) (c : Fin 15) :
    lowEnergy (fun z => eps (wordOf M z c)) d = if (M c).card ≤ d then 1 else 0 := by
  have hf : (fun z => eps (wordOf M z c)) = chi (M c) := by
    funext z
    exact eps_wordOf M z c
  rw [hf, lowEnergy_chi]

lemma highEnergy_wordOf (M : Fin 15 → Finset (Fin 11)) (c : Fin 15) :
    highEnergy (fun z => eps (wordOf M z c)) = if 3 ≤ (M c).card then 1 else 0 := by
  have hf : (fun z => eps (wordOf M z c)) = chi (M c) := by
    funext z
    exact eps_wordOf M z c
  rw [hf, highEnergy_chi]

lemma sum_ite_card (M : Fin 15 → Finset (Fin 11)) (d : ℕ) :
    (∑ c : Fin 15, (if (M c).card ≤ d then (1 : ℚ) else 0)) = (recoverable M d : ℚ) := by
  unfold recoverable
  rw [← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]

lemma JdBlock_wordOf (M : Fin 15 → Finset (Fin 11)) (d : ℕ) :
    JdBlock (wordOf M) d = JdMask M d := by
  unfold JdBlock JdMask
  have hsum : (∑ c : Fin 15, lowEnergy (fun z => eps (wordOf M z c)) d) = (recoverable M d : ℚ) := by
    simp_rw [lowEnergy_wordOf]
    exact sum_ite_card M d
  rw [hsum]
  ring

/-- 系统码（逐块编码 `sysWord`）的相位门控读出得分：
`J_1 = … = J_6 = 9611/64`，`J_7 = 12943/64`。 -/
theorem readout_systematic_J :
    JdBlock sysWord 1 = 9611 / 64 ∧ JdBlock sysWord 6 = 9611 / 64 ∧
    JdBlock sysWord 7 = 12943 / 64 := by
  have h := readout_systematic_J_mask
  rw [sysWord, JdBlock_wordOf, JdBlock_wordOf, JdBlock_wordOf]
  exact h

/-- 系统码在 `1 ≤ d ≤ 6` 时的精确值。 -/
theorem readout_systematic_J_low (d : ℕ) (hd1 : 1 ≤ d) (hd6 : d ≤ 6) :
    JdBlock sysWord d = 9611 / 64 := by
  rw [sysWord, JdBlock_wordOf]
  exact readout_systematic_J_mask_low d hd1 hd6

/-- 三元生成码（逐块编码 `triWord`）的相位门控读出得分：
`J_1 = 945/16`，`J_2 = 889/8`，`J_3 = 12943/64`。 -/
theorem readout_triple_J :
    JdBlock triWord 1 = 945 / 16 ∧ JdBlock triWord 2 = 889 / 8 ∧
    JdBlock triWord 3 = 12943 / 64 := by
  have h := readout_triple_J_mask
  rw [triWord, JdBlock_wordOf, JdBlock_wordOf, JdBlock_wordOf]
  exact h

/-- 三元生成码在 `d ≥ 3` 时的精确值。 -/
theorem readout_triple_J_ge3 (d : ℕ) (hd : 3 ≤ d) :
    JdBlock triWord d = 12943 / 64 := by
  rw [triWord, JdBlock_wordOf]
  exact readout_triple_J_mask_ge3 d hd

lemma sum_one_label : (∑ _z : Label, (1 : ℚ)) = (2 : ℚ) ^ 11 := by
  have hcard : Fintype.card Label = 2 ^ 11 := by
    simp [Label]
  calc (∑ _z : Label, (1 : ℚ)) = (Fintype.card Label : ℚ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    _ = (2 : ℚ) ^ 11 := by rw [hcard]; norm_num

/-- `±1` 函数的 Parseval 能量分解：低阶与高阶能量之和为 1。 -/
lemma lowEnergy_add_highEnergy (f : Label → ℚ) (hf : ∀ z, f z ^ 2 = 1) :
    lowEnergy f 2 + highEnergy f = 1 := by
  unfold lowEnergy highEnergy
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ S : Finset (Fin 11),
      (if S.card ≤ 2 then fhat f S ^ 2 else 0) + (if 3 ≤ S.card then fhat f S ^ 2 else 0)
        = fhat f S ^ 2 := by
    intro S
    by_cases h : S.card ≤ 2
    · have h3 : ¬ 3 ≤ S.card := by omega
      rw [if_pos h, if_neg h3]
      ring
    · have h3 : 3 ≤ S.card := by omega
      rw [if_neg h, if_pos h3]
      ring
  simp_rw [hterm]
  rw [parseval_self]
  have hsum : (∑ z : Label, f z ^ 2) = (2 : ℚ) ^ 11 := by
    simp_rw [hf]
    exact sum_one_label
  rw [hsum]
  have hN : ((2 : ℚ) ^ 11) ≠ 0 := pow_ne_zero 11 (by norm_num)
  field_simp

/-- 将 `∑_i Inf_i(f)` 写成 Fourier 系数加权的度数。 -/
lemma sum_infAt_eq (f : Label → ℚ) :
    (∑ i : Fin 11, infAt f i) =
      ∑ S : Finset (Fin 11), (S.card : ℚ) * fhat f S ^ 2 := by
  simp_rw [infAt_eq_sum_fhat]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← sum_eq_sum_ite_mem S (fun _ => fhat f S ^ 2)]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- 对 `±1` 函数：总影响度不超过 `2·E_{≤2} + 11·H`。 -/
lemma sum_infAt_le (f : Label → ℚ) (hf : ∀ z, f z ^ 2 = 1) :
    (∑ i : Fin 11, infAt f i) ≤ 2 * lowEnergy f 2 + 11 * highEnergy f := by
  rw [sum_infAt_eq]
  unfold lowEnergy highEnergy
  have hterm : ∀ S : Finset (Fin 11),
      (S.card : ℚ) * fhat f S ^ 2 ≤
        (if S.card ≤ 2 then 2 * fhat f S ^ 2 else 0) +
          (if 3 ≤ S.card then 11 * fhat f S ^ 2 else 0) := by
    intro S
    have hcard : S.card ≤ 11 := by
      have := Finset.card_le_univ S
      simpa using this
    have hx : 0 ≤ fhat f S ^ 2 := sq_nonneg _
    by_cases h2 : S.card ≤ 2
    · have h3 : ¬ 3 ≤ S.card := by omega
      rw [if_pos h2, if_neg h3]
      have hc : (S.card : ℚ) ≤ 2 := by exact_mod_cast h2
      nlinarith
    · have h3 : 3 ≤ S.card := by omega
      rw [if_neg h2, if_pos h3]
      have hc : (S.card : ℚ) ≤ 11 := by exact_mod_cast hcard
      nlinarith
  calc (∑ S : Finset (Fin 11), (S.card : ℚ) * fhat f S ^ 2)
      ≤ ∑ S : Finset (Fin 11),
          ((if S.card ≤ 2 then 2 * fhat f S ^ 2 else 0) +
            (if 3 ≤ S.card then 11 * fhat f S ^ 2 else 0)) :=
        Finset.sum_le_sum fun S _ => hterm S
    _ = 2 * (∑ S : Finset (Fin 11), if S.card ≤ 2 then fhat f S ^ 2 else 0) +
          11 * (∑ S : Finset (Fin 11), if 3 ≤ S.card then fhat f S ^ 2 else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro S _
        split_ifs <;> ring

/-! ### 3.1 码的最小距离 -/

/-- 15 位字的 Hamming 重量。 -/
def weight (w : Word15) : ℕ := ∑ c : Fin 15, if w c then 1 else 0

/-- 两个 15 位字的 Hamming 距离。 -/
def hammingDist (w w' : Word15) : ℕ := ∑ c : Fin 15, if w c ≠ w' c then 1 else 0

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with h | h <;> simp [h, zmod2_one_add_one]

lemma syn_xor (w w' : Word15) :
    syn (fun c => w c != w' c) = syn w + syn w' := by
  funext b
  simp only [syn, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  change (if (w c != w' c) then colVec c b else 0) =
    (if w c then colVec c b else 0) + (if w' c then colVec c b else 0)
  cases w c <;> cases w' c <;> simp [zmod2_add_self]

lemma colVec_injective : Function.Injective colVec := by
  decide

lemma colVec_exists_nonzero : ∀ c : Fin 15, ∃ b : Fin 4, colVec c b ≠ 0 := by
  decide

lemma sum_colVec_eq_zero_imp (T : Finset (Fin 15)) (hT : T.card ≤ 2) :
    (∀ b : Fin 4, (∑ c ∈ T, colVec c b) = 0) → T = ∅ := by
  intro hzero
  by_contra hne
  have hne' : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  have hcard : T.card = 1 ∨ T.card = 2 := by
    have hpos : 0 < T.card := Finset.card_pos.mpr hne'
    omega
  rcases hcard with h1 | h2
  · obtain ⟨c0, rfl⟩ := Finset.card_eq_one.mp h1
    obtain ⟨b, hb⟩ := colVec_exists_nonzero c0
    have h0 := hzero b
    simp only [Finset.sum_singleton] at h0
    exact hb h0
  · obtain ⟨c0, c1, hc01, rfl⟩ := Finset.card_eq_two.mp h2
    have heq : colVec c0 = colVec c1 := by
      funext b
      have hb := hzero b
      rw [Finset.sum_pair hc01] at hb
      have hneg : colVec c0 b = -colVec c1 b := eq_neg_of_add_eq_zero_left hb
      simpa [ZMod.neg_eq_self_mod_two] using hneg
    exact hc01 (colVec_injective heq)

/-- syndrome 为 0 的非零码字重量至少为 3（Hamming 码最小距离）。 -/
lemma syn_zero_weight_ge3 (d : Word15) (hsyn : syn d = 0) (hne : d ≠ zeroWord) :
    3 ≤ weight d := by
  by_contra hlt
  have hle : weight d ≤ 2 := by omega
  set T : Finset (Fin 15) := Finset.univ.filter (fun c => d c = true) with hTdef
  have hTcard : T.card = weight d := by
    unfold weight
    rw [Finset.card_filter]
  have hTle : T.card ≤ 2 := by omega
  have hzero : ∀ b : Fin 4, (∑ c ∈ T, colVec c b) = 0 := by
    intro b
    have hb : (∑ c : Fin 15, if d c then colVec c b else 0) = 0 := by
      have := congrFun hsyn b
      simpa [syn] using this
    rw [sum_eq_sum_ite_mem T (fun c => colVec c b)]
    calc (∑ c : Fin 15, if c ∈ T then colVec c b else 0)
        = ∑ c : Fin 15, if d c then colVec c b else 0 := by
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hc : c ∈ T
          · have hdc : d c = true := (Finset.mem_filter.mp hc).2
            simp [hc, hdc]
          · have hdc : d c = false := by
              cases hh : d c
              · rfl
              · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hh⟩) hc
            simp [hc, hdc]
      _ = 0 := hb
  have hTempty : T = ∅ := sum_colVec_eq_zero_imp T hTle hzero
  apply hne
  funext c
  have hc : c ∉ T := by rw [hTempty]; simp
  have hdc : d c = false := by
    cases hh : d c
    · rfl
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hh⟩) hc
  simp [zeroWord, hdc]

/-- 同 syndrome 的两不同码字距离至少 3。 -/
lemma hammingDist_ge3 (w w' : Word15) (hw : syn w = 0) (hw' : syn w' = 0) (hne : w ≠ w') :
    3 ≤ hammingDist w w' := by
  have hxor : syn (fun c => w c != w' c) = 0 := by
    rw [syn_xor, hw, hw']; simp
  have hd : (fun c => w c != w' c) ≠ zeroWord := by
    intro h
    apply hne
    funext c
    have hc := congrFun h c
    simp only [zeroWord] at hc
    cases hw' : w c <;> cases hw'' : w' c <;> simp_all
  have h3 := syn_zero_weight_ge3 (fun c => w c != w' c) hxor hd
  have heq : weight (fun c => w c != w' c) = hammingDist w w' := by
    unfold weight hammingDist
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : w c = w' c
    · simp [h]
    · have h' : w c ≠ w' c := h
      have hb : (w c != w' c) = true := by
        cases h1 : w c <;> cases h2 : w' c <;> simp_all
      simp [h', hb]
  rwa [heq] at h3

/-! ### 3.2 影响度下界与 `J_2` 上界 -/

lemma toggle_ne (i : Fin 11) (z : Label) : toggle i z ≠ z := by
  intro h
  have hi := congrFun h i
  rw [toggle_apply_same] at hi
  cases hz : z i <;> simp [hz] at hi

lemma eps_diff_sq (a b : Bool) : (eps a - eps b) ^ 2 = if a = b then 0 else 4 := by
  cases a <;> cases b <;> norm_num [eps]

/-- `±1` 坐标函数的影响度等于翻转标签位后码字改变的坐标指示概率。 -/
lemma infAt_eps_code (φ : Label → Word15) (i : Fin 11) (c : Fin 15) :
    infAt (fun z => eps (φ z c)) i =
      ((2 : ℚ) ^ 11)⁻¹ * ∑ z : Label, if φ z c = φ (toggle i z) c then 0 else 1 := by
  unfold infAt
  simp_rw [eps_diff_sq]
  have h4 : (∑ z : Label, (if φ z c = φ (toggle i z) c then (0 : ℚ) else 4))
      = 4 * ∑ z : Label, if φ z c = φ (toggle i z) c then 0 else 1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  rw [h4]
  have hN : ((2 : ℚ) ^ 11) ≠ 0 := pow_ne_zero 11 (by norm_num)
  field_simp

/-- 逐块双射的总影响度至少 `11·3 = 33`。 -/
lemma total_influence_ge (φ : Label → Word15)
    (hcode : ∀ z, syn (φ z) = 0) (hinj : Function.Injective φ) :
    (33 : ℚ) ≤ ∑ c : Fin 15, ∑ i : Fin 11, infAt (fun z => eps (φ z c)) i := by
  have hflip : ∀ i : Fin 11,
      (3 : ℚ) ≤ ∑ c : Fin 15, infAt (fun z => eps (φ z c)) i := by
    intro i
    have hterm : ∀ c : Fin 15,
        infAt (fun z => eps (φ z c)) i =
          ((2 : ℚ) ^ 11)⁻¹ * ∑ z : Label, if φ z c = φ (toggle i z) c then 0 else 1 :=
      fun c => infAt_eps_code φ i c
    have hinner : (∑ c : Fin 15, ∑ z : Label,
        if φ z c = φ (toggle i z) c then (0 : ℚ) else 1)
        = ∑ z : Label, (hammingDist (φ z) (φ (toggle i z)) : ℚ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hammingDist]
      push_cast
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : φ z c = φ (toggle i z) c <;> simp [hc]
    have hge : ∀ z : Label, (3 : ℚ) ≤ (hammingDist (φ z) (φ (toggle i z)) : ℚ) := by
      intro z
      have hne : φ z ≠ φ (toggle i z) := fun h => toggle_ne i z (hinj h.symm)
      have h3 := hammingDist_ge3 (φ z) (φ (toggle i z)) (hcode z) (hcode (toggle i z)) hne
      exact_mod_cast h3
    have hsum_ge : (3 : ℚ) * (2 : ℚ) ^ 11 ≤
        ∑ z : Label, (hammingDist (φ z) (φ (toggle i z)) : ℚ) := by
      calc (3 : ℚ) * (2 : ℚ) ^ 11 = 3 * (∑ _z : Label, (1 : ℚ)) := by rw [sum_one_label]
        _ = ∑ _z : Label, (3 : ℚ) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by ring
        _ ≤ ∑ z : Label, (hammingDist (φ z) (φ (toggle i z)) : ℚ) :=
            Finset.sum_le_sum fun z _ => hge z
    have hfinal : ((2 : ℚ) ^ 11)⁻¹ * ∑ z : Label, (hammingDist (φ z) (φ (toggle i z)) : ℚ)
        = ∑ c : Fin 15, infAt (fun z => eps (φ z c)) i := by
      symm
      simp_rw [hterm]
      rw [← Finset.mul_sum, hinner]
    calc (3 : ℚ) = ((2 : ℚ) ^ 11)⁻¹ * (3 * (2 : ℚ) ^ 11) := by
          have hN : ((2 : ℚ) ^ 11) ≠ 0 := pow_ne_zero 11 (by norm_num)
          field_simp
      _ ≤ ((2 : ℚ) ^ 11)⁻¹ * ∑ z : Label, (hammingDist (φ z) (φ (toggle i z)) : ℚ) :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
      _ = ∑ c : Fin 15, infAt (fun z => eps (φ z c)) i := hfinal
  calc (33 : ℚ) = ∑ _i : Fin 11, (3 : ℚ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        norm_num
    _ ≤ ∑ i : Fin 11, ∑ c : Fin 15, infAt (fun z => eps (φ z c)) i :=
        Finset.sum_le_sum fun i _ => hflip i
    _ = ∑ c : Fin 15, ∑ i : Fin 11, infAt (fun z => eps (φ z c)) i := Finset.sum_comm

/-- 任意逐块双射的高阶能量下界：`∑_c H(f_c) ≥ 1/3`。 -/
theorem readout_J2_highEnergy (φ : Label → Word15)
    (hcode : ∀ z, syn (φ z) = 0) (hinj : Function.Injective φ) :
    (1 / 3 : ℚ) ≤ ∑ c : Fin 15, highEnergy (fun z => eps (φ z c)) := by
  set H : ℚ := ∑ c : Fin 15, highEnergy (fun z => eps (φ z c)) with hH
  have hlow_sum : (∑ c : Fin 15, lowEnergy (fun z => eps (φ z c)) 2) = 15 - H := by
    have htot : (∑ c : Fin 15,
        (lowEnergy (fun z => eps (φ z c)) 2 + highEnergy (fun z => eps (φ z c)))) = (15 : ℚ) := by
      have heps : ∀ c : Fin 15, ∀ z : Label, (eps (φ z c)) ^ 2 = 1 := by
        intro c z
        cases φ z c <;> norm_num [eps]
      simp_rw [lowEnergy_add_highEnergy _ (fun z => heps _ z)]
      simp
    rw [Finset.sum_add_distrib] at htot
    linarith
  have hle : (33 : ℚ) ≤ 2 * (15 - H) + 11 * H := by
    have h1 := total_influence_ge φ hcode hinj
    have h2 : (∑ c : Fin 15, ∑ i : Fin 11, infAt (fun z => eps (φ z c)) i)
        ≤ 2 * (∑ c : Fin 15, lowEnergy (fun z => eps (φ z c)) 2) + 11 * H := by
      have hstep : (∑ c : Fin 15, ∑ i : Fin 11, infAt (fun z => eps (φ z c)) i)
          ≤ ∑ c : Fin 15, (2 * lowEnergy (fun z => eps (φ z c)) 2 +
              11 * highEnergy (fun z => eps (φ z c))) := by
        refine Finset.sum_le_sum fun c _ => ?_
        have heps : ∀ z : Label, (eps (φ z c)) ^ 2 = 1 := by
          intro z
          cases φ z c <;> norm_num [eps]
        exact sum_infAt_le (fun z => eps (φ z c)) heps
      calc (∑ c : Fin 15, ∑ i : Fin 11, infAt (fun z => eps (φ z c)) i)
          ≤ ∑ c : Fin 15, (2 * lowEnergy (fun z => eps (φ z c)) 2 +
              11 * highEnergy (fun z => eps (φ z c))) := hstep
        _ = 2 * (∑ c : Fin 15, lowEnergy (fun z => eps (φ z c)) 2) + 11 * H := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hlow_sum] at h2
    linarith
  linarith

/-- 逐块任意双射的 `J_2` 上界：`J_2 ≤ 9499/48 < 202`。 -/
theorem readout_J2_bound (φ : Label → Word15)
    (hcode : ∀ z, syn (φ z) = 0) (hinj : Function.Injective φ) :
    JdBlock φ 2 ≤ 9499 / 48 ∧ JdBlock φ 2 < 202 := by
  have hH := readout_J2_highEnergy φ hcode hinj
  have hlow_sum : (∑ c : Fin 15, lowEnergy (fun z => eps (φ z c)) 2)
      = 15 - ∑ c : Fin 15, highEnergy (fun z => eps (φ z c)) := by
    have htot : (∑ c : Fin 15,
        (lowEnergy (fun z => eps (φ z c)) 2 + highEnergy (fun z => eps (φ z c)))) = (15 : ℚ) := by
      have heps : ∀ c : Fin 15, ∀ z : Label, (eps (φ z c)) ^ 2 = 1 := by
        intro c z
        cases φ z c <;> norm_num [eps]
      simp_rw [lowEnergy_add_highEnergy _ (fun z => heps _ z)]
      simp
    rw [Finset.sum_add_distrib] at htot
    linarith
  have hJ : JdBlock φ 2 =
      7 + 17 * (49 / 64) * (15 - ∑ c : Fin 15, highEnergy (fun z => eps (φ z c))) := by
    unfold JdBlock
    rw [hlow_sum]
  have hval : (7 : ℚ) + 17 * (49 / 64) * (15 - 1 / 3) = 9499 / 48 := by norm_num
  have hle1 : JdBlock φ 2 ≤ 7 + 17 * (49 / 64) * (15 - 1 / 3) := by
    rw [hJ]
    have hcoef : 0 ≤ 17 * (49 / 64 : ℚ) := by norm_num
    have hinside : 15 - ∑ c : Fin 15, highEnergy (fun z => eps (φ z c)) ≤ 15 - 1 / 3 := by
      linarith
    have := mul_le_mul_of_nonneg_left hinside hcoef
    linarith
  refine ⟨?_, ?_⟩
  · rwa [hval] at hle1
  · have hlt : (9499 / 48 : ℚ) < 202 := by norm_num
    linarith

/-- 187 位联合双射版总影响度法的精确算术（纸面推导的机检常数）。

记 `E_high = ∑_{s=0}^{16} ∑_{c=0}^{14} H(f_{s,c})`，则
`J_2 = 7 + (49/64)·(255 − E_high)`；总影响度法给 `E_high ≥ 51/185`，
故 `J_2 ≤ 597989/2960`；要排除 `J_2 > 202` 需 `E_high ≥ 15/49`；
精确差额 `15/49 − 51/185 = 276/9065`。 -/
theorem readout_joint_arithmetic :
    (7 : ℚ) + (49 / 64) * (255 - 51 / 185) = 597989 / 2960 ∧
    ((15 / 49 : ℚ) - 51 / 185) = 276 / 9065 ∧
    (7 : ℚ) + (49 / 64) * (255 - 15 / 49) = 202 ∧
    (202 : ℚ) < 597989 / 2960 ∧
    (9499 / 48 : ℚ) < 202 := by
  norm_num

end Readout

/- 便于入口与审计直接以 `MathlibEnv.V6R22.<name>` 引用主声明。 -/
export Readout (
  readout_systematic_J readout_systematic_J_low readout_systematic_J_mask
  readout_systematic_J_mask_low readout_systematic_degrees readout_systematic_support
  readout_systematic_recoverable readout_triple_J readout_triple_J_ge3 readout_triple_J_mask
  readout_triple_J_mask_ge3 readout_triple_degrees readout_triple_recoverable
  readout_triple_masks_match_generators readout_triple_generators_syndrome_zero
  readout_systematic_columns_zero readout_code_eq readout_J2_bound readout_J2_highEnergy
  readout_joint_arithmetic)

end MathlibEnv.V6R22
