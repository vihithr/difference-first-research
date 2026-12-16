/-
# MathlibEnv.Common

公共底座（Step 0）。所有 Track 模块 `import MathlibEnv.Common` 后共享这里的定义：

* 概率与信息论底座：`IsPMF`、`entropy`、`crossEntropy`、`klDiv`、`condEntropy`、
  `mutualInfo`、`pushforward`，以及核心引擎 `klDiv_subprob_nonneg`
  （次概率 Gibbs 不等式，允许 `∑ q ≤ 1`）。
* 组合差异与决策树底座：`DTree`、`evalDTree`、`depthDTree`、`pathList`、`pathLen`、
  `queriesOf`、`Certifies`、`certCost`、`ReconSet`、`ReconSetR`。

全部为有限、确定性、无 `sorry` 的形式化。熵以 bit 为单位：`Real.logb 2 x = log x / log 2`。
-/
import Mathlib

open Finset
open scoped BigOperators
open Classical

namespace MathlibEnv

/-! ## 1. 有限概率分布与信息量 -/

/-- 有限类型 `ι` 上的概率质量函数。 -/
structure IsPMF {ι : Type*} [Fintype ι] (p : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  sum_eq_one : ∑ i, p i = 1

/-- 有限类型 `ι × κ` 上的联合分布。 -/
structure IsJointPMF {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ι → κ → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ p x y
  sum_eq_one : ∑ x, ∑ y, p x y = 1

namespace IsPMF

variable {ι : Type*} [Fintype ι] {p : ι → ℝ}

theorem nonneg' (hp : IsPMF p) (i : ι) : 0 ≤ p i := hp.nonneg i

theorem sum_eq_one' (hp : IsPMF p) : ∑ i, p i = 1 := hp.sum_eq_one

/-- 概率单点的质量不超过 1。 -/
theorem le_one (hp : IsPMF p) (i : ι) : p i ≤ 1 := by
  have h := Finset.single_le_sum (f := p) (fun j _ => hp.nonneg j) (Finset.mem_univ i)
  simpa [hp.sum_eq_one] using h

end IsPMF

namespace IsJointPMF

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ι → κ → ℝ}

theorem nonneg' (hp : IsJointPMF p) (x : ι) (y : κ) : 0 ≤ p x y := hp.nonneg x y

theorem sum_eq_one' (hp : IsJointPMF p) : ∑ x, ∑ y, p x y = 1 := hp.sum_eq_one

end IsJointPMF

/-- 香农熵（bit）：`H(p) = -∑ p i * log₂ (p i)`。 -/
noncomputable def entropy {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  -∑ i, p i * Real.logb 2 (p i)

/-- 交叉熵（bit）：`H(p, q) = -∑ p i * log₂ (q i)`。 -/
noncomputable def crossEntropy {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  -∑ i, p i * Real.logb 2 (q i)

/-- 相对熵（KL 散度，bit）：`D(p ‖ q) = ∑ p i * log₂ (p i / q i)`。 -/
noncomputable def klDiv {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ i, p i * Real.logb 2 (p i / q i)

/-- 期望：`E_p[f] = ∑ p i * f i`。 -/
noncomputable def expect {ι : Type*} [Fintype ι] (p : ι → ℝ) (f : ι → ℝ) : ℝ :=
  ∑ i, p i * f i

/-- `p` 在 `g` 下的前推分布（像分布）。 -/
noncomputable def pushforward {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (p : ι → ℝ) (g : ι → κ) : κ → ℝ :=
  fun y => ∑ x, if g x = y then p x else 0

theorem pushforward_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (p : ι → ℝ) (g : ι → κ) (hp : ∀ i, 0 ≤ p i) (y : κ) :
    0 ≤ pushforward p g y :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hp x; exact le_refl 0]

theorem pushforward_sum {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : ι → ℝ) (g : ι → κ) :
    ∑ y, pushforward p g y = ∑ x, p x := by
  unfold pushforward
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq]
  simp

theorem pushforward_isPMF {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {p : ι → ℝ} (g : ι → κ) (hp : IsPMF p) : IsPMF (pushforward p g) where
  nonneg := pushforward_nonneg p g hp.nonneg
  sum_eq_one := by rw [pushforward_sum, hp.sum_eq_one]

/-! ## 2. 核心引擎：次概率 Gibbs 不等式 -/

/-- KL 散度写成 `-(∑ p ln(q/p)) / ln 2`，只需要「`p i ≠ 0` 处 `q i > 0`」。 -/
theorem klDiv_eq_neg_log_sum {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hqpos : ∀ i, p i ≠ 0 → 0 < q i) :
    klDiv p q = -(∑ i, p i * Real.log (q i / p i)) / Real.log 2 := by
  have hterm2 : ∀ i, p i * Real.logb 2 (p i / q i) =
      -(p i * Real.log (q i / p i)) / Real.log 2 := by
    intro i
    by_cases hp0 : p i = 0
    · simp [hp0, Real.logb, Real.log_zero]
    · have hq := hqpos i hp0
      rw [Real.logb, Real.log_div hp0 hq.ne', Real.log_div hq.ne' hp0]
      ring
  unfold klDiv
  rw [Finset.sum_congr rfl (fun i _ => hterm2 i), ← Finset.sum_div, Finset.sum_neg_distrib]

/-- **核心引擎 1（次概率 Gibbs 不等式）**：若 `p` 是概率分布、`q ≥ 0`、`p` 的支撑上
`q > 0`，且只有 `∑ q ≤ 1`（无需等于 1），则 `0 ≤ D(p ‖ q)`。 -/
theorem klDiv_subprob_nonneg {ι : Type*} [Fintype ι] (p q : ι → ℝ) (hp : IsPMF p)
    (hq0 : ∀ i, 0 ≤ q i) (hqpos : ∀ i, p i ≠ 0 → 0 < q i)
    (hqsum : ∑ i, q i ≤ 1) : 0 ≤ klDiv p q := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ i, p i * Real.log (q i / p i) ≤
      (if p i = 0 then (0 : ℝ) else q i) - p i := by
    intro i
    by_cases hp0 : p i = 0
    · simp [hp0]
    · have hppos : 0 < p i := lt_of_le_of_ne (hp.nonneg i) (Ne.symm hp0)
      have h1 := Real.log_le_sub_one_of_pos (div_pos (hqpos i hp0) hppos)
      have h2 := mul_le_mul_of_nonneg_left h1 (hp.nonneg i)
      have h3 : p i * (q i / p i - 1) = (if p i = 0 then (0 : ℝ) else q i) - p i := by
        rw [ite_eq_right hp0]
        field_simp [hppos.ne']
      rwa [h3] at h2
  have hsum_le : ∑ i, p i * Real.log (q i / p i) ≤
      ∑ i, ((if p i = 0 then (0 : ℝ) else q i) - p i) :=
    Finset.sum_le_sum fun i _ => hterm i
  have hsum_le_zero : ∑ i, ((if p i = 0 then (0 : ℝ) else q i) - p i) ≤ 0 := by
    rw [Finset.sum_sub_distrib]
    have hle : ∑ i, (if p i = 0 then (0 : ℝ) else q i) ≤ ∑ i, q i := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hp0 : p i = 0
      · rw [ite_eq_left hp0]; exact hq0 i
      · rw [ite_eq_right hp0]
    linarith [hp.sum_eq_one]
  rw [klDiv_eq_neg_log_sum p q hqpos]
  apply div_nonneg _ hlog2.le
  linarith

/-- 满概率版 Gibbs 不等式：`q` 也是概率分布时 `0 ≤ D(p ‖ q)`。 -/
theorem klDiv_nonneg {ι : Type*} [Fintype ι] (p q : ι → ℝ) (hp : IsPMF p) (hq : IsPMF q)
    (hqpos : ∀ i, p i ≠ 0 → 0 < q i) : 0 ≤ klDiv p q :=
  klDiv_subprob_nonneg p q hp hq.nonneg hqpos (le_of_eq hq.sum_eq_one)

/-- 交叉熵 = 熵 + KL。 -/
theorem crossEntropy_eq_entropy_add_kl {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hqpos : ∀ i, p i ≠ 0 → 0 < q i) :
    crossEntropy p q = entropy p + klDiv p q := by
  have hterm : ∀ i, p i * Real.logb 2 (p i / q i) =
      p i * Real.logb 2 (p i) - p i * Real.logb 2 (q i) := by
    intro i
    by_cases hp0 : p i = 0
    · simp [hp0, Real.logb, Real.log_zero]
    · have hq := hqpos i hp0
      rw [Real.logb_div hp0 hq.ne', mul_sub]
  have hsum : (∑ i, p i * Real.logb 2 (p i / q i)) =
      (∑ i, p i * Real.logb 2 (p i)) - ∑ i, p i * Real.logb 2 (q i) := by
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib]
  unfold crossEntropy entropy klDiv
  rw [hsum]
  ring

/-- 熵非负：任意概率分布 `0 ≤ H(p)`。 -/
theorem entropy_nonneg {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : IsPMF p) :
    0 ≤ entropy p := by
  unfold entropy
  rw [neg_nonneg]
  refine Finset.sum_nonpos fun i _ => ?_
  rcases eq_or_lt_of_le (hp.nonneg i) with h0 | hpos
  · rw [← h0]
    simp [Real.logb, Real.log_zero]
  · exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos)
      (Real.logb_nonpos (by norm_num) (le_of_lt hpos) (hp.le_one i))

/-- 均匀分布是概率分布。 -/
theorem isPMF_uniform {ι : Type*} [Fintype ι] [Nonempty ι] :
    IsPMF (fun _ : ι => ((Fintype.card ι : ℝ))⁻¹) where
  nonneg _ := by positivity
  sum_eq_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    field_simp

/-- 熵的上界（约束在全体 `ι` 上）：`H(p) ≤ log₂ |ι|`。 -/
theorem entropy_le_log_card {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : IsPMF p) :
    entropy p ≤ Real.logb 2 (Fintype.card ι) := by
  have hne : Nonempty ι := by
    rw [← Finset.univ_nonempty_iff, Finset.nonempty_iff_ne_empty]
    intro hempty
    have hzero : (∑ i, p i) = 0 := by simp [hempty]
    rw [hp.sum_eq_one] at hzero
    exact one_ne_zero hzero
  haveI := hne
  set c : ℝ := (Fintype.card ι : ℝ) with hc
  have hcpos : 0 < c := by rw [hc]; exact_mod_cast Fintype.card_pos
  have hu : IsPMF (fun _ : ι => c⁻¹) := isPMF_uniform
  have hqpos : ∀ i, p i ≠ 0 → 0 < c⁻¹ := fun _ _ => inv_pos.mpr hcpos
  have hle : entropy p ≤ crossEntropy p (fun _ : ι => c⁻¹) := by
    rw [crossEntropy_eq_entropy_add_kl p _ hqpos]
    have := klDiv_nonneg p (fun _ : ι => c⁻¹) hp hu hqpos
    linarith
  have hce : crossEntropy p (fun _ : ι => c⁻¹) = Real.logb 2 c := by
    unfold crossEntropy
    have hconst : ∀ i, p i * Real.logb 2 (c⁻¹) = -(p i * Real.logb 2 c) := by
      intro i
      rw [Real.logb_inv]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hconst i), Finset.sum_neg_distrib,
      ← Finset.sum_mul, hp.sum_eq_one]
    ring
  rw [hce] at hle
  exact hle

/-- KL 为零当且仅当 `q` 在 `p` 的支撑上与 `p` 一致。 -/
theorem klDiv_eq_zero_iff {ι : Type*} [Fintype ι] (p q : ι → ℝ) (hp : IsPMF p)
    (hq : IsPMF q) (hqpos : ∀ i, p i ≠ 0 → 0 < q i) :
    klDiv p q = 0 ↔ ∀ i, p i ≠ 0 → p i = q i := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ i, p i * Real.log (q i / p i) ≤
      (if p i = 0 then (0 : ℝ) else q i) - p i := by
    intro i
    by_cases hp0 : p i = 0
    · simp [hp0]
    · have hppos : 0 < p i := lt_of_le_of_ne (hp.nonneg i) (Ne.symm hp0)
      have h1 := Real.log_le_sub_one_of_pos (div_pos (hqpos i hp0) hppos)
      have h2 := mul_le_mul_of_nonneg_left h1 (hp.nonneg i)
      have h3 : p i * (q i / p i - 1) = (if p i = 0 then (0 : ℝ) else q i) - p i := by
        rw [ite_eq_right hp0]
        field_simp [hppos.ne']
      rwa [h3] at h2
  have hsum_le : ∑ i, p i * Real.log (q i / p i) ≤
      ∑ i, ((if p i = 0 then (0 : ℝ) else q i) - p i) :=
    Finset.sum_le_sum fun i _ => hterm i
  have hupper_zero : ∑ i, ((if p i = 0 then (0 : ℝ) else q i) - p i) ≤ 0 := by
    rw [Finset.sum_sub_distrib]
    have hle : ∑ i, (if p i = 0 then (0 : ℝ) else q i) ≤ ∑ i, q i := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hp0 : p i = 0
      · rw [ite_eq_left hp0]; exact hq.nonneg i
      · rw [ite_eq_right hp0]
    linarith [hp.sum_eq_one, hq.sum_eq_one]
  constructor
  · intro hKL i hi
    by_contra hne
    have hppos : 0 < p i := lt_of_le_of_ne (hp.nonneg i) (Ne.symm hi)
    have hstrict : p i * Real.log (q i / p i) <
        (if p i = 0 then (0 : ℝ) else q i) - p i := by
      rw [ite_eq_right hi]
      have h1 := Real.log_lt_sub_one_of_pos (div_pos (hqpos i hi) hppos)
        (fun h => hne (((div_eq_one_iff_eq hppos.ne').mp h).symm))
      have h2 := mul_lt_mul_of_pos_left h1 hppos
      have h3 : p i * (q i / p i - 1) = q i - p i := by
        field_simp [hppos.ne']
      rwa [h3] at h2
    have hsumlt : ∑ j, p j * Real.log (q j / p j) <
        ∑ j, ((if p j = 0 then (0 : ℝ) else q j) - p j) :=
      Finset.sum_lt_sum (fun j _ => hterm j) ⟨i, Finset.mem_univ i, hstrict⟩
    have hzero : (∑ j, p j * Real.log (q j / p j)) = 0 := by
      have hlog2ne : Real.log 2 ≠ 0 := hlog2.ne'
      rw [klDiv_eq_neg_log_sum p q hqpos] at hKL
      simp only [neg_div, neg_eq_zero] at hKL
      simpa [hlog2ne] using hKL
    linarith
  · intro hEq
    rw [klDiv_eq_neg_log_sum p q hqpos]
    have hzero : ∑ i, p i * Real.log (q i / p i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : p i = 0
      · simp [hi]
      · have hqi : p i = q i := hEq i hi
        rw [← hqi, div_self hi, Real.log_one, mul_zero]
    rw [hzero, neg_zero, zero_div]

/-- 交叉熵 ≥ 熵（满概率 `q`）。 -/
theorem entropy_le_crossEntropy {ι : Type*} [Fintype ι] (p q : ι → ℝ) (hp : IsPMF p)
    (hq : IsPMF q) (hqpos : ∀ i, p i ≠ 0 → 0 < q i) : entropy p ≤ crossEntropy p q := by
  rw [crossEntropy_eq_entropy_add_kl p q hqpos]
  have := klDiv_nonneg p q hp hq hqpos
  linarith

/-! ## 3. 联合分布、条件熵与互信息 -/

/-- `X` 的边缘分布。 -/
noncomputable def margX {ι κ : Type*} [Fintype κ] (p : ι → κ → ℝ) : ι → ℝ :=
  fun x => ∑ y, p x y

/-- `Y` 的边缘分布。 -/
noncomputable def margY {ι κ : Type*} [Fintype ι] (p : ι → κ → ℝ) : κ → ℝ :=
  fun y => ∑ x, p x y

/-- 联合熵 `H(X, Y)`。 -/
noncomputable def jointEntropy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → κ → ℝ) : ℝ :=
  entropy (fun z : ι × κ => p z.1 z.2)

/-- 条件熵 `H(Y | X) = H(X, Y) - H(X) = -∑ p(x,y) log₂ (p(x,y) / p(x))`。 -/
noncomputable def condEntropy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → κ → ℝ) : ℝ :=
  -∑ x, ∑ y, p x y * Real.logb 2 (p x y / (∑ y', p x y'))

/-- 互信息 `I(X; Y) = H(X) + H(Y) - H(X,Y)`。 -/
noncomputable def mutualInfo {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → κ → ℝ) : ℝ :=
  entropy (margX p) + entropy (margY p) - jointEntropy p

theorem margX_isPMF {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ι → κ → ℝ}
    (hp : IsJointPMF p) : IsPMF (margX p) where
  nonneg x := Finset.sum_nonneg fun y _ => hp.nonneg x y
  sum_eq_one := by
    unfold margX
    exact hp.sum_eq_one

theorem margY_isPMF {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ι → κ → ℝ}
    (hp : IsJointPMF p) : IsPMF (margY p) where
  nonneg y := Finset.sum_nonneg fun x _ => hp.nonneg x y
  sum_eq_one := by
    unfold margY
    rw [Finset.sum_comm]
    exact hp.sum_eq_one

/-! ## 4. 决策树底座 -/

universe u

/-- 深度为 `n`、叶值在 `γ` 的二叉决策树（内点查询 `Fin n` 的一个坐标）。 -/
inductive DTree (n : ℕ) (γ : Type u) : Type u where
  | leaf (v : γ) : DTree n γ
  | node (i : Fin n) (t0 t1 : DTree n γ) : DTree n γ

namespace DTree

variable {n : ℕ} {γ : Type u}

/-- 沿输入 `x` 求值。 -/
def eval : DTree n γ → (Fin n → Bool) → γ
  | .leaf v, _ => v
  | .node i t0 t1, x => if x i then eval t1 x else eval t0 x

/-- 决策树深度（最长根—叶查询数）。 -/
def depth : DTree n γ → ℕ
  | .leaf _ => 0
  | .node _ t0 t1 => 1 + max (depth t0) (depth t1)

/-- 沿输入 `x` 的查询序列（按顺序，含重复）。 -/
def path : DTree n γ → (Fin n → Bool) → List (Fin n)
  | .leaf _, _ => []
  | .node i t0 t1, x => i :: (if x i then path t1 x else path t0 x)

/-- 沿输入 `x` 的查询次数（即路径长度）。 -/
def pathLen (t : DTree n γ) (x : Fin n → Bool) : ℕ := (path t x).length

/-- 沿输入 `x` 实际被查询的坐标集合。 -/
def queries (t : DTree n γ) (x : Fin n → Bool) : Finset (Fin n) := (path t x).toFinset

/-- 所有叶子的深度表（按叶子枚举、含重数）。 -/
def leafDepths : DTree n γ → List ℕ
  | .leaf _ => [0]
  | .node _ t0 t1 => (leafDepths t0).map (· + 1) ++ (leafDepths t1).map (· + 1)

@[simp] theorem eval_leaf (v : γ) (x : Fin n → Bool) : eval (.leaf v : DTree n γ) x = v := rfl
@[simp] theorem eval_node (i : Fin n) (t0 t1 : DTree n γ) (x : Fin n → Bool) :
    eval (.node i t0 t1) x = if x i then eval t1 x else eval t0 x := rfl
@[simp] theorem depth_leaf (v : γ) : depth (.leaf v : DTree n γ) = 0 := rfl
@[simp] theorem depth_node (i : Fin n) (t0 t1 : DTree n γ) :
    depth (.node i t0 t1) = 1 + max (depth t0) (depth t1) := rfl
@[simp] theorem path_leaf (v : γ) (x : Fin n → Bool) : path (.leaf v : DTree n γ) x = [] := rfl
@[simp] theorem path_node (i : Fin n) (t0 t1 : DTree n γ) (x : Fin n → Bool) :
    path (.node i t0 t1) x = i :: (if x i then path t1 x else path t0 x) := rfl
@[simp] theorem pathLen_leaf (v : γ) (x : Fin n → Bool) : pathLen (.leaf v : DTree n γ) x = 0 := rfl
@[simp] theorem pathLen_node (i : Fin n) (t0 t1 : DTree n γ) (x : Fin n → Bool) :
    pathLen (.node i t0 t1) x = 1 + (if x i then pathLen t1 x else pathLen t0 x) := by
  unfold pathLen
  rw [path_node]
  by_cases hx : x i <;> simp [hx] <;> omega
@[simp] theorem leafDepths_leaf (v : γ) : leafDepths (.leaf v : DTree n γ) = [0] := rfl
@[simp] theorem leafDepths_node (i : Fin n) (t0 t1 : DTree n γ) :
    leafDepths (.node i t0 t1) = (leafDepths t0).map (· + 1) ++ (leafDepths t1).map (· + 1) :=
  rfl

theorem queries_card_le_pathLen (t : DTree n γ) (x : Fin n → Bool) :
    (queries t x).card ≤ pathLen t x :=
  List.toFinset_card_le _

/-- 路径长度不超过树深度。 -/
theorem pathLen_le_depth (t : DTree n γ) (x : Fin n → Bool) : pathLen t x ≤ depth t := by
  induction t with
  | leaf v => simp
  | node i t0 t1 ih0 ih1 =>
    rw [pathLen_node, depth_node]
    by_cases hx : x i
    · rw [ite_eq_left hx]
      have := le_trans ih1 (le_max_right (depth t0) (depth t1))
      omega
    · rw [ite_eq_right hx]
      have := le_trans ih0 (le_max_left (depth t0) (depth t1))
      omega

/-- 若 `y` 与 `x` 在 `t` 沿 `x` 的整条查询路径上一致，则求值相同。 -/
theorem eval_eq_of_agree (t : DTree n γ) {x y : Fin n → Bool}
    (h : ∀ i ∈ path t x, y i = x i) : eval t y = eval t x := by
  induction t with
  | leaf v => simp
  | node i t0 t1 ih0 ih1 =>
    have hi : y i = x i := h i (by simp)
    rw [eval_node, eval_node, hi]
    by_cases hx : x i
    · rw [ite_eq_left hx, ite_eq_left hx]
      refine ih1 fun j hj => h j ?_
      rw [path_node, ite_eq_left hx]
      exact List.mem_cons_of_mem i hj
    · rw [ite_eq_right hx, ite_eq_right hx]
      refine ih0 fun j hj => h j ?_
      rw [path_node, ite_eq_right hx]
      exact List.mem_cons_of_mem i hj

theorem list_sum_map_shift (l : List ℕ) :
    ((l.map (fun d => (1 / 2 : ℝ) ^ (d + 1))).sum) =
      (1 / 2) * ((l.map (fun d => (1 / 2 : ℝ) ^ d)).sum) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hshift : (1 / 2 : ℝ) ^ (a + 1) = (1 / 2) * (1 / 2 : ℝ) ^ a := by
      rw [pow_succ]; ring
    simp only [List.map_cons, List.sum_cons, ih, hshift]
    ring

/-- 二元树叶深度满足精确 Kraft 等式 `∑_leaf 2^{-depth} = 1`。 -/
theorem kraft_sum_leafDepths (t : DTree n γ) :
    ((leafDepths t).map (fun d => (1 / 2 : ℝ) ^ d)).sum = 1 := by
  induction t with
  | leaf v => simp
  | node i t0 t1 ih0 ih1 =>
    simp only [leafDepths_node, List.map_append, List.sum_append, List.map_map]
    change ((List.map (fun d => (1 / 2 : ℝ) ^ (d + 1)) t0.leafDepths).sum +
        (List.map (fun d => (1 / 2 : ℝ) ^ (d + 1)) t1.leafDepths).sum) = 1
    rw [list_sum_map_shift, list_sum_map_shift, ih0, ih1]
    ring

end DTree

/-! ## 5. 证书与证书成本 -/

/-- `S` 是 `g` 在点 `x` 处的一个证书：任何与 `x` 在 `S` 上一致的输入都取同一输出。 -/
def Certifies {n : ℕ} {γ : Type*} (g : (Fin n → Bool) → γ) (x : Fin n → Bool)
    (S : Finset (Fin n)) : Prop :=
  ∀ y, (∀ i ∈ S, y i = x i) → g y = g x

/-- 全集总是证书。 -/
theorem certifies_univ {n : ℕ} {γ : Type*} (g : (Fin n → Bool) → γ) (x : Fin n → Bool) :
    Certifies g x Finset.univ := by
  intro y hy
  have hxy : y = x := funext fun i => hy i (Finset.mem_univ i)
  rw [hxy]

/-- 若决策树 `t` 计算 `g`，则沿 `x` 的查询集是 `g` 在 `x` 处的证书。 -/
theorem certifies_queries_of_computes {n : ℕ} {γ : Type*} (t : DTree n γ)
    (g : (Fin n → Bool) → γ) (ht : ∀ x, t.eval x = g x) (x : Fin n → Bool) :
    Certifies g x (t.queries x) := by
  intro y hy
  have hpath : ∀ i ∈ t.path x, y i = x i := fun i hi =>
    hy i (List.mem_toFinset.mpr hi)
  rw [← ht y, ← ht x, DTree.eval_eq_of_agree t hpath]

/-- 所有可能证书的规模集合。 -/
noncomputable def certCardSet {n : ℕ} {γ : Type*} (g : (Fin n → Bool) → γ)
    (x : Fin n → Bool) : Finset ℕ := by
  classical
  exact (Finset.univ.filter (fun S : Finset (Fin n) => Certifies g x S)).image Finset.card

theorem certCardSet_nonempty {n : ℕ} {γ : Type*} (g : (Fin n → Bool) → γ)
    (x : Fin n → Bool) : (certCardSet g x).Nonempty := by
  classical
  unfold certCardSet
  exact ⟨Finset.univ.card, Finset.mem_image.mpr
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, certifies_univ g x⟩, rfl⟩⟩

/-- 点态最小证书规模 `certCost g x`。 -/
noncomputable def certCost {n : ℕ} {γ : Type*} (g : (Fin n → Bool) → γ)
    (x : Fin n → Bool) : ℕ :=
  (certCardSet g x).min' (certCardSet_nonempty g x)

theorem certCost_mem {n : ℕ} {γ : Type*} (g : (Fin n → Bool) → γ) (x : Fin n → Bool) :
    certCost g x ∈ certCardSet g x :=
  Finset.min'_mem _ _

/-- 任何证书的规模都不小于 `certCost`。 -/
theorem certCost_le_of_certifies {n : ℕ} {γ : Type*} (g : (Fin n → Bool) → γ)
    (x : Fin n → Bool) {S : Finset (Fin n)} (h : Certifies g x S) :
    certCost g x ≤ S.card := by
  classical
  refine Finset.min'_le _ _ ?_
  exact Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

/-- 存在一个达到 `certCost` 规模的证书。 -/
theorem certCost_spec {n : ℕ} {γ : Type*} (g : (Fin n → Bool) → γ) (x : Fin n → Bool) :
    ∃ S : Finset (Fin n), Certifies g x S ∧ S.card = certCost g x := by
  classical
  rcases Finset.mem_image.mp (certCost_mem g x) with ⟨S, hS, hcard⟩
  exact ⟨S, (Finset.mem_filter.mp hS).2, hcard⟩

/-- 证书成本不超过维数 `n`。 -/
theorem certCost_le_n {n : ℕ} {γ : Type*} (g : (Fin n → Bool) → γ) (x : Fin n → Bool) :
    certCost g x ≤ n := by
  have h := certCost_le_of_certifies g x (certifies_univ g x)
  simpa using h

/-! ## 6. 重构集（语义闭包）与 Moore 闭包算子 -/

/-- 观察族 `J` 下约束整体 `W` 的语义重构集 `Ŵ_J`：与 `W` 中某点在每个 `S ∈ J` 上一致。 -/
def ReconSet {n : ℕ} (W : Set (Fin n → Bool)) (J : Set (Finset (Fin n))) :
    Set (Fin n → Bool) :=
  {x | ∃ w ∈ W, ∀ S ∈ J, ∀ i ∈ S, x i = w i}

/-- 只用大小 ≤ `r` 的观察集时的重构集 `Ŵ_r`。 -/
def ReconSetR {n : ℕ} (W : Set (Fin n → Bool)) (r : ℕ) : Set (Fin n → Bool) :=
  ReconSet W {S | S.card ≤ r}

/-- 扩张性：`W ⊆ Ŵ_J`。 -/
theorem subset_ReconSet {n : ℕ} (W : Set (Fin n → Bool)) (J : Set (Finset (Fin n))) :
    W ⊆ ReconSet W J := by
  intro x hx
  exact ⟨x, hx, fun S _ i _ => rfl⟩

/-- 对 `W` 单调。 -/
theorem ReconSet_mono {n : ℕ} {W₁ W₂ : Set (Fin n → Bool)} (h : W₁ ⊆ W₂)
    (J : Set (Finset (Fin n))) : ReconSet W₁ J ⊆ ReconSet W₂ J := by
  rintro x ⟨w, hw, hag⟩
  exact ⟨w, h hw, hag⟩

/-- 对观察族 `J` 反单调。 -/
theorem ReconSet_anti {n : ℕ} (W : Set (Fin n → Bool)) {J₁ J₂ : Set (Finset (Fin n))}
    (h : J₂ ⊆ J₁) : ReconSet W J₁ ⊆ ReconSet W J₂ := by
  rintro x ⟨w, hw, hag⟩
  exact ⟨w, hw, fun S hS => hag S (h hS)⟩

/-- 幂等性：`Ŵ̂_J = Ŵ_J`（Moore 闭包算子的核心性质）。 -/
theorem ReconSet_idem {n : ℕ} (W : Set (Fin n → Bool)) (J : Set (Finset (Fin n))) :
    ReconSet (ReconSet W J) J = ReconSet W J := by
  apply le_antisymm
  · rintro x ⟨w, ⟨v, hv, hagv⟩, hagx⟩
    exact ⟨v, hv, fun S hS i hi => (hagx S hS i hi).trans (hagv S hS i hi)⟩
  · exact subset_ReconSet (ReconSet W J) J

/-- `Ŵ_r` 对 `W` 单调。 -/
theorem ReconSetR_mono {n : ℕ} {W₁ W₂ : Set (Fin n → Bool)} (h : W₁ ⊆ W₂) (r : ℕ) :
    ReconSetR W₁ r ⊆ ReconSetR W₂ r :=
  ReconSet_mono h _

/-- `Ŵ_r` 对 `r` 反单调。 -/
theorem ReconSetR_anti {n : ℕ} (W : Set (Fin n → Bool)) {r₁ r₂ : ℕ} (h : r₂ ≤ r₁) :
    ReconSetR W r₁ ⊆ ReconSetR W r₂ := by
  unfold ReconSetR
  exact ReconSet_anti W fun S hS => le_trans hS h

/-- 带存在性规格：`Ŵ_r = W` 当且仅当每个 `W` 外的点都能被某个 ≤ r 的观察集排除。 -/
theorem mem_ReconSetR_iff {n : ℕ} (W : Set (Fin n → Bool)) (r : ℕ) (x : Fin n → Bool) :
    x ∈ ReconSetR W r ↔ ∃ w ∈ W, ∀ S : Finset (Fin n), S.card ≤ r → ∀ i ∈ S, x i = w i := by
  unfold ReconSetR ReconSet
  constructor
  · rintro ⟨w, hw, hag⟩
    exact ⟨w, hw, fun S hS => hag S hS⟩
  · rintro ⟨w, hw, hag⟩
    exact ⟨w, hw, fun S hS => hag S hS⟩

end MathlibEnv

