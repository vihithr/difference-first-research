/-
# MathlibEnv.V6R23.ReadoutBridge

R23 P0-A 可选真实读头桥（PLAN §A.3.2）：对 R22 原固定分块机，证明

  `∑_{m=1}^{269} sup_{h_m} E[2 S_m h_m - h_m²] = J_d`

其中读头按相位 `j = 0..14` 免费选择，相位 `j` 的读头是关于 187 个队列符号位
（队列标签 `a` 经 `Φ.symm` 表示为 `Fin 187 → Bool`）和 `j` 个前缀符号位的
实多线性多项式，总次数 `≤ d`（`d ≥ 1`）。

本文件分三层：
1. **单立方体正交投影**（`WalshPolyLE` / `truncWalsh` / `sup_walshPolyLE`）：
   对任意有限立方体 `{0,1}^N` 与任意函数 `f`，次数 ≤ d 的多线性多项式读头
   `h` 的得分 `E[2 f h - h²]` 以 `lowEnergyD f d` 为上界，且截断 Walsh 多项式
   `truncWalsh f d` 达到上确界。
2. **相位读头类**（`ReadheadLE d j`）：187 位队列符号位 + j 位前缀符号位的
   双块 Walsh 多项式，总次数 ≤ d；对前缀取条件平均仍为次数 ≤ d 的队列多项式。
3. **真实机器桥**（`bridge_sum_eq_JdJoint`）：用 `Queue.lean` 的平稳权 `π` 与
   `Profile.lean` 的真实读头递推 `g`（条件均值）及滞后公式，按相位条件化：
   前缀段每滞后给 1（共 `∑ j = 105`，平均 `7`）；队列段每个相位恰好列完
   255 个 `(slot, coordinate)` 各一次，坐标先乘 `7/8` 再平方，得
   `J_d = 7 + (49/64) · ∑_{slot,c} lowEnergyD f_{slot,c} d`。
   取 `Φ = JointCode.jointCodePhi` 时与 `JointCode.JdJoint d` 精确一致；
   `d ≥ 3` 时等于真实机器总得分 `Profile.sum_lam_eq = 12943/64`。

依赖：`MathlibEnv.V6R22.Queue`、`MathlibEnv.V6R22.Profile`、`MathlibEnv.V6R23.JointCode`。
不修改 R22、`JointCode.lean` 或入口。
-/
import MathlibEnv.V6R22.Queue
import MathlibEnv.V6R22.Profile
import MathlibEnv.V6R23.JointCode

set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R23

namespace ReadoutBridge

open MathlibEnv.V6R22
open MathlibEnv.V6R22.ReadoutJoint

/-! ## 1. 单立方体：Walsh 多项式、正交投影与截断 Walsh 上确界 -/

/-- 均匀期望 `E[g] = 2^{-N} ∑_x g(x)`（`ℚ` 值）。 -/
noncomputable def avg {N : ℕ} (g : (Fin N → Bool) → ℚ) : ℚ :=
  ((2 : ℚ) ^ N)⁻¹ * ∑ x : Fin N → Bool, g x

/-- 显式 Walsh 多项式：系数 `c S` 乘特征 `char S`。 -/
noncomputable def walshExp {N : ℕ} (c : Finset (Fin N) → ℚ)
    (x : Fin N → Bool) : ℚ :=
  ∑ S : Finset (Fin N), c S * char S x

/-- 次数 ≤ d 的实多线性多项式（显式 Walsh 展开，系数只在 `|S| ≤ d` 上非零）。 -/
def WalshPolyLE {N : ℕ} (d : ℕ) (h : (Fin N → Bool) → ℚ) : Prop :=
  ∃ c : Finset (Fin N) → ℚ,
    (∀ S : Finset (Fin N), d < S.card → c S = 0) ∧
    ∀ x : Fin N → Bool, h x = walshExp c x

/-- 截断 Walsh 多项式：保留 `|S| ≤ d` 的 Fourier 系数。 -/
noncomputable def truncWalsh {N : ℕ} (f : (Fin N → Bool) → ℚ) (d : ℕ) :
    (Fin N → Bool) → ℚ :=
  fun x => ∑ S : Finset (Fin N), if S.card ≤ d then fhat f S * char S x else 0

/-- 均匀期望的线性性。 -/
lemma avg_add {N : ℕ} (g h : (Fin N → Bool) → ℚ) :
    avg (fun x => g x + h x) = avg g + avg h := by
  unfold avg
  rw [← mul_add, ← Finset.sum_add_distrib]

lemma avg_mul_left {N : ℕ} (c : ℚ) (g : (Fin N → Bool) → ℚ) :
    avg (fun x => c * g x) = c * avg g := by
  unfold avg
  rw [← Finset.mul_sum (s := Finset.univ) (f := g) (a := c)]
  ring

lemma avg_neg {N : ℕ} (g : (Fin N → Bool) → ℚ) :
    avg (fun x => -g x) = - avg g := by
  unfold avg
  rw [show (∑ x : Fin N → Bool, -g x) = -∑ x, g x from by
    simpa using (Finset.sum_neg_distrib (s := Finset.univ) (f := g))]
  ring

lemma avg_sum {N : ℕ} {ι : Type*} (s : Finset ι) (g : ι → (Fin N → Bool) → ℚ) :
    avg (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, avg (g i) := by
  unfold avg
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

/-- 单个 Walsh 特征的平均。 -/
lemma avg_char {N : ℕ} (S : Finset (Fin N)) :
    avg (char S) = if S = ∅ then 1 else 0 := by
  unfold avg
  have hN : ((2 : ℚ) ^ N) ≠ 0 := pow_ne_zero N (by norm_num)
  have hsum : (∑ x : Fin N → Bool, char S x) = if S = ∅ then (2 : ℚ) ^ N else 0 := by
    rw [← chi_orthogonal S ∅]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [char_empty, mul_one]
  rw [hsum]
  by_cases h : S = ∅
  · rw [ite_eq_left h, ite_eq_left h, inv_mul_cancel₀ hN]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

lemma avg_const {N : ℕ} (c : ℚ) : avg (fun _ : Fin N → Bool => c) = c := by
  have h : (fun _ : Fin N → Bool => c) = fun x => c * char (∅ : Finset (Fin N)) x := by
    funext x
    simp [char_empty]
  rw [h, avg_mul_left, avg_char]
  simp

/-- 两个 Walsh 特征乘积的平均（正交性）。 -/
lemma avg_char_mul {N : ℕ} (S T : Finset (Fin N)) :
    avg (fun x => char S x * char T x) = if S = T then 1 else 0 := by
  unfold avg
  have hN : ((2 : ℚ) ^ N) ≠ 0 := pow_ne_zero N (by norm_num)
  rw [chi_orthogonal S T]
  by_cases h : S = T
  · rw [ite_eq_left h, ite_eq_left h, inv_mul_cancel₀ hN]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- `avg (f * char S) = fhat f S`。 -/
lemma avg_mul_char {N : ℕ} (f : (Fin N → Bool) → ℚ) (S : Finset (Fin N)) :
    avg (fun x => f x * char S x) = fhat f S := rfl

/-- Walsh 多项式与任意函数的内积：`E[f · h] = ∑_S c_S f̂(S)`。 -/
lemma avg_mul_walshExp {N : ℕ} (f : (Fin N → Bool) → ℚ)
    (c : Finset (Fin N) → ℚ) :
    avg (fun x => f x * walshExp c x) = ∑ S : Finset (Fin N), c S * fhat f S := by
  have h1 : (fun x : Fin N → Bool => f x * walshExp c x)
      = fun x => ∑ S : Finset (Fin N), c S * (f x * char S x) := by
    funext x
    unfold walshExp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    ring
  rw [h1, avg_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [avg_mul_left, avg_mul_char]

/-- Walsh 多项式的平方平均：`E[h²] = ∑_S c_S²`。 -/
lemma avg_walshExp_sq {N : ℕ} (c : Finset (Fin N) → ℚ) :
    avg (fun x => walshExp c x * walshExp c x)
      = ∑ S : Finset (Fin N), c S * c S := by
  have h1 : (fun x : Fin N → Bool => walshExp c x * walshExp c x)
      = fun x => ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
          c S * c T * (char S x * char T x) := by
    funext x
    unfold walshExp
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    ring
  rw [h1, avg_sum]
  have h2 : (∑ S : Finset (Fin N), avg (fun x : Fin N → Bool =>
        ∑ T : Finset (Fin N), c S * c T * (char S x * char T x)))
      = ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
          avg (fun x : Fin N → Bool => c S * c T * (char S x * char T x)) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    exact avg_sum Finset.univ _
  rw [h2]
  have h3 : ∀ S T : Finset (Fin N),
      avg (fun x : Fin N → Bool => c S * c T * (char S x * char T x))
        = if S = T then c S * c T else 0 := by
    intro S T
    rw [avg_mul_left, avg_char_mul]
    by_cases h : S = T <;> simp [h]
  simp_rw [h3]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hTS
    simp [hTS]
  · intro hS
    exact absurd (Finset.mem_univ S) hS

/-- 显式 Walsh 多项式在 `±1` 立方体上的均方能量上界：`E[h²] ≤ ∑_{|S|≤d} f̂²`（若 `c` 支撑在次数 ≤d）。 -/
lemma score_walshPolyLE_le {N d : ℕ} (f : (Fin N → Bool) → ℚ)
    (c : Finset (Fin N) → ℚ) (hc : ∀ S, d < S.card → c S = 0) :
    avg (fun x => 2 * f x * walshExp c x - walshExp c x ^ 2)
      ≤ ∑ S : Finset (Fin N), if S.card ≤ d then fhat f S ^ 2 else 0 := by
  have hscore : avg (fun x => 2 * f x * walshExp c x - walshExp c x ^ 2)
      = ∑ S : Finset (Fin N), (2 * c S * fhat f S - c S * c S) := by
    have h1 : (fun x : Fin N → Bool => 2 * f x * walshExp c x - walshExp c x ^ 2)
        = fun x => (2 * (f x * walshExp c x)) + (-(walshExp c x * walshExp c x)) := by
      funext x; ring
    rw [h1, avg_add, avg_mul_left, avg_neg, avg_walshExp_sq, avg_mul_walshExp]
    rw [Finset.mul_sum (s := Finset.univ) (f := fun S => c S * fhat f S) (a := 2)]
    rw [show -∑ S : Finset (Fin N), c S * c S = ∑ S, -(c S * c S) from
      (Finset.sum_neg_distrib (s := Finset.univ) (f := fun S => c S * c S)).symm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    ring
  rw [hscore]
  have hterm : ∀ S : Finset (Fin N),
      (2 * c S * fhat f S - c S * c S)
        = (if S.card ≤ d then fhat f S ^ 2 else 0)
          - (if S.card ≤ d then (fhat f S - c S) ^ 2 else 0) := by
    intro S
    by_cases hS : S.card ≤ d
    · rw [ite_eq_left hS, ite_eq_left hS]; ring
    · have hcS : c S = 0 := hc S (by omega)
      rw [ite_eq_right hS, ite_eq_right hS, hcS]; ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  have hnonneg : (0 : ℚ) ≤ ∑ S : Finset (Fin N),
      (if S.card ≤ d then (fhat f S - c S) ^ 2 else 0) := by
    refine Finset.sum_nonneg fun S _ => ?_
    by_cases hS : S.card ≤ d
    · rw [ite_eq_left hS]; exact sq_nonneg _
    · rw [ite_eq_right hS]
  linarith

/-- 截断 Walsh 系数。 -/
noncomputable def truncCoeff {N : ℕ} (f : (Fin N → Bool) → ℚ) (d : ℕ)
    (S : Finset (Fin N)) : ℚ :=
  if S.card ≤ d then fhat f S else 0

/-- 截断 Walsh 多项式就是系数为 `truncCoeff f d` 的显式 Walsh 多项式。 -/
lemma truncWalsh_eq_walshExp {N : ℕ} (f : (Fin N → Bool) → ℚ) (d : ℕ) :
    truncWalsh f d = walshExp (truncCoeff f d) := by
  funext x
  unfold truncWalsh walshExp truncCoeff
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S.card ≤ d <;> simp [hS]

/-- 截断 Walsh 多项式是次数 ≤ d 的多线性多项式。 -/
lemma walshPolyLE_truncWalsh {N : ℕ} (f : (Fin N → Bool) → ℚ) (d : ℕ) :
    WalshPolyLE d (truncWalsh f d) := by
  refine ⟨truncCoeff f d, ?_, ?_⟩
  · intro S hS
    unfold truncCoeff
    rw [ite_eq_right (by omega)]
  · intro x
    exact congrFun (truncWalsh_eq_walshExp f d) x

/-- 截断 Walsh 多项式的得分恰好等于低阶能量。 -/
lemma score_truncWalsh {N : ℕ} (f : (Fin N → Bool) → ℚ) (d : ℕ) :
    avg (fun x => 2 * f x * truncWalsh f d x - truncWalsh f d x ^ 2)
      = ∑ S : Finset (Fin N), if S.card ≤ d then fhat f S ^ 2 else 0 := by
  have hscore : avg (fun x => 2 * f x * truncWalsh f d x - truncWalsh f d x ^ 2)
      = ∑ S : Finset (Fin N), (2 * truncCoeff f d S * fhat f S
          - truncCoeff f d S * truncCoeff f d S) := by
    rw [truncWalsh_eq_walshExp]
    have h1 : (fun x : Fin N → Bool =>
          2 * f x * walshExp (truncCoeff f d) x - walshExp (truncCoeff f d) x ^ 2)
        = fun x => (2 * (f x * walshExp (truncCoeff f d) x))
            + (-(walshExp (truncCoeff f d) x * walshExp (truncCoeff f d) x)) := by
      funext x; ring
    rw [h1, avg_add, avg_mul_left, avg_neg, avg_walshExp_sq, avg_mul_walshExp]
    rw [Finset.mul_sum (s := Finset.univ)
      (f := fun S => truncCoeff f d S * fhat f S) (a := 2)]
    rw [show -∑ S : Finset (Fin N), truncCoeff f d S * truncCoeff f d S
        = ∑ S, -(truncCoeff f d S * truncCoeff f d S) from
      (Finset.sum_neg_distrib (s := Finset.univ)
        (f := fun S => truncCoeff f d S * truncCoeff f d S)).symm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    ring
  rw [hscore]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold truncCoeff
  by_cases hS : S.card ≤ d <;> simp [hS] <;> ring

/-- **单立方体上确界定理**：次数 ≤ d 的多线性多项式读头的最优得分是 `lowEnergyD f d`，
由截断 Walsh 多项式达到。 -/
theorem sup_walshPolyLE {N d : ℕ} (f : (Fin N → Bool) → ℚ) :
    (∀ h : (Fin N → Bool) → ℚ, WalshPolyLE d h →
      avg (fun x => 2 * f x * h x - h x ^ 2)
        ≤ ∑ S : Finset (Fin N), if S.card ≤ d then fhat f S ^ 2 else 0) ∧
    WalshPolyLE d (truncWalsh f d) ∧
    avg (fun x => 2 * f x * truncWalsh f d x - truncWalsh f d x ^ 2)
      = ∑ S : Finset (Fin N), if S.card ≤ d then fhat f S ^ 2 else 0 := by
  refine ⟨?_, walshPolyLE_truncWalsh f d, score_truncWalsh f d⟩

  intro h ⟨c, hc, hrep⟩
  have hh : h = walshExp c := funext hrep
  rw [hh]
  exact score_walshPolyLE_le f c hc

/-- 数乘线性：`lowEnergyD (c·f) d = c² · lowEnergyD f d`。 -/
lemma lowEnergyD_mul_left {N : ℕ} (c : ℚ) (f : (Fin N → Bool) → ℚ) (d : ℕ) :
    (∑ S : Finset (Fin N), if S.card ≤ d then fhat (fun x => c * f x) S ^ 2 else 0)
      = c ^ 2 * ∑ S : Finset (Fin N), if S.card ≤ d then fhat f S ^ 2 else 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [JointCode.fhat_mul_left]
  by_cases hS : S.card ≤ d <;> simp [hS] <;> ring

/-! ## 2. 相位读头类：187 位队列符号位 + j 位前缀符号位的多线性多项式 -/

/-- 相位 `j` 的读头：关于 187 位队列符号位与 `j` 位前缀符号位的实多线性多项式，
总次数 ≤ `d`（用双块 Walsh 展开显式表示）。 -/
def ReadheadLE (d : ℕ) (j : ℕ)
    (h : (Fin 187 → Bool) → (Fin j → Bool) → ℚ) : Prop :=
  ∃ c : Finset (Fin 187) → Finset (Fin j) → ℚ,
    (∀ S T, d < S.card + T.card → c S T = 0) ∧
    ∀ y w, h y w = ∑ S : Finset (Fin 187), ∑ T : Finset (Fin j),
      c S T * char S y * char T w

/-- 对前缀变量取平均：`h̄(y) = 2^{-j} ∑_w h(y,w)`。 -/
noncomputable def prefixAvg (j : ℕ)
    (h : (Fin 187 → Bool) → (Fin j → Bool) → ℚ) : (Fin 187 → Bool) → ℚ :=
  fun y => ((2 : ℚ) ^ j)⁻¹ * ∑ w : Fin j → Bool, h y w

/-- 对前缀取平均后仍是次数 ≤ `d` 的队列多项式。 -/
lemma walshPolyLE_prefixAvg {d j : ℕ} {h : (Fin 187 → Bool) → (Fin j → Bool) → ℚ}
    (hh : ReadheadLE d j h) :
    WalshPolyLE d (prefixAvg j h) := by
  obtain ⟨c, hc, hrep⟩ := hh
  refine ⟨fun S => c S ∅, ?_, ?_⟩
  · intro S hS
    exact hc S ∅ (by simpa using hS)
  · intro y
    unfold prefixAvg
    -- 展开 h 并对 w 求和；正交性只留 T = ∅
    have hsum : (∑ w : Fin j → Bool, h y w)
        = ∑ S : Finset (Fin 187), ∑ T : Finset (Fin j),
            c S T * char S y * (∑ w : Fin j → Bool, char T w) := by
      simp_rw [hrep y]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.mul_sum]
    rw [hsum]
    have hdist : ((2 : ℚ) ^ j)⁻¹ * (∑ S : Finset (Fin 187), ∑ T : Finset (Fin j),
          c S T * char S y * (∑ w : Fin j → Bool, char T w))
        = ∑ S : Finset (Fin 187), ∑ T : Finset (Fin j),
            c S T * char S y * (((2 : ℚ) ^ j)⁻¹ * ∑ w : Fin j → Bool, char T w) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      ring
    rw [hdist]
    have hchar : ∀ T : Finset (Fin j),
        ((2 : ℚ) ^ j)⁻¹ * (∑ w : Fin j → Bool, char T w)
          = if T = ∅ then 1 else 0 := by
      intro T
      exact avg_char (N := j) T
    simp_rw [hchar]
    have hinner : ∀ S : Finset (Fin 187),
        (∑ T : Finset (Fin j),
          c S T * char S y * (if T = ∅ then (1 : ℚ) else 0))
          = c S ∅ * char S y := by
      intro S
      rw [Finset.sum_eq_single (∅ : Finset (Fin j))]
      · simp
      · intro T _ hT
        simp [hT]
      · intro h
        exact absurd (Finset.mem_univ ∅) h
    simp_rw [hinner]
    rfl

/-- 队列 Walsh 多项式可提升为任意相位的读头（与前缀无关）。 -/
lemma readheadLE_of_walshPolyLE {d j : ℕ} {g : (Fin 187 → Bool) → ℚ}
    (hg : WalshPolyLE d g) :
    ReadheadLE d j (fun y _w => g y) := by
  obtain ⟨c, hc, hrep⟩ := hg
  refine ⟨fun S T => if T = ∅ then c S else 0, ?_, ?_⟩
  · intro S T hST
    by_cases hT : T = ∅
    · subst hT
      simp only [ite_true]
      exact hc S (by simpa using hST)
    · simp [hT]
  · intro y w
    have hinner : ∀ S : Finset (Fin 187),
        (∑ T : Finset (Fin j), (if T = ∅ then c S else 0) * char S y * char T w)
          = c S * char S y := by
      intro S
      rw [Finset.sum_eq_single (∅ : Finset (Fin j))]
      · simp [char_empty]
      · intro T _ hT
        simp [hT]
      · intro h
        exact absurd (Finset.mem_univ ∅) h
    simp_rw [hinner]
    exact hrep y

/-- 单点前缀特征读头：`h(y,w) = char {i} w` 是次数 1 的合法读头（`d ≥ 1`）。 -/
lemma readheadLE_char_prefix {d j : ℕ} (hd : 1 ≤ d) (i : Fin j) :
    ReadheadLE d j (fun _y w => char ({i} : Finset (Fin j)) w) := by
  refine ⟨fun S T => if S = ∅ ∧ T = {i} then 1 else 0, ?_, ?_⟩
  · intro S T hST
    by_cases h : S = ∅ ∧ T = {i}
    · rcases h with ⟨rfl, rfl⟩
      simp only [ite_true]
      have hcard : (∅ : Finset (Fin 187)).card + ({i} : Finset (Fin j)).card = 1 := by
        simp
      omega
    · simp [h]
  · intro y w
    have hinner : ∀ S : Finset (Fin 187),
        (∑ T : Finset (Fin j),
          (if S = ∅ ∧ T = {i} then (1 : ℚ) else 0) * char S y * char T w)
          = if S = ∅ then char ({i} : Finset (Fin j)) w else 0 := by
      intro S
      by_cases hS : S = ∅
      · subst hS
        rw [Finset.sum_eq_single ({i} : Finset (Fin j))]
        · simp [char_empty]
        · intro T _ hT
          simp [hT]
        · intro h
          exact absurd (Finset.mem_univ {i}) h
      · simp [hS]
    simp_rw [hinner]
    rw [Finset.sum_eq_single (∅ : Finset (Fin 187))]
    · simp [char_empty]
    · intro S _ hS
      simp [hS]
    · intro h
      exact absurd (Finset.mem_univ ∅) h

/-- 前缀立方体上：`E[H²] = (E H)² + E[(H - E H)²]`。 -/
lemma avg_sub_sq_eq {N : ℕ} (H : (Fin N → Bool) → ℚ) :
    avg (fun x => (H x - avg H) ^ 2)
      = avg (fun x => H x ^ 2) - (avg H) ^ 2 := by
  have h1 : (fun x : Fin N → Bool => (H x - avg H) ^ 2)
      = fun x => H x ^ 2 + (-(2 * avg H * H x)) + (avg H) ^ 2 := by
    funext x; ring
  rw [h1, avg_add, avg_add, avg_neg, avg_mul_left, avg_const]
  ring

/-- 前缀平均的方差恒等式：`E_w[H²] = (E_w H)² + E_w[(H - E_w H)²]`。 -/
lemma avg_sq_eq_sq_avg_add {N : ℕ} (H : (Fin N → Bool) → ℚ) :
    avg (fun x => H x ^ 2) = (avg H) ^ 2 + avg (fun x => (H x - avg H) ^ 2) := by
  have h := avg_sub_sq_eq H
  linarith

lemma avg_nonneg {N : ℕ} (g : (Fin N → Bool) → ℚ) (hg : ∀ x, 0 ≤ g x) :
    0 ≤ avg g := by
  unfold avg
  have hinv : (0 : ℚ) ≤ ((2 : ℚ) ^ N)⁻¹ := inv_nonneg.mpr (by positivity)
  exact mul_nonneg hinv (Finset.sum_nonneg fun x _ => hg x)

/-- 固定队列点 `y`、对前缀变量平均：读头得分不超过前缀平均读头的得分。 -/
lemma prefix_score_le {j : ℕ} (g : (Fin 187 → Bool) → ℚ)
    (h : (Fin 187 → Bool) → (Fin j → Bool) → ℚ) (y : Fin 187 → Bool) :
    ((2 : ℚ) ^ j)⁻¹ * ∑ w : Fin j → Bool,
        (2 * g y * h y w - h y w ^ 2)
      ≤ 2 * g y * prefixAvg j h y - (prefixAvg j h y) ^ 2 := by
  have hsplit : ((2 : ℚ) ^ j)⁻¹ * ∑ w : Fin j → Bool,
        (2 * g y * h y w - h y w ^ 2)
      = 2 * g y * prefixAvg j h y - avg (fun w => (h y w) ^ 2) := by
    unfold prefixAvg avg
    rw [Finset.sum_sub_distrib]
    have hlin : (∑ w : Fin j → Bool, 2 * g y * h y w)
        = 2 * g y * ∑ w : Fin j → Bool, h y w := by
      rw [Finset.mul_sum]
    rw [hlin]
    simp only
    ring
  have hvar : avg (fun w => (h y w) ^ 2)
      = (prefixAvg j h y) ^ 2 + avg (fun w => (h y w - prefixAvg j h y) ^ 2) := by
    have := avg_sq_eq_sq_avg_add (fun w : Fin j → Bool => h y w)
    simpa [prefixAvg, avg] using this
  have hnonneg : 0 ≤ avg (fun w : Fin j → Bool => (h y w - prefixAvg j h y) ^ 2) :=
    avg_nonneg _ (fun w => sq_nonneg _)
  rw [hsplit, hvar]
  linarith

/-! ## 3. 真实固定分块机：平稳律、相位条件化与前缀/队列分解 -/

lemma sum_cube_const {N : ℕ} (c : ℚ) :
    (∑ _x : Fin N → Bool, c) = (2 : ℚ) ^ N * c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun]
  simp only [Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

lemma avg_le_avg {N : ℕ} {g h : (Fin N → Bool) → ℚ} (hgh : ∀ x, g x ≤ h x) :
    avg g ≤ avg h := by
  unfold avg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hgh x)
    (inv_nonneg.mpr (by positivity))

/-- `Bool ↔ Fin 2` 的等价（用于把前缀位向量编码为 `Fin (2^j)`）。 -/
def boolFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i.val = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `j` 位前缀位向量与 `Fin (2^j)` 的等价。 -/
noncomputable def prefixEquiv (j : ℕ) : (Fin j → Bool) ≃ Fin (2 ^ j) :=
  (Equiv.piCongrRight (fun _ : Fin j => boolFin2)).trans
    (finFunctionFinEquiv (m := 2) (n := j))

lemma prefixEquiv_val (j : ℕ) (b : Fin j → Bool) :
    (prefixEquiv j b).val = ∑ i : Fin j, (if b i then 1 else 0) * 2 ^ i.val := by
  simp [prefixEquiv, boolFin2]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : b x <;> simp [h]

lemma prefixEquiv_symm_apply (j : ℕ) (w : Fin (2 ^ j)) (i : Fin j) :
    (prefixEquiv j).symm w i = decide ((w.val / 2 ^ i.val) % 2 = 1) := by
  simp [prefixEquiv, boolFin2]

/-- `prefixEquiv` 的二进制位提取：第 `i` 位恰好是 `b i`。 -/
lemma prefixEquiv_bit (j : ℕ) (b : Fin j → Bool) (i : Fin j) :
    decide (((prefixEquiv j b).val / 2 ^ i.val) % 2 = 1) = b i := by
  rw [← prefixEquiv_symm_apply j (prefixEquiv j b) i, Equiv.symm_apply_apply]

lemma prefixEquiv_digit (j : ℕ) (b : Fin j → Bool) (i : Fin j) :
    ((prefixEquiv j b).val / 2 ^ i.val) % 2 = 1 ↔ b i = true := by
  have hbit := prefixEquiv_bit j b i
  by_cases hb : b i = true
  · have hd : decide (((prefixEquiv j b).val / 2 ^ i.val) % 2 = 1) = true := by
      rw [hbit, hb]
    exact iff_of_true (of_decide_eq_true hd) hb
  · have hb' : b i = false := by
      cases h : b i <;> simp_all
    have hd : decide (((prefixEquiv j b).val / 2 ^ i.val) % 2 = 1) = false := by
      rw [hbit, hb']
    constructor
    · intro hh
      rw [decide_eq_true hh] at hd
      contradiction
    · intro hh
      exact absurd hh (by simp [hb'])

/-- 从 `Fin 187 → Bool` 读回队列标签（`Φ` 的逆）。 -/
def queueOf (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) (y : Fin 187 → Bool) : Queue :=
  Φ y

/-- 队列标签的 187 位表示。 -/
def queueBits (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) (a : Queue) : Fin 187 → Bool :=
  Φ.symm a

/-- 读头族在真实状态上的取值：队列经 `Φ.symm`、前缀经 `prefixEquiv.symm` 解释。 -/
noncomputable def evalFamily (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (h : ∀ j : Fin 15, (Fin 187 → Bool) → (Fin j.val → Bool) → ℚ) (q : Q) : ℚ :=
  h q.2.1 (Φ.symm q.1) ((prefixEquiv q.2.1.val).symm q.2.2)

/-- 相位 `j` 的读头类。 -/
def FamilyReadhead (d : ℕ)
    (h : ∀ j : Fin 15, (Fin 187 → Bool) → (Fin j.val → Bool) → ℚ) : Prop :=
  ∀ j : Fin 15, ReadheadLE d j.val (h j)

/-- 真实平稳律下、滞后 `m` 的读头得分 `E_π[2 g_m H - H²]`（逐状态求和形式）。 -/
noncomputable def scoreLag (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) (m : ℕ)
    (h : ∀ j : Fin 15, (Fin 187 → Bool) → (Fin j.val → Bool) → ℚ) : ℚ :=
  ∑ q : Q, MathlibEnv.V6R22.pi q *
    (2 * Profile.g m q * evalFamily Φ h q - (evalFamily Φ h q) ^ 2)

/-- 相位 `j` 条件化后的读头得分（关于队列 187 位与 `j` 位前缀的均匀平均）。 -/
noncomputable def phaseScore (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (j : Fin 15) (m : ℕ) (h : (Fin 187 → Bool) → (Fin j.val → Bool) → ℚ) : ℚ :=
  ((2 : ℚ) ^ 187)⁻¹ * ((2 : ℚ) ^ j.val)⁻¹ *
    ∑ y : Fin 187 → Bool, ∑ b : Fin j.val → Bool,
      (2 * Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) * h y b - h y b ^ 2)

/-- 平稳权在相位 `j` 处的值：`π(a,(j,w)) = 1/(15·2^187·2^j)`。 -/
lemma pi_apply_phase (a : Queue) (j : Fin 15) (w : Fin (2 ^ j.val)) :
    MathlibEnv.V6R22.pi (a, ⟨j, w⟩)
      = (1 / 15 : ℚ) * ((2 : ℚ) ^ 187)⁻¹ * ((2 : ℚ) ^ j.val)⁻¹ := by
  unfold MathlibEnv.V6R22.pi
  have h2048 : (2048 : ℚ) ^ 17 = (2 : ℚ) ^ 187 := by
    rw [show (2048 : ℚ) = 2 ^ 11 by norm_num, ← pow_mul]
  rw [h2048]
  push_cast
  have h2 : (2 : ℚ) ^ j.val ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2' : (2 : ℚ) ^ 187 ≠ 0 := pow_ne_zero _ (by norm_num)
  have h15 : (15 : ℚ) ≠ 0 := by norm_num
  field_simp

/-- 平稳律求和按相位/前缀/队列分层（前缀与队列独立均匀）。 -/
lemma sum_pi_mul_eq_layers (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) (F : Q → ℚ) :
    (∑ q : Q, MathlibEnv.V6R22.pi q * F q)
      = (1 / 15 : ℚ) * ∑ j : Fin 15, ((2 : ℚ) ^ 187)⁻¹ * ((2 : ℚ) ^ j.val)⁻¹ *
          ∑ y : Fin 187 → Bool, ∑ b : Fin j.val → Bool,
            F (Φ y, ⟨j, prefixEquiv j.val b⟩) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sigma]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hreindex : (∑ a : Queue, ∑ w : Fin (2 ^ j.val), F (a, ⟨j, w⟩))
      = ∑ y : Fin 187 → Bool, ∑ b : Fin j.val → Bool,
          F (Φ y, ⟨j, prefixEquiv j.val b⟩) := by
    have hq : (∑ a : Queue, ∑ w : Fin (2 ^ j.val), F (a, ⟨j, w⟩))
        = ∑ y : Fin 187 → Bool, ∑ w : Fin (2 ^ j.val), F (Φ y, ⟨j, w⟩) := by
      simpa using (Equiv.sum_comp Φ.symm (fun y : Fin 187 → Bool =>
        ∑ w : Fin (2 ^ j.val), F (Φ y, ⟨j, w⟩)))
    rw [hq]
    refine Finset.sum_congr rfl fun y _ => ?_
    exact (Equiv.sum_comp (prefixEquiv j.val)
      (fun w : Fin (2 ^ j.val) => F (Φ y, ⟨j, w⟩))).symm
  calc (∑ a : Queue, ∑ w : Fin (2 ^ j.val),
        MathlibEnv.V6R22.pi (a, ⟨j, w⟩) * F (a, ⟨j, w⟩))
      = ∑ a : Queue, ∑ w : Fin (2 ^ j.val),
          ((1 / 15 : ℚ) * ((2 : ℚ) ^ 187)⁻¹ * ((2 : ℚ) ^ j.val)⁻¹) * F (a, ⟨j, w⟩) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => ?_
        rw [pi_apply_phase]
      _ = ((1 / 15 : ℚ) * ((2 : ℚ) ^ 187)⁻¹ * ((2 : ℚ) ^ j.val)⁻¹) *
            ∑ a : Queue, ∑ w : Fin (2 ^ j.val), F (a, ⟨j, w⟩) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
      _ = (1 / 15 : ℚ) * (((2 : ℚ) ^ 187)⁻¹ * ((2 : ℚ) ^ j.val)⁻¹ *
            ∑ y : Fin 187 → Bool, ∑ b : Fin j.val → Bool,
              F (Φ y, ⟨j, prefixEquiv j.val b⟩)) := by
        rw [hreindex]; ring

/-- `scoreLag` 等于各相位得分按相位均匀（`1/15`）平均。 -/
lemma scoreLag_eq_layers (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) (m : ℕ)
    (h : ∀ j : Fin 15, (Fin 187 → Bool) → (Fin j.val → Bool) → ℚ) :
    scoreLag Φ m h = (1 / 15 : ℚ) * ∑ j : Fin 15, phaseScore Φ j m (h j) := by
  unfold scoreLag
  rw [sum_pi_mul_eq_layers Φ (fun q => 2 * Profile.g m q * evalFamily Φ h q
    - (evalFamily Φ h q) ^ 2)]
  have hinside : ∀ j : Fin 15,
      ((2 : ℚ) ^ 187)⁻¹ * ((2 : ℚ) ^ j.val)⁻¹ *
          ∑ y : Fin 187 → Bool, ∑ b : Fin j.val → Bool,
            (2 * Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) *
                evalFamily Φ h (Φ y, ⟨j, prefixEquiv j.val b⟩)
              - (evalFamily Φ h (Φ y, ⟨j, prefixEquiv j.val b⟩)) ^ 2)
        = phaseScore Φ j m (h j) := by
    intro j
    unfold phaseScore
    apply congrArg (fun z => ((2 : ℚ) ^ 187)⁻¹ * ((2 : ℚ) ^ j.val)⁻¹ * z)
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => ?_
    unfold evalFamily
    simp [Equiv.symm_apply_apply]
  rw [Finset.sum_congr rfl fun j _ => hinside j]

/-- 一般联合双射 `Φ` 的 `d` 阶联合读出（与 `JointCode.JdJoint` 同一定义）。 -/
noncomputable def JdPhi (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) (d : ℕ) : ℚ :=
  7 + (49 / 64) * ∑ j : Fin 255, JointCode.lowEnergyD
    (fun y : Fin 187 → Bool => sgn (jointBit Φ j y)) d

lemma JdPhi_jointCodePhi (d : ℕ) : JdPhi JointCode.jointCodePhi d = JointCode.JdJoint d := rfl

lemma sgn_jointBit_pair (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (slot : Fin 17) (c : Fin 15) (y : Fin 187 → Bool) :
    sgn (jointBit Φ (finProdFinEquiv (m := 17) (n := 15) (slot, c)) y)
      = signCoord (decode (Φ y slot)) c := by
  rw [jointBit_pair]
  rfl

/-- 联合读出的 255 个坐标按 `finProdFinEquiv` 拆成 `17 × 15` 个块坐标。 -/
lemma JdPhi_eq_sum_coords (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) (d : ℕ) :
    JdPhi Φ d = 7 + (49 / 64) * ∑ slot : Fin 17, ∑ c : Fin 15,
      JointCode.lowEnergyD (fun y : Fin 187 → Bool =>
        signCoord (decode (Φ y slot)) c) d := by
  have hsum : (∑ j : Fin 255, JointCode.lowEnergyD
        (fun y : Fin 187 → Bool => sgn (jointBit Φ j y)) d)
      = ∑ p : Fin 17 × Fin 15, JointCode.lowEnergyD
          (fun y : Fin 187 → Bool =>
            sgn (jointBit Φ (finProdFinEquiv (m := 17) (n := 15) p) y)) d := by
    exact (Fintype.sum_equiv (finProdFinEquiv (m := 17) (n := 15))
      (fun p : Fin 17 × Fin 15 => JointCode.lowEnergyD
        (fun y : Fin 187 → Bool =>
          sgn (jointBit Φ (finProdFinEquiv (m := 17) (n := 15) p) y)) d)
      (fun j : Fin 255 => JointCode.lowEnergyD
        (fun y : Fin 187 → Bool => sgn (jointBit Φ j y)) d)
      (fun p => rfl)).symm
  unfold JdPhi
  rw [hsum]
  apply congrArg (fun z : ℚ => (7 : ℚ) + (49 / 64) * z)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun slot _ => Finset.sum_congr rfl fun c _ => ?_
  apply congrArg (fun f : (Fin 187 → Bool) → ℚ => JointCode.lowEnergyD f d)
  funext y
  rw [sgn_jointBit_pair]

/-! ### 3.1 逐相位读头：前缀段、队列段与上确界 -/

/-- 队列坐标函数：`m > j` 时读第 `(m-j-1)/15` 槽、坐标 `14 - (m-j-1)%15`；越界为 0。 -/
noncomputable def queueCoordFun (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (m : ℕ) (j : Fin 15) (y : Fin 187 → Bool) : ℚ :=
  if hs : ((m - j.val - 1) / 15) < 17 then
    signCoord (decode (Φ y ⟨(m - j.val - 1) / 15, hs⟩))
      ⟨14 - (m - j.val - 1) % 15, by
        have h := Nat.mod_lt (m - j.val - 1) (show 0 < 15 by norm_num); omega⟩
  else 0

/-- 相位 `j`、滞后 `m` 的显式上确界值：前缀段为 1，队列段为 `(49/64)·lowEnergyD`。 -/
noncomputable def phaseSup (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (d m : ℕ) (j : Fin 15) : ℚ :=
  if m ≤ j.val then 1 else (49 / 64) * JointCode.lowEnergyD (queueCoordFun Φ m j) d

lemma lowEnergyD_zero (d : ℕ) :
    JointCode.lowEnergyD (fun _ : Fin 187 → Bool => (0 : ℚ)) d = 0 := by
  unfold JointCode.lowEnergyD
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hS : S.card ≤ d
  · rw [ite_eq_left hS]
    have h0 : fhat (fun _ : Fin 187 → Bool => (0 : ℚ)) S = 0 := by
      unfold fhat
      simp
    rw [h0]
    norm_num
  · rw [ite_eq_right hS]

/-- 读头 `g_m` 在相位 `j < m` 时等于 `(7/8)` 乘队列坐标函数。 -/
lemma g_queue_eq (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (m : ℕ) (j : Fin 15) (y : Fin 187 → Bool) (b : Fin j.val → Bool)
    (hmj : j.val < m) :
    Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩)
      = (7 / 8) * queueCoordFun Φ m j y := by
  rw [Profile.g_of_gt (a := Φ y) (j := j) (w := prefixEquiv j.val b) hmj]
  by_cases hs : ((m - j.val - 1) / 15) < 17
  · rw [Profile.gQueue_of_lt (a := Φ y) (s := m - j.val) hs]
    unfold queueCoordFun
    rw [dif_pos hs]
  · have hsge : 17 ≤ (m - j.val - 1) / 15 := by omega
    rw [Profile.gQueue_of_ge (a := Φ y) (s := m - j.val) hsge]
    unfold queueCoordFun
    rw [dif_neg hs]
    ring

/-- 前缀段：`g_m` 是单个前缀 Walsh 特征（次数 1）。 -/
lemma g_prefix_eq_char (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (m : ℕ) (j : Fin 15) (hm1 : 1 ≤ m) (hmj : m ≤ j.val)
    (y : Fin 187 → Bool) (b : Fin j.val → Bool) :
    Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩)
      = char ({⟨m - 1, by omega⟩} : Finset (Fin j.val)) b := by
  rw [Profile.g_of_le (a := Φ y) (j := j) (w := prefixEquiv j.val b) (m := m) hm1 hmj]
  rw [char_singleton]
  have hbit := prefixEquiv_digit j.val b ⟨m - 1, by omega⟩
  by_cases hb : b ⟨m - 1, by omega⟩ = true
  · have h1 : ((prefixEquiv j.val b).val / 2 ^ (m - 1)) % 2 = 1 := by
      have := hbit.mpr hb
      simpa using this
    simp [h1, hb, sgn]
  · have hb' : b ⟨m - 1, by omega⟩ = false := by
      cases h : b ⟨m - 1, by omega⟩ <;> simp_all
    have h1 : ¬ (((prefixEquiv j.val b).val / 2 ^ (m - 1)) % 2 = 1) := by
      intro hh
      exact hb (hbit.mp (by simpa using hh))
    simp [h1, hb', sgn]

/-- 前缀段相位得分上界：`≤ 1`（逐点 `2gh - h² ≤ g² = 1`）。 -/
lemma phaseScore_prefix_le (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    {d m : ℕ} (j : Fin 15) (hm1 : 1 ≤ m) (hmj : m ≤ j.val)
    {h : (Fin 187 → Bool) → (Fin j.val → Bool) → ℚ}
    (hh : ReadheadLE d j.val h) :
    phaseScore Φ j m h ≤ 1 := by
  have hpt : ∀ y : Fin 187 → Bool, ∀ b : Fin j.val → Bool,
      2 * Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) * h y b - h y b ^ 2 ≤ 1 := by
    intro y b
    have hg2 : (Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩)) ^ 2 = 1 :=
      Profile.g_sq_of_le (a := Φ y) (j := j) (w := prefixEquiv j.val b) (m := m) hm1 hmj
    have hsq : (0 : ℚ) ≤ (Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) - h y b) ^ 2 :=
      sq_nonneg _
    nlinarith
  have hS : (∑ y : Fin 187 → Bool, ∑ b : Fin j.val → Bool,
        (2 * Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) * h y b - h y b ^ 2))
      ≤ (2 : ℚ) ^ 187 * (2 : ℚ) ^ j.val := by
    calc (∑ y : Fin 187 → Bool, ∑ b : Fin j.val → Bool,
          (2 * Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) * h y b - h y b ^ 2))
        ≤ ∑ y : Fin 187 → Bool, ∑ b : Fin j.val → Bool, (1 : ℚ) :=
          Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun b _ => hpt y b
      _ = ∑ y : Fin 187 → Bool, (2 : ℚ) ^ j.val := by
          refine Finset.sum_congr rfl fun y _ => ?_
          simpa using sum_cube_const (N := j.val) 1
      _ = (2 : ℚ) ^ 187 * (2 : ℚ) ^ j.val := sum_cube_const (N := 187) _
  have hcoef : 0 ≤ ((2 : ℚ) ^ 187)⁻¹ * ((2 : ℚ) ^ j.val)⁻¹ :=
    mul_nonneg (inv_nonneg.mpr (by positivity)) (inv_nonneg.mpr (by positivity))
  have hle := mul_le_mul_of_nonneg_left hS hcoef
  have hval : ((2 : ℚ) ^ 187)⁻¹ * ((2 : ℚ) ^ j.val)⁻¹ *
      ((2 : ℚ) ^ 187 * (2 : ℚ) ^ j.val) = 1 := by
    have h187 : (2 : ℚ) ^ 187 ≠ 0 := pow_ne_zero _ (by norm_num)
    have hj : (2 : ℚ) ^ j.val ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
  unfold phaseScore
  calc ((2 : ℚ) ^ 187)⁻¹ * ((2 : ℚ) ^ j.val)⁻¹ *
        ∑ y : Fin 187 → Bool, ∑ b : Fin j.val → Bool,
          (2 * Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) * h y b - h y b ^ 2)
      ≤ ((2 : ℚ) ^ 187)⁻¹ * ((2 : ℚ) ^ j.val)⁻¹ *
          ((2 : ℚ) ^ 187 * (2 : ℚ) ^ j.val) := hle
    _ = 1 := hval

/-- 前缀段达到上确界的读头：读前缀第 `m-1` 位（次数 1）。 -/
noncomputable def prefixBest (m : ℕ) (j : Fin 15) (hm : m - 1 < j.val) :
    (Fin 187 → Bool) → (Fin j.val → Bool) → ℚ :=
  fun _ b => char ({⟨m - 1, hm⟩} : Finset (Fin j.val)) b

lemma phaseScore_prefixBest_eq (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (d m : ℕ) (j : Fin 15) (hm1 : 1 ≤ m) (hmj : m ≤ j.val) :
    phaseScore Φ j m (prefixBest m j (by omega)) = 1 := by
  have hlt : m - 1 < j.val := by omega
  have hrep : prefixBest m j hlt = fun _ b =>
      char ({⟨m - 1, hlt⟩} : Finset (Fin j.val)) b := by
    funext y b
    rfl
  rw [hrep]
  have hpt : ∀ y : Fin 187 → Bool, ∀ b : Fin j.val → Bool,
      2 * Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) *
          char ({⟨m - 1, hlt⟩} : Finset (Fin j.val)) b
        - (char ({⟨m - 1, hlt⟩} : Finset (Fin j.val)) b) ^ 2 = 1 := by
    intro y b
    rw [g_prefix_eq_char Φ m j hm1 hmj y b]
    have hsq : (char ({⟨m - 1, hlt⟩} : Finset (Fin j.val)) b) ^ 2 = 1 :=
      JointCode.char_sq _ b
    nlinarith
  unfold phaseScore
  simp_rw [hpt]
  have hsum : (∑ y : Fin 187 → Bool, ∑ b : Fin j.val → Bool, (1 : ℚ))
      = (2 : ℚ) ^ 187 * (2 : ℚ) ^ j.val := by
    calc (∑ y : Fin 187 → Bool, ∑ b : Fin j.val → Bool, (1 : ℚ))
        = ∑ y : Fin 187 → Bool, (2 : ℚ) ^ j.val := by
          refine Finset.sum_congr rfl fun y _ => ?_
          simpa using sum_cube_const (N := j.val) 1
      _ = (2 : ℚ) ^ 187 * (2 : ℚ) ^ j.val := sum_cube_const (N := 187) _
  rw [hsum]
  have h187 : (2 : ℚ) ^ 187 ≠ 0 := pow_ne_zero _ (by norm_num)
  have hj : (2 : ℚ) ^ j.val ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

/-- 队列段达到上确界的截断 Walsh 读头（独立于前缀变量）。 -/
noncomputable def queueBest (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (d m : ℕ) (j : Fin 15) :
    (Fin 187 → Bool) → (Fin j.val → Bool) → ℚ :=
  fun y _ => truncWalsh (fun y : Fin 187 → Bool => (7 / 8) * queueCoordFun Φ m j y) d y

/-- 队列段相位得分上界：`≤ (49/64)·lowEnergyD (queueCoordFun) d`。 -/
lemma phaseScore_queue_le (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (d m : ℕ) (j : Fin 15) (hmj : j.val < m)
    {h : (Fin 187 → Bool) → (Fin j.val → Bool) → ℚ}
    (hh : ReadheadLE d j.val h) :
    phaseScore Φ j m h
      ≤ (49 / 64) * JointCode.lowEnergyD (queueCoordFun Φ m j) d := by
  have hsplit : phaseScore Φ j m h
      = avg (fun y : Fin 187 → Bool => ((2 : ℚ) ^ j.val)⁻¹ *
          ∑ b : Fin j.val → Bool,
            (2 * ((7 / 8) * queueCoordFun Φ m j y) * h y b - h y b ^ 2)) := by
    unfold phaseScore avg
    have hL : ((2 : ℚ) ^ 187)⁻¹ * ((2 : ℚ) ^ j.val)⁻¹ *
          ∑ y : Fin 187 → Bool, ∑ b : Fin j.val → Bool,
            (2 * Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) * h y b - h y b ^ 2)
        = ∑ y : Fin 187 → Bool, ((2 : ℚ) ^ 187)⁻¹ * (((2 : ℚ) ^ j.val)⁻¹ *
            ∑ b : Fin j.val → Bool,
              (2 * Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) * h y b - h y b ^ 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [mul_assoc]
    rw [hL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    apply congrArg (fun z : ℚ => ((2 : ℚ) ^ 187)⁻¹ * z)
    apply congrArg (fun z : ℚ => ((2 : ℚ) ^ j.val)⁻¹ * z)
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [g_queue_eq Φ m j y b hmj]
  have hpoint : ∀ y : Fin 187 → Bool,
      ((2 : ℚ) ^ j.val)⁻¹ * ∑ b : Fin j.val → Bool,
          (2 * ((7 / 8) * queueCoordFun Φ m j y) * h y b - h y b ^ 2)
        ≤ 2 * ((7 / 8) * queueCoordFun Φ m j y) * prefixAvg j.val h y
            - (prefixAvg j.val h y) ^ 2 := by
    intro y
    exact prefix_score_le (fun y : Fin 187 → Bool => (7 / 8) * queueCoordFun Φ m j y) h y
  have hupper := avg_le_avg hpoint
  have hpoly := (sup_walshPolyLE
    (fun y : Fin 187 → Bool => (7 / 8) * queueCoordFun Φ m j y) (d := d)).1
    (prefixAvg j.val h) (walshPolyLE_prefixAvg hh)
  have hdecomp : (∑ S : Finset (Fin 187), if S.card ≤ d then
        fhat (fun y : Fin 187 → Bool => (7 / 8) * queueCoordFun Φ m j y) S ^ 2 else 0)
      = (49 / 64) * JointCode.lowEnergyD (queueCoordFun Φ m j) d := by
    have h := lowEnergyD_mul_left (7 / 8) (queueCoordFun Φ m j) d
    have h2 : (7 / 8 : ℚ) ^ 2 = 49 / 64 := by norm_num
    rw [h, h2]
    rfl
  calc phaseScore Φ j m h
      = avg (fun y : Fin 187 → Bool => ((2 : ℚ) ^ j.val)⁻¹ *
          ∑ b : Fin j.val → Bool,
            (2 * ((7 / 8) * queueCoordFun Φ m j y) * h y b - h y b ^ 2)) := hsplit
    _ ≤ avg (fun y : Fin 187 → Bool =>
          2 * ((7 / 8) * queueCoordFun Φ m j y) * prefixAvg j.val h y
            - (prefixAvg j.val h y) ^ 2) := hupper
    _ ≤ ∑ S : Finset (Fin 187), if S.card ≤ d then
          fhat (fun y : Fin 187 → Bool => (7 / 8) * queueCoordFun Φ m j y) S ^ 2 else 0 := hpoly
    _ = (49 / 64) * JointCode.lowEnergyD (queueCoordFun Φ m j) d := hdecomp

/-- 队列段截断 Walsh 读头达到上确界 `(49/64)·lowEnergyD`。 -/
lemma phaseScore_queueBest_eq (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (d m : ℕ) (j : Fin 15) (hmj : j.val < m) :
    phaseScore Φ j m (queueBest Φ d m j)
      = (49 / 64) * JointCode.lowEnergyD (queueCoordFun Φ m j) d := by
  have hstep : phaseScore Φ j m (queueBest Φ d m j)
      = avg (fun y : Fin 187 → Bool =>
          2 * ((7 / 8) * queueCoordFun Φ m j y) *
              truncWalsh (fun y : Fin 187 → Bool => (7 / 8) * queueCoordFun Φ m j y) d y
            - (truncWalsh (fun y : Fin 187 → Bool =>
                (7 / 8) * queueCoordFun Φ m j y) d y) ^ 2) := by
    unfold phaseScore avg queueBest
    have hinner : ∀ y : Fin 187 → Bool,
        (∑ b : Fin j.val → Bool,
          (2 * Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) *
              truncWalsh (fun y : Fin 187 → Bool => (7 / 8) * queueCoordFun Φ m j y) d y
            - (truncWalsh (fun y : Fin 187 → Bool =>
                (7 / 8) * queueCoordFun Φ m j y) d y) ^ 2))
          = (2 : ℚ) ^ j.val *
            (2 * ((7 / 8) * queueCoordFun Φ m j y) *
                truncWalsh (fun y : Fin 187 → Bool => (7 / 8) * queueCoordFun Φ m j y) d y
              - (truncWalsh (fun y : Fin 187 → Bool =>
                  (7 / 8) * queueCoordFun Φ m j y) d y) ^ 2) := by
      intro y
      simp_rw [g_queue_eq Φ m j y _ hmj]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun]
      simp only [Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    simp_rw [hinner]
    rw [← Finset.mul_sum]
    have h187 : (2 : ℚ) ^ 187 ≠ 0 := pow_ne_zero _ (by norm_num)
    have hj : (2 : ℚ) ^ j.val ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
  rw [hstep]
  have hscore := score_truncWalsh
    (fun y : Fin 187 → Bool => (7 / 8) * queueCoordFun Φ m j y) d
  have hdecomp := lowEnergyD_mul_left (7 / 8) (queueCoordFun Φ m j) d
  have h2 : (7 / 8 : ℚ) ^ 2 = 49 / 64 := by norm_num
  calc avg (fun y : Fin 187 → Bool =>
        2 * ((7 / 8) * queueCoordFun Φ m j y) *
            truncWalsh (fun y : Fin 187 → Bool => (7 / 8) * queueCoordFun Φ m j y) d y
          - (truncWalsh (fun y : Fin 187 → Bool =>
              (7 / 8) * queueCoordFun Φ m j y) d y) ^ 2)
      = (∑ S : Finset (Fin 187), if S.card ≤ d then
          fhat (fun y : Fin 187 → Bool => (7 / 8) * queueCoordFun Φ m j y) S ^ 2 else 0) :=
        hscore
    _ = (7 / 8 : ℚ) ^ 2 * (∑ S : Finset (Fin 187), if S.card ≤ d then
          fhat (queueCoordFun Φ m j) S ^ 2 else 0) := hdecomp
    _ = (49 / 64) * JointCode.lowEnergyD (queueCoordFun Φ m j) d := by
        rw [h2]; rfl

/-- 逐相位上界：任意合法读头得分不超过显式上确界 `phaseSup`。 -/
lemma phaseScore_le_phaseSup (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (d : ℕ) (hd : 1 ≤ d) (m : ℕ) (hm1 : 1 ≤ m) (j : Fin 15)
    {h : (Fin 187 → Bool) → (Fin j.val → Bool) → ℚ}
    (hh : ReadheadLE d j.val h) :
    phaseScore Φ j m h ≤ phaseSup Φ d m j := by
  by_cases hmj : m ≤ j.val
  · rw [phaseSup, ite_eq_left hmj]
    exact phaseScore_prefix_le Φ j hm1 hmj hh
  · have hjlt : j.val < m := by omega
    rw [phaseSup, ite_eq_right hmj]
    exact phaseScore_queue_le Φ d m j hjlt hh

/-- 逐相位上确界可达到（前缀用相位位，队列用截断 Walsh）。 -/
lemma phaseScore_attained (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (d : ℕ) (hd : 1 ≤ d) (m : ℕ) (hm1 : 1 ≤ m) (j : Fin 15) :
    ∃ h : (Fin 187 → Bool) → (Fin j.val → Bool) → ℚ,
      ReadheadLE d j.val h ∧ phaseScore Φ j m h = phaseSup Φ d m j := by
  by_cases hmj : m ≤ j.val
  · have hlt : m - 1 < j.val := by omega
    refine ⟨prefixBest m j hlt, ?_, ?_⟩
    · exact readheadLE_char_prefix hd ⟨m - 1, hlt⟩
    · rw [phaseScore_prefixBest_eq Φ d m j hm1 hmj, phaseSup, ite_eq_left hmj]
  · have hjlt : j.val < m := by omega
    refine ⟨queueBest Φ d m j, ?_, ?_⟩
    · exact readheadLE_of_walshPolyLE (walshPolyLE_truncWalsh _ d)
    · rw [phaseScore_queueBest_eq Φ d m j hjlt, phaseSup, ite_eq_right hmj]

/-! ### 3.2 逐滞后/逐相位求和与主桥定理 -/

lemma readheadLE_zero (d j : ℕ) : ReadheadLE d j (fun _ _ => (0 : ℚ)) := by
  refine ⟨fun _ _ => 0, ?_, ?_⟩
  · intro S T h; rfl
  · intro y w; simp

/-- 坐标反序 `c ↦ 14 - c`。 -/
def revCoord : Fin 15 ≃ Fin 15 where
  toFun c := ⟨14 - c.val, by omega⟩
  invFun c := ⟨14 - c.val, by omega⟩
  left_inv c := by apply Fin.ext; simp; omega
  right_inv c := by apply Fin.ext; simp; omega

/-- `i : Fin 255` 的槽位 `i / 15 : Fin 17`。 -/
def slotOf (i : Fin 255) : Fin 17 :=
  ⟨i.val / 15, by
    have hi := i.isLt
    rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 15)]
    omega⟩

/-- `i : Fin 255` 的坐标 `14 - i % 15 : Fin 15`（与 `Profile.g` 的坐标顺序一致）。 -/
def coordOf (i : Fin 255) : Fin 15 :=
  ⟨14 - i.val % 15, by
    have h := Nat.mod_lt i.val (show 0 < 15 by norm_num)
    omega⟩

/-- 255 个坐标（`i = 15·slot + r`，坐标取 `14 - r`）按 `17 × 15` 重排。 -/
lemma sum_fin255_coords (F : Fin 17 → Fin 15 → ℚ) :
    (∑ i : Fin 255, F (slotOf i) (coordOf i))
      = ∑ slot : Fin 17, ∑ c : Fin 15, F slot c := by
  have h1 : (∑ i : Fin 255, F (slotOf i) (coordOf i))
      = ∑ p : Fin 17 × Fin 15, F p.1 (revCoord p.2) := by
    symm
    refine Fintype.sum_equiv (finProdFinEquiv (m := 17) (n := 15))
      (fun p : Fin 17 × Fin 15 => F p.1 (revCoord p.2))
      (fun i : Fin 255 => F (slotOf i) (coordOf i)) ?_
    intro p
    obtain ⟨slot, r⟩ := p
    have hval : ((finProdFinEquiv (m := 17) (n := 15) (slot, r)) : Fin 255).val
        = r.val + 15 * slot.val := rfl
    have hr : r.val < 15 := r.isLt
    have hslot : slot.val < 17 := slot.isLt
    congr 1
    · apply Fin.ext
      simp [slotOf, hval]
      omega
    · apply Fin.ext
      simp [coordOf, revCoord, hval]
      omega
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun slot _ => ?_
  simp only [Prod.fst, Prod.snd]
  exact Equiv.sum_comp revCoord (fun c : Fin 15 => F slot c)

/-- 单相位在 `m = 1..269` 上的显式上确界和：前缀 `j` 项各 1，队列 255 坐标各一次。 -/
lemma sum_phaseSup (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (d : ℕ) (j : Fin 15) :
    (∑ m ∈ Finset.range 269, phaseSup Φ d (m + 1) j)
      = (j.val : ℚ) + (49 / 64) * ∑ slot : Fin 17, ∑ c : Fin 15,
          JointCode.lowEnergyD (fun y : Fin 187 → Bool =>
            signCoord (decode (Φ y slot)) c) d := by
  have hj14 : j.val ≤ 14 := by have := j.isLt; omega
  have hsplit : 269 = j.val + (269 - j.val) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hfirst : (∑ m ∈ Finset.range j.val, phaseSup Φ d (m + 1) j) = (j.val : ℚ) := by
    have hcongr : (∑ m ∈ Finset.range j.val, phaseSup Φ d (m + 1) j)
        = ∑ m ∈ Finset.range j.val, (1 : ℚ) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_range] at hm
      unfold phaseSup
      rw [ite_eq_left (by omega : m + 1 ≤ j.val)]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
  have hsecond : (∑ i ∈ Finset.range (269 - j.val), phaseSup Φ d (j.val + i + 1) j)
      = (49 / 64) * ∑ slot : Fin 17, ∑ c : Fin 15,
          JointCode.lowEnergyD (fun y : Fin 187 → Bool =>
            signCoord (decode (Φ y slot)) c) d := by
    have h269 : 269 - j.val = 255 + (269 - j.val - 255) := by omega
    rw [h269, Finset.sum_range_add]
    have hB : (∑ i ∈ Finset.range (269 - j.val - 255),
          phaseSup Φ d (j.val + (255 + i) + 1) j) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hgt : ¬ (j.val + (255 + i) + 1 ≤ j.val) := by omega
      unfold phaseSup
      rw [ite_eq_right hgt]
      have hzero : queueCoordFun Φ (j.val + (255 + i) + 1) j = fun _ => 0 := by
        funext y
        unfold queueCoordFun
        have hsge : ¬ ((j.val + (255 + i) + 1 - j.val - 1) / 15 < 17) := by
          have hsub : j.val + (255 + i) + 1 - j.val - 1 = 255 + i := by omega
          rw [hsub, Nat.div_lt_iff_lt_mul (by norm_num : 0 < 15)]
          omega
        rw [dif_neg hsge]
      rw [hzero, lowEnergyD_zero, mul_zero]
    have hAfin : (∑ i ∈ Finset.range 255, phaseSup Φ d (j.val + i + 1) j)
        = ∑ i : Fin 255, phaseSup Φ d (j.val + i.val + 1) j := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun i : ℕ => phaseSup Φ d (j.val + i + 1) j) 255]
    have hA : (∑ i : Fin 255, phaseSup Φ d (j.val + i.val + 1) j)
        = (49 / 64) * ∑ slot : Fin 17, ∑ c : Fin 15,
            JointCode.lowEnergyD (fun y : Fin 187 → Bool =>
              signCoord (decode (Φ y slot)) c) d := by
      have hterm : ∀ i : Fin 255,
          phaseSup Φ d (j.val + i.val + 1) j
            = (49 / 64) * JointCode.lowEnergyD
                (fun y : Fin 187 → Bool =>
                  signCoord (decode (Φ y (slotOf i))) (coordOf i)) d := by
        intro i
        have hgt : ¬ (j.val + i.val + 1 ≤ j.val) := by have := i.isLt; omega
        unfold phaseSup
        rw [ite_eq_right hgt]
        apply congrArg (fun z : ℚ => (49 / 64) * z)
        apply congrArg (fun f : (Fin 187 → Bool) → ℚ => JointCode.lowEnergyD f d)
        funext y
        have hsub : j.val + i.val + 1 - j.val - 1 = i.val := by omega
        have hs : i.val / 15 < 17 := by
          have hi := i.isLt
          rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 15)]
          omega
        have hs' : (j.val + i.val + 1 - j.val - 1) / 15 < 17 := by
          rw [hsub]; exact hs
        unfold queueCoordFun
        rw [dif_pos hs']
        have harg1 : (⟨(j.val + i.val + 1 - j.val - 1) / 15, hs'⟩ : Fin 17) = slotOf i := by
          apply Fin.ext; simp [slotOf, hsub]
        have harg2 : (⟨14 - (j.val + i.val + 1 - j.val - 1) % 15, by
              have h := Nat.mod_lt (j.val + i.val + 1 - j.val - 1)
                (show 0 < 15 by norm_num); omega⟩
              : Fin 15) = coordOf i := by
          apply Fin.ext; simp [coordOf, hsub]
        rw [harg1, harg2]
      rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum]
      apply congrArg (fun z : ℚ => (49 / 64) * z)
      exact sum_fin255_coords (fun slot c =>
        JointCode.lowEnergyD (fun y : Fin 187 → Bool =>
          signCoord (decode (Φ y slot)) c) d)
    rw [hAfin, hA, hB, add_zero]
  rw [hfirst, hsecond]

/-- 相位/滞后求和：`∑_j ∑_{m<269} phaseSup = 105 + (49/64)·15·∑_{slot,c} lowEnergyD`。 -/
lemma sum_phaseSup_all (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) (d : ℕ) :
    (∑ j : Fin 15, ∑ m ∈ Finset.range 269, phaseSup Φ d (m + 1) j)
      = 105 + (49 / 64) * (15 * ∑ slot : Fin 17, ∑ c : Fin 15,
          JointCode.lowEnergyD (fun y : Fin 187 → Bool =>
            signCoord (decode (Φ y slot)) c) d) := by
  simp_rw [sum_phaseSup]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (j : ℚ)) 15]
    norm_num [Finset.sum_range_succ]
  · congr 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num

/-- 相位分层求和等于 `JdPhi`。 -/
lemma sum_layers_phaseSup (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) (d : ℕ) :
    (∑ m ∈ Finset.range 269, (1 / 15 : ℚ) * ∑ j : Fin 15,
        phaseSup Φ d (m + 1) j) = JdPhi Φ d := by
  rw [← Finset.mul_sum, Finset.sum_comm, sum_phaseSup_all, JdPhi_eq_sum_coords]
  ring

/-- 逐相位最优读头族（对给定滞后 `m` 选择相位各自的达到者）。 -/
noncomputable def bestFamily (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (d : ℕ) (hd : 1 ≤ d) (m : ℕ) (hm1 : 1 ≤ m) :
    ∀ j : Fin 15, (Fin 187 → Bool) → (Fin j.val → Bool) → ℚ :=
  fun j => Classical.choose (phaseScore_attained Φ d hd m hm1 j)

lemma bestFamily_readheadLE (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (d : ℕ) (hd : 1 ≤ d) (m : ℕ) (hm1 : 1 ≤ m) (j : Fin 15) :
    ReadheadLE d j.val (bestFamily Φ d hd m hm1 j) :=
  (Classical.choose_spec (phaseScore_attained Φ d hd m hm1 j)).1

lemma bestFamily_phaseScore (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (d : ℕ) (hd : 1 ≤ d) (m : ℕ) (hm1 : 1 ≤ m) (j : Fin 15) :
    phaseScore Φ j m (bestFamily Φ d hd m hm1 j) = phaseSup Φ d m j :=
  (Classical.choose_spec (phaseScore_attained Φ d hd m hm1 j)).2

/-- **A.3.2 主桥定理**（对任意联合双射 `Φ`）：相位读头类（每相位一个关于
187 位队列符号位与 `j` 位前缀符号位、总次数 ≤ d 的多线性多项式）的
`∑_{m=1}^{269}` 最优得分等于 `JdPhi Φ d`；上界对任意合法读头族成立，
并由逐相位截断 Walsh 读头族达到。 -/
theorem bridge_sum_eq_JdPhi (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (d : ℕ) (hd : 1 ≤ d) :
    (∀ (h : ℕ → ∀ j : Fin 15, (Fin 187 → Bool) → (Fin j.val → Bool) → ℚ),
        (∀ m j, ReadheadLE d j.val (h m j)) →
        (∑ m ∈ Finset.range 269, scoreLag Φ (m + 1) (h (m + 1))) ≤ JdPhi Φ d) ∧
    (∃ h : ℕ → ∀ j : Fin 15, (Fin 187 → Bool) → (Fin j.val → Bool) → ℚ,
        (∀ m j, ReadheadLE d j.val (h m j)) ∧
        (∑ m ∈ Finset.range 269, scoreLag Φ (m + 1) (h (m + 1))) = JdPhi Φ d) := by
  constructor
  · intro h hh
    have hlayer : ∀ m : ℕ, scoreLag Φ (m + 1) (h (m + 1))
        ≤ (1 / 15 : ℚ) * ∑ j : Fin 15, phaseSup Φ d (m + 1) j := by
      intro m
      rw [scoreLag_eq_layers]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact Finset.sum_le_sum fun j _ =>
        phaseScore_le_phaseSup Φ d hd (m + 1) (by omega) j (hh (m + 1) j)
    calc (∑ m ∈ Finset.range 269, scoreLag Φ (m + 1) (h (m + 1)))
        ≤ ∑ m ∈ Finset.range 269, (1 / 15 : ℚ) * ∑ j : Fin 15,
            phaseSup Φ d (m + 1) j := Finset.sum_le_sum fun m _ => hlayer m
      _ = JdPhi Φ d := sum_layers_phaseSup Φ d
  · let h : ℕ → ∀ j : Fin 15, (Fin 187 → Bool) → (Fin j.val → Bool) → ℚ :=
      fun m j => if hm : 1 ≤ m then bestFamily Φ d hd m hm j else fun _ _ => 0
    refine ⟨h, ?_, ?_⟩
    · intro m j
      dsimp only [h]
      by_cases hm : 1 ≤ m
      · rw [dif_pos hm]
        exact bestFamily_readheadLE Φ d hd m hm j
      · rw [dif_neg hm]
        exact readheadLE_zero d j.val
    · have hscore : ∀ m ∈ Finset.range 269,
          scoreLag Φ (m + 1) (h (m + 1))
            = (1 / 15 : ℚ) * ∑ j : Fin 15, phaseSup Φ d (m + 1) j := by
        intro m _
        rw [scoreLag_eq_layers]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [h]
        rw [dif_pos (show 1 ≤ m + 1 by omega)]
        exact bestFamily_phaseScore Φ d hd (m + 1) (by omega) j
      rw [Finset.sum_congr rfl hscore]
      exact sum_layers_phaseSup Φ d

/-- 取 `Φ = jointCodePhi`：桥的值就是 A.3.1 的 `JdJoint`。 -/
theorem bridge_sum_eq_JdJoint (d : ℕ) (hd : 1 ≤ d) :
    (∀ (h : ℕ → ∀ j : Fin 15, (Fin 187 → Bool) → (Fin j.val → Bool) → ℚ),
        (∀ m j, ReadheadLE d j.val (h m j)) →
        (∑ m ∈ Finset.range 269,
            scoreLag JointCode.jointCodePhi (m + 1) (h (m + 1))) ≤ JointCode.JdJoint d) ∧
    (∃ h : ℕ → ∀ j : Fin 15, (Fin 187 → Bool) → (Fin j.val → Bool) → ℚ,
        (∀ m j, ReadheadLE d j.val (h m j)) ∧
        (∑ m ∈ Finset.range 269,
            scoreLag JointCode.jointCodePhi (m + 1) (h (m + 1))) = JointCode.JdJoint d) := by
  have h := bridge_sum_eq_JdPhi JointCode.jointCodePhi d hd
  rw [JdPhi_jointCodePhi] at h
  exact h

/-- `d ≥ 3` 时桥的最优值等于真实机器总得分 `Profile.sum_lam_eq = 12943/64`。 -/
theorem bridge_sum_eq_real_total (d : ℕ) (hd : 3 ≤ d) :
    JointCode.JdJoint d
      = ∑ i ∈ Finset.range 269, ∑ q : Q,
          MathlibEnv.V6R22.pi q * Profile.g (i + 1) q ^ 2 := by
  rw [JointCode.jointCode_J_ge3 d hd, Profile.sum_lam_eq]

/-- 二阶桥严格低于真实机器三阶总分（`889/8 < 12943/64`）：必须三阶。 -/
theorem bridge_J2_lt_real_total :
    JointCode.JdJoint 2
      < ∑ i ∈ Finset.range 269, ∑ q : Q,
          MathlibEnv.V6R22.pi q * Profile.g (i + 1) q ^ 2 := by
  rw [JointCode.jointCode_J2.2, Profile.sum_lam_eq]
  norm_num

end ReadoutBridge

end MathlibEnv.V6R23
