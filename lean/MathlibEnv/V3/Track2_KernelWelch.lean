/-
# Track 2: 连续差异核矩阵与非传递容差叠加硬界（Gram / Welch）

本文件形式化 `plan_v3`「试验场 2」的三组目标（V2.1–V2.3）。

* V2.1 Gram 核半正定性与极化恒等式。对 `φ : Fin N → EuclideanSpace ℝ (Fin d)` 定义
  `gramK φ i j = ⟪φ i, φ j⟫_ℝ`，证明：对称性；二次型恒等式
  `∑ i, ∑ j, c i * K i j * c j = ‖∑ i, c i • φ i‖²`（从而半正定）；
  极化恒等式 `‖φ i - φ j‖² = K i i + K j j - 2 K i j`；
  Gram 矩阵秩界 `(gramMat φ).rank ≤ d`，路线是
  `gramMat φ = coordMat φ * coordMat φᵀ`、`Matrix.rank_mul_le_left`、`Matrix.rank_le_width`。
* V2.2 Welch 硬界（不使用特征值）。`1 ≤ d < N` 且全部 `‖φ i‖ = 1` 时，
  离对角平方和 `offDiagSq φ ≥ N(N-d)/d`，且存在一对 `i ≠ j` 使
  `⟪φ i, φ j⟫² ≥ (N-d)/(d(N-1))`。关键恒等式
  `∑ a, ∑ b, (M a b)² = ∑ i, ∑ j, (K i j)²`（`M a b = ∑ i, (φ i) a * (φ i) b`）
  与逐行 Cauchy–Schwarz（`sq_sum_le_card_mul_sum_sq`）。
* V2.3 两个精确紧例。平面等边三角形（`d = 2, N = 3`，两两内积 `-1/2`）与
  3 位偶校验正四面体（`d = 3, N = 4`，两两内积 `-1/3`）；两者的逐对平方
  都恰好等于 V2.2 的存在性门限 `(N-d)/(d(N-1))`（`1/4` 与 `1/9`），即打平下界。

与 `plan_v2` 的桥：`gramK` 是差异核的连续（欧氏）版本，Welch 界把
"高维近似正交向量族的容差"量化为可复用的硬下界。全部为有限维、完整机检的形式化。

定理编号 ↔ 定理名 ↔ 一句话内容对照表：

| 编号 | 定理名 | 内容 |
|---|---|---|
| V2.1 | `v2_1_gram_symmetric` | `K i j = K j i` |
| V2.1 | `v2_1_gram_quadratic` | `∑ i ∑ j c i K i j c j = ‖∑ i c i • φ i‖²` |
| V2.1 | `v2_1_gram_psd` | 上述二次型非负（半正定） |
| V2.1 | `v2_1_polarization` | `‖φ i - φ j‖² = K i i + K j j - 2 K i j` |
| V2.1 | `v2_1_gramMat_eq_mul_transpose` | `gramMat φ = coordMat φ * coordMat φᵀ` |
| V2.1 | `v2_1_gram_rank_le` | `(gramMat φ).rank ≤ d` |
| V2.2 | `v2_2_sum_sq_identity` | `∑ a b (M a b)² = ∑ i j (K i j)²` |
| V2.2 | `v2_2_offdiag_lower_bound` | `N(N-d)/d ≤ ∑_{i≠j} K i j²` |
| V2.2 | `v2_2_exists_pair_lower_bound` | `∃ i ≠ j, K i j² ≥ (N-d)/(d(N-1))` |
| V2.3 | `v2_3_triangle_exists` | `d=2, N=3` 等边三角形紧例 |
| V2.3 | `v2_3_tetrahedron_exists` | `d=3, N=4` 正四面体紧例（打平 1/9） |
| V2.3 | `v2_3_triangle_ties_bound` | 三角形离对角平方和 `= 3/2`（打平和式下界） |
| V2.3 | `v2_3_tetra_ties_bound` | 正四面体离对角平方和 `= 4/3`（打平和式下界） |
-/
import Mathlib
import MathlibEnv.Common

open Finset
open scoped BigOperators
open scoped InnerProductSpace

namespace MathlibEnv.V3.Track2

noncomputable section

/-! ## 0. 定义 -/

/-- Gram 核：`gramK φ i j = ⟪φ i, φ j⟫_ℝ`。 -/
noncomputable def gramK {N d : ℕ} (φ : Fin N → EuclideanSpace ℝ (Fin d)) :
    Fin N → Fin N → ℝ :=
  fun i j => ⟪φ i, φ j⟫_ℝ

/-- 坐标 Gram 矩阵：`coordGram φ a b = ∑ i, (φ i) a * (φ i) b`。 -/
noncomputable def coordGram {N d : ℕ} (φ : Fin N → EuclideanSpace ℝ (Fin d)) :
    Fin d → Fin d → ℝ :=
  fun a b => ∑ i, (φ i) a * (φ i) b

/-- 离对角平方和 `∑_{i≠j} ⟪φ i, φ j⟫²`。 -/
noncomputable def offDiagSq {N d : ℕ} (φ : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, ∑ j ∈ univ.filter (fun j : Fin N => j ≠ i), (gramK φ i j) ^ 2

/-- Gram 矩阵 `Matrix.of fun i j => ⟪φ i, φ j⟫`。 -/
noncomputable def gramMat {N d : ℕ} (φ : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => gramK φ i j

/-- 坐标矩阵 `Matrix.of fun i a => (φ i) a`。 -/
noncomputable def coordMat {N d : ℕ} (φ : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin N) (Fin d) ℝ :=
  Matrix.of fun i a => (φ i) a

/-! ## 1. 公共基础引理 -/

/-- 坐标内积公式：`⟪φ i, φ j⟫ = ∑ a, (φ i) a * (φ j) a`。 -/
theorem gramK_coord {N d : ℕ} (φ : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    gramK φ i j = ∑ a, (φ i) a * (φ j) a := by
  simp only [gramK]
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp [mul_comm]

/-- 逐行把对角项从整行平方和中拆出。 -/
theorem sum_sq_row_split {N d : ℕ} (φ : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    ∑ j, (gramK φ i j) ^ 2
      = (gramK φ i i) ^ 2
        + ∑ j ∈ univ.filter (fun j : Fin N => j ≠ i), (gramK φ i j) ^ 2 := by
  have hmain := Finset.sum_erase_add (s := (univ : Finset (Fin N)))
    (f := fun j => (gramK φ i j) ^ 2) (Finset.mem_univ i)
  have hf : ∑ j ∈ univ.filter (fun j : Fin N => j ≠ i), (gramK φ i j) ^ 2
      = ∑ j ∈ univ.erase i, (gramK φ i j) ^ 2 := by
    rw [Finset.filter_ne']
  linarith

/-- 行内过滤集的基数：`#{j ≠ i} = N - 1`（实数形式）。 -/
theorem card_filter_ne_cast {N : ℕ} (i : Fin N) (hN : 1 ≤ N) :
    ((univ.filter (fun j : Fin N => j ≠ i)).card : ℝ) = (N : ℝ) - 1 := by
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin]
  rw [Nat.cast_sub hN, Nat.cast_one]

/-- 四重求和换序：`∑ a ∑ b ∑ c ∑ e = ∑ c ∑ e ∑ a ∑ b`。 -/
theorem sum_sum_comm4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e := by
  calc ∑ a, ∑ b, ∑ c, ∑ e, f a b c e
      = ∑ b, ∑ a, ∑ c, ∑ e, f a b c e := by rw [Finset.sum_comm]
    _ = ∑ b, ∑ c, ∑ a, ∑ e, f a b c e := by
          apply Finset.sum_congr rfl; intro b _; rw [Finset.sum_comm]
    _ = ∑ c, ∑ b, ∑ a, ∑ e, f a b c e := by rw [Finset.sum_comm]
    _ = ∑ c, ∑ a, ∑ b, ∑ e, f a b c e := by
          apply Finset.sum_congr rfl; intro c _; rw [Finset.sum_comm]
    _ = ∑ c, ∑ a, ∑ e, ∑ b, f a b c e := by
          apply Finset.sum_congr rfl; intro c _
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_comm]
    _ = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e := by
          apply Finset.sum_congr rfl; intro c _; rw [Finset.sum_comm]

/-! ## 2. V2.1 Gram 核半正定性与极化恒等式 -/

/-- V2.1①：Gram 核对称。 -/
theorem v2_1_gram_symmetric {N d : ℕ} (φ : Fin N → EuclideanSpace ℝ (Fin d))
    (i j : Fin N) : gramK φ i j = gramK φ j i := by
  simp only [gramK]
  rw [real_inner_comm (φ j) (φ i)]

/-- V2.1②（等式形）：二次型恒等于和向量的范数平方。 -/
theorem v2_1_gram_quadratic {N d : ℕ} (φ : Fin N → EuclideanSpace ℝ (Fin d))
    (c : Fin N → ℝ) :
    ∑ i, ∑ j, c i * gramK φ i j * c j = ‖∑ i, c i • φ i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_left]
  rw [inner_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_right]
  simp only [gramK]
  ring

/-- V2.1②（不等式形）：Gram 核半正定。 -/
theorem v2_1_gram_psd {N d : ℕ} (φ : Fin N → EuclideanSpace ℝ (Fin d))
    (c : Fin N → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * gramK φ i j * c j := by
  rw [v2_1_gram_quadratic]
  exact sq_nonneg _

/-- V2.1③：极化恒等式。 -/
theorem v2_1_polarization {N d : ℕ} (φ : Fin N → EuclideanSpace ℝ (Fin d))
    (i j : Fin N) :
    ‖φ i - φ j‖ ^ 2 = gramK φ i i + gramK φ j j - 2 * gramK φ i j := by
  rw [← real_inner_self_eq_norm_sq]
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [gramK]
  rw [real_inner_comm (φ i) (φ j)]
  ring

/-- V2.1④（分解形）：Gram 矩阵等于坐标矩阵乘其转置。 -/
theorem v2_1_gramMat_eq_mul_transpose {N d : ℕ}
    (φ : Fin N → EuclideanSpace ℝ (Fin d)) :
    gramMat φ = coordMat φ * Matrix.transpose (coordMat φ) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, gramMat, coordMat, Matrix.of_apply]
  rw [← gramK_coord φ i j]

/-- V2.1④（秩界）：Gram 矩阵的秩不超过环境维数 `d`。 -/
theorem v2_1_gram_rank_le {N d : ℕ} (φ : Fin N → EuclideanSpace ℝ (Fin d)) :
    (gramMat φ).rank ≤ d := by
  have h1 : (gramMat φ).rank ≤ (coordMat φ).rank := by
    rw [v2_1_gramMat_eq_mul_transpose]
    exact Matrix.rank_mul_le_left _ _
  have h2 : (coordMat φ).rank ≤ d := Matrix.rank_le_width (coordMat φ)
  omega

/-! ## 3. V2.2 Welch 硬界（Cauchy–Schwarz 路线，不使用特征值） -/

/-- V2.2 关键恒等式：坐标 Gram 矩阵的平方和等于 Gram 核的平方和。 -/
theorem v2_2_sum_sq_identity {N d : ℕ} (φ : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∑ a, ∑ b, (coordGram φ a b) ^ 2 = ∑ i, ∑ j, (gramK φ i j) ^ 2 := by
  have hL : ∑ a, ∑ b, (coordGram φ a b) ^ 2
      = ∑ a, ∑ b, ∑ i, ∑ j, (((φ i) a * (φ j) a) * ((φ i) b * (φ j) b)) := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    simp only [coordGram]
    rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hR : ∑ i, ∑ j, (gramK φ i j) ^ 2
      = ∑ i, ∑ j, ∑ a, ∑ b, (((φ i) a * (φ j) a) * ((φ i) b * (φ j) b)) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [gramK_coord φ i j, sq, Finset.sum_mul_sum]
  rw [hL, hR]
  exact sum_sum_comm4 (fun a b i j => (((φ i) a * (φ j) a) * ((φ i) b * (φ j) b)))

/-- 主对角迹：`∑ a, M a a = N`（单位向量假设）。 -/
theorem coordGram_trace {N d : ℕ} (φ : Fin N → EuclideanSpace ℝ (Fin d))
    (hunit : ∀ i, ‖φ i‖ = 1) :
    ∑ a, coordGram φ a a = (N : ℝ) := by
  have hcoord : ∀ i, ∑ a, (φ i) a * (φ i) a = (1 : ℝ) := by
    intro i
    rw [← gramK_coord φ i i]
    simp only [gramK]
    rw [real_inner_self_eq_norm_sq, hunit i]
    norm_num
  have h1 : ∑ a, coordGram φ a a = ∑ a, ∑ i, ((φ i) a * (φ i) a) := by
    apply Finset.sum_congr rfl
    intro a _
    simp only [coordGram]
  rw [h1, Finset.sum_comm]
  have h2 : ∑ i, ∑ a, ((φ i) a * (φ i) a) = ∑ _i : Fin N, (1 : ℝ) := by
    apply Finset.sum_congr rfl
    intro i _
    exact hcoord i
  rw [h2]
  simp

/-- V2.2①：离对角平方和下界 `N(N-d)/d`（只需 `1 ≤ d`；点态平方和下界不依赖 `d < N`，
故此处给强化陈述，`d < N` 由 V2.2② 使用）。 -/
theorem v2_2_offdiag_lower_bound {N d : ℕ} (φ : Fin N → EuclideanSpace ℝ (Fin d))
    (h1 : 1 ≤ d) (hunit : ∀ i, ‖φ i‖ = 1) :
    ((N : ℝ) * ((N : ℝ) - (d : ℝ))) / (d : ℝ) ≤ offDiagSq φ := by
  classical
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast h1
  -- 对角项：`K i i = 1`
  have hdiag : ∀ i, gramK φ i i = 1 := by
    intro i
    simp only [gramK]
    rw [real_inner_self_eq_norm_sq, hunit i]
    norm_num
  -- 逐行 Cauchy–Schwarz
  have hCS : (∑ a, coordGram φ a a) ^ 2 ≤
      (d : ℝ) * ∑ a, (coordGram φ a a) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin d)))
      (f := fun a => coordGram φ a a)
    simpa using h
  have hrowle : ∑ a, (coordGram φ a a) ^ 2
      ≤ ∑ a, ∑ b, (coordGram φ a b) ^ 2 := by
    apply Finset.sum_le_sum
    intro a _
    exact Finset.single_le_sum (f := fun b => (coordGram φ a b) ^ 2)
      (fun b _ => sq_nonneg _) (Finset.mem_univ a)
  have htrace := coordGram_trace φ hunit
  have hbig : (N : ℝ) ^ 2 ≤ (d : ℝ) * (∑ i, ∑ j, (gramK φ i j) ^ 2) := by
    have hstep1 : (N : ℝ) ^ 2 ≤ (d : ℝ) * ∑ a, (coordGram φ a a) ^ 2 := by
      rw [← htrace]
      exact hCS
    have hstep2 : (d : ℝ) * ∑ a, (coordGram φ a a) ^ 2
        ≤ (d : ℝ) * (∑ a, ∑ b, (coordGram φ a b) ^ 2) :=
      mul_le_mul_of_nonneg_left hrowle (le_of_lt hdpos)
    have hstep3 : ∑ a, ∑ b, (coordGram φ a b) ^ 2
        = ∑ i, ∑ j, (gramK φ i j) ^ 2 := v2_2_sum_sq_identity φ
    calc (N : ℝ) ^ 2 ≤ (d : ℝ) * ∑ a, (coordGram φ a a) ^ 2 := hstep1
      _ ≤ (d : ℝ) * (∑ a, ∑ b, (coordGram φ a b) ^ 2) := hstep2
      _ = (d : ℝ) * (∑ i, ∑ j, (gramK φ i j) ^ 2) := by rw [hstep3]
  -- 拆出对角项
  have hsplit : ∑ i, ∑ j, (gramK φ i j) ^ 2 = (N : ℝ) + offDiagSq φ := by
    calc ∑ i, ∑ j, (gramK φ i j) ^ 2
        = ∑ i, ((gramK φ i i) ^ 2
            + ∑ j ∈ univ.filter (fun j : Fin N => j ≠ i), (gramK φ i j) ^ 2) := by
          apply Finset.sum_congr rfl
          intro i _
          exact sum_sq_row_split φ i
      _ = (∑ i, (gramK φ i i) ^ 2)
            + ∑ i, ∑ j ∈ univ.filter (fun j : Fin N => j ≠ i), (gramK φ i j) ^ 2 :=
          Finset.sum_add_distrib
      _ = (N : ℝ) + offDiagSq φ := by
          simp only [offDiagSq]
          congr 1
          simp [hdiag]
  have hbig2 : (N : ℝ) ^ 2 ≤ (d : ℝ) * ((N : ℝ) + offDiagSq φ) := by
    rw [← hsplit]
    exact hbig
  rw [div_le_iff₀ hdpos]
  nlinarith [hbig2]

/-- 行和常数化：`∑_{j≠i} t = (N-1) * t`。 -/
theorem sum_filter_ne_const {N : ℕ} (i : Fin N) (hN : 1 ≤ N) (t : ℝ) :
    ∑ _j ∈ univ.filter (fun j : Fin N => j ≠ i), t = ((N : ℝ) - 1) * t := by
  rw [Finset.sum_const, nsmul_eq_mul, card_filter_ne_cast i hN]

/-- 离对角元平方恒为 `c` 时，离对角平方和等于 `N(N-1)c`
（V2.3 两个紧例"打平下界"的计算引擎）。 -/
theorem offDiagSq_of_offdiag_const {N d : ℕ} (φ : Fin N → EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (hN : 1 ≤ N) (hoff : ∀ i j : Fin N, i ≠ j → (gramK φ i j) ^ 2 = c) :
    offDiagSq φ = (N : ℝ) * ((N : ℝ) - 1) * c := by
  have hrow : ∀ i : Fin N,
      ∑ j ∈ univ.filter (fun j : Fin N => j ≠ i), (gramK φ i j) ^ 2
        = ((N : ℝ) - 1) * c := by
    intro i
    have hc : ∑ j ∈ univ.filter (fun j : Fin N => j ≠ i), (gramK φ i j) ^ 2
        = ∑ _j ∈ univ.filter (fun j : Fin N => j ≠ i), c := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hoff i j (Finset.mem_filter.mp hj).2.symm
    rw [hc, sum_filter_ne_const i hN c]
  simp only [offDiagSq]
  calc ∑ i, ∑ j ∈ univ.filter (fun j : Fin N => j ≠ i), (gramK φ i j) ^ 2
      = ∑ _i : Fin N, ((N : ℝ) - 1) * c := by
        apply Finset.sum_congr rfl
        intro i _
        exact hrow i
    _ = (N : ℝ) * ((N : ℝ) - 1) * c := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        ring

/-- V2.2②：存在一对 `i ≠ j` 使 `⟪φ i, φ j⟫² ≥ (N-d)/(d(N-1))`。 -/
theorem v2_2_exists_pair_lower_bound {N d : ℕ} (φ : Fin N → EuclideanSpace ℝ (Fin d))
    (h1 : 1 ≤ d) (hdN : d < N) (hunit : ∀ i, ‖φ i‖ = 1) :
    ∃ i j : Fin N, i ≠ j ∧
      ((N : ℝ) - (d : ℝ)) / ((d : ℝ) * ((N : ℝ) - 1)) ≤ (gramK φ i j) ^ 2 := by
  classical
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hdne : (d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast h1
    linarith
  have hN1ne : ((N : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  set t : ℝ := ((N : ℝ) - (d : ℝ)) / ((d : ℝ) * ((N : ℝ) - 1)) with ht
  by_contra hcon
  push_neg at hcon
  -- 每行严格小于 `(N-1) * t`
  have hrow : ∀ i : Fin N,
      ∑ j ∈ univ.filter (fun j : Fin N => j ≠ i), (gramK φ i j) ^ 2 < ((N : ℝ) - 1) * t := by
    intro i
    have hcardpos : 0 < (univ.filter (fun j : Fin N => j ≠ i)).card := by
      have hc := card_filter_ne_cast i hN1
      have hpos : (1 : ℝ) ≤ ((univ.filter (fun j : Fin N => j ≠ i)).card : ℝ) := by
        rw [hc]
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        linarith
      exact_mod_cast hpos
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hcardpos
    have hj₀ne : j₀ ≠ i := (Finset.mem_filter.mp hj₀).2
    have hle : ∀ j ∈ univ.filter (fun j : Fin N => j ≠ i), (gramK φ i j) ^ 2 ≤ t := by
      intro j hj
      exact le_of_lt (hcon i j (Finset.mem_filter.mp hj).2.symm)
    have hlt : ∃ j ∈ univ.filter (fun j : Fin N => j ≠ i), (gramK φ i j) ^ 2 < t :=
      ⟨j₀, hj₀, hcon i j₀ hj₀ne.symm⟩
    have hsum := Finset.sum_lt_sum hle hlt
    rwa [sum_filter_ne_const i hN1 t] at hsum
  -- 全行求和
  have htot : ∑ i, ∑ j ∈ univ.filter (fun j : Fin N => j ≠ i), (gramK φ i j) ^ 2
      < ∑ _i : Fin N, ((N : ℝ) - 1) * t := by
    apply Finset.sum_lt_sum
    · intro i _
      exact le_of_lt (hrow i)
    · exact ⟨⟨0, by omega⟩, Finset.mem_univ _, hrow ⟨0, by omega⟩⟩
  have hrhs : ∑ _i : Fin N, ((N : ℝ) - 1) * t = (N : ℝ) * (((N : ℝ) - 1) * t) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hrhs] at htot
  have htN : (N : ℝ) * (((N : ℝ) - 1) * t) = ((N : ℝ) * ((N : ℝ) - (d : ℝ))) / (d : ℝ) := by
    rw [ht]
    field_simp
  have hlt : offDiagSq φ < ((N : ℝ) * ((N : ℝ) - (d : ℝ))) / (d : ℝ) := by
    calc offDiagSq φ
        = ∑ i, ∑ j ∈ univ.filter (fun j : Fin N => j ≠ i), (gramK φ i j) ^ 2 := rfl
      _ < _ := htot.trans_eq htN
  have hge := v2_2_offdiag_lower_bound φ h1 hunit
  linarith

/-! ## 4. V2.3 Welch 界的精确紧例 -/

/-- 平面等边三角形的半边长 `√3 / 2`。 -/
noncomputable def triS : ℝ := Real.sqrt 3 / 2

theorem triS_sq : triS ^ 2 = 3 / 4 := by
  unfold triS
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- 等边三角形三顶点的坐标。 -/
def triCoords : Fin 3 → Fin 2 → ℝ :=
  ![![1, 0], ![-1 / 2, triS], ![-1 / 2, -triS]]

/-- 等边三角形三顶点（欧氏空间向量）。 -/
noncomputable def triVec : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  fun i => (EuclideanSpace.equiv (Fin 2) ℝ).symm (triCoords i)

theorem triVec_ofLp (i : Fin 3) (a : Fin 2) : (triVec i).ofLp a = triCoords i a := rfl

theorem triVec_unit (i : Fin 3) : ‖triVec i‖ = 1 := by
  have hinner : ⟪triVec i, triVec i⟫_ℝ = 1 := by
    fin_cases i <;>
      · rw [PiLp.inner_apply]
        simp [triVec, triCoords, Fin.sum_univ_two] <;> nlinarith [triS_sq]
  rw [real_inner_self_eq_norm_sq] at hinner
  nlinarith [norm_nonneg (triVec i)]

theorem triVec_pair_inner (i j : Fin 3) (hij : i ≠ j) :
    ⟪triVec i, triVec j⟫_ℝ = -(1 / 2) := by
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | (rw [PiLp.inner_apply]
         simp [triVec, triCoords, Fin.sum_univ_two] <;> nlinarith [triS_sq])

/-- V2.3①：`d = 2, N = 3` 的等边三角形紧例，逐对平方打平门限 `1/4`。 -/
theorem v2_3_triangle_exists :
    ∃ φ : Fin 3 → EuclideanSpace ℝ (Fin 2),
      (∀ i, ‖φ i‖ = 1) ∧
      (∀ i j, i ≠ j → ⟪φ i, φ j⟫_ℝ = -(1 / 2)) ∧
      (∀ i j, i ≠ j →
        (⟪φ i, φ j⟫_ℝ) ^ 2 = ((3 : ℝ) - 2) / (2 * ((3 : ℝ) - 1))) := by
  refine ⟨triVec, triVec_unit, triVec_pair_inner, ?_⟩
  intro i j hij
  rw [triVec_pair_inner i j hij]
  norm_num

/-- V2.3① 紧性：等边三角形的离对角平方和 `∑_{i≠j} ⟪φ i, φ j⟫² = 3/2`，
恰等于 V2.2 的和式下界 `N(N-d)/d = 3·(3-2)/2`（打平）。 -/
theorem v2_3_triangle_ties_bound : offDiagSq triVec = (3 : ℝ) * (3 - 2) / 2 := by
  have hoff : ∀ i j : Fin 3, i ≠ j → (gramK triVec i j) ^ 2 = (1 : ℝ) / 4 := by
    intro i j hij
    simp only [gramK]
    rw [triVec_pair_inner i j hij]
    norm_num
  rw [offDiagSq_of_offdiag_const triVec (1 / 4) (by norm_num) hoff]
  norm_num

/-- 正四面体归一化系数 `1 / √3`。 -/
noncomputable def invSqrt3 : ℝ := 1 / Real.sqrt 3

theorem invSqrt3_sq : invSqrt3 ^ 2 = 1 / 3 := by
  unfold invSqrt3
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- 3 位偶校验正四面体四顶点的坐标（已除以 `√3`）。 -/
def tetCoords : Fin 4 → Fin 3 → ℝ :=
  ![![invSqrt3, invSqrt3, invSqrt3], ![invSqrt3, -invSqrt3, -invSqrt3],
    ![-invSqrt3, invSqrt3, -invSqrt3], ![-invSqrt3, -invSqrt3, invSqrt3]]

/-- 正四面体四顶点（欧氏空间向量）。 -/
noncomputable def tetVec : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  fun i => (EuclideanSpace.equiv (Fin 3) ℝ).symm (tetCoords i)

theorem tetVec_unit (i : Fin 4) : ‖tetVec i‖ = 1 := by
  have hinner : ⟪tetVec i, tetVec i⟫_ℝ = 1 := by
    fin_cases i <;>
      · rw [PiLp.inner_apply]
        simp [tetVec, tetCoords, Fin.sum_univ_three] <;> nlinarith [invSqrt3_sq]
  rw [real_inner_self_eq_norm_sq] at hinner
  nlinarith [norm_nonneg (tetVec i)]

theorem tetVec_pair_inner (i j : Fin 4) (hij : i ≠ j) :
    ⟪tetVec i, tetVec j⟫_ℝ = -(1 / 3) := by
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | (rw [PiLp.inner_apply]
         simp [tetVec, tetCoords, Fin.sum_univ_three] <;> nlinarith [invSqrt3_sq])

/-- V2.3②：`d = 3, N = 4` 的正四面体紧例，逐对平方恰为 `1/9 = (N-d)/(d(N-1))`。 -/
theorem v2_3_tetrahedron_exists :
    ∃ φ : Fin 4 → EuclideanSpace ℝ (Fin 3),
      (∀ i, ‖φ i‖ = 1) ∧
      (∀ i j, i ≠ j → ⟪φ i, φ j⟫_ℝ = -(1 / 3)) ∧
      (∀ i j, i ≠ j →
        (⟪φ i, φ j⟫_ℝ) ^ 2 = ((4 : ℝ) - 3) / (3 * ((4 : ℝ) - 1))) := by
  refine ⟨tetVec, tetVec_unit, tetVec_pair_inner, ?_⟩
  intro i j hij
  rw [tetVec_pair_inner i j hij]
  norm_num

/-- V2.3② 紧性：正四面体的离对角平方和 `∑_{i≠j} ⟪φ i, φ j⟫² = 4/3`，
恰等于 V2.2 的和式下界 `N(N-d)/d = 4·(4-3)/3`（打平）。 -/
theorem v2_3_tetra_ties_bound : offDiagSq tetVec = (4 : ℝ) * (4 - 3) / 3 := by
  have hoff : ∀ i j : Fin 4, i ≠ j → (gramK tetVec i j) ^ 2 = (1 : ℝ) / 9 := by
    intro i j hij
    simp only [gramK]
    rw [tetVec_pair_inner i j hij]
    norm_num
  rw [offDiagSq_of_offdiag_const tetVec (1 / 9) (by norm_num) hoff]
  norm_num

end
end MathlibEnv.V3.Track2
