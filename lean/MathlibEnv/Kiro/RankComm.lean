import MathlibEnv.V5.Rank
import MathlibEnv.V5.Examples
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-
# MathlibEnv.Kiro.RankComm

Kiro 增补 K1（V5 之后，不修改 V1–V5 任何模块）：V5 题书 14 号 B2 的**秩方向之一**。

* `rankN_implies_comm`：若拉丁表张量 `T_f` 的复精确秩至多 `N`（`HasRankAtMost L N`），
  则所有相对变化两两交换，即 `commCount L = N^4`（`p = 1`）。
  证明照题书 §B2 第 2 步：行切片 `M_x` 是置换矩阵；`N` 项分解给 `M_x = W · diag(u(x)) · V`，
  可逆性迫使 `W`、`V`、每个对角因子都可逆；于是 `M_a M_b⁻¹ = W · diag(u(a)/u(b)) · W⁻¹`
  被同一个 `W` 同时对角化，两两交换；置换到矩阵的映射是单射，交换性搬回置换。
* `rank_gt_of_commCount_ne`：只要 `commCount L ≠ N^4`（一个不交换见证即可），
  就有 `∀ r ≤ N, ¬ HasRankAtMost L r`，即精确秩 `≥ N+1`。不依赖任何外部定理。
* 实例：`d8_rank_gt_eight`（`D₈` 群表秩 `≥ 9`）、`s3_rank_gt_six`（`S₃` 群表秩 `≥ 7`）。
  题书引用的精确值 11 与 9 仍依赖外部定理（Alder–Strassen、构造上界），这里只给无条件下界。
* `rankN_implies_abelianIsotope`：与 V5 的组合等价 `comm_iff_abelian_isotope` 拼接。

仍未证（B2 另一方向）：`p = 1 ⇒ R = N`（需交换置换矩阵同时对角化或阿贝尔群特征表）。
-/

open scoped BigOperators
open Matrix

namespace MathlibEnv.Kiro

open MathlibEnv.V5

variable {N : ℕ}

/-- 置换矩阵：`permMat σ z y = 1 ↔ σ y = z`。与张量切片 `T_f(x,·,·)` 的方向一致。 -/
def permMat (σ : Equiv.Perm (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun z y => if σ y = z then 1 else 0

theorem permMat_apply (σ : Equiv.Perm (Fin N)) (z y : Fin N) :
    permMat σ z y = if σ y = z then 1 else 0 := rfl

/-- 置换矩阵是乘法同态：`permMat σ * permMat τ = permMat (σ * τ)`。 -/
theorem permMat_mul (σ τ : Equiv.Perm (Fin N)) :
    permMat σ * permMat τ = permMat (σ * τ) := by
  ext z y
  rw [Matrix.mul_apply, permMat_apply, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (τ y)]
  · simp [permMat_apply]
  · intro k _ hk
    simp [permMat_apply, Ne.symm hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem permMat_one : permMat (1 : Equiv.Perm (Fin N)) = 1 := by
  ext z y
  rw [permMat_apply, Equiv.Perm.one_apply, Matrix.one_apply]
  by_cases h : z = y
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- 置换到矩阵的映射是单射。 -/
theorem permMat_injective : Function.Injective (permMat (N := N)) := by
  intro σ τ h
  refine Equiv.ext (fun y => ?_)
  have h1 := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M (σ y) y) h
  simp only [permMat_apply] at h1
  by_cases hτ : τ y = σ y
  · exact hτ.symm
  · simp [hτ] at h1

/-- 置换矩阵可逆（行列式是单位）。 -/
theorem isUnit_det_permMat (σ : Equiv.Perm (Fin N)) : IsUnit (permMat σ).det :=
  Matrix.isUnit_det_of_right_inverse (B := permMat σ⁻¹)
    (by rw [permMat_mul, mul_inv_cancel, permMat_one])

/-- 分解的输出因子矩阵 `W z i = w i z`。 -/
def facW (w : Fin N → Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun z i => w i z

/-- 分解的列因子矩阵 `V i y = v i y`。 -/
def facV (v : Fin N → Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i y => v i y

/-- 分解的行对角因子 `D_x = diag(u(·, x))`。 -/
def facD (u : Fin N → Fin N → ℂ) (x : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun i => u i x

/-- `N` 项分解下的行切片：`M_x = W · D_x · V`。 -/
theorem slice_eq (L : Latin N) (u v w : Fin N → Fin N → ℂ)
    (hT : ∀ x y z, (if L.row x y = z then (1 : ℂ) else 0) = ∑ i, u i x * v i y * w i z)
    (x : Fin N) : permMat (L.row x) = facW w * facD u x * facV v := by
  ext z y
  rw [Matrix.mul_apply, permMat_apply, hT x y z]
  simp only [facD, Matrix.mul_diagonal, facW, facV, Matrix.of_apply]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- 可逆性：`W`、`V` 可逆，且每个 `u i x ≠ 0`。 -/
theorem factors_invertible (L : Latin N) (u v w : Fin N → Fin N → ℂ)
    (hT : ∀ x y z, (if L.row x y = z then (1 : ℂ) else 0) = ∑ i, u i x * v i y * w i z)
    (x : Fin N) :
    IsUnit (facW w).det ∧ IsUnit (facV v).det ∧ ∀ i, u i x ≠ 0 := by
  have h0 : (facW w).det * (facD u x).det * (facV v).det ≠ 0 := by
    have h := (isUnit_det_permMat (L.row x)).ne_zero
    rwa [slice_eq L u v w hT x, Matrix.det_mul, Matrix.det_mul] at h
  have hD : (facD u x).det = ∏ i, u i x := Matrix.det_diagonal
  refine ⟨isUnit_iff_ne_zero.mpr ?_, isUnit_iff_ne_zero.mpr ?_, ?_⟩
  · intro hw
    apply h0
    rw [hw]
    ring
  · intro hv
    apply h0
    rw [hv]
    ring
  · intro i hi
    apply h0
    rw [hD, Finset.prod_eq_zero (Finset.mem_univ i) hi]
    ring

/-- 对角因子的逆是逐项取逆。 -/
theorem facD_inv (u : Fin N → Fin N → ℂ) (x : Fin N) (hx : ∀ i, u i x ≠ 0) :
    (facD u x)⁻¹ = Matrix.diagonal fun i => (u i x)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [facD, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact mul_inv_cancel₀ (hx i)

/-- 相对变化的矩阵被同一个 `W` 对角化：`M_a M_b⁻¹ = W · diag(u(a)/u(b)) · W⁻¹`。 -/
theorem permMat_delta (L : Latin N) (u v w : Fin N → Fin N → ℂ)
    (hT : ∀ x y z, (if L.row x y = z then (1 : ℂ) else 0) = ∑ i, u i x * v i y * w i z)
    (a b : Fin N) :
    permMat (L.delta a b) =
      facW w * Matrix.diagonal (fun i => u i a * (u i b)⁻¹) * (facW w)⁻¹ := by
  obtain ⟨hWu, hVu, hb⟩ := factors_invertible L u v w hT b
  have hDu : IsUnit (facD u b).det := by
    rw [facD, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => hb i))
  have hVV : facV v * (facV v)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hVu
  have hDD : facD u b * (facD u b)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hDu
  have hWW : facW w * (facW w)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hWu
  have hinvb : permMat ((L.row b)⁻¹) = (facV v)⁻¹ * (facD u b)⁻¹ * (facW w)⁻¹ := by
    have h1 : permMat (L.row b) * permMat ((L.row b)⁻¹) = 1 := by
      rw [permMat_mul, mul_inv_cancel, permMat_one]
    have h2 : (facW w * facD u b * facV v) * ((facV v)⁻¹ * (facD u b)⁻¹ * (facW w)⁻¹) = 1 := by
      calc (facW w * facD u b * facV v) * ((facV v)⁻¹ * (facD u b)⁻¹ * (facW w)⁻¹)
          = facW w * facD u b * (facV v * (facV v)⁻¹) * (facD u b)⁻¹ * (facW w)⁻¹ := by
            simp only [mul_assoc]
        _ = facW w * (facD u b * (facD u b)⁻¹) * (facW w)⁻¹ := by
            rw [hVV, mul_one]
            simp only [mul_assoc]
        _ = 1 := by rw [hDD, mul_one, hWW]
    calc permMat ((L.row b)⁻¹) = (permMat (L.row b))⁻¹ := (Matrix.inv_eq_right_inv h1).symm
      _ = (facW w * facD u b * facV v)⁻¹ := by rw [slice_eq L u v w hT b]
      _ = (facV v)⁻¹ * (facD u b)⁻¹ * (facW w)⁻¹ := Matrix.inv_eq_right_inv h2
  calc permMat (L.delta a b) = permMat (L.row a) * permMat ((L.row b)⁻¹) := by
        rw [Latin.delta, permMat_mul]
    _ = (facW w * facD u a * facV v) * ((facV v)⁻¹ * (facD u b)⁻¹ * (facW w)⁻¹) := by
        rw [slice_eq L u v w hT a, hinvb]
    _ = facW w * facD u a * (facV v * (facV v)⁻¹) * (facD u b)⁻¹ * (facW w)⁻¹ := by
        simp only [mul_assoc]
    _ = facW w * (facD u a * (facD u b)⁻¹) * (facW w)⁻¹ := by
        rw [hVV, mul_one]
        simp only [mul_assoc]
    _ = facW w * Matrix.diagonal (fun i => u i a * (u i b)⁻¹) * (facW w)⁻¹ := by
        rw [facD_inv u b hb, facD, Matrix.diagonal_mul_diagonal]

/-- **K1（B2 秩方向之一）**：复精确秩至多 `N` ⇒ 全部相对变化交换，`commCount L = N^4`。 -/
theorem rankN_implies_comm (L : Latin N) (h : HasRankAtMost L N) : commCount L = N ^ 4 := by
  obtain ⟨u, v, w, hT⟩ := h
  apply commCount_eq_total_of_all_commute
  intro a b c d
  obtain ⟨hWu, -, -⟩ := factors_invertible L u v w hT a
  have hWW : (facW w)⁻¹ * facW w = 1 := Matrix.nonsing_inv_mul _ hWu
  show L.delta a b * L.delta c d = L.delta c d * L.delta a b
  apply permMat_injective
  rw [← permMat_mul, ← permMat_mul, permMat_delta L u v w hT a b, permMat_delta L u v w hT c d]
  set X : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun i => u i a * (u i b)⁻¹) with hX
  set Y : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun i => u i c * (u i d)⁻¹) with hY
  have hXY : X * Y = Y * X := by
    rw [hX, hY, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    ring
  calc facW w * X * (facW w)⁻¹ * (facW w * Y * (facW w)⁻¹)
      = facW w * X * ((facW w)⁻¹ * facW w) * Y * (facW w)⁻¹ := by simp only [mul_assoc]
    _ = facW w * (X * Y) * (facW w)⁻¹ := by
        rw [hWW, mul_one]
        simp only [mul_assoc]
    _ = facW w * (Y * X) * (facW w)⁻¹ := by rw [hXY]
    _ = facW w * Y * ((facW w)⁻¹ * facW w) * X * (facW w)⁻¹ := by
        rw [hWW, mul_one]
        simp only [mul_assoc]
    _ = facW w * Y * (facW w)⁻¹ * (facW w * X * (facW w)⁻¹) := by simp only [mul_assoc]

/-- 一个不交换见证就够：`commCount L ≠ N^4` ⇒ 精确秩 `≥ N + 1`。 -/
theorem rank_gt_of_commCount_ne (L : Latin N) (hne : commCount L ≠ N ^ 4) :
    ∀ r, r ≤ N → ¬ HasRankAtMost L r := by
  intro r hr hrank
  rcases Nat.lt_or_ge r N with hlt | hge
  · exact no_rank_below_N L r hlt hrank
  · have hrN : r = N := le_antisymm hr hge
    subst hrN
    exact hne (rankN_implies_comm L hrank)

/-- 与 V5 组合等价拼接：秩 `N` ⇒ 阿贝尔群同位（`N > 0`）。 -/
theorem rankN_implies_abelianIsotope (hN : 0 < N) (L : Latin N) (h : HasRankAtMost L N) :
    IsAbelianIsotope L :=
  (comm_iff_abelian_isotope hN L).mp (rankN_implies_comm L h)

/-- `D₈` 群表：精确复秩 `≥ 9`（无条件；题书的精确值 11 依赖外部定理）。 -/
theorem d8_rank_gt_eight : ∀ r, r ≤ 8 → ¬ HasRankAtMost exD8Latin r :=
  rank_gt_of_commCount_ne exD8Latin (by rw [d8_commCount]; norm_num)

/-- `S₃` 群表：精确复秩 `≥ 7`（无条件；题书的精确值 9 依赖外部定理）。 -/
theorem s3_rank_gt_six :
    ∀ r, r ≤ 6 → ¬ HasRankAtMost (Latin.ofGroup 6 (Equiv.Perm (Fin 3)) exS3Equiv) r :=
  rank_gt_of_commCount_ne _ (by rw [s3_commCount]; norm_num)

end MathlibEnv.Kiro

/-! 公理足迹自检（编译时打印；只允许 `propext / Classical.choice / Quot.sound`）。 -/
#print axioms MathlibEnv.Kiro.rankN_implies_comm
#print axioms MathlibEnv.Kiro.rank_gt_of_commCount_ne
#print axioms MathlibEnv.Kiro.rankN_implies_abelianIsotope
#print axioms MathlibEnv.Kiro.d8_rank_gt_eight
#print axioms MathlibEnv.Kiro.s3_rank_gt_six
