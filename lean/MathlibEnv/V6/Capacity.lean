import MathlibEnv.V6.Core

/-
# MathlibEnv.V6.Capacity

V6 包 `capacity`（题 A1–A6）：共享编码的容量与容错。

## 内容与状态（逐条见 `plan_v6/runs/capacity/RESULT.md`）

* **A4（已证，纯线性代数）**：
  * `a4Score` / `a4ScoreMat` / `a4Feat` / `a4HeadMat` / `a4FracMat` / `a4Coeff`：
    `m` 个仿射头（分数 `b + ∑ a_j·sgn_j(z)`）加上平凡常数头（恒 1）构成的**分数矩阵**，
    行 = `m+1` 个头，列 = `2^n` 个编码行；`a4Feat` 是“编码行补常数 1”的 `(n+1) × 2^n` 评估矩阵。
  * `a4_rank_le`：分数矩阵秩 `≤ m+1`（行数界）；`a4_rank_le_feature`：秩 `≤ n+1`
    （因为分数矩阵因子化为 `系数矩阵 * a4Feat`，每列都是 `(z,1)` 的线性函数）。
  * `chi_mul_self` / `chi_eq_one_or_neg_one` / `chi_cast_eq_track3` / `chi_sum_mul`：
    任务符号矩阵的行是 Walsh–Hadamard 行，两两正交且范数平方为 `2^n`。
  * `ForsterRowOrthogonal`：**Forster 型下界的外部假设**（外部定理，未在本工程形式化；
    见 cslib-frontier 的 `Cslib.Communication` 的 Forster 条目）：行两两正交的 `±1` 矩阵，
    任何符号实现它的实矩阵的秩至少为 `√(行数·列数)/‖M‖ = √行数`，等价地
    `行数 ≤ 秩²`。
  * `a4_forster_bound`：在 `ForsterRowOrthogonal` 下，`m` 个严格可读任务的符号矩阵
    符号实现秩 `≤ n+1`，故 **`m ≤ (n+1)^2`**（容量上界是二次的，不是指数的；
    2^{n/2} 是 Hadamard 矩阵的符号秩，不是可读任务数的下界）。
  * `a4_forster_bound_all_parities`：若**全部** `2^n` 个 Walsh 任务（含空任务）都被仿射头
    严格读出，则 `Forster + 秩 ≤ n+1` 强制 **`2^n ≤ (n+1)^2`**；`a4_not_all_parities_six`
    在 `n = 6` 时给出矛盾（`64 ≤ 49` 为假）。
  * `a4_not_imply_sqrt`（**红队修正版**）：命题“对一切 `n m`，`HasK n m → √(2^n) ≤ m+1`”
    是假的；见证 `n = 7, m = 9`（V4 `a1_block_lower 7` 给 9 个可读任务，而
    `√128 ≈ 11.31 > 10`）。**量词说明**：题书原句“**全部**奇偶严格可读时 `m+1 ≥ 2^{n/2}`”
    在“全部 `2^n` 个任务可读”的量词下平凡真；本定理只否定被误读成“对一切 `HasK n m`”的版本。
    旧的 `a4_literal_claim_refuted` 已按红队意见 **WITHDRAWN**（它只是算术事实，不是对 A4 的反驳）。
  * `a4_walsh_independent`：Walsh 特征族线性无关 ⇒ 任意精确实值线性读数至少需要
    “任务数”个特征。`a4_strict_readout_gap_eight`：`n = 8` 时严格 `±1` 仿射头至多读
    `81` 个任务，而实值 Walsh 特征可读全部 `255` 个（指数级损失的具体化）。
  * `a4_real_features_read_all`：若允许任意实值特征（全部 `2^n` 个 Walsh 特征），
    每个任务都是它们的精确线性泛函（Walsh 展开），即二值/±1 读数相对任意实读数的
    **指数级损失**：`(n+1)^2` vs `2^n - 1`。

* **A1（外部证书）**：`a1_m6_eq_eight_of_external_cert` 把 `hcert` 作为**显式外部假设**
  重述 `M(6) = 8`；`hcert` 由 `scripts/kiro_m6_certificate.py` 对 94,572 个 5 元阈值函数的
  枚举核对（最小值 `43/64`），不是 Mathlib 定理，也不宣称 `n ≤ 6` 全部机检。

* **A6（有限，Z3² 可加读数）**：`A6` 命名空间：方向 `d ∈ Z3²` 给出三分类
  `x ↦ d₁x₁ + d₂x₂`；读数 = 每坐标、每类自由打分的可加分数（严格 argmax）。
  恒等编码下 `(1,0)`、`(0,1)` 两个方向可读（`A6.reads_d0`、`A6.reads_d1`），
  另外两个方向 `(1,1)`、`(1,2)` 不可读（`A6.not_reads_dSum`、`A6.not_reads_dDiff`），
  证明是横截线（每行每列恰一点）上的可加性和正负矛盾；四个射影方向的覆盖由
  `A6.dir_complete` 机检。
  **A6 见证（NEW）**：`A6.a6_witness`（+ 四条 `a6_witness_d0/d1/dSum/dDiff`）在 `Fin 9`
  上给出显式编码 `grid 372 = [0,1,3,2,4,7,5,6,8]` 与四张整数打分表，`decide` 逐点核验
  四个方向 `x`、`y`、`x+y`、`x−y` 全部严格可读（margin ≥ 1）。故"3 个以上方向是否可能"
  的答案是**可能**；穷举（10080 个规范编码 × 4 方向，见 `runs/capacity/`）表明最大 = 4、
  432 个编码读出全部 4 个方向。恒等编码只是"先验 2 个方向"，不是最优。

本文件不使用任何占位；公理足迹只用 `propext / Classical.choice / Quot.sound`。
-/

open Finset
open scoped BigOperators

namespace MathlibEnv.V6
namespace Capacity

/-! ## A4：分数矩阵、秩界与 Forster 下界 -/

/-- 实数化的符号坐标：`true ↦ -1`、`false ↦ 1`。 -/
def a4sgnR {n : ℕ} (z : Side n) (i : Fin n) : ℝ := if z i then -1 else 1

theorem a4sgnR_mul_self {n : ℕ} (z : Side n) (i : Fin n) :
    a4sgnR z i * a4sgnR z i = 1 := by
  unfold a4sgnR
  split <;> norm_num

/-- 单个仿射头的分数 `b + ∑_j a_j · z_j`。 -/
noncomputable def a4Score {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (z : Side n) : ℝ :=
  b + ∑ j, a j * a4sgnR z j

/-- 任务分数矩阵：行 = 任务 `ι`，列 = `2^n` 个编码行。 -/
noncomputable def a4ScoreMat {n : ℕ} {ι : Type} (a : ι → Fin n → ℝ) (b : ι → ℝ) :
    Matrix ι (Side n) ℝ :=
  Matrix.of fun i z => a4Score (a i) (b i) z

/-- 编码行补常数 1 的评估矩阵：`(n+1) × 2^n`，第 0 行恒 `1`，第 `k+1` 行是 `sgn_k(z)`。 -/
noncomputable def a4Feat (n : ℕ) : Matrix (Fin (n + 1)) (Side n) ℝ :=
  Matrix.of fun j z => Fin.cases (1 : ℝ) (fun k => a4sgnR z k) j

/-- 任务侧系数矩阵：第 0 列常数项、第 `k+1` 列是第 `k` 个坐标权重。 -/
noncomputable def a4HeadMat {n : ℕ} {ι : Type} (a : ι → Fin n → ℝ) (b : ι → ℝ) :
    Matrix ι (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => Fin.cases (b i) (fun k => a i k) j

/-- 因子化：分数矩阵 = 系数矩阵 × 补 1 的评估矩阵。 -/
theorem a4ScoreMat_eq_mul {n : ℕ} {ι : Type} (a : ι → Fin n → ℝ) (b : ι → ℝ) :
    a4ScoreMat a b = a4HeadMat a b * a4Feat n := by
  ext i z
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [a4ScoreMat, a4HeadMat, a4Feat, a4Score]

/-- **A4 秩界（有效形式）**：分数矩阵秩 `≤ n+1`（每列是 `(z,1)` 的线性函数）。 -/
theorem a4_score_rank_le {n : ℕ} {ι : Type} [Fintype ι] (a : ι → Fin n → ℝ) (b : ι → ℝ) :
    (a4ScoreMat a b).rank ≤ n + 1 := by
  rw [a4ScoreMat_eq_mul]
  calc (a4HeadMat a b * a4Feat n).rank ≤ (a4Feat n).rank := Matrix.rank_mul_le_right _ _
    _ ≤ n + 1 := by
        have h := Matrix.rank_le_card_height (a4Feat n)
        simpa using h

/-- **A4 分数矩阵**：行 0 = 平凡常数头（恒 `1`），行 `i+1` = 第 `i` 个任务的分数。 -/
noncomputable def a4FracMat {n m : ℕ} (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    Matrix (Fin (m + 1)) (Side n) ℝ :=
  Matrix.of fun i => Fin.cases (fun _ => (1 : ℝ)) (fun k => a4ScoreMat a b k) i

/-- 分数矩阵左侧的系数矩阵：第 0 行 = 常数头的单位行。 -/
noncomputable def a4Coeff {n m : ℕ} (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i => Fin.cases (fun j => Fin.cases (1 : ℝ) (fun _ => 0) j)
    (fun k => a4HeadMat a b k) i

theorem a4FracMat_eq_mul {n m : ℕ} (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    a4FracMat a b = a4Coeff a b * a4Feat n := by
  ext i z
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [a4FracMat, a4Coeff, a4Feat]
  · rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [a4FracMat, a4Coeff, a4Feat, a4HeadMat, a4ScoreMat, a4Score]

/-- **A4 秩界（字面形式）**：分数矩阵秩 `≤ m+1`。 -/
theorem a4_rank_le {n m : ℕ} (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    (a4FracMat a b).rank ≤ m + 1 := by
  have h := Matrix.rank_le_card_height (a4FracMat a b)
  simpa using h

/-- **A4 秩界（分数矩阵的 `n+1` 形式）**：秩 `≤ n+1`。 -/
theorem a4_rank_le_feature {n m : ℕ} (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    (a4FracMat a b).rank ≤ n + 1 := by
  rw [a4FracMat_eq_mul]
  calc (a4Coeff a b * a4Feat n).rank ≤ (a4Feat n).rank := Matrix.rank_mul_le_right _ _
    _ ≤ n + 1 := by
        have h := Matrix.rank_le_card_height (a4Feat n)
        simpa using h

/-! ### Walsh–Hadamard 结构（符号矩阵的行正交） -/

/-- `sgn` 的平方为 1。 -/
theorem sgn_mul_self {n : ℕ} (z : Side n) (i : Fin n) : sgn z i * sgn z i = 1 := by
  unfold sgn
  split <;> norm_num

/-- Walsh 特征的平方为 1。 -/
theorem chi_mul_self {n : ℕ} (T : Finset (Fin n)) (z : Side n) : chi T z * chi T z = 1 := by
  rw [chi, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun i _ => sgn_mul_self z i)

/-- Walsh 特征只取 `±1`。 -/
theorem chi_eq_one_or_neg_one {n : ℕ} (T : Finset (Fin n)) (z : Side n) :
    chi T z = 1 ∨ chi T z = -1 :=
  Int.eq_one_or_neg_one_of_mul_eq_one (chi_mul_self T z)

/-- Walsh 特征的实数化也只取 `±1`。 -/
theorem chi_cast_eq_one_or_neg_one {n : ℕ} (T : Finset (Fin n)) (z : Side n) :
    ((chi T z : ℤ) : ℝ) = 1 ∨ ((chi T z : ℤ) : ℝ) = -1 := by
  rcases chi_eq_one_or_neg_one T z with h | h
  · left; rw [h]; norm_num
  · right; rw [h]; norm_num

/-- V6 的整数 Walsh 特征与 `Track3` 的实 Walsh 特征逐点一致。 -/
theorem chi_cast_eq_track3 {n : ℕ} (T : Finset (Fin n)) (z : Side n) :
    ((chi T z : ℤ) : ℝ) = MathlibEnv.Track3.chi T z := by
  rw [chi, MathlibEnv.Track3.chi, Finset.prod_ite_mem, Finset.univ_inter]
  push_cast
  refine Finset.prod_congr rfl (fun i _ => ?_)
  unfold sgn MathlibEnv.Track3.eps
  cases z i <;> norm_num

/-- **Walsh–Hadamard 行正交**：`∑_z χ_S(z)χ_T(z) = 2^n δ_{S,T}`。 -/
theorem chi_sum_mul {n : ℕ} (S T : Finset (Fin n)) :
    (∑ z : Side n, ((chi S z : ℤ) : ℝ) * ((chi T z : ℤ) : ℝ))
      = if S = T then (2 : ℝ) ^ n else 0 := by
  simp_rw [chi_cast_eq_track3]
  exact MathlibEnv.Track3.chi_orthogonal S T

/-- 任意立方体双射保持 Walsh 正交性（双射只重排求和）。 -/
theorem chi_sum_mul_comp {n : ℕ} (e : Equiv.Perm (Side n)) (S T : Finset (Fin n)) :
    (∑ z : Side n, ((chi S (e.symm z) : ℤ) : ℝ) * ((chi T (e.symm z) : ℤ) : ℝ))
      = if S = T then (2 : ℝ) ^ n else 0 := by
  rw [Equiv.sum_comp e.symm (fun z => ((chi S z : ℤ) : ℝ) * ((chi T z : ℤ) : ℝ))]
  exact chi_sum_mul S T

/-- `Side n` 的基数（编码行数）。 -/
theorem card_side (n : ℕ) : Fintype.card (Side n) = 2 ^ n := by
  simp [Side]

/-! ### Forster 型外部假设与容量上界 -/

/-- **Forster 型外部假设**（外部定理，未在本工程形式化）：
行两两正交、范数平方为列数的 `±1` 矩阵 `M`，任何满足 `0 < B i z * M i z` 的实矩阵 `B`
（即 `B` 符号实现 `M`）的秩至少 `√行数`；等价地 `行数 ≤ rank(B)^2`。

来源：J. Forster, *A linear lower bound on the unbounded error probabilistic communication
complexity*, JCSS 65(4):612–625, 2002；cslib-frontier 的
`CslibFrontier.Computability.Communication.Forster` 给出 Lean 参照但**未安装在本地**，
故这里作为显式假设，而不是 Mathlib 定理。 -/
def ForsterRowOrthogonal : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (M B : Matrix ι κ ℝ),
    (∀ i z, M i z = 1 ∨ M i z = -1) →
    (∀ i z, 0 < B i z * M i z) →
    (∀ i j, (∑ z, M i z * M j z) = if i = j then (Fintype.card κ : ℝ) else 0) →
    Fintype.card ι ≤ B.rank ^ 2

/-- **A4 的核心（一般正交 `±1` 族）**：若 `m` 个两两正交、范数平方为 `2^n` 的 `±1` 读数
都被 `m` 个仿射头严格同号读出，则 `m ≤ (n+1)^2`。

证明：`ForsterRowOrthogonal` 给 `m ≤ rank(B)^2`；而分数矩阵 `B` 的每列是 `(z,1)` 的线性函数，
故 `rank(B) ≤ n+1`。 -/
theorem a4_capacity_of_orthogonal_family (hF : ForsterRowOrthogonal) {n m : ℕ}
    (g : Fin m → Side n → ℝ)
    (hsign : ∀ i z, g i z = 1 ∨ g i z = -1)
    (horth : ∀ i j, (∑ z, g i z * g j z)
      = if i = j then (Fintype.card (Side n) : ℝ) else 0)
    (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (hRead : ∀ (i : Fin m) (z : Side n), 0 < g i z * a4Score (a i) (b i) z) :
    m ≤ (n + 1) ^ 2 := by
  let B : Matrix (Fin m) (Side n) ℝ := a4ScoreMat a b
  have hRead' : ∀ (i : Fin m) (z : Side n), 0 < B i z * g i z := by
    intro i z
    have h := hRead i z
    show 0 < a4Score (a i) (b i) z * g i z
    rw [mul_comm]
    exact h
  have h := hF g B hsign hRead' horth
  have hBrank : B.rank ≤ n + 1 := a4_score_rank_le a b
  have hm : m ≤ B.rank ^ 2 := by simpa [Fintype.card_fin] using h
  calc m ≤ B.rank ^ 2 := hm
    _ ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left hBrank 2

/-- **A4（Forster 型容量上界，恒等编码）**：`m` 个两两不同、严格可读的 Walsh 任务满足
`m ≤ (n+1)^2`。即：每个任务的符号行贡献 `√m` 的符号秩下界，而分数矩阵的秩至多 `n+1`。

这是 A4 的正确量级结论：**容量至多二次**（不是指数）。 -/
theorem a4_forster_bound (hF : ForsterRowOrthogonal) {n m : ℕ}
    (S : Fin m → Finset (Fin n)) (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (hInj : Function.Injective S)
    (hRead : ∀ (i : Fin m) (z : Side n),
      0 < ((chi (S i) z : ℤ) : ℝ) * a4Score (a i) (b i) z) :
    m ≤ (n + 1) ^ 2 := by
  have horth : ∀ i j, (∑ z, ((chi (S i) z : ℤ) : ℝ) * ((chi (S j) z : ℤ) : ℝ))
      = if i = j then (Fintype.card (Side n) : ℝ) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      calc (∑ z, ((chi (S i) z : ℤ) : ℝ) * ((chi (S i) z : ℤ) : ℝ))
          = ∑ _z : Side n, (1 : ℝ) := by
            refine Finset.sum_congr rfl (fun z _ => ?_)
            have h := chi_mul_self (S i) z
            rw [← Int.cast_mul, h, Int.cast_one]
        _ = (Fintype.card (Side n) : ℝ) := by simp
    · rw [if_neg hij]
      have hST : S i ≠ S j := fun h => hij (hInj h)
      rw [chi_sum_mul (S i) (S j), if_neg hST]
  exact a4_capacity_of_orthogonal_family hF (fun i z => ((chi (S i) z : ℤ) : ℝ))
    (fun i z => chi_cast_eq_one_or_neg_one (S i) z) horth a b hRead

/-- **A4（Forster 型容量上界，任意双射编码）**：对任意立方体双射 `e`，若 `m` 个 Walsh 任务
`χ_{S_i} ∘ e⁻¹` 都被仿射头严格读出（`S_i` 两两不同），则 `m ≤ (n+1)^2`。
这是题书 A4 所指的“共享编码”模型的完整形式。 -/
theorem a4_forster_bound_encoding (hF : ForsterRowOrthogonal) {n m : ℕ}
    (e : Equiv.Perm (Side n)) (S : Fin m → Finset (Fin n))
    (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (hInj : Function.Injective S)
    (hRead : ∀ (i : Fin m) (z : Side n),
      0 < ((chi (S i) (e.symm z) : ℤ) : ℝ) * a4Score (a i) (b i) z) :
    m ≤ (n + 1) ^ 2 := by
  have horth : ∀ i j,
      (∑ z, ((chi (S i) (e.symm z) : ℤ) : ℝ) * ((chi (S j) (e.symm z) : ℤ) : ℝ))
        = if i = j then (Fintype.card (Side n) : ℝ) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      calc (∑ z, ((chi (S i) (e.symm z) : ℤ) : ℝ) * ((chi (S i) (e.symm z) : ℤ) : ℝ))
          = ∑ _z : Side n, (1 : ℝ) := by
            refine Finset.sum_congr rfl (fun z _ => ?_)
            have h := chi_mul_self (S i) (e.symm z)
            rw [← Int.cast_mul, h, Int.cast_one]
        _ = (Fintype.card (Side n) : ℝ) := by simp
    · rw [if_neg hij]
      have hST : S i ≠ S j := fun h => hij (hInj h)
      rw [chi_sum_mul_comp e (S i) (S j), if_neg hST]
  exact a4_capacity_of_orthogonal_family hF
    (fun i z => ((chi (S i) (e.symm z) : ℤ) : ℝ))
    (fun i z => chi_cast_eq_one_or_neg_one (S i) (e.symm z)) horth a b hRead

/-- **A4（全部奇偶时 Forster 给出的指数矛盾）**：若 `2^n` 个 Walsh 任务（含空任务）
全部被仿射头严格读出，则 `2^n ≤ (n+1)^2`。左端指数、右端二次，故只有很小的 `n` 才可能。 -/
theorem a4_forster_bound_all_parities (hF : ForsterRowOrthogonal) {n : ℕ}
    (a : Finset (Fin n) → Fin n → ℝ) (b : Finset (Fin n) → ℝ)
    (hRead : ∀ (T : Finset (Fin n)) (z : Side n),
      0 < ((chi T z : ℤ) : ℝ) * a4Score (a T) (b T) z) :
    (2 : ℕ) ^ n ≤ (n + 1) ^ 2 := by
  let M : Matrix (Finset (Fin n)) (Side n) ℝ := fun T z => ((chi T z : ℤ) : ℝ)
  let B : Matrix (Finset (Fin n)) (Side n) ℝ := a4ScoreMat a b
  have hM1 : ∀ i z, M i z = 1 ∨ M i z = -1 := by
    intro i z
    rcases chi_eq_one_or_neg_one i z with h | h
    · left; simp [M, h]
    · right; simp [M, h]
  have hMB : ∀ i z, 0 < B i z * M i z := by
    intro i z
    have h := hRead i z
    show 0 < a4Score (a i) (b i) z * ((chi i z : ℤ) : ℝ)
    rw [mul_comm]
    exact h
  have hOrth : ∀ i j, (∑ z, M i z * M j z)
      = if i = j then (Fintype.card (Side n) : ℝ) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      calc (∑ z, M i z * M i z) = ∑ _z : Side n, (1 : ℝ) := by
            refine Finset.sum_congr rfl (fun z _ => ?_)
            have h := chi_mul_self i z
            show ((chi i z : ℤ) : ℝ) * ((chi i z : ℤ) : ℝ) = 1
            rw [← Int.cast_mul, h, Int.cast_one]
        _ = (Fintype.card (Side n) : ℝ) := by simp
    · rw [if_neg hij]
      rw [chi_sum_mul i j, if_neg hij]
  have h := hF M B hM1 hMB hOrth
  have hBrank : B.rank ≤ n + 1 := a4_score_rank_le a b
  have hcard : Fintype.card (Finset (Fin n)) = 2 ^ n := by simp
  have hm : 2 ^ n ≤ B.rank ^ 2 := by
    rw [hcard] at h
    exact h
  calc (2 : ℕ) ^ n ≤ B.rank ^ 2 := hm
    _ ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left hBrank 2

/-- **A4 推论（`n = 6` 时全部奇偶严格可读不可能）**：`Forster` 型假设下，
不存在仿射头把 `2^6 = 64` 个 Walsh 任务全部严格读出。 -/
theorem a4_not_all_parities_six (hF : ForsterRowOrthogonal) :
    ¬ ∃ (a : Finset (Fin 6) → Fin 6 → ℝ) (b : Finset (Fin 6) → ℝ),
      ∀ (T : Finset (Fin 6)) (z : Side 6),
        0 < ((chi T z : ℤ) : ℝ) * a4Score (a T) (b T) z := by
  rintro ⟨a, b, hRead⟩
  have h := a4_forster_bound_all_parities hF a b hRead
  norm_num at h

/-- 算术事实：`√(2^7) = √128 > 10`（供 `a4_not_imply_sqrt` 使用）。 -/
theorem sqrt_two_pow_seven_gt_ten : (10 : ℝ) < Real.sqrt ((2 : ℝ) ^ 7) := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

/-- **A4（红队修正版，`a4_not_imply_sqrt`）**：命题
“对一切 `n m`，`HasK n m → √(2^n) ≤ m+1`” 是**假的**。
见证 `n = 7, m = 9`：V4 的 3+3+1 分块构造 `a1_block_lower 7 : HasK 7 9` 给出 9 个
同时可读任务，而 `√128 ≈ 11.31 > 10 = m+1`。

**量词说明**：题书 A4 的原句是“**全部**奇偶严格可读时 `m+1 ≥ 2^{n/2}`”。
在“全部 `2^n` 个任务（含空任务）都可读”的量词下，`m = 2^n`，命题是**平凡真**的；
本定理否定的是把它误读成“对一切 `HasK n m` 成立”的版本。
（旧的 `a4_literal_claim_refuted` 已按红队意见 **WITHDRAWN**：它只证明了 `√128 > 10`
这一算术事实，被错误地当成对题书 A4 原句的反驳。） -/
theorem a4_not_imply_sqrt :
    ¬ ∀ (n m : ℕ), MathlibEnv.V4.HasK n m → Real.sqrt ((2 : ℝ) ^ n) ≤ (m : ℝ) + 1 := by
  intro h
  have h7 : Real.sqrt ((2 : ℝ) ^ 7) ≤ (9 : ℝ) + 1 := by
    have hK : MathlibEnv.V4.HasK 7 9 := by simpa using MathlibEnv.V4.a1_block_lower 7
    exact h 7 9 hK
  have hlt := sqrt_two_pow_seven_gt_ten
  linarith

/-- **Walsh 特征族线性无关**：`∑_S c_S χ_S = 0`（逐点）⇒ 全部 `c_S = 0`。
这是“任意实值线性读数的特征数必须 ≥ 任务数”的线性代数根源
（`m` 个不同的 Walsh 任务线性无关，故任何精确表示它们的特征族至少需要 `m` 个特征）。 -/
theorem a4_walsh_independent {n : ℕ} (c : Finset (Fin n) → ℝ)
    (h : ∀ z : Side n, ∑ S, c S * ((chi S z : ℤ) : ℝ) = 0) : ∀ S, c S = 0 := by
  intro T
  have hzero : (∑ z : Side n,
      (∑ S : Finset (Fin n), c S * ((chi S z : ℤ) : ℝ)) * ((chi T z : ℤ) : ℝ)) = 0 := by
    refine Finset.sum_eq_zero (fun z _ => ?_)
    rw [h z, zero_mul]
  have hexp : (∑ z : Side n,
      (∑ S : Finset (Fin n), c S * ((chi S z : ℤ) : ℝ)) * ((chi T z : ℤ) : ℝ))
      = ∑ S : Finset (Fin n),
          c S * (∑ z : Side n, ((chi S z : ℤ) : ℝ) * ((chi T z : ℤ) : ℝ)) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    ring
  rw [hexp] at hzero
  simp only [chi_sum_mul] at hzero
  rw [Finset.sum_eq_single T] at hzero
  · rw [if_pos rfl] at hzero
    exact (mul_eq_zero.mp hzero).resolve_right (pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0))
  · intro S _ hS
    rw [if_neg hS, mul_zero]
  · intro hT
    exact absurd (Finset.mem_univ T) hT

/-- **A4 的“二值 vs 任意实特征”指数级损失（可证方向，`n = 8` 具体化）**：
在 `n = 8` 时，严格 `±1` 仿射头至多读出 `(8+1)^2 = 81` 个任务（`a4_forster_bound_encoding`），
而实值 Walsh 特征可精确读出全部 `2^8 - 1 = 255` 个非空任务（`a4_real_features_read_all`）；
`81 < 255`。一般地 `(n+1)^2 < 2^n - 1` 从 `n = 8` 起成立，差距指数级。 -/
theorem a4_strict_readout_gap_eight (hF : ForsterRowOrthogonal) {m : ℕ}
    (e : Equiv.Perm (Side 8)) (S : Fin m → Finset (Fin 8))
    (a : Fin m → Fin 8 → ℝ) (b : Fin m → ℝ)
    (hInj : Function.Injective S)
    (hRead : ∀ (i : Fin m) (z : Side 8),
      0 < ((chi (S i) (e.symm z) : ℤ) : ℝ) * a4Score (a i) (b i) z) :
    m ≤ 81 := by
  have h := a4_forster_bound_encoding hF e S a b hInj hRead
  simpa using h

/-- **A4 的“二值 vs 任意实特征”损失**：每个 Walsh 任务都是全部 `2^n` 个 Walsh 特征的
精确线性泛函（Walsh 展开），即任意实读数可读出全部 `2^n - 1` 个非空任务；
而严格 `±1` 仿射头（`a4_forster_bound`）至多读出 `(n+1)^2` 个。 -/
theorem a4_real_features_read_all {n : ℕ} (S : Finset (Fin n)) :
    ∃ c : Finset (Fin n) → ℝ, ∀ z : Side n,
      ((chi S z : ℤ) : ℝ) = ∑ T : Finset (Fin n), c T * ((chi T z : ℤ) : ℝ) := by
  refine ⟨fun T => if T = S then 1 else 0, fun z => ?_⟩
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hT
    simp [hT]
  · intro h
    exact absurd (Finset.mem_univ S) h

/-! ## A1：`M(6) = 8` 的外部证书形式 -/

/-- **A1**：`M(6) = 8` 在外部证书假设下的精确形式（与 `MathlibEnv.Kiro.m6_eq_eight` 相同）。
`hcert` 由 `scripts/kiro_m6_certificate.py` 的枚举核对（5 元阈值函数恰 94,572 个，
最小值 `43/64`），是本工程外部的有限计算证书，**不是** Mathlib 定理；
本定理也不宣称 `n ≤ 6` 的全部情形都被机检。 -/
theorem a1_m6_eq_eight_of_external_cert
    (hcert : ∀ g : MathlibEnv.V4.Cube 6 → ℤ,
      (∀ z, g z = 1 ∨ g z = -1) → ∑ z, g z = 0 → MathlibEnv.V4.StrictLTF g →
      (43 : ℝ) / 64 ≤ MathlibEnv.V4.w1 g) :
    MathlibEnv.V4.HasK 6 8 ∧ ∀ k : ℕ, 9 ≤ k → ¬ MathlibEnv.V4.HasK 6 k :=
  MathlibEnv.Kiro.m6_eq_eight hcert

/-! ## A6：`Z3²` 上按比例等价的任务与可加读数 -/

namespace A6

/-- 方向 `d` 给出的三分类标签：`x ↦ d₁x₁ + d₂x₂`（在 `ZMod 3` 中）。 -/
def dirLab (d : Fin 2 → ZMod 3) (x : Fin 2 → ZMod 3) : ZMod 3 := ∑ i, d i * x i

/-- 可加分数：`Fin 2` 上每坐标、每类自由打分（两个坐标各一项）。 -/
noncomputable def sc (u : ZMod 3 → Fin 2 → ZMod 3 → ℝ) (c : ZMod 3) (z : Fin 2 → ZMod 3) : ℝ :=
  u c 0 (z 0) + u c 1 (z 1)

/-- 严格 argmax 可读：正确类的分数严格大于其余两类。 -/
def Readable (d : Fin 2 → ZMod 3) (u : ZMod 3 → Fin 2 → ZMod 3 → ℝ) : Prop :=
  ∀ z c, c ≠ dirLab d z → sc u c z < sc u (dirLab d z) z

/-- 方向 `(1,0)`。 -/
def d0 : Fin 2 → ZMod 3 := ![1, 0]

/-- 方向 `(0,1)`。 -/
def d1 : Fin 2 → ZMod 3 := ![0, 1]

/-- 方向 `(1,1)`（“和”方向）。 -/
def dSum : Fin 2 → ZMod 3 := ![1, 1]

/-- 方向 `(1,2)`（“差”方向，`2 = -1`）。 -/
def dDiff : Fin 2 → ZMod 3 := ![1, 2]

/-- 点 `(a,b)` 作为 `Fin 2 → ZMod 3`。 -/
def pt (a b : ZMod 3) : Fin 2 → ZMod 3 := fun i => if i = 0 then a else b

theorem one_ne_zero_fin2 : (1 : Fin 2) ≠ 0 := by decide

theorem pt_zero (a b : ZMod 3) : pt a b 0 = a := by simp [pt]

theorem pt_one (a b : ZMod 3) : pt a b 1 = b := by
  simp [pt, one_ne_zero_fin2]

theorem dirLab_d0 (z : Fin 2 → ZMod 3) : dirLab d0 z = z 0 := by
  simp [dirLab, d0]

theorem dirLab_d1 (z : Fin 2 → ZMod 3) : dirLab d1 z = z 1 := by
  simp [dirLab, d1]

theorem dirLab_dSum (z : Fin 2 → ZMod 3) : dirLab dSum z = z 0 + z 1 := by
  simp [dirLab, dSum]

theorem dirLab_dDiff (z : Fin 2 → ZMod 3) : dirLab dDiff z = z 0 + 2 * z 1 := by
  simp [dirLab, dDiff]

/-- 读出第一个坐标的分数表：坐标 0 上是 `c = v` 的指示，坐标 1 上恒 0。 -/
noncomputable def uD0 (c : ZMod 3) : Fin 2 → ZMod 3 → ℝ :=
  fun i v => if i = 0 then (if c = v then 1 else 0) else 0

/-- 读出第二个坐标的分数表：坐标 1 上是 `c = v` 的指示，坐标 0 上恒 0。 -/
noncomputable def uD1 (c : ZMod 3) : Fin 2 → ZMod 3 → ℝ :=
  fun i v => if i = 1 then (if c = v then 1 else 0) else 0

theorem uD0_zero (c v : ZMod 3) : uD0 c 0 v = if c = v then 1 else 0 := by
  simp [uD0]

theorem uD0_one (c v : ZMod 3) : uD0 c 1 v = 0 := by
  simp [uD0, one_ne_zero_fin2]

theorem uD1_zero (c v : ZMod 3) : uD1 c 0 v = 0 := by
  simp [uD1]

theorem uD1_one (c v : ZMod 3) : uD1 c 1 v = if c = v then 1 else 0 := by
  simp [uD1]

/-- **A6（恒等编码读出方向 `(1,0)`）**。 -/
theorem reads_d0 : Readable d0 uD0 := by
  intro z c hc
  have h : c ≠ z 0 := by simpa [dirLab_d0] using hc
  simp [sc, dirLab_d0, uD0_zero, uD0_one, h]

/-- **A6（恒等编码读出方向 `(0,1)`）**。 -/
theorem reads_d1 : Readable d1 uD1 := by
  intro z c hc
  have h : c ≠ z 1 := by simpa [dirLab_d1] using hc
  simp [sc, dirLab_d1, uD1_zero, uD1_one, h]

/-! ### 两条横截线上的类标签（`decide` 核对的有限事实） -/

theorem lab_dSum_00 : dirLab dSum (pt 0 0) = 0 := by
  rw [dirLab_dSum, pt_zero, pt_one]; decide

theorem lab_dSum_12 : dirLab dSum (pt 1 2) = 0 := by
  rw [dirLab_dSum, pt_zero, pt_one]; decide

theorem lab_dSum_21 : dirLab dSum (pt 2 1) = 0 := by
  rw [dirLab_dSum, pt_zero, pt_one]; decide

theorem lab_dSum_01 : dirLab dSum (pt 0 1) = 1 := by
  rw [dirLab_dSum, pt_zero, pt_one]; decide

theorem lab_dSum_10 : dirLab dSum (pt 1 0) = 1 := by
  rw [dirLab_dSum, pt_zero, pt_one]; decide

theorem lab_dSum_22 : dirLab dSum (pt 2 2) = 1 := by
  rw [dirLab_dSum, pt_zero, pt_one]; decide

theorem lab_dDiff_00 : dirLab dDiff (pt 0 0) = 0 := by
  rw [dirLab_dDiff, pt_zero, pt_one]; decide

theorem lab_dDiff_11 : dirLab dDiff (pt 1 1) = 0 := by
  rw [dirLab_dDiff, pt_zero, pt_one]; decide

theorem lab_dDiff_22 : dirLab dDiff (pt 2 2) = 0 := by
  rw [dirLab_dDiff, pt_zero, pt_one]; decide

theorem lab_dDiff_02 : dirLab dDiff (pt 0 2) = 1 := by
  rw [dirLab_dDiff, pt_zero, pt_one]; decide

theorem lab_dDiff_10 : dirLab dDiff (pt 1 0) = 1 := by
  rw [dirLab_dDiff, pt_zero, pt_one]; decide

theorem lab_dDiff_21 : dirLab dDiff (pt 2 1) = 1 := by
  rw [dirLab_dDiff, pt_zero, pt_one]; decide

/-- 方向 `(1,1)` 不可读：类 0 与类 1 的点集都是 3×3 网格的横截线（每行每列恰一点），
可加分数在任一条横截线上的和相同，故不能一条全正、一条全负。 -/
theorem not_reads_dSum (u : ZMod 3 → Fin 2 → ZMod 3 → ℝ) : ¬ Readable dSum u := by
  intro h
  have hp1 : sc u 1 (pt 0 0) < sc u 0 (pt 0 0) := by
    have hh := h (pt 0 0) 1 (by rw [lab_dSum_00]; decide)
    rwa [lab_dSum_00] at hh
  have hp2 : sc u 1 (pt 1 2) < sc u 0 (pt 1 2) := by
    have hh := h (pt 1 2) 1 (by rw [lab_dSum_12]; decide)
    rwa [lab_dSum_12] at hh
  have hp3 : sc u 1 (pt 2 1) < sc u 0 (pt 2 1) := by
    have hh := h (pt 2 1) 1 (by rw [lab_dSum_21]; decide)
    rwa [lab_dSum_21] at hh
  have hq1 : sc u 0 (pt 0 1) < sc u 1 (pt 0 1) := by
    have hh := h (pt 0 1) 0 (by rw [lab_dSum_01]; decide)
    rwa [lab_dSum_01] at hh
  have hq2 : sc u 0 (pt 1 0) < sc u 1 (pt 1 0) := by
    have hh := h (pt 1 0) 0 (by rw [lab_dSum_10]; decide)
    rwa [lab_dSum_10] at hh
  have hq3 : sc u 0 (pt 2 2) < sc u 1 (pt 2 2) := by
    have hh := h (pt 2 2) 0 (by rw [lab_dSum_22]; decide)
    rwa [lab_dSum_22] at hh
  have e0 : sc u 0 (pt 0 0) + sc u 0 (pt 1 2) + sc u 0 (pt 2 1)
      = sc u 0 (pt 0 1) + sc u 0 (pt 1 0) + sc u 0 (pt 2 2) := by
    simp only [sc, pt_zero, pt_one]
    ring
  have e1 : sc u 1 (pt 0 0) + sc u 1 (pt 1 2) + sc u 1 (pt 2 1)
      = sc u 1 (pt 0 1) + sc u 1 (pt 1 0) + sc u 1 (pt 2 2) := by
    simp only [sc, pt_zero, pt_one]
    ring
  linarith

/-- 方向 `(1,2)` 不可读：类 0 与类 1 的点集同样是两条横截线，论证与 `(1,1)` 相同。 -/
theorem not_reads_dDiff (u : ZMod 3 → Fin 2 → ZMod 3 → ℝ) : ¬ Readable dDiff u := by
  intro h
  have hp1 : sc u 1 (pt 0 0) < sc u 0 (pt 0 0) := by
    have hh := h (pt 0 0) 1 (by rw [lab_dDiff_00]; decide)
    rwa [lab_dDiff_00] at hh
  have hp2 : sc u 1 (pt 1 1) < sc u 0 (pt 1 1) := by
    have hh := h (pt 1 1) 1 (by rw [lab_dDiff_11]; decide)
    rwa [lab_dDiff_11] at hh
  have hp3 : sc u 1 (pt 2 2) < sc u 0 (pt 2 2) := by
    have hh := h (pt 2 2) 1 (by rw [lab_dDiff_22]; decide)
    rwa [lab_dDiff_22] at hh
  have hq1 : sc u 0 (pt 0 2) < sc u 1 (pt 0 2) := by
    have hh := h (pt 0 2) 0 (by rw [lab_dDiff_02]; decide)
    rwa [lab_dDiff_02] at hh
  have hq2 : sc u 0 (pt 1 0) < sc u 1 (pt 1 0) := by
    have hh := h (pt 1 0) 0 (by rw [lab_dDiff_10]; decide)
    rwa [lab_dDiff_10] at hh
  have hq3 : sc u 0 (pt 2 1) < sc u 1 (pt 2 1) := by
    have hh := h (pt 2 1) 0 (by rw [lab_dDiff_21]; decide)
    rwa [lab_dDiff_21] at hh
  have e0 : sc u 0 (pt 0 0) + sc u 0 (pt 1 1) + sc u 0 (pt 2 2)
      = sc u 0 (pt 0 2) + sc u 0 (pt 1 0) + sc u 0 (pt 2 1) := by
    simp only [sc, pt_zero, pt_one]
    ring
  have e1 : sc u 1 (pt 0 0) + sc u 1 (pt 1 1) + sc u 1 (pt 2 2)
      = sc u 1 (pt 0 2) + sc u 1 (pt 1 0) + sc u 1 (pt 2 1) := by
    simp only [sc, pt_zero, pt_one]
    ring
  linarith

/-- **A6（四个方向的覆盖）**：`Z3²` 中每个非零线性泛函都按比例等于
`(1,0)`、`(0,1)`、`(1,1)`、`(1,2)` 之一（有限 `decide` 核对）。 -/
theorem dir_complete :
    ∀ d : Fin 2 → ZMod 3, d ≠ 0 →
      ∃ c : ZMod 3, ∃ e : Fin 2 → ZMod 3,
        (e = d0 ∨ e = d1 ∨ e = dSum ∨ e = dDiff) ∧ d = fun i => c * e i := by
  decide

/-- **A6（恒等编码恰读出 2 个方向）**：两个坐标方向可读，两个非坐标方向不可读。 -/
theorem identity_reads_exactly_two :
    Readable d0 uD0 ∧ Readable d1 uD1 ∧
      (∀ u, ¬ Readable dSum u) ∧ (∀ u, ¬ Readable dDiff u) :=
  ⟨reads_d0, reads_d1, not_reads_dSum, not_reads_dDiff⟩

/-! ### A6 见证：编码 `grid 372 = [0,1,3,2,4,7,5,6,8]` 读出全部四个方向（NEW）

`Fin 9` 上的显式有限模型：域点 `x : Fin 9` 对应 `Z3²` 的点 `(x/3, x%3)`；
编码把域点 `x` 送到格 `(encRow x, encCol x)`（这是网格 `grid 372` 的逆：格 `(r,c)` 里是
`grid[3r+c]`，即 `[0,1,3,2,4,7,5,6,8]`）。读数是每类、每坐标自由的可加分数
`wSc u c x = u c 0 (encRow x) + u c 1 (encCol x)`，要求正确类的分数严格最大
（整数 margin ≥ 1）。四个方向的打分表 `wD0/wD1/wDSum/wDDiff` 来自
`plan_v6/runs/capacity/sub_a6/a6_results.json` 的 `example_all_four_directions`
（精确有理数，此处均为整数），逐点由 `decide` 核验。 -/

/-- 见证编码的行坐标（`grid 372` 的逆）。 -/
def encRow : Fin 9 → Fin 3 := ![0, 0, 1, 0, 1, 2, 2, 1, 2]

/-- 见证编码的列坐标。 -/
def encCol : Fin 9 → Fin 3 := ![0, 1, 0, 2, 1, 0, 1, 2, 2]

/-- 方向 `d0 = x` 的类标签。 -/
def labX : Fin 9 → Fin 3 := ![0, 0, 0, 1, 1, 1, 2, 2, 2]

/-- 方向 `d1 = y` 的类标签。 -/
def labY : Fin 9 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2]

/-- 方向 `dSum = x + y` 的类标签。 -/
def labSum : Fin 9 → Fin 3 := ![0, 1, 2, 1, 2, 0, 2, 0, 1]

/-- 方向 `dDiff = x - y` 的类标签。 -/
def labDiff : Fin 9 → Fin 3 := ![0, 2, 1, 1, 0, 2, 2, 1, 0]

/-- 见证模型的可加分数。 -/
noncomputable def wSc (u : Fin 3 → Fin 2 → Fin 3 → ℤ) (c : Fin 3) (x : Fin 9) : ℤ :=
  u c 0 (encRow x) + u c 1 (encCol x)

/-- 见证模型的严格可读性（整数 margin ≥ 1）。 -/
def wReadable (lab : Fin 9 → Fin 3) (u : Fin 3 → Fin 2 → Fin 3 → ℤ) : Prop :=
  ∀ x l, l ≠ lab x → wSc u l x < wSc u (lab x) x

/-- 方向 `d0` 的打分表（类 0 规范化为 0）。 -/
def wD0 : Fin 3 → Fin 2 → Fin 3 → ℤ :=
  ![fun _ _ => 0, ![![1, 3, 5], ![-4, -2, 0]], ![![0, 4, 8], ![-8, -4, 0]]]

/-- 方向 `d1` 的打分表。 -/
def wD1 : Fin 3 → Fin 2 → Fin 3 → ℤ :=
  ![fun _ _ => 0, ![![-1, 2, -3], ![-2, 2, 0]], ![![-1, 1, 1], ![0, -2, 0]]]

/-- 方向 `dSum` 的打分表。 -/
def wDSum : Fin 3 → Fin 2 → Fin 3 → ℤ :=
  ![fun _ _ => 0, ![![2, -1, 1], ![-3, -1, 0]], ![![-4, -1, -3], ![2, 4, 0]]]

/-- 方向 `dDiff` 的打分表。 -/
def wDDiff : Fin 3 → Fin 2 → Fin 3 → ℤ :=
  ![fun _ _ => 0, ![![1, 3, -1], ![-2, -4, 0]], ![![-3, -5, -1], ![2, 4, 0]]]

/-- **A6 见证（`grid 372`，方向 `d0 = x`）**。 -/
theorem a6_witness_d0 : wReadable labX wD0 := by
  unfold wReadable
  decide

/-- **A6 见证（`grid 372`，方向 `d1 = y`）**。 -/
theorem a6_witness_d1 : wReadable labY wD1 := by
  unfold wReadable
  decide

/-- **A6 见证（`grid 372`，方向 `dSum = x + y`）**。 -/
theorem a6_witness_dSum : wReadable labSum wDSum := by
  unfold wReadable
  decide

/-- **A6 见证（`grid 372`，方向 `dDiff = x - y`）**。 -/
theorem a6_witness_dDiff : wReadable labDiff wDDiff := by
  unfold wReadable
  decide

/-- **A6 见证总述（NEW）**：编码 `grid 372 = [0,1,3,2,4,7,5,6,8]` 在 `Z3²` 上把
四个方向 `x`、`y`、`x+y`、`x−y` 全部严格读出（每类每坐标自由打分，整数 margin ≥ 1）。
这否证了“3 个以上方向不可能”的猜测；穷举（`plan_v6/runs/capacity/`）表明 10080 个规范
编码中有 432 个读出全部 4 个方向、最大即 4。 -/
theorem a6_witness :
    wReadable labX wD0 ∧ wReadable labY wD1 ∧
      wReadable labSum wDSum ∧ wReadable labDiff wDDiff :=
  ⟨a6_witness_d0, a6_witness_d1, a6_witness_dSum, a6_witness_dDiff⟩

end A6

end Capacity
end MathlibEnv.V6

/-! ## 自检：公理足迹与公开定理签名（单文件检查时打印） -/

#print axioms MathlibEnv.V6.Capacity.a4_rank_le
#print axioms MathlibEnv.V6.Capacity.a4_rank_le_feature
#print axioms MathlibEnv.V6.Capacity.a4_score_rank_le
#print axioms MathlibEnv.V6.Capacity.chi_sum_mul
#print axioms MathlibEnv.V6.Capacity.chi_sum_mul_comp
#print axioms MathlibEnv.V6.Capacity.a4_capacity_of_orthogonal_family
#print axioms MathlibEnv.V6.Capacity.a4_forster_bound
#print axioms MathlibEnv.V6.Capacity.a4_forster_bound_encoding
#print axioms MathlibEnv.V6.Capacity.a4_forster_bound_all_parities
#print axioms MathlibEnv.V6.Capacity.a4_not_all_parities_six
#print axioms MathlibEnv.V6.Capacity.sqrt_two_pow_seven_gt_ten
#print axioms MathlibEnv.V6.Capacity.a4_not_imply_sqrt
#print axioms MathlibEnv.V6.Capacity.a4_walsh_independent
#print axioms MathlibEnv.V6.Capacity.a4_strict_readout_gap_eight
#print axioms MathlibEnv.V6.Capacity.A6.a6_witness
#print axioms MathlibEnv.V6.Capacity.a4_real_features_read_all
#print axioms MathlibEnv.V6.Capacity.a1_m6_eq_eight_of_external_cert
#print axioms MathlibEnv.V6.Capacity.A6.identity_reads_exactly_two
#print axioms MathlibEnv.V6.Capacity.A6.dir_complete

#check @MathlibEnv.V6.Capacity.ForsterRowOrthogonal
#check @MathlibEnv.V6.Capacity.sgn_mul_self
#check @MathlibEnv.V6.Capacity.chi_mul_self
#check @MathlibEnv.V6.Capacity.chi_eq_one_or_neg_one
#check @MathlibEnv.V6.Capacity.chi_cast_eq_track3
#check @MathlibEnv.V6.Capacity.card_side
#check @MathlibEnv.V6.Capacity.a4_rank_le
#check @MathlibEnv.V6.Capacity.a4_rank_le_feature
#check @MathlibEnv.V6.Capacity.a4_score_rank_le
#check @MathlibEnv.V6.Capacity.chi_cast_eq_one_or_neg_one
#check @MathlibEnv.V6.Capacity.chi_sum_mul_comp
#check @MathlibEnv.V6.Capacity.a4_capacity_of_orthogonal_family
#check @MathlibEnv.V6.Capacity.a4_forster_bound
#check @MathlibEnv.V6.Capacity.a4_forster_bound_encoding
#check @MathlibEnv.V6.Capacity.a4_forster_bound_all_parities
#check @MathlibEnv.V6.Capacity.a4_not_all_parities_six
#check @MathlibEnv.V6.Capacity.sqrt_two_pow_seven_gt_ten
#check @MathlibEnv.V6.Capacity.a4_not_imply_sqrt
#check @MathlibEnv.V6.Capacity.a4_walsh_independent
#check @MathlibEnv.V6.Capacity.a4_strict_readout_gap_eight
#check @MathlibEnv.V6.Capacity.a4_real_features_read_all
#check @MathlibEnv.V6.Capacity.a1_m6_eq_eight_of_external_cert
#check @MathlibEnv.V6.Capacity.A6.dirLab
#check @MathlibEnv.V6.Capacity.A6.sc
#check @MathlibEnv.V6.Capacity.A6.Readable
#check @MathlibEnv.V6.Capacity.A6.reads_d0
#check @MathlibEnv.V6.Capacity.A6.reads_d1
#check @MathlibEnv.V6.Capacity.A6.not_reads_dSum
#check @MathlibEnv.V6.Capacity.A6.not_reads_dDiff
#check @MathlibEnv.V6.Capacity.A6.dir_complete
#check @MathlibEnv.V6.Capacity.A6.identity_reads_exactly_two
#check @MathlibEnv.V6.Capacity.A6.a6_witness_d0
#check @MathlibEnv.V6.Capacity.A6.a6_witness_d1
#check @MathlibEnv.V6.Capacity.A6.a6_witness_dSum
#check @MathlibEnv.V6.Capacity.A6.a6_witness_dDiff
#check @MathlibEnv.V6.Capacity.A6.a6_witness
