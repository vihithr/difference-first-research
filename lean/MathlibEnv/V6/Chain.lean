/-
# MathlibEnv.V6.Chain

V6 包 `chain`（题 L1–L2、L10）的形式化结果。分三块：

1. **L1 前向保留**（`l1_*`）：2×2 对角矩阵 `diag(a,1)`、`diag(1,a)`（`0<a<1`）的逐层
   增益下界、合成增益的精确计算，以及"相同单层奇异值、交换对齐方式"的精确对照；
   L1a 的路径乘积 telescope 恒等式，与"已合并的边永远为零"的精确陈述。
2. **L2 反向可见**（`l2_*`）：固定轨迹 `v_{ℓ+1} = J_ℓ v_ℓ`、`g_ℓ = J_ℓᵀ g_{ℓ+1}` 的
   伴随不变量 `⟨g_ℓ,v_ℓ⟩ = ⟨g_{ℓ+1},v_{ℓ+1}⟩`（一般维数 + 两层 + 2×2 精确数值例）；
   有限差异（割线）下失效的最小反例；前向端点相同但梯度不同的计算图与光滑函数例。
3. **L10 更新次序**（`l10_*`）：从原点出发、`L_A=(x−1)²/2`、`L_B=(y+xz−1)²/2` 的精确
   离散见证（先 A 后 B 得 `(η,η,η²)`，先 B 后 A 得 `(η,η,0)`）；旧坐标相同、第三坐标
   差恰为 `η²`；`η²` 项来自交换子 / Hessian–向量积的精确陈述。

所有结果对步长 `η : ℝ` 是多项式恒等式（`∀ η`），不含极限、渐近或概率假设。
2×2 矩阵按行（行主序）给出，`act2` 是矩阵乘列向量；`sq2` 是平方欧氏范数。

**L1b（几何 → bit 的桥）**：复用 `MathlibEnv.EntropyAlgebra` 的互信息代数与
`MathlibEnv.Track6a_ProductFano` 的逐点 Gibbs 比较，给出
(a) 抽象 Fano 桥：解码错误率 `Pe ≤ q`、`q ≤ 1 - 1/|β|` 时
`I(Y;Z) ≥ H(Y) - h₂(q) - q log₂(|β|-1)`（截断单调性用"以 q 为比较分布"的 Gibbs 界实现，
不需要对 `H₂` 求导）；(b) 最近样本解码的确定性正确性与计数型错误界
`Pr[错误] ≤ Pr[2‖ξ‖ ≥ m(X)]`；(c) 两者的组装。熵一律以 bit 为单位（`Real.logb 2`）。
本文件不使用占位式证明，不使用非安全特性。
-/
import MathlibEnv.V6.Core
import Mathlib.Data.Matrix.Mul
import MathlibEnv.EntropyAlgebra
import MathlibEnv.Track6a_ProductFano

open Finset
open scoped BigOperators
open scoped Matrix

set_option maxHeartbeats 1000000

namespace MathlibEnv.V6.Chain

/-! ## 0　2×2 矩阵、平方范数与 2 维点积（L1 / L2 共用） -/

/-- 2×2 实矩阵，按行给出：`((a,b),(c,d))` 表示 `[[a,b],[c,d]]`。 -/
abbrev Mat2 := (ℝ × ℝ) × (ℝ × ℝ)

/-- 2×2 矩阵乘 2 维列向量。 -/
def act2 (M : Mat2) (v : ℝ × ℝ) : ℝ × ℝ :=
  (M.1.1 * v.1 + M.1.2 * v.2, M.2.1 * v.1 + M.2.2 * v.2)

/-- 2×2 矩阵的转置乘向量 `Mᵀ *ᵥ g`。 -/
def act2T (M : Mat2) (g : ℝ × ℝ) : ℝ × ℝ :=
  (M.1.1 * g.1 + M.2.1 * g.2, M.1.2 * g.1 + M.2.2 * g.2)

/-- 2 维点积 `⟨p,q⟩ = p₁q₁ + p₂q₂`。 -/
def dot2 (p q : ℝ × ℝ) : ℝ := p.1 * q.1 + p.2 * q.2

/-- 2 维向量的平方欧氏范数 `‖p‖² = p₁² + p₂²`。 -/
def sq2 (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

/-- 平方范数非负。 -/
theorem sq2_nonneg (p : ℝ × ℝ) : 0 ≤ sq2 p := by
  simp only [sq2]
  nlinarith [sq_nonneg p.1, sq_nonneg p.2]

/-- 平方范数严格为正当且仅当向量非零。 -/
theorem sq2_pos {p : ℝ × ℝ} (hp : p ≠ 0) : 0 < sq2 p := by
  rcases p with ⟨x, y⟩
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (Prod.ext h.1 h.2)
  rcases hxy with hx | hy
  · have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    simp only [sq2]
    nlinarith [sq_nonneg y]
  · have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
    simp only [sq2]
    nlinarith [sq_nonneg x]

/-! ## 1　L1：前向保留的逐层界与精确对照 -/

/-- 对角矩阵 `diag(a,b)`（按行给出）。 -/
def diagM2 (a b : ℝ) : Mat2 := ((a, 0), (0, b))

/-- `diag(a,b)` 的作用是逐坐标乘 `a`、`b`。 -/
theorem act2_diagM2 (a b : ℝ) (p : ℝ × ℝ) :
    act2 (diagM2 a b) p = (a * p.1, b * p.2) := by
  simp [act2, diagM2]

/-- `diag(a,b)` 作用后的平方范数：`a²p₁² + b²p₂²`。 -/
theorem sq2_act2_diagM2 (a b : ℝ) (p : ℝ × ℝ) :
    sq2 (act2 (diagM2 a b) p) = a ^ 2 * p.1 ^ 2 + b ^ 2 * p.2 ^ 2 := by
  simp only [sq2, act2_diagM2]
  ring

/-- 两层 `diag(a,1)` 与 `diag(1,a)` 有相同的单层奇异值集合 `{a,1}`（只是坐标对齐不同）。 -/
theorem l1_same_singular_values (a : ℝ) (p : ℝ × ℝ) :
    (sq2 (act2 (diagM2 a 1) p) = a ^ 2 * p.1 ^ 2 + p.2 ^ 2) ∧
    (sq2 (act2 (diagM2 1 a) p) = p.1 ^ 2 + a ^ 2 * p.2 ^ 2) := by
  constructor <;> simp only [sq2_act2_diagM2] <;> ring

/-- 单层增益下界（`diag(a,1)`）：对一切 `p`，`a²‖p‖² ≤ ‖diag(a,1)p‖²`。 -/
theorem l1_layer_lower_left (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (p : ℝ × ℝ) :
    a ^ 2 * sq2 p ≤ sq2 (act2 (diagM2 a 1) p) := by
  have h2 : a ^ 2 ≤ 1 := by
    nlinarith [mul_le_mul ha1 ha1 ha (by norm_num : (0 : ℝ) ≤ 1)]
  have hmul : a ^ 2 * p.2 ^ 2 ≤ 1 * p.2 ^ 2 :=
    mul_le_mul_of_nonneg_right h2 (sq_nonneg p.2)
  rw [sq2_act2_diagM2]
  simp only [sq2]
  nlinarith

/-- 单层增益下界（`diag(1,a)`）：对一切 `p`，`a²‖p‖² ≤ ‖diag(1,a)p‖²`。 -/
theorem l1_layer_lower_right (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (p : ℝ × ℝ) :
    a ^ 2 * sq2 p ≤ sq2 (act2 (diagM2 1 a) p) := by
  have h2 : a ^ 2 ≤ 1 := by
    nlinarith [mul_le_mul ha1 ha1 ha (by norm_num : (0 : ℝ) ≤ 1)]
  have hmul : a ^ 2 * p.1 ^ 2 ≤ 1 * p.1 ^ 2 :=
    mul_le_mul_of_nonneg_right h2 (sq_nonneg p.1)
  rw [sq2_act2_diagM2]
  simp only [sq2]
  nlinarith

/-- cross 对齐的合成：`diag(1,a) ∘ diag(a,1)` 的平方增益恒为 `a²`（即增益恒为 `a`）。 -/
theorem l1_composed_cross_sq2 (a : ℝ) (p : ℝ × ℝ) :
    sq2 (act2 (diagM2 1 a) (act2 (diagM2 a 1) p)) = a ^ 2 * sq2 p := by
  simp only [act2_diagM2, sq2]
  ring

/-- same 对齐的合成：`diag(a,1) ∘ diag(a,1) = diag(a²,1)`，平方增益为 `a⁴p₁² + p₂²`。 -/
theorem l1_composed_same_sq2 (a : ℝ) (p : ℝ × ℝ) :
    sq2 (act2 (diagM2 a 1) (act2 (diagM2 a 1) p)) = a ^ 4 * p.1 ^ 2 + p.2 ^ 2 := by
  simp only [act2_diagM2, sq2]
  ring

/-- **L1a 主定理（逐层下界与精确对照）**。设 `0 < a < 1`：

* 每层 `diag(a,1)`、`diag(1,a)` 的增益下界都是 `a`（平方形式 `a²`）；
* 两层的逐层下界相乘给出合成下界 `(a·a)² = a⁴`（平方形式）；
* cross 对齐 `diag(1,a)∘diag(a,1)` 的**实际**平方增益恒为 `a²`（增益 `a`），
  严格大于逐层乘积下界 `a⁴`；
* 但界是 sharp 的：same 对齐 `diag(a,1)∘diag(a,1)` 在 `p=(1,0)` 处平方增益恰为 `a⁴`；
* 两种对齐的单层奇异值集合相同（都是 `{a,1}`），合成结果却相差 `a²` 倍（增益 `a` vs `a²`）。 -/
theorem l1_layer_bound_sharp (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    (∀ p : ℝ × ℝ, a ^ 2 * sq2 p ≤ sq2 (act2 (diagM2 a 1) p)) ∧
    (∀ p : ℝ × ℝ, a ^ 2 * sq2 p ≤ sq2 (act2 (diagM2 1 a) p)) ∧
    (∀ p : ℝ × ℝ, (a * a) ^ 2 * sq2 p ≤
      sq2 (act2 (diagM2 1 a) (act2 (diagM2 a 1) p))) ∧
    (∀ p : ℝ × ℝ, sq2 (act2 (diagM2 1 a) (act2 (diagM2 a 1) p)) = a ^ 2 * sq2 p) ∧
    (∀ p : ℝ × ℝ, sq2 (act2 (diagM2 a 1) (act2 (diagM2 a 1) p)) =
      a ^ 4 * p.1 ^ 2 + p.2 ^ 2) ∧
    (sq2 (act2 (diagM2 a 1) (act2 (diagM2 a 1) ((1, 0) : ℝ × ℝ))) = (a * a) ^ 2) ∧
    ((a * a) ^ 2 < a ^ 2) := by
  have ha : 0 ≤ a := le_of_lt ha0
  have ha1' : a ≤ 1 := le_of_lt ha1
  have h4le : (a * a) ^ 2 ≤ a ^ 2 := by
    have h2 : a ^ 2 < 1 := by
      nlinarith [mul_neg_of_neg_of_pos (show a - 1 < 0 by linarith)
        (show (0 : ℝ) < a + 1 by linarith)]
    have hpos : 0 < a ^ 2 := pow_pos ha0 2
    nlinarith [h2, hpos]
  refine ⟨fun p => l1_layer_lower_left a ha ha1' p,
    fun p => l1_layer_lower_right a ha ha1' p, fun p => ?_,
    fun p => l1_composed_cross_sq2 a p,
    fun p => l1_composed_same_sq2 a p, ?_, ?_⟩
  · have hnn : 0 ≤ sq2 p := sq2_nonneg p
    rw [l1_composed_cross_sq2]
    nlinarith
  · rw [l1_composed_same_sq2]
    ring
  · have h4lt : (a * a) ^ 2 < a ^ 2 := by
      have h2 : a ^ 2 < 1 := by
        nlinarith [mul_neg_of_neg_of_pos (show a - 1 < 0 by linarith)
          (show (0 : ℝ) < a + 1 by linarith)]
      have hpos : 0 < a ^ 2 := pow_pos ha0 2
      nlinarith [h2, hpos]
    exact h4lt

/-- **L1a 路径乘积恒等式（telescoping）**。若各层距离 `d ℓ` 全非零，则

`d 0 · ∏_{ℓ<L} (d(ℓ+1)/d(ℓ)) = d L`。

即"先乘后取最小"的路径增益就是端点比，与中间层无关。 -/
theorem l1a_path_product (d : ℕ → ℝ) (hd : ∀ ℓ, d ℓ ≠ 0) (L : ℕ) :
    d 0 * ∏ ℓ ∈ Finset.range L, (d (ℓ + 1) / d ℓ) = d L := by
  induction L with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ih]
      have hn : d n ≠ 0 := hd n
      field_simp

/-- **L1a 已合并边（精确合并 `d k = 0`）**：若此后每层只把"当前状态"线性读出
（`d(ℓ+1) = c ℓ · d ℓ`），则 `d ℓ = 0` 对所有 `ℓ ≥ k` 永远成立。
这就是"绝不把 `0/0` 记成 1"的精确陈述：合并之后的可恢复信息恒为零。 -/
theorem l1a_merged_stays_zero (d c : ℕ → ℝ) (k : ℕ) (hk : d k = 0)
    (hlin : ∀ ℓ, d (ℓ + 1) = c ℓ * d ℓ) : ∀ ℓ, k ≤ ℓ → d ℓ = 0 := by
  intro ℓ hℓ
  induction ℓ, hℓ using Nat.le_induction with
  | base => exact hk
  | succ m _ ih => rw [hlin m, ih, mul_zero]

/-! ## 2　L2：伴随不变量与失效例 -/

/-- **L2a 伴随不变量（一般维数）**。对任意 `J : Matrix (Fin n) (Fin n) ℝ`、
切向量 `v` 与反传向量 `g`：

`⟨Jᵀg, v⟩ = ⟨g, Jv⟩`。

即一层前向 `v ↦ Jv` 与一层反向 `g ↦ Jᵀg` 保持双线性配对。 -/
theorem l2_adjoint_invariant {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (v g : Fin n → ℝ) :
    dotProduct (Matrix.mulVec (Matrix.transpose J) g) v =
      dotProduct g (Matrix.mulVec J v) := by
  calc dotProduct (Matrix.mulVec (Matrix.transpose J) g) v
      = dotProduct v (Matrix.mulVec (Matrix.transpose J) g) := dotProduct_comm _ _
    _ = dotProduct g (Matrix.mulVec J v) := Matrix.dotProduct_transpose_mulVec J v g

/-- **L2a 两层传递**：`v₂ = J₁(J₀v)`、`g₀ = J₀ᵀ(J₁ᵀg)` 时
`⟨g₀,v⟩ = ⟨g, v₂⟩`（两层都保持配对）。 -/
theorem l2_adjoint_invariant_two_layer {n : ℕ} (J0 J1 : Matrix (Fin n) (Fin n) ℝ)
    (v g : Fin n → ℝ) :
    dotProduct
        (Matrix.mulVec (Matrix.transpose J0) (Matrix.mulVec (Matrix.transpose J1) g)) v =
      dotProduct g (Matrix.mulVec J1 (Matrix.mulVec J0 v)) := by
  calc dotProduct
        (Matrix.mulVec (Matrix.transpose J0) (Matrix.mulVec (Matrix.transpose J1) g)) v
      = dotProduct (Matrix.mulVec (Matrix.transpose J1) g) (Matrix.mulVec J0 v) :=
        l2_adjoint_invariant J0 v (Matrix.mulVec (Matrix.transpose J1) g)
    _ = dotProduct g (Matrix.mulVec J1 (Matrix.mulVec J0 v)) :=
        l2_adjoint_invariant J1 (Matrix.mulVec J0 v) g

/-- 2×2 伴随不变量（手算版本，用作 2 层 2 维精确例的基础）。 -/
theorem l2_adjoint_2d (M : Mat2) (v g : ℝ × ℝ) :
    dot2 (act2T M g) v = dot2 g (act2 M v) := by
  simp only [dot2, act2T, act2]
  ring

/-- 两层 2×2 矩阵：`J₀ = [[1,2],[0,1]]`、`J₁ = [[2,0],[1,3]]`。 -/
def J0 : Mat2 := ((1, 2), (0, 1))

/-- 第二层矩阵 `J₁ = [[2,0],[1,3]]`。 -/
def J1 : Mat2 := ((2, 0), (1, 3))

/-- **L2a 两层 2 维精确例**：`v=(3,2)`、`g=(1,-1)`，`J₀=[[1,2],[0,1]]`、`J₁=[[2,0],[1,3]]`
时两侧配对相等。 -/
theorem l2_adjoint_two_layer_2d :
    dot2 (act2T J0 (act2T J1 (1, -1))) (3, 2) =
      dot2 (1, -1) (act2 J1 (act2 J0 (3, 2))) := by
  norm_num [dot2, act2T, act2, J0, J1]

/-- 上例两侧的具体数值都是 `1`（说明等式非平凡：不是 `0 = 0`）。 -/
theorem l2_adjoint_two_layer_2d_value :
    dot2 (act2T J0 (act2T J1 (1, -1))) (3, 2) = 1 ∧
      dot2 (1, -1) (act2 J1 (act2 J0 (3, 2))) = 1 := by
  constructor <;> norm_num [dot2, act2T, act2, J0, J1]

/-- **L2a 有限差异（割线）下伴随不变量失效的最小光滑反例**。
`F(x) = x²` 在 `h = 0` 与 `h' = 1` 的割线是 `F(1) − F(0) = 1`，
而把 `0` 处的切向量按 `F'(0) = 0` 传播得到 `0`；两者不相等。
即"割线不是切向量"，逐层用雅可比乘割线一般不成立。 -/
theorem l2_secant_neq_tangent :
    (fun x : ℝ => x ^ 2) 1 - (fun x : ℝ => x ^ 2) 0 ≠
      deriv (fun x : ℝ => x ^ 2) 0 * (1 - 0) := by
  rw [deriv_pow_field 2]
  norm_num

/-- **L2c 光滑例**：`x` 与 `x³` 在前向端点 `x = ±1` 处取值完全相同，但导数不同
（`1` 对 `3x² = 3`）。前向端点相同不能推出梯度相同。 -/
theorem l2_x_cube_same_endpoints_diff_deriv :
    ((1 : ℝ) ^ 3 = 1 ∧ (-1 : ℝ) ^ 3 = -1) ∧
    (deriv (fun x : ℝ => x) 1 = 1 ∧ deriv (fun x : ℝ => x ^ 3) 1 = 3) ∧
    (deriv (fun x : ℝ => x) (-1) = 1 ∧ deriv (fun x : ℝ => x ^ 3) (-1) = 3) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp
  · rw [deriv_pow_field 3]; norm_num
  · simp
  · rw [deriv_pow_field 3]; norm_num

/-- **L2b 压扁例**：`x²` 把 `±1` 合并为同一前向值，但两端导数 `±2` 都非零。
"两端输出相同"与"两端梯度为零"是两件不同的事。 -/
theorem l2_x_sq_merges_endpoints_diff_deriv :
    ((fun x : ℝ => x ^ 2) 1 = (fun x : ℝ => x ^ 2) (-1)) ∧
    (deriv (fun x : ℝ => x ^ 2) 1 = 2 ∧ deriv (fun x : ℝ => x ^ 2) (-1) = -2) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [deriv_pow_field 2]; norm_num
  · rw [deriv_pow_field 2]; norm_num

/-- 一元计算图约定：前向值函数 `val` 与反向登记的导数乘子 `bwd`。 -/
structure Graph1 where
  val : ℝ → ℝ
  bwd : ℝ → ℝ

/-- 恒等图：反向乘子恒为 `1`。 -/
def idGraph : Graph1 := ⟨fun x => x, fun _ => 1⟩

/-- 停止梯度图：前向恒等，反向乘子恒为 `0`。 -/
def stopGraph : Graph1 := ⟨fun x => x, fun _ => 0⟩

/-- **L2c 计算图约定例**：`x` 与 `stopgrad(x)` 的前向值函数在所有点相同，
但反向登记的乘子（`1` 对 `0`）不同；且 `stopgrad` 的反向乘子不等于真实导数。
这正是"前向端点相同、梯度不同"可以只由图的约定造成。 -/
theorem l2_stopgrad_same_forward_diff_gradient :
    (∀ x, idGraph.val x = stopGraph.val x) ∧
    (stopGraph.bwd 1 = 0 ∧ deriv stopGraph.val 1 = 1) ∧
    (stopGraph.bwd 1 ≠ deriv stopGraph.val 1) := by
  refine ⟨fun x => rfl, ⟨rfl, ?_⟩, ?_⟩
  · simp [stopGraph]
  · simp [stopGraph]

/-! ## 3　L10：更新次序的精确离散见证 -/

/-- 三维参数向量 `(x, y, z)`。 -/
abbrev P3 := ℝ × ℝ × ℝ

/-- `L_A = (x−1)²/2` 的梯度：`(x−1, 0, 0)`。 -/
def gradA (p : P3) : P3 := (p.1 - 1, 0, 0)

/-- `L_B = (y + xz − 1)²/2` 的梯度：`(z·s, s, x·s)`，其中 `s = y + xz − 1`。 -/
def gradB (p : P3) : P3 :=
  (p.2.2 * (p.2.1 + p.1 * p.2.2 - 1),
   p.2.1 + p.1 * p.2.2 - 1,
   p.1 * (p.2.1 + p.1 * p.2.2 - 1))

/-- 一步梯度下降 `θ ↦ θ − η ∇L(θ)`。 -/
def step (g : P3 → P3) (η : ℝ) (p : P3) : P3 :=
  (p.1 - η * (g p).1, p.2.1 - η * (g p).2.1, p.2.2 - η * (g p).2.2)

/-- 任务 A 的一步更新 `U_A`。 -/
def UA (η : ℝ) : P3 → P3 := step gradA η

/-- 任务 B 的一步更新 `U_B`。 -/
def UB (η : ℝ) : P3 → P3 := step gradB η

/-- 先 A 后 B：从原点出发得到 `(η, η, η²)`。 -/
theorem l10_UA_then_B (η : ℝ) :
    UB η (UA η (0, 0, 0)) = (η, η, η ^ 2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [UB, UA, step, gradA, gradB] <;> ring

/-- 先 B 后 A：从原点出发得到 `(η, η, 0)`（两批初始梯度都没有 `z` 分量）。 -/
theorem l10_UB_then_A (η : ℝ) :
    UA η (UB η (0, 0, 0)) = (η, η, 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [UB, UA, step, gradA, gradB] <;> ring

/-- **L10 主见证（离散精确）**：同两批、同步长，两种次序的终点分别是
`(η,η,η²)` 与 `(η,η,0)`。这是对一切 `η : ℝ` 的多项式恒等式，不是渐近式。 -/
theorem l10_order_witness (η : ℝ) :
    UB η (UA η (0, 0, 0)) = (η, η, η ^ 2) ∧
    UA η (UB η (0, 0, 0)) = (η, η, 0) :=
  ⟨l10_UA_then_B η, l10_UB_then_A η⟩

/-- 两种次序的旧坐标 `x, y` 终点完全相同。 -/
theorem l10_same_old_coords (η : ℝ) :
    (UB η (UA η (0, 0, 0))).1 = (UA η (UB η (0, 0, 0))).1 ∧
    (UB η (UA η (0, 0, 0))).2.1 = (UA η (UB η (0, 0, 0))).2.1 := by
  rw [l10_UA_then_B, l10_UB_then_A]
  exact ⟨rfl, rfl⟩

/-- 第三坐标之差恰为 `η²`。 -/
theorem l10_third_coord_diff (η : ℝ) :
    (UB η (UA η (0, 0, 0))).2.2 - (UA η (UB η (0, 0, 0))).2.2 = η ^ 2 := by
  rw [l10_UA_then_B, l10_UB_then_A]
  ring

/-- 两种次序的终点不同当且仅当 `η ≠ 0`（`η = 0` 时两边都是原点，次序无意义）。 -/
theorem l10_orders_differ_iff (η : ℝ) :
    UB η (UA η (0, 0, 0)) ≠ UA η (UB η (0, 0, 0)) ↔ η ≠ 0 := by
  rw [l10_UA_then_B, l10_UB_then_A]
  constructor
  · intro h hη
    apply h
    rw [hη]
    norm_num
  · intro hη h
    have hz : η ^ 2 = 0 := by
      have := congrArg (fun p : P3 => p.2.2) h
      simpa using this
    exact hη (mul_self_eq_zero.mp (by simpa [pow_two] using hz))

/-- **`η²` 项的来源（Hessian–向量积）**。A 步把参数从原点到 `(η,0,0)` 后，`L_B` 梯度的
第三分量从 `0` 变成 `−η`；这正是 Hessian–向量积 `η·(∇²L_B·e_x)_z`，而混合偏导
`∂²L_B/∂z∂x(0) = −1`。B 步在 `z` 方向的更新量是 `−η·(∇L_B)_z`，故乘积给出 `η²`。 -/
theorem l10_b_gradient_shift (η : ℝ) :
    (gradB (η, 0, 0)).2.2 - (gradB (0, 0, 0)).2.2 = -η := by
  simp [gradB]

/-- A 侧的一阶变化为零（`∇²L_A` 沿 `y` 方向为 `0`）：它不贡献交换子。 -/
theorem l10_a_gradient_shift (η : ℝ) :
    (gradA (0, η, 0)).2.1 - (gradA (0, 0, 0)).2.1 = 0 := by
  simp [gradA]

/-- **交换子 = Hessian 间隙**：次序差的 `z` 分量等于
`−η·(∇L_B 沿 A 步的变化) + η·(∇L_A 沿 B 步的变化) = η²·1`，
两个一阶变化分别是 `∇²L_B·e_x` 与 `∇²L_A·e_y` 的相应分量。 -/
theorem l10_commutator_hessian_gap (η : ℝ) :
    (UB η (UA η (0, 0, 0))).2.2 - (UA η (UB η (0, 0, 0))).2.2 =
      -(η * ((gradB (η, 0, 0)).2.2 - (gradB (0, 0, 0)).2.2))
        + η * ((gradA (0, η, 0)).2.1 - (gradA (0, 0, 0)).2.1) := by
  rw [l10_third_coord_diff, l10_b_gradient_shift]
  simp [gradA]
  ring

/-! ## 4　L1b：几何 → bit 的桥

复用 `MathlibEnv.EntropyAlgebra`（互信息代数）与 `MathlibEnv.Track6a_ProductFano`
（逐点 Gibbs 比较、条件分布、误差概率）。三块：

* `l1b_fano_bridge`：抽象 Fano 步（不依赖几何）；
* `l1b_nearest_sample`：最近样本解码的确定性正确性 + 计数型错误界；
* `l1b_info_lower` / `l1b_nearest_info_lower`：组装成带 `max{0,·}` 截断的下界。
-/

open MathlibEnv.Track6a
open MathlibEnv.Entropy

/-- **L1b 抽象 Fano 桥（核心，可复用）**。设 `p` 是观测 `α` 与标签 `β` 的联合分布，
`f : α → β` 是解码器，`Pe = errProb p f`。若 `2 ≤ |β|`、`0 ≤ q ≤ 1 - 1/|β|` 且 `Pe ≤ q`，则

`H(Y) - h₂(q) - q·log₂(|β|-1) ≤ I(Y; 观测)`。

证明：条件熵按条件分布展开，对每个 `x` 用比较分布
`r(y) = (y = f x ? 1-q : q/(|β|-1))`（它是概率分布）作逐点 Gibbs 比较；求和时只需
`∑_x p_X(x)·p(f x | x) = 1 - Pe` 与 `Pe ≤ q`，最后一步是标量不等式
`(q - Pe)·log₂((1-q)(|β|-1)/q) ≥ 0`（`q ≤ 1-1/|β|` 保证对数的自变量 ≥ 1）。
这条路线等价于在截断区间 `[0, 1-1/|β|]` 上验证 Fano 界的单调性，但不需要对 `H₂` 求导。 -/
theorem l1b_fano_bridge {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p : α → β → ℝ) (hp : IsJointPMF p) (f : α → β) {q : ℝ}
    (hk : 2 ≤ Fintype.card β) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1 - 1 / (Fintype.card β : ℝ))
    (hPe : errProb p f ≤ q) :
    entropy (margY p) - H2 q - q * Real.logb 2 ((Fintype.card β - 1 : ℕ) : ℝ) ≤
      mutualInfo p := by
  set k : ℝ := (Fintype.card β : ℝ) with hkdef
  have hk2 : (2 : ℝ) ≤ k := by rw [hkdef]; exact_mod_cast hk
  have hkpos : 0 < k := by linarith
  have hkm1 : 0 < k - 1 := by linarith
  have hLk : ((Fintype.card β - 1 : ℕ) : ℝ) = k - 1 := by
    rw [hkdef]
    exact Nat.cast_sub (by omega : 1 ≤ Fintype.card β)
  have hI : mutualInfo p = entropy (margY p) - condEntropy p :=
    mutualInfo_eq_entropy_sub_cond hp
  have hcond : condEntropy p ≤ H2 q + q * Real.logb 2 (k - 1) := by
    rcases eq_or_lt_of_le hq0 with hq | hqpos
    · -- q = 0：错误率必须为 0，条件熵为 0
      have hPe0 : errProb p f = 0 := le_antisymm (hq ▸ hPe) (errProb_nonneg hp f)
      have hce : condEntropy p = 0 := condEntropy_eq_zero_of_errProb_zero hp f hPe0
      have hqzero : q = 0 := hq.symm
      rw [hce, hqzero]
      have hH20 : H2 0 = 0 := by
        unfold H2
        simp
      rw [hH20]
      simp
    · -- q > 0：以 q 为比较分布做逐点 Gibbs
      set c : ℝ := 1 - q with hcdef
      set d : ℝ := q / (k - 1) with hddef
      have hcpos : 0 < c := by
        have hk1pos : 0 < 1 / k := by positivity
        have h1 : 1 / k < 1 := by
          rw [div_lt_one hkpos]
          linarith
        rw [hcdef]
        linarith
      have hdpos : 0 < d := by
        rw [hddef]
        exact div_pos hqpos hkm1
      have hsum : c + (k - 1) * d = 1 := by
        rw [hcdef, hddef]
        field_simp
        ring
      have hsum' : c + ((Fintype.card β : ℝ) - 1) * d = 1 := by
        rw [← hkdef]
        exact hsum
      have hpt : ∀ x : α, margP p x * entropy (condP p x) ≤
          margP p x * (-(condP p x (f x) * Real.logb 2 c +
            (1 - condP p x (f x)) * Real.logb 2 d)) := by
        intro x
        by_cases hm : margP p x = 0
        · rw [hm, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left
            (entropy_condP_le_gibbs hp hm hcpos.le hdpos.le (le_of_eq hsum')
              (fun _ => hcpos) (fun _ _ _ => hdpos))
            (margP_nonneg hp x)
      have hcond1 : condEntropy p ≤
          ∑ x, margP p x * (-(condP p x (f x) * Real.logb 2 c +
            (1 - condP p x (f x)) * Real.logb 2 d)) := by
        rw [condEntropy_eq_sum_entropy hp]
        exact Finset.sum_le_sum (fun x _ => hpt x)
      have hPeval : errProb p f = ∑ x, margP p x * (1 - condP p x (f x)) :=
        errProb_eq_sum hp f
      have hA : ∑ x, margP p x * condP p x (f x) = 1 - errProb p f := by
        have h1 : ∑ x, margP p x * condP p x (f x) = ∑ x, p x (f x) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          exact (p_eq_marg_mul_condP hp x (f x)).symm
        have h2 : ∑ x, margP p x * (1 - condP p x (f x)) =
            ∑ x, (margP p x - p x (f x)) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [mul_sub, mul_one, (p_eq_marg_mul_condP hp x (f x)).symm]
        rw [h1, hPeval, h2, Finset.sum_sub_distrib, margP_sum_one hp]
        ring
      have hB : ∑ x, margP p x * (1 - condP p x (f x)) = errProb p f := hPeval.symm
      have hsumEval : (∑ x, margP p x * (-(condP p x (f x) * Real.logb 2 c +
            (1 - condP p x (f x)) * Real.logb 2 d)))
          = -((1 - errProb p f) * Real.logb 2 c + errProb p f * Real.logb 2 d) := by
        have hsplit : ∀ x : α, margP p x * (-(condP p x (f x) * Real.logb 2 c +
              (1 - condP p x (f x)) * Real.logb 2 d))
            = -((margP p x * condP p x (f x)) * Real.logb 2 c +
                (margP p x * (1 - condP p x (f x))) * Real.logb 2 d) := by
          intro x
          ring
        rw [Finset.sum_congr rfl (fun x _ => hsplit x), Finset.sum_neg_distrib]
        congr 1
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hA, hB]
      have hcpos' : 0 < 1 - q := by rw [← hcdef]; exact hcpos
      have hscalar : -((1 - errProb p f) * Real.logb 2 c + errProb p f * Real.logb 2 d)
          ≤ H2 q + q * Real.logb 2 (k - 1) := by
        have hlogd : Real.logb 2 d = Real.logb 2 q - Real.logb 2 (k - 1) := by
          rw [hddef, Real.logb_div hqpos.ne' hkm1.ne']
        have hkey : H2 q + q * Real.logb 2 (k - 1) -
              (-((1 - errProb p f) * Real.logb 2 c + errProb p f * Real.logb 2 d))
            = (q - errProb p f) * Real.logb 2 (c * (k - 1) / q) := by
          unfold H2
          rw [hlogd, hcdef]
          rw [Real.logb_div (mul_ne_zero hcpos'.ne' hkm1.ne') hqpos.ne',
            Real.logb_mul hcpos'.ne' hkm1.ne']
          ring
        have hratio : 1 ≤ c * (k - 1) / q := by
          rw [le_div_iff₀ hqpos]
          have hmul : q * k ≤ (1 - 1 / k) * k := mul_le_mul_of_nonneg_right hq1 hkpos.le
          have hsimp : (1 - 1 / k) * k = k - 1 := by
            field_simp
          rw [hsimp] at hmul
          have hcq : q ≤ c * (k - 1) := by
            rw [hcdef]
            nlinarith
          simpa using hcq
        have hlogratio : 0 ≤ Real.logb 2 (c * (k - 1) / q) :=
          Real.logb_nonneg (by norm_num) hratio
        have hprod : 0 ≤ (q - errProb p f) * Real.logb 2 (c * (k - 1) / q) :=
          mul_nonneg (by linarith) hlogratio
        linarith [hkey, hprod]
      calc condEntropy p
          ≤ ∑ x, margP p x * (-(condP p x (f x) * Real.logb 2 c +
              (1 - condP p x (f x)) * Real.logb 2 d)) := hcond1
        _ = -((1 - errProb p f) * Real.logb 2 c + errProb p f * Real.logb 2 d) := hsumEval
        _ ≤ H2 q + q * Real.logb 2 (k - 1) := hscalar
  rw [hI, hLk]
  linarith [hcond]

/-! ### 4.1　最近样本解码（有限模型，无测度论） -/

section NearestSample

/-- **L1b 最近样本解码的确定性正确性**。有限样本集 `S`，表征 `h : S → E`（任意赋范群），
噪声 `ξ ω`，观测 `Z ω = h (X ω) + ξ ω`。若 `dec ω` 是离 `Z ω` 最近的样本
（`hdec`：到 `dec ω` 的距离 ≤ 到任何样本的距离），且 `2‖ξ ω‖ < m (X ω)`
（`m x` 是 `x` 到最近异类表征的距离下界，`hm`），则解码标签正确。

证明：若解到异类 `x'`，则 `m(Xω) ≤ ‖h(Xω) - h(x')‖ ≤ ‖ξω‖ + ‖ξω‖ = 2‖ξω‖`，矛盾。 -/
theorem l1b_nearest_sample_det {Ω S β E : Type*} [DecidableEq β] [NormedAddCommGroup E]
    (X : Ω → S) (h : S → E) (ξ : Ω → E) (Yt : S → β)
    (m : S → ℝ) (dec : Ω → S)
    (hm : ∀ x x', Yt x' ≠ Yt x → m x ≤ dist (h x) (h x'))
    (hdec : ∀ ω x', dist (h (X ω) + ξ ω) (h (dec ω)) ≤ dist (h (X ω) + ξ ω) (h x')) :
    ∀ ω, 2 * ‖ξ ω‖ < m (X ω) → Yt (dec ω) = Yt (X ω) := by
  intro ω hnoise
  by_contra hne
  have hmle : m (X ω) ≤ dist (h (X ω)) (h (dec ω)) := hm (X ω) (dec ω) hne
  have h1 : dist (h (X ω)) (h (X ω) + ξ ω) = ‖ξ ω‖ := by
    rw [dist_eq_norm]
    have hsub : h (X ω) - (h (X ω) + ξ ω) = -ξ ω := by abel
    rw [hsub, norm_neg]
  have h2 : dist (h (X ω) + ξ ω) (h (dec ω)) ≤ ‖ξ ω‖ := by
    calc dist (h (X ω) + ξ ω) (h (dec ω))
        ≤ dist (h (X ω) + ξ ω) (h (X ω)) := hdec ω (X ω)
      _ = ‖ξ ω‖ := by rw [dist_comm]; exact h1
  have h3 : dist (h (X ω)) (h (dec ω)) ≤ 2 * ‖ξ ω‖ := by
    calc dist (h (X ω)) (h (dec ω))
        ≤ dist (h (X ω)) (h (X ω) + ξ ω) + dist (h (X ω) + ξ ω) (h (dec ω)) :=
          dist_triangle _ _ _
      _ ≤ ‖ξ ω‖ + ‖ξ ω‖ := by linarith
      _ = 2 * ‖ξ ω‖ := by ring
  linarith

/-- **L1b 计数型错误界**：在有限概率空间 `Ω`（分布 `pΩ`）上，最近样本解码的错误概率
不超过噪声事件 `2‖ξ‖ ≥ m(X)` 的概率。错误集合包含于噪声集合，逐点比较即可。 -/
theorem l1b_nearest_sample_prob {Ω S β E : Type*} [Fintype Ω] [DecidableEq β]
    [NormedAddCommGroup E]
    (pΩ : Ω → ℝ) (hpΩ : IsPMF pΩ) (X : Ω → S) (h : S → E) (ξ : Ω → E)
    (Yt : S → β) (m : S → ℝ) (dec : Ω → S)
    (hm : ∀ x x', Yt x' ≠ Yt x → m x ≤ dist (h x) (h x'))
    (hdec : ∀ ω x', dist (h (X ω) + ξ ω) (h (dec ω)) ≤ dist (h (X ω) + ξ ω) (h x')) :
    (∑ ω, if Yt (dec ω) ≠ Yt (X ω) then pΩ ω else 0) ≤
      ∑ ω, if m (X ω) ≤ 2 * ‖ξ ω‖ then pΩ ω else 0 := by
  refine Finset.sum_le_sum (fun ω _ => ?_)
  by_cases herr : Yt (dec ω) ≠ Yt (X ω)
  · have hnoise : m (X ω) ≤ 2 * ‖ξ ω‖ := by
      by_contra hlt
      push Not at hlt
      exact herr (l1b_nearest_sample_det X h ξ Yt m dec hm hdec ω hlt)
    rw [if_pos herr, if_pos hnoise]
  · rw [if_neg herr]
    by_cases hn : m (X ω) ≤ 2 * ‖ξ ω‖
    · rw [if_pos hn]
      exact hpΩ.nonneg ω
    · rw [if_neg hn]

/-- **L1b 最近样本解码（几何步，合取）**：确定性正确性 + 计数型错误界。 -/
theorem l1b_nearest_sample {Ω S β E : Type*} [Fintype Ω] [DecidableEq β]
    [NormedAddCommGroup E]
    (pΩ : Ω → ℝ) (hpΩ : IsPMF pΩ) (X : Ω → S) (h : S → E) (ξ : Ω → E)
    (Yt : S → β) (m : S → ℝ) (dec : Ω → S)
    (hm : ∀ x x', Yt x' ≠ Yt x → m x ≤ dist (h x) (h x'))
    (hdec : ∀ ω x', dist (h (X ω) + ξ ω) (h (dec ω)) ≤ dist (h (X ω) + ξ ω) (h x')) :
    (∀ ω, 2 * ‖ξ ω‖ < m (X ω) → Yt (dec ω) = Yt (X ω)) ∧
      (∑ ω, if Yt (dec ω) ≠ Yt (X ω) then pΩ ω else 0) ≤
        ∑ ω, if m (X ω) ≤ 2 * ‖ξ ω‖ then pΩ ω else 0 :=
  ⟨l1b_nearest_sample_det X h ξ Yt m dec hm hdec,
    l1b_nearest_sample_prob pΩ hpΩ X h ξ Yt m dec hm hdec⟩

end NearestSample

/-! ### 4.2　组装：截断下界与最近样本模型 -/

/-- **L1b 组装（截断 + Fano）**：若联合分布 `p` 上解码器 `f` 的错误率 `Pe ≤ pn`
（`0 ≤ pn`，`pn` 可为噪声概率等上界），取 `q = min pn (1 - 1/|β|)`，则

`max{0, H(Y) - h₂(q) - q·log₂(|β|-1)} ≤ I(Y; 观测)`。

两段：若 `Pe ≤ 1-1/|β|`，则 `Pe ≤ q`，直接用 Fano 桥；否则必有 `pn > 1-1/|β|`，
于是 `q = 1-1/|β|`，此时右端等于 `H(Y) - log₂|β| ≤ 0`（熵的上界），故 `max{0,·} = 0 ≤ I`。
`max{0,·}` 来自互信息非负。 -/
theorem l1b_info_lower {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p : α → β → ℝ) (hp : IsJointPMF p) (f : α → β) (pn : ℝ)
    (hk : 2 ≤ Fintype.card β) (hpn0 : 0 ≤ pn) (hpn : errProb p f ≤ pn) :
    max 0 (entropy (margY p) - H2 (min pn (1 - 1 / (Fintype.card β : ℝ))) -
        min pn (1 - 1 / (Fintype.card β : ℝ)) *
          Real.logb 2 ((Fintype.card β - 1 : ℕ) : ℝ)) ≤ mutualInfo p := by
  set k : ℝ := (Fintype.card β : ℝ) with hkdef
  have hk2 : (2 : ℝ) ≤ k := by rw [hkdef]; exact_mod_cast hk
  have hkpos : 0 < k := by linarith
  have hkm1 : 0 < k - 1 := by linarith
  have hkm1' : k - 1 ≠ 0 := hkm1.ne'
  have hkne : k ≠ 0 := hkpos.ne'
  have hLk : ((Fintype.card β - 1 : ℕ) : ℝ) = k - 1 := by
    rw [hkdef]
    exact Nat.cast_sub (by omega : 1 ≤ Fintype.card β)
  have hq_le : min pn (1 - 1 / k) ≤ 1 - 1 / k := min_le_right _ _
  have hq0 : 0 ≤ min pn (1 - 1 / k) := by
    refine le_min hpn0 ?_
    have h2 : 1 / k ≤ 1 := by
      rw [div_le_one hkpos]
      linarith
    linarith
  by_cases hcase : errProb p f ≤ 1 - 1 / k
  · -- 情形 A：错误率在 Fano 窗口内，直接应用桥
    have hq_ge : errProb p f ≤ min pn (1 - 1 / k) := le_min hpn hcase
    exact max_le (mutualInfo_nonneg hp) (l1b_fano_bridge p hp f hk hq0 hq_le hq_ge)
  · -- 情形 B：错误率超过窗口 ⇒ q = 1 - 1/k，右端 ≤ 0
    push Not at hcase
    have hpn_gt : 1 - 1 / k < pn := lt_of_lt_of_le hcase hpn
    have hq_eq : min pn (1 - 1 / k) = 1 - 1 / k := min_eq_right (le_of_lt hpn_gt)
    have h1q : 1 - 1 / k = (k - 1) / k := by field_simp
    have h1q' : 1 - (k - 1) / k = 1 / k := by
      field_simp
      ring
    have hlog1 : Real.logb 2 ((k - 1) / k) = Real.logb 2 (k - 1) - Real.logb 2 k :=
      Real.logb_div hkm1' hkne
    have hlog2 : Real.logb 2 (1 / k) = -Real.logb 2 k := by
      rw [Real.logb_div (by norm_num : (1 : ℝ) ≠ 0) hkne, Real.logb_one]
      ring
    have hid : H2 (1 - 1 / k) + (1 - 1 / k) * Real.logb 2 (k - 1) = Real.logb 2 k := by
      unfold H2
      rw [h1q, h1q', hlog1, hlog2]
      field_simp
      ring
    have hent : entropy (margY p) ≤ Real.logb 2 k := by
      have h := entropy_le_log_card (margY p) (margY_isPMF hp)
      simpa [hkdef] using h
    have hzero : entropy (margY p) - H2 (1 - 1 / k) -
        (1 - 1 / k) * Real.logb 2 ((Fintype.card β - 1 : ℕ) : ℝ) ≤ 0 := by
      rw [hLk]
      linarith [hid, hent]
    have hmax : max 0 (entropy (margY p) - H2 (1 - 1 / k) -
        (1 - 1 / k) * Real.logb 2 ((Fintype.card β - 1 : ℕ) : ℝ)) = 0 :=
      max_eq_left hzero
    rw [hq_eq, hmax]
    exact mutualInfo_nonneg hp

/-- 最近样本模型诱导的联合分布：观测 = 解码出的样本索引 `dec ω`，标签 = `Yt (X ω)`。
（这是真实观测 `Z = h(X)+ξ` 的有限值函数，因此其互信息不超过 `I(Y;Z)`——见 RESULT 的
数据加工不等式说明。） -/
noncomputable def decodedJoint {Ω S β : Type*} [Fintype Ω] [DecidableEq S] [DecidableEq β]
    (pΩ : Ω → ℝ) (X : Ω → S) (dec : Ω → S) (Yt : S → β) : S → β → ℝ :=
  fun x y => MathlibEnv.pushforward pΩ (fun ω => (dec ω, Yt (X ω))) (x, y)

/-- `decodedJoint` 是联合分布。 -/
theorem decodedJoint_isJointPMF {Ω S β : Type*} [Fintype Ω] [Fintype S] [Fintype β]
    [DecidableEq S] [DecidableEq β] (pΩ : Ω → ℝ) (hpΩ : IsPMF pΩ)
    (X : Ω → S) (dec : Ω → S) (Yt : S → β) :
    IsJointPMF (decodedJoint pΩ X dec Yt) := by
  constructor
  · intro x y
    exact MathlibEnv.pushforward_nonneg _ _ (fun i => hpΩ.nonneg i) _
  · calc ∑ x, ∑ y, decodedJoint pΩ X dec Yt x y
        = ∑ z : S × β, decodedJoint pΩ X dec Yt z.1 z.2 :=
          (Fintype.sum_prod_type (fun z : S × β => decodedJoint pΩ X dec Yt z.1 z.2)).symm
      _ = ∑ z : S × β, MathlibEnv.pushforward pΩ (fun ω => (dec ω, Yt (X ω))) z := by
          refine Finset.sum_congr rfl (fun z _ => ?_)
          obtain ⟨x, y⟩ := z
          rfl
      _ = ∑ ω, pΩ ω := MathlibEnv.pushforward_sum pΩ _
      _ = 1 := hpΩ.sum_eq_one

/-- `decodedJoint` 的标签边缘 = 真实标签分布 `Yt ∘ X` 的前推。 -/
theorem decodedJoint_margY {Ω S β : Type*} [Fintype Ω] [Fintype S] [DecidableEq S]
    [DecidableEq β]
    (pΩ : Ω → ℝ) (X : Ω → S) (dec : Ω → S) (Yt : S → β) (y : β) :
    margY (decodedJoint pΩ X dec Yt) y = ∑ ω, if Yt (X ω) = y then pΩ ω else 0 := by
  unfold decodedJoint margY MathlibEnv.pushforward
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  have hterm : ∀ x : S, (if (dec ω, Yt (X ω)) = (x, y) then pΩ ω else 0)
      = if dec ω = x then (if Yt (X ω) = y then pΩ ω else 0) else 0 := by
    intro x
    by_cases hx : dec ω = x
    · subst hx
      by_cases hy : Yt (X ω) = y
      · simp [hy]
      · simp [hy]
    · rw [if_neg hx, if_neg]
      intro heq
      exact hx (congrArg Prod.fst heq)
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]
  rw [Finset.sum_ite_eq Finset.univ (dec ω)
    (fun _ => (if Yt (X ω) = y then pΩ ω else 0))]
  simp

/-- `decodedJoint` 上以 `Yt` 为解码器的误差概率 = 真实解码错误概率。 -/
theorem decodedJoint_errProb {Ω S β : Type*} [Fintype Ω] [Fintype S] [Fintype β]
    [DecidableEq S] [DecidableEq β] (pΩ : Ω → ℝ) (X : Ω → S) (dec : Ω → S) (Yt : S → β) :
    errProb (decodedJoint pΩ X dec Yt) Yt =
      ∑ ω, if Yt (dec ω) ≠ Yt (X ω) then pΩ ω else 0 := by
  unfold errProb decodedJoint MathlibEnv.pushforward
  have hstep1 : ∀ x y, (if Yt x = y then 0 else
        ∑ ω, if (dec ω, Yt (X ω)) = (x, y) then pΩ ω else 0)
      = ∑ ω, (if Yt x = y then 0 else
          if (dec ω, Yt (X ω)) = (x, y) then pΩ ω else 0) := by
    intro x y
    by_cases h : Yt x = y <;> simp [h]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hstep1 x y))]
  have hswap : ∀ (F : S → β → Ω → ℝ), (∑ x, ∑ y, ∑ ω, F x y ω) = ∑ ω, ∑ x, ∑ y, F x y ω := by
    intro F
    calc ∑ x, ∑ y, ∑ ω, F x y ω
        = ∑ x, ∑ ω, ∑ y, F x y ω := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          exact Finset.sum_comm
      _ = ∑ ω, ∑ x, ∑ y, F x y ω := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  have hinner : (∑ x, ∑ y, (if Yt x = y then 0 else
        if (dec ω, Yt (X ω)) = (x, y) then pΩ ω else 0))
      = if Yt (dec ω) = Yt (X ω) then 0 else pΩ ω := by
    rw [← Fintype.sum_prod_type (fun z : S × β =>
      (if Yt z.1 = z.2 then 0 else
        if (dec ω, Yt (X ω)) = z then pΩ ω else 0))]
    have hpt : ∀ z : S × β, (if Yt z.1 = z.2 then 0 else
          if (dec ω, Yt (X ω)) = z then pΩ ω else 0)
        = if (dec ω, Yt (X ω)) = z then
            (if Yt (dec ω) = Yt (X ω) then 0 else pΩ ω) else 0 := by
      intro z
      by_cases hz : (dec ω, Yt (X ω)) = z
      · subst hz
        simp
      · rw [if_neg hz]
        by_cases hy : Yt z.1 = z.2
        · simp [hy, hz]
        · simp [hy, hz]
    rw [Finset.sum_congr rfl (fun z _ => hpt z)]
    rw [Finset.sum_ite_eq Finset.univ (dec ω, Yt (X ω))
      (fun _ => (if Yt (dec ω) = Yt (X ω) then 0 else pΩ ω))]
    simp
  rw [hinner]
  by_cases h : Yt (dec ω) = Yt (X ω) <;> simp [h]

/-- **L1b 主组装（最近样本模型 → 信息下界）**。在有限概率空间上，最近样本解码的错误概率
≤ 噪声概率 `pn = Pr[2‖ξ‖ ≥ m(X)]`；取 `q = min pn (1-1/|β|)`，则

`max{0, H(Y) - h₂(q) - q·log₂(|β|-1)} ≤ I(Y; 解码出的样本索引)`。

`H(Y)` 是标签分布 `Yt ∘ X` 的熵（由 `decodedJoint_margY` 给出）。 -/
theorem l1b_nearest_info_lower {Ω S β E : Type*} [Fintype Ω] [Fintype S] [Fintype β]
    [DecidableEq S] [DecidableEq β] [NormedAddCommGroup E]
    (pΩ : Ω → ℝ) (hpΩ : IsPMF pΩ) (X : Ω → S) (h : S → E) (ξ : Ω → E)
    (Yt : S → β) (m : S → ℝ) (dec : Ω → S) (hk : 2 ≤ Fintype.card β)
    (hm : ∀ x x', Yt x' ≠ Yt x → m x ≤ dist (h x) (h x'))
    (hdec : ∀ ω x', dist (h (X ω) + ξ ω) (h (dec ω)) ≤ dist (h (X ω) + ξ ω) (h x')) :
    max 0 (entropy (margY (decodedJoint pΩ X dec Yt)) -
        H2 (min (∑ ω, if m (X ω) ≤ 2 * ‖ξ ω‖ then pΩ ω else 0)
              (1 - 1 / (Fintype.card β : ℝ))) -
        min (∑ ω, if m (X ω) ≤ 2 * ‖ξ ω‖ then pΩ ω else 0)
            (1 - 1 / (Fintype.card β : ℝ)) *
          Real.logb 2 ((Fintype.card β - 1 : ℕ) : ℝ)) ≤
      mutualInfo (decodedJoint pΩ X dec Yt) := by
  have hPe : errProb (decodedJoint pΩ X dec Yt) Yt ≤
      ∑ ω, if m (X ω) ≤ 2 * ‖ξ ω‖ then pΩ ω else 0 := by
    rw [decodedJoint_errProb]
    exact l1b_nearest_sample_prob pΩ hpΩ X h ξ Yt m dec hm hdec
  have hpn0 : 0 ≤ ∑ ω, if m (X ω) ≤ 2 * ‖ξ ω‖ then pΩ ω else 0 := by
    refine Finset.sum_nonneg (fun ω _ => ?_)
    by_cases h : m (X ω) ≤ 2 * ‖ξ ω‖
    · rw [if_pos h]
      exact hpΩ.nonneg ω
    · rw [if_neg h]
  exact l1b_info_lower (decodedJoint pΩ X dec Yt) (decodedJoint_isJointPMF pΩ hpΩ X dec Yt)
    Yt _ hk hpn0 hPe

end MathlibEnv.V6.Chain
