/-
# MathlibEnv.V6.SafeUpdate

V6 `write` 包（题 L3 / L4 / L8）：旧差异保护下的参数可写性、切向漂移与秩突变、
共享标量阻塞的最小反例、参数化价格审计。

## 结构

* `l4_*`：L4 —— 原点处旧约束 `y - x² = 0` 的切向漂移 `t²` 与沿 `(t, t²)` 的精确保持；
  旧约束 `x² = 0` 在原点导数全零所导致的秩突变与精确不可行。
* `l3_*`：L3 —— 两条新指令由同一标量控制时的不可同时写（最小反例，ℚ 上精确）；
  最小范数更新的最小性（ℝ 内积空间，一般形式）；有限维三参数精确价格；参数化价格审计。
* `l8_*`：L8 —— 分块更新的“验毒”反例：分开更新全被锁死，合起来可动。

精确代数结论在 ℚ 上陈述（`ring` 可判定的恒等式）；范数类结论在 ℝ 内积空间上陈述。
本文件不使用占位证明与非安全特性。
-/
import MathlibEnv.V6.Core
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

namespace MathlibEnv.V6

/-! ## 1. L4：原点处的切向漂移（曲率项） -/

/-- L4 的旧约束函数 `y - x²`；其零点集是抛物线 `y = x²`，原点在其上。 -/
def l4Old (p : ℚ × ℚ) : ℚ := p.2 - p.1 ^ 2

/-- 旧约束在原点的一阶导数（线性化）：`(a, b) ↦ b`，即只有 `y` 方向可见。 -/
def l4Jac (v : ℚ × ℚ) : ℚ := v.2

/-- 原点满足旧约束。 -/
theorem l4_origin_on_old : l4Old (0, 0) = 0 := by
  simp [l4Old]

/-- 旧约束的零点集恰好是抛物线 `y = x²`。 -/
theorem l4_curve_iff (x y : ℚ) : l4Old (x, y) = 0 ↔ y = x ^ 2 := by
  simp [l4Old, sub_eq_zero]

/-- **一阶 Taylor 展开是精确的**：`f(v) = f(0) + J v - x²`。即线性化完全看不见切向步
    造成的漂移，漂移是纯二次余项（曲率项）。 -/
theorem l4_taylor_exact (v : ℚ × ℚ) :
    l4Old v - l4Old (0, 0) - l4Jac v = -(v.1 ^ 2) := by
  unfold l4Old l4Jac
  ring

/-- **L4 关键反例（切向漂移）**：原点处旧约束 `y - x² = 0`。切向一步 `(t, 0)` 把旧差异从
    `0` 漂移到 `-t²`（漂移量恰为 `t²`，纯二阶、不随 `t` 线性）；沿 `(t, t²)` 则**精确保持**
    旧差异为 `0`。两条路径的一阶行为完全相同（同在切线上），差别全部在二次项。 -/
theorem l4_tangential_drift (t : ℚ) :
    l4Old (t, 0) = -t ^ 2 ∧
      l4Old (t, t ^ 2) = 0 ∧
      l4Old (0, 0) - l4Old (t, 0) = t ^ 2 ∧
      l4Old (0, 0) - l4Old (t, t ^ 2) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [l4Old]

/-- 把切向步 `(t, 0)` 修正回真实等值曲线的竖直位移**唯一**：必须 `y = t²`。 -/
theorem l4_tangent_correction_unique (t y : ℚ) (h : l4Old (t, y) = 0) : y = t ^ 2 :=
  (l4_curve_iff t y).mp h

/-- **切向漂移上界是紧的**：把保护误差记成 `L η²‖v‖²/2` 时（此处 `η = 1`、
    单位切向量 `v = (1, 0)`），任何 `L < 2` 都被 `t = 1` 的实例违反，
    故抛物线上 `L_o = 2` 的 Lipschitz 型界不可再改进。 -/
theorem l4_drift_bound_tight (L : ℚ) (hL : L < 2) :
    L * (1 : ℚ) ^ 2 * (1 ^ 2 + (0 : ℚ) ^ 2) / 2 < l4Old (0, 0) - l4Old (1, 0) := by
  simp [l4Old]
  linarith

/-- 切向步 `(t, 0)` 之后，旧差异的真实值就是 `-t²`（无需不等式即精确）。 -/
theorem l4_drift_exact (t : ℚ) : l4Old (t, 0) = -t ^ 2 :=
  (l4_tangential_drift t).1

/-! ## 2. L4：秩突变——`x² = 0` 在原点导数全零 -/

/-- 秩突变型的旧约束 `x²`（零点集在 ℚ 上只有单点 `0`）。 -/
def l4RankOld (x : ℚ) : ℚ := x ^ 2

/-- 旧约束 `x²` 在原点的一阶导数为 `0`：线性化给出零约束，任何方向都被判为“可行”。 -/
theorem l4_rank_deriv_zero : HasDerivAt (fun x : ℝ => x ^ 2) 0 0 := by
  simpa using hasDerivAt_pow 2 (0 : ℝ)

/-- 旧约束 `x²` 在非原点处一阶导数为 `2x ≠ 0`：导数的秩从 `0` 跳到 `1`（秩突变）。 -/
theorem l4_rank_deriv_nonzero (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t ∧ 2 * t ≠ 0 := by
  refine ⟨?_, mul_ne_zero two_ne_zero ht⟩
  simpa using hasDerivAt_pow 2 t

/-- 线性化与真实几何的分裂：线性化（导数 `0`）说任何方向都可走；真实可行集只有单点。 -/
theorem l4_rank_linearization_blind : (∀ v : ℝ, (0 : ℝ) * v = 0) ∧ (∀ x : ℚ, l4RankOld x = 0 → x = 0) := by
  refine ⟨fun v => zero_mul v, fun x hx => ?_⟩
  simp only [l4RankOld] at hx
  exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hx

/-- **L4 秩突变反例（精确不可行）**：旧约束 `x² = 0` 在原点导数全零，但要求新差异
    `x = t ≠ 0` 与旧约束**完全不可同时满足**；且可行集 `{0}` 到 `t` 的距离恒为 `|t|`。 -/
theorem l4_singular_rank_jump (t : ℝ) (ht : t ≠ 0) :
    (HasDerivAt (fun x : ℝ => x ^ 2) 0 0) ∧
      (∀ x : ℝ, x ^ 2 = 0 → x = 0) ∧
      (¬ ∃ x : ℝ, x ^ 2 = 0 ∧ x = t) ∧
      (∀ x : ℝ, x ^ 2 = 0 → |x - t| = |t|) := by
  refine ⟨l4_rank_deriv_zero, ?_, ?_, ?_⟩
  · intro x hx
    exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hx
  · rintro ⟨x, hx, rfl⟩
    exact ht (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hx)
  · intro x hx
    rw [pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hx]
    simp

/-- **秩突变的定量版本**：要新差异 `x = t`，任何点都必须付旧约束违反 `x² > 0`；最小联合
    平方误差 `x² + (x - t)²` 在 `x = t/2` 取到 `t²/2`（旧违反与新误差各付一半），
    故精确可行（误差 `0`）当且仅当 `t = 0`。 -/
theorem l4_singular_infeasible_tradeoff (t x : ℚ) :
    l4RankOld x + (x - t) ^ 2 = 2 * (x - t / 2) ^ 2 + t ^ 2 / 2 := by
  unfold l4RankOld
  ring

/-! ## 3. L3：同一标量控制两条指令——不可同时写的最小反例 -/

/-- 两条新指令由**同一个标量** `θ₁ + θ₂` 控制：两个坐标都等于它。 -/
def l3Shared (θ : ℚ × ℚ) : ℚ × ℚ := (θ.1 + θ.2, θ.1 + θ.2)

/-- 与网络无关的闭环约束：两条新差异之差恒为 `0`。 -/
theorem l3_shared_invariant (θ : ℚ × ℚ) : (l3Shared θ).1 - (l3Shared θ).2 = 0 := by
  simp [l3Shared]

/-- 可写集恰为对角线：目标 `y` 可写当且仅当 `y₁ = y₂`（独立可写方向数为 `1`，不是 `2`）。 -/
theorem l3_shared_image (y : ℚ × ℚ) : (∃ θ : ℚ × ℚ, l3Shared θ = y) ↔ y.1 = y.2 := by
  constructor
  · rintro ⟨θ, rfl⟩
    exact sub_eq_zero.mp (l3_shared_invariant θ)
  · intro hy
    refine ⟨(y.1, 0), ?_⟩
    simp only [l3Shared, add_zero]
    exact Prod.ext rfl (by rw [hy])

/-- 每条指令**单独**可写：目标 `1` 与目标 `-1` 分别有解。 -/
theorem l3_shared_each_writable :
    (∃ θ : ℚ × ℚ, (l3Shared θ).1 = 1) ∧ (∃ θ : ℚ × ℚ, (l3Shared θ).2 = -1) := by
  constructor
  · exact ⟨(1, 0), by simp [l3Shared]⟩
  · exact ⟨(-1, 0), by simp [l3Shared]⟩

/-- **L3 最小反例**：两条新指令由同一标量控制，各自可写，但目标 `(1, -1)` **不可同时写**。 -/
theorem l3_shared_scalar_blocked :
    (∀ θ : ℚ × ℚ, (l3Shared θ).1 - (l3Shared θ).2 = 0) ∧
      (∃ θ : ℚ × ℚ, (l3Shared θ).1 = 1) ∧
      (∃ θ : ℚ × ℚ, (l3Shared θ).2 = -1) ∧
      ¬ ∃ θ : ℚ × ℚ, l3Shared θ = (1, -1) := by
  refine ⟨l3_shared_invariant, l3_shared_each_writable.1, l3_shared_each_writable.2, ?_⟩
  rintro ⟨θ, hθ⟩
  have h := l3_shared_invariant θ
  rw [hθ] at h
  norm_num at h

/-- 不可写部分是**整个**目标的反对称分量：残差 `l3Shared θ - r` 的反对称分量恒等于 `r₂ - r₁`，
    与 `θ` 无关。取 `r = (1, -1)` 得残差反对称分量恒为 `2 ≠ 0`，故精确不可写分量为 `r` 本身。 -/
theorem l3_unwritable_part (θ r : ℚ × ℚ) :
    ((l3Shared θ).2 - r.2) - ((l3Shared θ).1 - r.1) = r.1 - r.2 := by
  simp [l3Shared]

/-- 形式伪逆价格 `rᵀ K† r`，其中 `K = [[1, 1], [1, 1]]`、`K† = ¼ [[1, 1], [1, 1]]`。 -/
def l3PinvPrice (r : ℚ × ℚ) : ℚ := (r.1 + r.2) ^ 2 / 4

/-- **不可行目标不能只报伪逆价格**：目标 `(1, -1)` 的最小平方残差恒 `≥ 2`（在 `θ₁ + θ₂ = 0`
    取到），而形式伪逆价格给出 `0`。伪逆价格 `0` 会被误读成“免费”，实际价格是残差 `2` 不可消除。 -/
theorem l3_infeasible_price_false (θ : ℚ × ℚ) :
    l3PinvPrice (1, -1) = 0 ∧
      2 ≤ ((l3Shared θ).1 - 1) ^ 2 + ((l3Shared θ).2 - (-1)) ^ 2 ∧
      ((l3Shared θ).1 - 1) ^ 2 + ((l3Shared θ).2 - (-1)) ^ 2
        = 2 * (θ.1 + θ.2) ^ 2 + 2 := by
  have hres : ((l3Shared θ).1 - 1) ^ 2 + ((l3Shared θ).2 - (-1)) ^ 2
      = 2 * (θ.1 + θ.2) ^ 2 + 2 := by
    simp [l3Shared]
    ring
  refine ⟨?_, ?_, hres⟩
  · simp [l3PinvPrice]
  · rw [hres]
    nlinarith [sq_nonneg (θ.1 + θ.2)]

/-! ## 4. L3a：最小范数更新的最小性（一般形式）与有限维精确价格 -/

/-- **L3a 最小性（一般形式，ℝ 内积空间）**：`A` 是旧对比雅可比、`B` 是新对比雅可比。
若 `v₀` 可行（`A v₀ = 0`、`B v₀ = r`）且与所有“既不改变旧对比也不改变新对比”的方向
（`ker A ∩ ker B`）正交，则 `v₀` 是所有可行更新中欧氏范数最小者。
这是 `v* = P J_nᵀ K† r` 的**最小性一半**：它不需要伪逆接口，也不假设可行集非空之外的东西。 -/
theorem l3a_min_norm_minimal
    {V W₁ W₂ : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
    (A : V →ₗ[ℝ] W₁) (B : V →ₗ[ℝ] W₂) (v₀ : V) (r : W₂)
    (hA : A v₀ = 0) (hB : B v₀ = r)
    (horth : ∀ w : V, A w = 0 → B w = 0 → inner ℝ v₀ w = 0) :
    ∀ v : V, A v = 0 → B v = r → ‖v₀‖ ≤ ‖v‖ := by
  intro v hvA hvB
  have hwA : A (v - v₀) = 0 := by rw [map_sub, hvA, hA, sub_self]
  have hwB : B (v - v₀) = 0 := by rw [map_sub, hvB, hB, sub_self]
  have hinter : inner ℝ v₀ (v - v₀) = 0 := horth (v - v₀) hwA hwB
  have hsplit : v = v₀ + (v - v₀) := by abel_nf
  have hsq : ‖v‖ ^ 2 = ‖v₀‖ ^ 2 + ‖v - v₀‖ ^ 2 := by
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, hinter]
    ring
  have hle : ‖v₀‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [hsq]
    nlinarith [sq_nonneg ‖v - v₀‖]
  exact (sq_le_sq₀ (norm_nonneg v₀) (norm_nonneg v)).mp hle

/-- **L3a 最小性的反向（必要条件）**：若可行点 `v₀` 已经是最小范数可行解，则它必与
    一切“既不改变旧对比也不改变新对比”的方向（`ker A ∩ ker B`）正交。
    证明是标准的扰动论证：若某个 `w` 有非零内积，取 `v₀ - t w`（`t = ⟪v₀,w⟫ / (2‖w‖²)`）
    仍可行，而平方范数减少 `3⟪v₀,w⟫² / (4‖w‖²) > 0`，与最小性矛盾。
    与 `l3a_min_norm_minimal` 合起来给出 `v* = P J_nᵀ K† r` 的**双向**刻画。 -/
theorem l3a_min_norm_orthogonal
    {V W₁ W₂ : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
    (A : V →ₗ[ℝ] W₁) (B : V →ₗ[ℝ] W₂) (v₀ : V) (r : W₂)
    (hA : A v₀ = 0) (hB : B v₀ = r)
    (hmin : ∀ v : V, A v = 0 → B v = r → ‖v₀‖ ≤ ‖v‖) :
    ∀ w : V, A w = 0 → B w = 0 → inner ℝ v₀ w = 0 := by
  intro w hwA hwB
  by_contra hne
  have hw : w ≠ 0 := by
    rintro rfl
    exact hne (by simp)
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hw2 : 0 < ‖w‖ ^ 2 := pow_pos hwn 2
  set d : ℝ := inner ℝ v₀ w with hd
  set t : ℝ := d / (2 * ‖w‖ ^ 2) with ht
  have hfeasA : A (v₀ - t • w) = 0 := by
    rw [map_sub, map_smul, hA, hwA, smul_zero, sub_zero]
  have hfeasB : B (v₀ - t • w) = r := by
    rw [map_sub, map_smul, hB, hwB, smul_zero, sub_zero]
  have hmin' : ‖v₀‖ ≤ ‖v₀ - t • w‖ := hmin _ hfeasA hfeasB
  have hsq : ‖v₀‖ ^ 2 ≤ ‖v₀ - t • w‖ ^ 2 := by
    rw [pow_two, pow_two]
    exact mul_self_le_mul_self (norm_nonneg _) hmin'
  have hns : ‖v₀ - t • w‖ ^ 2 = ‖v₀‖ ^ 2 - 2 * t * d + (t * ‖w‖) ^ 2 := by
    rw [norm_sub_sq_real, hd, norm_smul, Real.norm_eq_abs, inner_smul_right, mul_pow, sq_abs]
    ring
  have hcalc : ‖v₀ - t • w‖ ^ 2 = ‖v₀‖ ^ 2 - 3 * d ^ 2 / (4 * ‖w‖ ^ 2) := by
    rw [hns, ht]
    field_simp
    ring
  have hpos : 0 < 3 * d ^ 2 / (4 * ‖w‖ ^ 2) := by
    apply div_pos
    · have hdne : d ≠ 0 := by rw [hd]; exact hne
      have : 0 < d ^ 2 := sq_pos_of_ne_zero hdne
      nlinarith
    · nlinarith
  linarith

/-- **L3a 有限维精确价格（三参数，可逆 `K`）**：旧对比 `u + v + w`、新对比 `u - v` 时，
    可行更新 `(u, v, w)` 的平方范数恰为 `6 (u - r/2)² + r²/2 ≥ r²/2`，等号只在
    `u = r/2, v = -r/2, w = 0` 取到。这里是 `v* = P J_nᵀ K⁻¹ r` 与价格 `rᵀ K⁻¹ r` 的精确
    有限实例（`K = 2`，故价格 `r²/2`），最小性由配方直接得到，不需要伪逆接口。 -/
theorem l3a_min_norm_price (r u v w : ℚ) (hOld : u + v + w = 0) (hNew : u - v = r) :
    u ^ 2 + v ^ 2 + w ^ 2 = 6 * (u - r / 2) ^ 2 + r ^ 2 / 2 ∧
      r ^ 2 / 2 ≤ u ^ 2 + v ^ 2 + w ^ 2 := by
  have hv : v = u - r := by linarith
  have hw : w = r - 2 * u := by linarith
  have hid : u ^ 2 + v ^ 2 + w ^ 2 = 6 * (u - r / 2) ^ 2 + r ^ 2 / 2 := by
    rw [hv, hw]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  nlinarith [sq_nonneg (u - r / 2)]

/-- 上述最小范数更新被**取到**：`v* = (r/2, -r/2, 0)` 可行且平方范数恰为 `r²/2`
    （与 `rᵀ K⁻¹ r`、`K = 2` 一致），故 `r²/2` 是真实价格而非下界。 -/
theorem l3a_min_norm_attained (r : ℚ) :
    (r / 2 + (-r / 2) + 0 = 0) ∧ (r / 2 - (-r / 2) = r) ∧
      ((r / 2) ^ 2 + (-r / 2) ^ 2 + (0 : ℚ) ^ 2 = r ^ 2 / 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- **L3a 一般公式的显式条件版（缺省接口说明）**：设 `K` 以显式两侧逆 `C` 给出、
    `v* = P J_nᵀ C r`。这里把“`P` 是正交投影到 `ker J_o`”的接口难点换成可验证的正交条件
    （见 `l3a_min_norm_minimal`），从而给出最小性；一般伪逆接口不在本文件内形式化。 -/
theorem l3a_min_norm_minimal_feasible
    {V W₁ W₂ : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
    (A : V →ₗ[ℝ] W₁) (B : V →ₗ[ℝ] W₂) (v₀ : V) (r : W₂)
    (hA : A v₀ = 0) (hB : B v₀ = r)
    (horth : ∀ w : V, A w = 0 → B w = 0 → inner ℝ v₀ w = 0) :
    (∃ v : V, A v = 0 ∧ B v = r) ∧
      ∀ v : V, A v = 0 → B v = r → ‖v₀‖ ≤ ‖v‖ :=
  ⟨⟨v₀, hA, hB⟩, l3a_min_norm_minimal A B v₀ r hA hB horth⟩

/-! ## 5. L3b：参数化价格审计（`f(x) = a b x`） -/

/-- 输入导数 `∂(a b x)/∂x` 在 `x = 1` 的值。 -/
def l3bInputGrad (a b : ℚ) : ℚ := a * b

/-- 参数梯度（`∂/∂a = b x`、`∂/∂b = a x`，取 `x = 1`）的平方范数。 -/
def l3bParamPrice (a b : ℚ) : ℚ := a ^ 2 + b ^ 2

/-- **L3b 精确代数**：变换 `(a, b) ↦ (c a, b/c)`（`c ≠ 0`）下，输入导数**不变**；
    参数梯度平方范数变为 `c² a² + b²/c²`，与旧值之差精确分解为
    `(c² - 1)(c² a² - b²)/c²`。即价格依赖参数单位。 -/
theorem l3b_reparam_price (a b c : ℚ) (hc : c ≠ 0) :
    l3bInputGrad (c * a) (b / c) = l3bInputGrad a b ∧
      l3bParamPrice (c * a) (b / c) = c ^ 2 * a ^ 2 + b ^ 2 / c ^ 2 ∧
      l3bParamPrice (c * a) (b / c) - l3bParamPrice a b
        = (c ^ 2 - 1) * (c ^ 2 * a ^ 2 - b ^ 2) / c ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [l3bInputGrad]
    field_simp
  · simp only [l3bParamPrice]
    ring
  · simp only [l3bParamPrice]
    field_simp
    ring

/-- `a = b = 1, c = 2` 的精确见证：输入导数保持 `1`，但参数价格从 `2` 变成 `17/4`。 -/
theorem l3b_price_numeric_witness :
    l3bInputGrad (2 * 1) (1 / 2) = l3bInputGrad 1 1 ∧
      l3bParamPrice (2 * 1) (1 / 2) = 17 / 4 ∧
      l3bParamPrice 1 1 = 2 ∧ (17 : ℚ) / 4 ≠ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [l3bInputGrad, l3bParamPrice]

/-- **连同度量一同变换才守恒**：线性重参数化 `D = diag(c, 1/c)` 下梯度按 `D⁻¹` 反变
    （`g' = (b/c, c a)`），把度量按 `M' = D M Dᵀ` 一同变换（`M = 1` 时 `M' = diag(c², 1/c²)`），
    则价格 `g'ᵀ M' g'` 精确等于 `gᵀ M g = a² + b²`。只换参数不换度量则不守恒
    （见 `l3b_reparam_price` 的分解式）。 -/
theorem l3b_metric_price_invariant (a b c : ℚ) (hc : c ≠ 0) :
    (b / c) * c ^ 2 * (b / c) + (c * a) * (1 / c ^ 2) * (c * a) = b * b + a * a := by
  field_simp

/-! ## 6. L8：分块更新的验毒反例 -/

/-- L8 的旧对比 `u + v`。 -/
def l8Old (u v : ℚ) : ℚ := u + v

/-- L8 的新对比 `u - v`。 -/
def l8New (u v : ℚ) : ℚ := u - v

/-- **L8 验毒（两参数）**：独立参数块 `u`、`v` 的单独更新都改变旧对比（被旧约束锁死），
    而联合更新 `(1, -1)` 精确保持旧对比并把新对比移动 `-2`。故“分块投影价格直接相加”是错的。 -/
theorem l8_poison_separate_locked :
    l8Old 1 0 = 1 ∧ l8Old 0 1 = 1 ∧ l8Old 1 (-1) = 0 ∧ l8New 1 (-1) = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [l8Old]
  · norm_num [l8Old]
  · norm_num [l8Old]
  · norm_num [l8New]

/-- **L8 联合最小范数更新**：要在旧对比 `u + v = 0` 下把新对比写成 `1`，唯一更新是
    `(1/2, -1/2)`，平方范数 `1/2`；任何其他可行更新都不存在，故它自动最小。 -/
theorem l8_poison_joint_min_norm :
    l8Old (1 / 2) (-1 / 2) = 0 ∧ l8New (1 / 2) (-1 / 2) = 1 ∧
      (∀ u v : ℚ, l8Old u v = 0 → l8New u v = 1 → u ^ 2 + v ^ 2 ≥ 1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [l8Old]
  · norm_num [l8New]
  · intro u v h1 h2
    have hv : v = -u := by simp only [l8Old] at h1; linarith
    have hu : u = 1 / 2 := by simp only [l8New] at h2; rw [hv] at h2; linarith
    rw [hv, hu]
    norm_num

/-! ## 7. L3a（NEW）：一般最小范数更新——有限维内积空间的正交投影路线（不用伪逆）

第 4 节只给了「双向刻画 + 可逆 `K` 的具体实例」。本节换路线：在有限维实内积空间中用
**正交投影 / 最近点**（`Submodule.starProjection`）直接构造 `v*` 并证明存在唯一性与刻画，
从而不再需要 Moore–Penrose 伪逆接口。

* 可行集 `l3aFeasSet A B r = {v | A v = 0 ∧ B v = r}`；
* 方向空间 `l3aDir A B = ker A ⊓ ker B`（既不改变旧对比也不影响新对比的零代价方向）；
* 核心分解 `l3a_sq_decomp`：对任一可行点 `w`，`v* = w − proj_K w` 与任一可行点 `u` 满足
  `‖u‖² = ‖v*‖² + ‖u − v*‖²`（因为 `u − v* ∈ K` 而 `v* ⊥ K`）；
* 由此：存在唯一最小范数解、`v* ∈ Kᗮ` 的唯一刻画、价格 `= ‖v*‖²` 且被取到；
* 不可行时：`feasSet = ∅`，无最小范数解（价格不是伪逆值）；并给可判定的可行性判据；
* 余力：二维实例验证 `v* = P J_nᵀ (J_n P J_nᵀ)⁻¹ r` 形式。 -/

/-- L3a 的可行集：旧对比 `A v = 0` 且新对比 `B v = r`。 -/
def l3aFeasSet {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] (A : E →ₗ[ℝ] F) (B : E →ₗ[ℝ] G) (r : G) : Set E :=
  {v | A v = 0 ∧ B v = r}

/-- 方向空间 `K = ker A ∩ ker B`：既不改变旧对比、也不影响新对比的零代价方向。 -/
def l3aDir {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] (A : E →ₗ[ℝ] F) (B : E →ₗ[ℝ] G) : Submodule ℝ E :=
  LinearMap.ker A ⊓ LinearMap.ker B

/-- 可行集的字面展开。 -/
theorem l3a_feas_iff {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] [AddCommGroup G] [Module ℝ G] {A : E →ₗ[ℝ] F} {B : E →ₗ[ℝ] G} {r : G}
    {v : E} : v ∈ l3aFeasSet A B r ↔ A v = 0 ∧ B v = r := Iff.rfl

/-- 方向空间的字面展开：`v ∈ K ↔ A v = 0 ∧ B v = 0`。 -/
theorem l3a_mem_dir_iff {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] [AddCommGroup G] [Module ℝ G] {A : E →ₗ[ℝ] F} {B : E →ₗ[ℝ] G} {v : E} :
    v ∈ l3aDir A B ↔ A v = 0 ∧ B v = 0 := by
  simp [l3aDir, LinearMap.mem_ker, Submodule.mem_inf]

/-- 可行性判据：`r` 落在旧核经新对比映射的像中。 -/
theorem l3a_feasible_iff_map {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] [AddCommGroup G] [Module ℝ G] (A : E →ₗ[ℝ] F) (B : E →ₗ[ℝ] G) (r : G) :
    (l3aFeasSet A B r).Nonempty ↔ r ∈ (LinearMap.ker A).map B := by
  constructor
  · rintro ⟨v, hv⟩
    rw [l3a_feas_iff] at hv
    exact Submodule.mem_map.2 ⟨v, LinearMap.mem_ker.2 hv.1, hv.2⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, l3a_feas_iff.2 ⟨LinearMap.mem_ker.1 hv, rfl⟩⟩

section L3aProj

variable {E F G : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
variable {A : E →ₗ[ℝ] F} {B : E →ₗ[ℝ] G} {r : G}

omit [FiniteDimensional ℝ E] in
/-- **可行集是仿射子空间**：给定任一可行点 `w`，`feasSet A B r = w + K`，
    即 `{v | v − w ∈ K}`（`K = ker A ⊓ ker B` 是方向空间）。 -/
theorem l3a_feasSet_affine {w : E} (hw : w ∈ l3aFeasSet A B r) :
    l3aFeasSet A B r = (fun k : E => w + k) '' (l3aDir A B : Set E) := by
  have hw' := l3a_feas_iff.1 hw
  ext v
  constructor
  · intro hv
    have hv' := l3a_feas_iff.1 hv
    have hmem : v - w ∈ l3aDir A B := by
      rw [l3a_mem_dir_iff]
      exact ⟨by rw [map_sub, hv'.1, hw'.1, sub_zero],
        by rw [map_sub, hv'.2, hw'.2, sub_self]⟩
    exact ⟨v - w, hmem, by abel_nf⟩
  · rintro ⟨k, hk, rfl⟩
    have hk' : A k = 0 ∧ B k = 0 := l3a_mem_dir_iff.1 hk
    rw [l3a_feas_iff]
    exact ⟨by rw [map_add, hw'.1, hk'.1, add_zero],
      by rw [map_add, hw'.2, hk'.2, add_zero]⟩

/-- **核心二次分解**：设 `w` 可行、`v* = w − proj_K w`。则任一可行点 `u` 满足
    `‖u‖² = ‖v*‖² + ‖u − v*‖²`。理由：`u − v* ∈ K`，而 `v* ⊥ K`。 -/
theorem l3a_sq_decomp {w : E} (hw : w ∈ l3aFeasSet A B r) {u : E}
    (hu : u ∈ l3aFeasSet A B r) :
    ‖u‖ ^ 2 = ‖w - (l3aDir A B).starProjection w‖ ^ 2 +
      ‖u - (w - (l3aDir A B).starProjection w)‖ ^ 2 := by
  have hw' := l3a_feas_iff.1 hw
  have hu' := l3a_feas_iff.1 hu
  have huw : u - w ∈ l3aDir A B := by
    rw [l3a_mem_dir_iff]
    exact ⟨by rw [map_sub, hu'.1, hw'.1, sub_zero],
      by rw [map_sub, hu'.2, hw'.2, sub_self]⟩
  have hproj : (l3aDir A B).starProjection w ∈ l3aDir A B :=
    Submodule.starProjection_apply_mem (l3aDir A B) w
  have hdiff : u - (w - (l3aDir A B).starProjection w) ∈ l3aDir A B := by
    have h1 : u - (w - (l3aDir A B).starProjection w)
        = (u - w) + (l3aDir A B).starProjection w := by abel_nf
    rw [h1]
    exact Submodule.add_mem (l3aDir A B) huw hproj
  have hinner : inner ℝ (w - (l3aDir A B).starProjection w)
      (u - (w - (l3aDir A B).starProjection w)) = 0 :=
    Submodule.starProjection_inner_eq_zero (K := l3aDir A B) w _ hdiff
  have hdecomp : u = (w - (l3aDir A B).starProjection w) +
      (u - (w - (l3aDir A B).starProjection w)) := by abel_nf
  conv_lhs => rw [hdecomp]
  rw [norm_add_sq_real, hinner]
  ring

/-- **投影公式**：任一可行点 `w` 给出最小范数解 `v* = w − proj_K w`；它可行、落在 `Kᗮ`、
    且对所有可行 `u` 有 `‖v*‖ ≤ ‖u‖`。这就是 `P J_nᵀ K† r` 的免伪逆替代形式。 -/
theorem l3a_min_norm_formula {w : E} (hw : w ∈ l3aFeasSet A B r) :
    (w - (l3aDir A B).starProjection w) ∈ l3aFeasSet A B r ∧
      (w - (l3aDir A B).starProjection w) ∈ (l3aDir A B)ᗮ ∧
      ∀ u : E, u ∈ l3aFeasSet A B r →
        ‖w - (l3aDir A B).starProjection w‖ ≤ ‖u‖ := by
  have hw' := l3a_feas_iff.1 hw
  have hdirA : A ((l3aDir A B).starProjection w) = 0 :=
    (l3a_mem_dir_iff.1 (Submodule.starProjection_apply_mem (l3aDir A B) w)).1
  have hdirB : B ((l3aDir A B).starProjection w) = 0 :=
    (l3a_mem_dir_iff.1 (Submodule.starProjection_apply_mem (l3aDir A B) w)).2
  refine ⟨?_, Submodule.sub_starProjection_mem_orthogonal w, ?_⟩
  · rw [l3a_feas_iff]
    exact ⟨by rw [map_sub, hw'.1, hdirA, sub_zero],
      by rw [map_sub, hw'.2, hdirB, sub_zero]⟩
  · intro u hu
    have hsq := l3a_sq_decomp hw hu
    have hle : ‖w - (l3aDir A B).starProjection w‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [hsq]
      nlinarith [sq_nonneg ‖u - (w - (l3aDir A B).starProjection w)‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle

/-- **L3a（NEW）存在唯一性**：可行集非空时，存在唯一的最小欧氏范数可行更新。 -/
theorem l3a_min_norm_exists_unique (A : E →ₗ[ℝ] F) (B : E →ₗ[ℝ] G) (r : G)
    (hne : (l3aFeasSet A B r).Nonempty) :
    ∃! v : E, v ∈ l3aFeasSet A B r ∧
      ∀ u : E, u ∈ l3aFeasSet A B r → ‖v‖ ≤ ‖u‖ := by
  obtain ⟨w, hw⟩ := hne
  obtain ⟨hfeas, -, hmin⟩ := l3a_min_norm_formula (A := A) (B := B) (r := r) hw
  refine ⟨w - (l3aDir A B).starProjection w, ⟨hfeas, hmin⟩, ?_⟩
  intro y hy
  obtain ⟨hyfeas, hymin⟩ := hy
  have h1 : ‖y‖ ≤ ‖w - (l3aDir A B).starProjection w‖ := hymin _ hfeas
  have h2 : ‖w - (l3aDir A B).starProjection w‖ ≤ ‖y‖ := hmin y hyfeas
  have heq : ‖y‖ = ‖w - (l3aDir A B).starProjection w‖ := le_antisymm h1 h2
  have hsq := l3a_sq_decomp (A := A) (B := B) (r := r) hw hyfeas
  have hsq2 : ‖y‖ ^ 2 = ‖w - (l3aDir A B).starProjection w‖ ^ 2 := by rw [heq]
  have hzero : ‖y - (w - (l3aDir A B).starProjection w)‖ ^ 2 = 0 := by nlinarith [hsq, hsq2]
  have hnorm : ‖y - (w - (l3aDir A B).starProjection w)‖ = 0 :=
    pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hzero
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- **L3a（NEW）刻画**：最小范数解是**唯一**一个既可行又落在方向空间正交补 `Kᗮ` 中的点；
    这给出 `v* ∈ Kᗮ` 的完整刻画（`K = ker A ⊓ ker B`）。 -/
theorem l3a_min_norm_char (A : E →ₗ[ℝ] F) (B : E →ₗ[ℝ] G) (r : G)
    (hne : (l3aFeasSet A B r).Nonempty) :
    ∃ v : E, v ∈ l3aFeasSet A B r ∧ v ∈ (l3aDir A B)ᗮ ∧
      (∀ u : E, u ∈ l3aFeasSet A B r → ‖v‖ ≤ ‖u‖) ∧
      ∀ x : E, x ∈ l3aFeasSet A B r → x ∈ (l3aDir A B)ᗮ → x = v := by
  obtain ⟨w, hw⟩ := hne
  obtain ⟨hfeas, hperp, hmin⟩ := l3a_min_norm_formula (A := A) (B := B) (r := r) hw
  refine ⟨w - (l3aDir A B).starProjection w, hfeas, hperp, hmin, ?_⟩
  intro x hxfeas hxperp
  have hxw : x - w ∈ l3aDir A B := by
    rw [l3a_mem_dir_iff]
    have hw' := l3a_feas_iff.1 hw
    have hx' := l3a_feas_iff.1 hxfeas
    exact ⟨by rw [map_sub, hx'.1, hw'.1, sub_zero],
      by rw [map_sub, hx'.2, hw'.2, sub_self]⟩
  have hproj : (l3aDir A B).starProjection w ∈ l3aDir A B :=
    Submodule.starProjection_apply_mem (l3aDir A B) w
  have hdiff : x - (w - (l3aDir A B).starProjection w) ∈ l3aDir A B := by
    have h1 : x - (w - (l3aDir A B).starProjection w)
        = (x - w) + (l3aDir A B).starProjection w := by abel_nf
    rw [h1]
    exact Submodule.add_mem (l3aDir A B) hxw hproj
  have hperp : x - (w - (l3aDir A B).starProjection w) ∈ (l3aDir A B)ᗮ :=
    Submodule.sub_mem _ hxperp hperp
  have hzero : inner ℝ (x - (w - (l3aDir A B).starProjection w))
      (x - (w - (l3aDir A B).starProjection w)) = 0 :=
    (Submodule.mem_orthogonal' (l3aDir A B) _).1 hperp _ hdiff
  have hnorm : ‖x - (w - (l3aDir A B).starProjection w)‖ = 0 := by
    have h2 : ‖x - (w - (l3aDir A B).starProjection w)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      exact hzero
    exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp h2
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- **L3a（NEW）价格 = 最小平方范数**：最小平方价格恰为 `‖v*‖²`（`v*` 为最小范数解），
    在可行集上被唯一取到；不是用“存在解”定义出来的同义反复。 -/
theorem l3a_price_eq (A : E →ₗ[ℝ] F) (B : E →ₗ[ℝ] G) (r : G)
    (hne : (l3aFeasSet A B r).Nonempty) :
    ∃ v : E, v ∈ l3aFeasSet A B r ∧ v ∈ (l3aDir A B)ᗮ ∧
      (∀ u : E, u ∈ l3aFeasSet A B r → ‖v‖ ^ 2 ≤ ‖u‖ ^ 2) ∧
      ∀ u : E, u ∈ l3aFeasSet A B r → ‖u‖ ^ 2 = ‖v‖ ^ 2 → u = v := by
  obtain ⟨w, hw⟩ := hne
  obtain ⟨hfeas, hperp, hmin⟩ := l3a_min_norm_formula (A := A) (B := B) (r := r) hw
  refine ⟨w - (l3aDir A B).starProjection w, hfeas, hperp, ?_, ?_⟩
  · intro u hu
    have h1 : ‖w - (l3aDir A B).starProjection w‖ ≤ ‖u‖ := hmin u hu
    nlinarith [norm_nonneg u, norm_nonneg (w - (l3aDir A B).starProjection w)]
  · intro u hu hpow
    have h1 : ‖w - (l3aDir A B).starProjection w‖ ≤ ‖u‖ := hmin u hu
    have h2 : ‖u‖ = ‖w - (l3aDir A B).starProjection w‖ := by
      have h3 : ‖u‖ ^ 2 = ‖w - (l3aDir A B).starProjection w‖ ^ 2 := hpow
      refine le_antisymm ?_ ?_
      · exact (sq_le_sq₀ (norm_nonneg u) (norm_nonneg _)).mp (le_of_eq h3)
      · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg u)).mp (le_of_eq h3.symm)
    have hsq := l3a_sq_decomp (A := A) (B := B) (r := r) hw hu
    have hsq2 : ‖u‖ ^ 2 = ‖w - (l3aDir A B).starProjection w‖ ^ 2 := by rw [h2]
    have hzero : ‖u - (w - (l3aDir A B).starProjection w)‖ ^ 2 = 0 := by
      nlinarith [hsq, hsq2]
    have hnorm : ‖u - (w - (l3aDir A B).starProjection w)‖ = 0 :=
      pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hzero
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

omit [FiniteDimensional ℝ E] in
/-- **L3a（NEW）不可行 = 无价格**：若可行集为空，则不存在最小范数解，任何有限数都不可能作为
    被取到的最小平方价格；此时不能只报伪逆值（具体反例见第 3 节的 `l3_infeasible_price_false`）。 -/
theorem l3a_price_infeasible (A : E →ₗ[ℝ] F) (B : E →ₗ[ℝ] G) (r : G)
    (h : l3aFeasSet A B r = ∅) :
    (∀ v : E, v ∉ l3aFeasSet A B r) ∧
      ¬ ∃ p : ℝ, ∃ v : E, v ∈ l3aFeasSet A B r ∧ p = ‖v‖ ^ 2 := by
  refine ⟨fun v hv => ?_, ?_⟩
  · simp [h] at hv
  · rintro ⟨p, v, hv, -⟩
    exact absurd hv (by simp [h])

end L3aProj

/-! ### 7.1 余力：二维实例验证 `v* = P J_nᵀ (J_n P J_nᵀ)⁻¹ r` -/

/-- 二维旧对比 `u + v`（`J_o`）。 -/
def l3aOld2 (x : ℚ × ℚ) : ℚ := x.1 + x.2

/-- 二维新对比 `u − v`（`J_n`）。 -/
def l3aNew2 (x : ℚ × ℚ) : ℚ := x.1 - x.2

/-- 到 `ker J_o = {(c, −c)}` 的正交投影 `P`（点积取坐标乘积之和）。 -/
def l3aProj2 (x : ℚ × ℚ) : ℚ × ℚ := ((x.1 - x.2) / 2, (x.2 - x.1) / 2)

/-- `P` 的值域落在 `ker J_o` 内。 -/
theorem l3a_proj2_mem (x : ℚ × ℚ) : l3aOld2 (l3aProj2 x) = 0 := by
  simp [l3aOld2, l3aProj2]
  ring

/-- `P` 是到 `ker J_o` 的**正交**投影：`x − P x` 与 `ker J_o` 正交。 -/
theorem l3a_proj2_orth (x k : ℚ × ℚ) (hk : l3aOld2 k = 0) :
    (x.1 - (l3aProj2 x).1) * k.1 + (x.2 - (l3aProj2 x).2) * k.2 = 0 := by
  simp only [l3aOld2, l3aProj2] at hk ⊢
  ring_nf at hk ⊢
  rw [show k.2 = -k.1 by linarith]
  ring

/-- **二维公式验证**：`J_n P J_nᵀ = 2`（标量），故 `v* = P J_nᵀ (J_n P J_nᵀ)⁻¹ r = (r/2, −r/2)`；
    它满足旧对比 `0`、新对比 `r`，平方价格 `r²/2 = rᵀ (J_n P J_nᵀ)⁻¹ r`。 -/
theorem l3a_k_formula_2d (r : ℚ) :
    l3aNew2 (l3aProj2 (r, -r)) = 2 * r ∧
      l3aProj2 (r / 2, -(r / 2)) = (r / 2, -(r / 2)) ∧
      l3aOld2 ((r / 2, -(r / 2)) : ℚ × ℚ) = 0 ∧
      l3aNew2 ((r / 2, -(r / 2)) : ℚ × ℚ) = r ∧
      ((r / 2) ^ 2 + (-(r / 2)) ^ 2 = r ^ 2 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [l3aNew2, l3aProj2]
    ring
  · simp [l3aProj2]
    ring
  · simp [l3aOld2]
  · simp [l3aNew2]
  · ring

end MathlibEnv.V6

