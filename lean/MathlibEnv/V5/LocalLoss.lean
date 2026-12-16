/-
# MathlibEnv.V5.LocalLoss

题书 14 号 §A2：拉丁表上的局部读头、Softmax 与交叉熵下界。

## 模型

固定 `N : ℕ`、拉丁表 `L : Latin N`。输入 `S = (X,Y)` 均匀取遍 `Fin N × Fin N`，
目标 `Z = f(X,Y) = L.row X Y`（拉丁表，故 `Z` 由 `(X,Y)` 决定，`H(Z|X,Y) = 0`）。

* `lossSoftmax a x y z = exp (a z x y) / ∑ w, exp (a w x y)`：对全体标签做一次联合 Softmax；
* `lossPoint a t x y = -log₂ (lossSoftmax a x y t)`：目标标签 `t` 的负对数似然（bit）；
* `lossGen L a = (N²)⁻¹ ∑_{x,y} lossPoint a (L.row x y) x y`：**整符号窗口**读头的期望损失；
* `lossScore b u v z x y = b z + u z x + v z y`：题书的可加读头 `a_z(x,y)=b_z+u_z(x)+v_z(y)`；
* `lossHead L b u v = lossGen L (lossScore b u v)`；
* `lossQ a = (N³)⁻¹ ∑_{x,y,z} lossPoint a z x y`：把 `P` 换成三项独立均匀 `Q` 后的同一损失。

## 主要结果

* `latin_loss_one_lower`：对**任意**有限实参数 `b,u,v`，`log₂ N ≤ lossHead L b u v`；
* `latin_loss_one_upper`：取全零分数（Softmax 均匀）时 `lossHead L 0 0 0 = log₂ N`；
* `latin_loss_one`：上述两条的合取，即「下确界 `= log₂ N`」（用「下界 + 达到」代替 `sInf`）；
* `latin_loss_two_windows`：任意可加读头参数下，`P`-损失 `= Q`-损失；
* `latin_loss_two_zero`：放宽到整符号窗口 `u_z(x,y)` 后下确界为 `0`：
  `∀ ε > 0, ∃ a, lossGen L a < ε`（配 `lossGen_nonneg` 得 `inf = 0`，见 `latin_loss_two_inf_zero`）；
* `latin_condEntropy_zero`：`H(Z|X,Y) = 0`（`Z = f(X,Y)` 的确定性），
  与 `L₁* = log₂ N` 并列即题书 A2 的「两个事实同时成立」。

## 证明骨架

* 下界的关键是逐点凸性下界 `loss_log_sum_exp_ge`：`log N + N⁻¹ ∑_z s_z ≤ log (∑_z e^{s_z})`，
  只用 `1 + x ≤ exp x`（不用 AM–GM、不用 `sInf`），再除以 `log 2`；
* 对 `(x,y)` 平均后，`log N` 项留成 `N² log N`，分数项由**拉丁双射**抵消：
  `sum_headScore_diag`：`∑_{x,y} a_{f(x,y)}(x,y) = N⁻¹ ∑_{x,y,z} a_z(x,y)`
  （`b,u` 用行双射，`v` 用列双射）；这正是「`H(Z|X,Y)=0` 却不降低交叉熵」的算术来源。

## 诚实边界（不要读成更强的东西）

* 第一节的损失是**标签后验**的负对数似然，不是 `H(Z|X,Y)` 本身：`H(Z|X,Y) = 0`
  （第 8 节 `latin_condEntropy_zero`）与 `L₁* = log₂ N` 并不矛盾，因为 `N > 1` 时任何有限实
  分数的 Softmax 都恒 `> 0`，取不到确定性后验。两件事分别形式化、互不冒充。
* `latin_loss_two_zero` 里的参数是**整符号窗口** `u_z(x,y)`（每个 `(x,y)` 一个独立实分数），
  **不是**一位比特窗口；后者的量化是另一个问题，本文件不涉及，也不把前者悄悄换成后者。
* `latin_loss_one*` 与 `latin_loss_two_windows` 要求 `1 ≤ N`；`latin_loss_two_zero` 要求 `2 ≤ N`
  （`N = 1` 时损失恒 `0 = log₂ 1`，是退化情形，不单列）。
-/
import MathlibEnv.V5.Core

open Finset
open scoped BigOperators

namespace MathlibEnv.V5

variable {N : ℕ}

/-! ## 1. 读头、Softmax 与损失 -/

/-- 可加读头的分数：`a_z(x,y) = b_z + u_z(x) + v_z(y)`（题书 A2 的局部读头）。 -/
def lossScore (b : Fin N → ℝ) (u v : Fin N → Fin N → ℝ) (z x y : Fin N) : ℝ :=
  b z + u z x + v z y

/-- 全体标签的配分函数 `∑_z exp (a_z(x,y))`。 -/
noncomputable def lossPart (a : Fin N → Fin N → Fin N → ℝ) (x y : Fin N) : ℝ :=
  ∑ z, Real.exp (a z x y)

/-- 标签 `z` 的联合 Softmax 概率。 -/
noncomputable def lossSoftmax (a : Fin N → Fin N → Fin N → ℝ) (x y z : Fin N) : ℝ :=
  Real.exp (a z x y) / lossPart a x y

/-- 目标标签 `t` 的负对数似然（bit）：`-log₂ softmax(a)_{t}`。 -/
noncomputable def lossPoint (a : Fin N → Fin N → Fin N → ℝ) (t x y : Fin N) : ℝ :=
  -Real.logb 2 (lossSoftmax a x y t)

/-- `P`（输入均匀、`Z = f(X,Y)`）下整符号窗口读头 `a` 的期望损失。 -/
noncomputable def lossGen (L : Latin N) (a : Fin N → Fin N → Fin N → ℝ) : ℝ :=
  ((N : ℝ) ^ 2)⁻¹ * ∑ x, ∑ y, lossPoint a (L.row x y) x y

/-- 可加读头的期望损失。 -/
noncomputable def lossHead (L : Latin N) (b : Fin N → ℝ) (u v : Fin N → Fin N → ℝ) : ℝ :=
  lossGen L (lossScore b u v)

/-- `Q`（三项独立均匀）下的期望损失（不依赖 `L`）。 -/
noncomputable def lossQ (a : Fin N → Fin N → Fin N → ℝ) : ℝ :=
  ((N : ℝ) ^ 3)⁻¹ * ∑ x, ∑ y, ∑ z, lossPoint a z x y

/-! ## 2. 损失的基本恒等式 -/

/-- 配分函数为正（`N ≥ 1`）。 -/
theorem lossPart_pos (hN : 1 ≤ N) (a : Fin N → Fin N → Fin N → ℝ) (x y : Fin N) :
    0 < lossPart a x y := by
  exact Finset.sum_pos (fun z _ => Real.exp_pos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

/-- 负对数似然的对数形式：`-log₂ softmax = (log 配分函数 − 分数) / log 2`。 -/
theorem lossPoint_eq (hN : 1 ≤ N) (a : Fin N → Fin N → Fin N → ℝ) (t x y : Fin N) :
    lossPoint a t x y = (Real.log (lossPart a x y) - a t x y) / Real.log 2 := by
  have hS := lossPart_pos hN a x y
  unfold lossPoint lossSoftmax
  rw [Real.logb, Real.log_div (Real.exp_ne_zero _) hS.ne', Real.log_exp]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp
  ring

/-- 期望损失的对数形式（把 `(log 2)⁻¹` 提到求和外）。 -/
theorem lossGen_eq (hN : 1 ≤ N) (L : Latin N) (a : Fin N → Fin N → Fin N → ℝ) :
    lossGen L a = ((N : ℝ) ^ 2)⁻¹ * (Real.log 2)⁻¹ *
      ∑ x, ∑ y, (Real.log (lossPart a x y) - a (L.row x y) x y) := by
  have hsum : (∑ x, ∑ y, lossPoint a (L.row x y) x y) =
      (Real.log 2)⁻¹ * ∑ x, ∑ y, (Real.log (lossPart a x y) - a (L.row x y) x y) := by
    simp_rw [lossPoint_eq hN, div_eq_mul_inv, ← Finset.sum_mul]
    rw [mul_comm]
  unfold lossGen
  rw [hsum]
  ring

/-- `Q`-损失的对数形式。 -/
theorem lossQ_eq (hN : 1 ≤ N) (a : Fin N → Fin N → Fin N → ℝ) :
    lossQ a = ((N : ℝ) ^ 3)⁻¹ * (Real.log 2)⁻¹ *
      ∑ x, ∑ y, ∑ z, (Real.log (lossPart a x y) - a z x y) := by
  have hsum : (∑ x, ∑ y, ∑ z, lossPoint a z x y) =
      (Real.log 2)⁻¹ * ∑ x, ∑ y, ∑ z, (Real.log (lossPart a x y) - a z x y) := by
    simp_rw [lossPoint_eq hN, div_eq_mul_inv, ← Finset.sum_mul]
    rw [mul_comm]
  unfold lossQ
  rw [hsum]
  ring

/-! ## 3. 逐点下界：`log (∑ exp s_z) ≥ log N + 平均分` -/

/-- 逐点对数和下界（只用 `1 + x ≤ exp x`，不用 AM–GM / 凹性）：
`log N + N⁻¹ ∑_z s_z ≤ log (∑_z exp (s_z))`。 -/
theorem loss_log_sum_exp_ge (hN : 1 ≤ N) (s : Fin N → ℝ) :
    Real.log N + (N : ℝ)⁻¹ * ∑ z, s z ≤ Real.log (∑ z, Real.exp (s z)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set m : ℝ := (N : ℝ)⁻¹ * ∑ z, s z with hm
  -- 平移后的分数之和为零
  have hshift : ∑ z, (s z - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hm]
    field_simp
    ring
  -- 关键估计：`N = ∑ (1 + (s_z − m)) ≤ ∑ exp (s_z − m)`
  have hsum_one : ∑ z, ((1 : ℝ) + (s z - m)) = (N : ℝ) := by
    rw [Finset.sum_add_distrib, hshift]
    simp
  have hchain : (N : ℝ) ≤ ∑ z, Real.exp (s z - m) := by
    have hstep : ∑ z, ((1 : ℝ) + (s z - m)) ≤ ∑ z, Real.exp (s z - m) :=
      Finset.sum_le_sum fun z _ => by
        have h := Real.add_one_le_exp (s z - m)
        linarith
    rwa [hsum_one] at hstep
  -- 提出 `exp (−m)`
  have hSpos : 0 < ∑ z, Real.exp (s z) :=
    Finset.sum_pos (fun z _ => Real.exp_pos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hfac : ∑ z, Real.exp (s z - m) = Real.exp (-m) * ∑ z, Real.exp (s z) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by
      rw [Real.exp_sub, Real.exp_neg]
      ring
  have hlog : Real.log (N : ℝ) ≤ Real.log (Real.exp (-m) * ∑ z, Real.exp (s z)) := by
    rw [← hfac]
    exact Real.log_le_log hNpos hchain
  rw [Real.log_mul (Real.exp_ne_zero _) hSpos.ne', Real.log_exp] at hlog
  rw [hm] at hlog ⊢
  linarith

/-! ## 4. 拉丁双射的求和抵消 -/

/-- 行双射：固定行 `x`，`y ↦ f(x,y)` 是置换。 -/
theorem loss_sum_row_perm (L : Latin N) (x : Fin N) (g : Fin N → ℝ) :
    ∑ y, g (L.row x y) = ∑ z, g z :=
  Equiv.sum_comp (L.row x) g

/-- 列双射：固定列 `y`，`x ↦ f(x,y)` 是双射。 -/
theorem loss_sum_col_perm (L : Latin N) (y : Fin N) (g : Fin N → ℝ) :
    ∑ x, g (L.row x y) = ∑ z, g z := by
  have h := Equiv.sum_comp (Equiv.ofBijective (fun x : Fin N => L.row x y) (L.col y)) g
  simpa using h

/-- **拉丁双射的抵消**：对可加读头，
`∑_{x,y} a_{f(x,y)}(x,y) = N⁻¹ ∑_{x,y,z} a_z(x,y)`。
（`b` 与 `u` 用行双射，`v` 用列双射；这正是 `H(Z|X,Y)=0` 与 `L₁*=log₂N` 的算术来源。） -/
theorem sum_headScore_diag (L : Latin N) (hN : 1 ≤ N)
    (b : Fin N → ℝ) (u v : Fin N → Fin N → ℝ) :
    ∑ x, ∑ y, lossScore b u v (L.row x y) x y
      = (N : ℝ)⁻¹ * ∑ x, ∑ y, ∑ z, lossScore b u v z x y := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  -- 左边按三项拆开
  have hL : ∑ x, ∑ y, lossScore b u v (L.row x y) x y
      = (∑ x, ∑ y, b (L.row x y)) + (∑ x, ∑ y, u (L.row x y) x)
        + (∑ x, ∑ y, v (L.row x y) y) := by
    simp only [lossScore, Finset.sum_add_distrib]
  have hB : (∑ x, ∑ y, b (L.row x y)) = (N : ℝ) * ∑ z, b z := by
    have h1 : ∀ x : Fin N, ∑ y, b (L.row x y) = ∑ z, b z := fun x => loss_sum_row_perm L x b
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hU : (∑ x, ∑ y, u (L.row x y) x) = ∑ x, ∑ z, u z x :=
    Finset.sum_congr rfl fun x _ => loss_sum_row_perm L x (fun z => u z x)
  have hV : (∑ x, ∑ y, v (L.row x y) y) = ∑ y, ∑ z, v z y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => loss_sum_col_perm L y (fun z => v z y)
  -- 右边按三项拆开并算系数
  have hR : ∑ x, ∑ y, ∑ z, lossScore b u v z x y
      = (∑ x : Fin N, ∑ y : Fin N, ∑ z, b z) + (∑ x : Fin N, ∑ y : Fin N, ∑ z, u z x) + (∑ x : Fin N, ∑ y : Fin N, ∑ z, v z y) := by
    simp only [lossScore, Finset.sum_add_distrib]
  have hZb : (∑ x : Fin N, ∑ y : Fin N, ∑ z, b z) = (N : ℝ) ^ 2 * ∑ z, b z := by
    have hy : ∀ x : Fin N, ∑ y : Fin N, ∑ z, b z = (N : ℝ) * ∑ z, b z := by
      intro x
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (∑ x : Fin N, ∑ y : Fin N, ∑ z, b z)
        = ∑ x : Fin N, ((N : ℝ) * ∑ z, b z) := Finset.sum_congr rfl fun x _ => hy x
      _ = (N : ℝ) * ((N : ℝ) * ∑ z, b z) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (N : ℝ) ^ 2 * ∑ z, b z := by ring
  have hZu : (∑ x : Fin N, ∑ y : Fin N, ∑ z, u z x) = (N : ℝ) * ∑ x, ∑ z, u z x := by
    have hy : ∀ x : Fin N, ∑ y : Fin N, ∑ z, u z x = (N : ℝ) * ∑ z, u z x := by
      intro x
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (∑ x : Fin N, ∑ y : Fin N, ∑ z, u z x)
        = ∑ x : Fin N, ((N : ℝ) * ∑ z, u z x) := Finset.sum_congr rfl fun x _ => hy x
      _ = (N : ℝ) * ∑ x, ∑ z, u z x := by rw [Finset.mul_sum]
  have hZv : (∑ x : Fin N, ∑ y : Fin N, ∑ z, v z y) = (N : ℝ) * ∑ y, ∑ z, v z y := by
    have hx : ∀ y : Fin N, ∑ x : Fin N, ∑ z, v z y = (N : ℝ) * ∑ z, v z y := by
      intro y
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (∑ x : Fin N, ∑ y : Fin N, ∑ z, v z y)
        = ∑ y : Fin N, ∑ x : Fin N, ∑ z, v z y := Finset.sum_comm
      _ = ∑ y : Fin N, ((N : ℝ) * ∑ z, v z y) := Finset.sum_congr rfl fun y _ => hx y
      _ = (N : ℝ) * ∑ y, ∑ z, v z y := by rw [Finset.mul_sum]
  rw [hL, hB, hU, hV, hR, hZb, hZu, hZv]
  field_simp

/-! ## 5. 第一条主定理：`L₁* = log₂ N`（下界 + 达到） -/

/-- **A2 下界**：对任意有限实参数 `b,u,v`，可加读头的期望负对数似然（bit）
不低于 `log₂ N`。 -/
theorem latin_loss_one_lower (L : Latin N) (hN : 1 ≤ N)
    (b : Fin N → ℝ) (u v : Fin N → Fin N → ℝ) :
    Real.logb 2 N ≤ lossHead L b u v := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  -- 逐点：对数配分函数 ≥ log N + 平均分
  have hpt : ∀ x y : Fin N,
      Real.log N + (N : ℝ)⁻¹ * ∑ z, lossScore b u v z x y - lossScore b u v (L.row x y) x y
        ≤ Real.log (lossPart (lossScore b u v) x y) - lossScore b u v (L.row x y) x y := by
    intro x y
    have h := loss_log_sum_exp_ge hN (fun z => lossScore b u v z x y)
    simp only [lossPart]
    linarith
  have hsum : (∑ x, ∑ y, (Real.log N + (N : ℝ)⁻¹ * ∑ z, lossScore b u v z x y
        - lossScore b u v (L.row x y) x y))
      ≤ ∑ x, ∑ y, (Real.log (lossPart (lossScore b u v) x y)
        - lossScore b u v (L.row x y) x y) :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
  -- 左侧之和恰为 `N² log N`（拉丁双射抵消）
  have hval : (∑ x, ∑ y, (Real.log N + (N : ℝ)⁻¹ * ∑ z, lossScore b u v z x y
        - lossScore b u v (L.row x y) x y)) = (N : ℝ) ^ 2 * Real.log N := by
    have hsplit : (∑ x, ∑ y, (Real.log N + (N : ℝ)⁻¹ * ∑ z, lossScore b u v z x y
          - lossScore b u v (L.row x y) x y))
        = (∑ x : Fin N, ∑ y : Fin N, Real.log N)
          + (∑ x : Fin N, ∑ y : Fin N, (N : ℝ)⁻¹ * ∑ z, lossScore b u v z x y)
          - ∑ x, ∑ y, lossScore b u v (L.row x y) x y := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ x : Fin N, ∑ y : Fin N, Real.log N) = (N : ℝ) ^ 2 * Real.log N := by
      have hy : ∀ x : Fin N, ∑ y : Fin N, Real.log N = (N : ℝ) * Real.log N := by
        intro x
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (∑ x : Fin N, ∑ y : Fin N, Real.log N)
          = ∑ x : Fin N, ((N : ℝ) * Real.log N) := Finset.sum_congr rfl fun x _ => hy x
        _ = (N : ℝ) * ((N : ℝ) * Real.log N) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (N : ℝ) ^ 2 * Real.log N := by ring
    have h2 : (∑ x, ∑ y, (N : ℝ)⁻¹ * ∑ z, lossScore b u v z x y)
        = (N : ℝ)⁻¹ * ∑ x, ∑ y, ∑ z, lossScore b u v z x y := by
      have hstep : ∀ x : Fin N, ∑ y, ((N : ℝ)⁻¹ * ∑ z, lossScore b u v z x y)
          = (N : ℝ)⁻¹ * ∑ y, ∑ z, lossScore b u v z x y := by
        intro x
        rw [Finset.mul_sum]
      calc (∑ x, ∑ y, (N : ℝ)⁻¹ * ∑ z, lossScore b u v z x y)
          = ∑ x, ((N : ℝ)⁻¹ * ∑ y, ∑ z, lossScore b u v z x y) :=
            Finset.sum_congr rfl fun x _ => hstep x
        _ = (N : ℝ)⁻¹ * ∑ x, ∑ y, ∑ z, lossScore b u v z x y := by rw [Finset.mul_sum]
    rw [hsplit, h1, h2, ← sum_headScore_diag L hN b u v]
    ring
  have hmain : (N : ℝ) ^ 2 * Real.log N
      ≤ ∑ x, ∑ y, (Real.log (lossPart (lossScore b u v) x y)
        - lossScore b u v (L.row x y) x y) := by
    rw [← hval]
    exact hsum
  -- 收尾：两边同乘正的 `(N²)⁻¹ (log 2)⁻¹`
  rw [lossHead, lossGen_eq hN, Real.logb, div_eq_mul_inv]
  have hNsq : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hstep : (Real.log 2)⁻¹ * Real.log N
      ≤ (Real.log 2)⁻¹ * (((N : ℝ) ^ 2)⁻¹
        * ∑ x, ∑ y, (Real.log (lossPart (lossScore b u v) x y)
          - lossScore b u v (L.row x y) x y)) := by
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (inv_pos.mpr hlog2))
    calc Real.log N = ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) ^ 2 * Real.log N) := by
          field_simp
      _ ≤ ((N : ℝ) ^ 2)⁻¹
            * ∑ x, ∑ y, (Real.log (lossPart (lossScore b u v) x y)
              - lossScore b u v (L.row x y) x y) :=
          mul_le_mul_of_nonneg_left hmain (le_of_lt (inv_pos.mpr hNsq))
  calc Real.log N * (Real.log 2)⁻¹
      = (Real.log 2)⁻¹ * Real.log N := by ring
    _ ≤ (Real.log 2)⁻¹ * (((N : ℝ) ^ 2)⁻¹
        * ∑ x, ∑ y, (Real.log (lossPart (lossScore b u v) x y)
          - lossScore b u v (L.row x y) x y)) := hstep
    _ = ((N : ℝ) ^ 2)⁻¹ * (Real.log 2)⁻¹
        * ∑ x, ∑ y, (Real.log (lossPart (lossScore b u v) x y)
          - lossScore b u v (L.row x y) x y) := by ring

/-- **A2 达到**：所有分数取零（Softmax 均匀）时，损失恰为 `log₂ N`。 -/
theorem lossHead_zero (L : Latin N) (hN : 1 ≤ N) :
    lossHead L (fun _ : Fin N => 0) (fun _ _ => 0) (fun _ _ => 0) = Real.logb 2 N := by
  have hpf : ∀ x y : Fin N,
      lossPart (lossScore (fun _ : Fin N => 0) (fun _ _ => 0) (fun _ _ => 0)) x y = (N : ℝ) := by
    intro x y
    simp [lossPart, lossScore, Finset.sum_const, nsmul_eq_mul]
  have hpt : ∀ x y : Fin N,
      lossPoint (lossScore (fun _ : Fin N => 0) (fun _ _ => 0) (fun _ _ => 0))
        (L.row x y) x y = Real.logb 2 (N : ℝ) := by
    intro x y
    rw [lossPoint_eq hN, hpf]
    have h2 : lossScore (fun _ : Fin N => 0) (fun _ _ => 0) (fun _ _ => 0)
        (L.row x y) x y = 0 := by simp [lossScore]
    rw [h2]
    simp [Real.logb]
  rw [lossHead, lossGen]
  simp_rw [hpt]
  have hsum : (∑ x : Fin N, ∑ y : Fin N, Real.logb 2 (N : ℝ))
      = (N : ℝ) ^ 2 * Real.logb 2 (N : ℝ) := by
    have hy : ∀ x : Fin N, ∑ y : Fin N, Real.logb 2 (N : ℝ)
        = (N : ℝ) * Real.logb 2 (N : ℝ) := by
      intro x
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (∑ x : Fin N, ∑ y : Fin N, Real.logb 2 (N : ℝ))
        = ∑ x : Fin N, ((N : ℝ) * Real.logb 2 (N : ℝ)) :=
          Finset.sum_congr rfl fun x _ => hy x
      _ = (N : ℝ) * ((N : ℝ) * Real.logb 2 (N : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (N : ℝ) ^ 2 * Real.logb 2 (N : ℝ) := by ring
  rw [hsum]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNsq : ((N : ℝ) ^ 2) ≠ 0 := by positivity
  field_simp

/-- **A2 上界**：存在参数（全零分数）使损失恰为 `log₂ N`。 -/
theorem latin_loss_one_upper (L : Latin N) (hN : 1 ≤ N) :
    ∃ (b : Fin N → ℝ) (u v : Fin N → Fin N → ℝ), lossHead L b u v = Real.logb 2 N :=
  ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0, lossHead_zero L hN⟩

/-- **A2 主定理（`L₁* = log₂ N`）**：`H(Z|X,Y) = 0` 的拉丁表上，可加读头的
最优期望负对数似然仍是 `log₂ N` bit。
用「任意参数有下界 `log₂ N`」+「存在参数达到 `log₂ N`」两条代替 `sInf` 形式。 -/
theorem latin_loss_one (L : Latin N) (hN : 1 ≤ N) :
    (∀ (b : Fin N → ℝ) (u v : Fin N → Fin N → ℝ), Real.logb 2 N ≤ lossHead L b u v) ∧
    (∃ (b : Fin N → ℝ) (u v : Fin N → Fin N → ℝ), lossHead L b u v = Real.logb 2 N) :=
  ⟨fun b u v => latin_loss_one_lower L hN b u v, latin_loss_one_upper L hN⟩

/-! ## 6. 第二条：`P`-损失与 `Q`-损失相同 -/

/-- **A2 两窗口**：对任意可加读头参数，拉丁表上的 `P`-损失与三项独立均匀 `Q`-损失相同。
（逐点配分项只看 `(x,y)`；标签项的差由拉丁行、列双射抵消。） -/
theorem latin_loss_two_windows (L : Latin N) (hN : 1 ≤ N)
    (b : Fin N → ℝ) (u v : Fin N → Fin N → ℝ) :
    lossHead L b u v = lossQ (lossScore b u v) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  -- `∑_{x,y,z} log 配分函数 = N ∑_{x,y} log 配分函数`
  have hlog3 : (∑ x, ∑ y, ∑ z : Fin N, Real.log (lossPart (lossScore b u v) x y))
      = (N : ℝ) * ∑ x, ∑ y, Real.log (lossPart (lossScore b u v) x y) := by
    have hinner : ∀ x y : Fin N, ∑ z : Fin N, Real.log (lossPart (lossScore b u v) x y)
        = (N : ℝ) * Real.log (lossPart (lossScore b u v) x y) := by
      intro x y
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (∑ x, ∑ y, ∑ z : Fin N, Real.log (lossPart (lossScore b u v) x y))
        = ∑ x, ∑ y, ((N : ℝ) * Real.log (lossPart (lossScore b u v) x y)) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hinner x y
      _ = ∑ x, ((N : ℝ) * ∑ y, Real.log (lossPart (lossScore b u v) x y)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
      _ = (N : ℝ) * ∑ x, ∑ y, Real.log (lossPart (lossScore b u v) x y) := by
          rw [Finset.mul_sum]
  -- 标签项：`∑_{x,y,z} a_z(x,y) = N ∑_{x,y} a_{f(x,y)}(x,y)`
  have hZN : (∑ x, ∑ y, ∑ z : Fin N, lossScore b u v z x y)
      = (N : ℝ) * ∑ x, ∑ y, lossScore b u v (L.row x y) x y := by
    have hT := sum_headScore_diag L hN b u v
    calc (∑ x, ∑ y, ∑ z : Fin N, lossScore b u v z x y)
        = (N : ℝ) * ((N : ℝ)⁻¹ * ∑ x, ∑ y, ∑ z : Fin N, lossScore b u v z x y) := by
          field_simp
      _ = (N : ℝ) * ∑ x, ∑ y, lossScore b u v (L.row x y) x y := by rw [← hT]
  have hsplit1 : (∑ x, ∑ y, (Real.log (lossPart (lossScore b u v) x y)
        - lossScore b u v (L.row x y) x y))
      = (∑ x, ∑ y, Real.log (lossPart (lossScore b u v) x y))
        - ∑ x, ∑ y, lossScore b u v (L.row x y) x y := by
    simp only [Finset.sum_sub_distrib]
  have hsplit2 : (∑ x, ∑ y, ∑ z, (Real.log (lossPart (lossScore b u v) x y)
        - lossScore b u v z x y))
      = (∑ x, ∑ y, ∑ z : Fin N, Real.log (lossPart (lossScore b u v) x y))
        - ∑ x, ∑ y, ∑ z : Fin N, lossScore b u v z x y := by
    simp only [Finset.sum_sub_distrib]
  rw [lossHead, lossGen_eq hN, lossQ_eq hN, hsplit1, hsplit2, hlog3, hZN]
  have hNsq : ((N : ℝ) ^ 2) ≠ 0 := by positivity
  have hNcu : ((N : ℝ) ^ 3) ≠ 0 := by positivity
  have hlog2ne : Real.log 2 ≠ 0 := hlog2.ne'
  field_simp

/-! ## 7. 第三条：整符号窗口下降为 `0` -/

/-- 整符号窗口的「打满」读头：`a_z(x,y) = C · 1_{z = f(x,y)}`。 -/
noncomputable def lossSpike (L : Latin N) (C : ℝ) (z x y : Fin N) : ℝ :=
  if z = L.row x y then C else 0

/-- 「打满」读头的损失值：`log (1 + (N−1) e^{−C}) / log 2 → 0`（`C → +∞`）。 -/
theorem lossGen_spike (L : Latin N) (hN : 1 ≤ N) (C : ℝ) :
    lossGen L (lossSpike L C)
      = Real.log (1 + ((N : ℝ) - 1) * Real.exp (-C)) / Real.log 2 := by
  have hNm1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have h : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  -- 配分函数：`e^C + (N−1)`
  have hpart : ∀ x y : Fin N,
      lossPart (lossSpike L C) x y = Real.exp C + ((N : ℝ) - 1) := by
    intro x y
    have hterm : ∀ z : Fin N, Real.exp (lossSpike L C z x y)
        = 1 + (if z = L.row x y then Real.exp C - 1 else 0) := by
      intro z
      rw [lossSpike]
      split_ifs with h
      · ring
      · rw [Real.exp_zero]; ring
    have hsingle : (∑ z : Fin N, (if z = L.row x y then (Real.exp C - 1) else 0))
        = Real.exp C - 1 := by
      rw [Finset.sum_eq_single (L.row x y)]
      · simp
      · intro b _ hb
        simp [hb]
      · intro h
        exact absurd (Finset.mem_univ (L.row x y)) h
    rw [lossPart]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [hsingle]
    ring
  have htgt : ∀ x y : Fin N, lossSpike L C (L.row x y) x y = C := by
    intro x y
    simp [lossSpike]
  -- 对数化简：`log (e^C + N − 1) − C = log (1 + (N−1) e^{−C})`
  have hXpos : 0 < 1 + ((N : ℝ) - 1) * Real.exp (-C) := by
    have := mul_nonneg hNm1 (Real.exp_pos (-C)).le
    linarith
  have hfac : Real.exp C * (1 + ((N : ℝ) - 1) * Real.exp (-C))
      = Real.exp C + ((N : ℝ) - 1) := by
    have h1 : Real.exp C * Real.exp (-C) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc Real.exp C * (1 + ((N : ℝ) - 1) * Real.exp (-C))
        = Real.exp C + ((N : ℝ) - 1) * (Real.exp C * Real.exp (-C)) := by ring
      _ = Real.exp C + ((N : ℝ) - 1) := by rw [h1]; ring
  have hApos : 0 < Real.exp C + ((N : ℝ) - 1) := by
    have := Real.exp_pos C
    linarith
  have hlogeq : Real.log (Real.exp C + ((N : ℝ) - 1)) - C
      = Real.log (1 + ((N : ℝ) - 1) * Real.exp (-C)) := by
    rw [← hfac, Real.log_mul (Real.exp_ne_zero C) hXpos.ne', Real.log_exp]
    ring
  have hpt : ∀ x y : Fin N,
      lossPoint (lossSpike L C) (L.row x y) x y
        = Real.log (1 + ((N : ℝ) - 1) * Real.exp (-C)) / Real.log 2 := by
    intro x y
    rw [lossPoint_eq hN, hpart, htgt, hlogeq]
  rw [lossGen]
  simp_rw [hpt]
  have hsum : (∑ x : Fin N, ∑ y : Fin N,
        Real.log (1 + ((N : ℝ) - 1) * Real.exp (-C)) / Real.log 2)
      = (N : ℝ) ^ 2 * (Real.log (1 + ((N : ℝ) - 1) * Real.exp (-C)) / Real.log 2) := by
    have hy : ∀ x : Fin N, ∑ y : Fin N,
        Real.log (1 + ((N : ℝ) - 1) * Real.exp (-C)) / Real.log 2
        = (N : ℝ) * (Real.log (1 + ((N : ℝ) - 1) * Real.exp (-C)) / Real.log 2) := by
      intro x
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (∑ x : Fin N, ∑ y : Fin N,
          Real.log (1 + ((N : ℝ) - 1) * Real.exp (-C)) / Real.log 2)
        = ∑ x : Fin N, ((N : ℝ) *
            (Real.log (1 + ((N : ℝ) - 1) * Real.exp (-C)) / Real.log 2)) :=
          Finset.sum_congr rfl fun x _ => hy x
      _ = (N : ℝ) * ((N : ℝ) *
            (Real.log (1 + ((N : ℝ) - 1) * Real.exp (-C)) / Real.log 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (N : ℝ) ^ 2 *
            (Real.log (1 + ((N : ℝ) - 1) * Real.exp (-C)) / Real.log 2) := by ring
  rw [hsum]
  have hNsq : ((N : ℝ) ^ 2) ≠ 0 := by positivity
  field_simp

/-- **A2 第三窗口**：允许整符号窗口 `u_z(x,y)` 后下确界为 `0`
（`∀ ε > 0`，存在参数使损失 `< ε`）。

注意：`N > 1` 时，任何**有限实**参数的 Softmax 都恒为正，取不到确定性后验，
所以「`0` 可达」不成立、只有「`0` 可以任意逼近」。这里的参数是整符号窗口
（每个 `(x,y)` 一个独立实分数），**不是**一位比特窗口。 -/
theorem latin_loss_two_zero (L : Latin N) (hN : 2 ≤ N) :
    ∀ ε : ℝ, 0 < ε → ∃ a : Fin N → Fin N → Fin N → ℝ, lossGen L a < ε := by
  intro ε hε
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have h : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  set δ : ℝ := ε * Real.log 2 / (2 * ((N : ℝ) - 1)) with hδ
  have hδpos : 0 < δ := by
    rw [hδ]
    positivity
  have hδm : ((N : ℝ) - 1) * δ = ε * Real.log 2 / 2 := by
    rw [hδ]
    field_simp
  refine ⟨lossSpike L (-Real.log δ), ?_⟩
  rw [lossGen_spike L (by omega : 1 ≤ N)]
  have hexp : Real.exp (-(-Real.log δ)) = δ := by
    rw [neg_neg, Real.exp_log hδpos]
  rw [hexp]
  have hx : 0 < 1 + ((N : ℝ) - 1) * δ := by
    have := mul_pos hNm1 hδpos
    linarith
  have hlog_le : Real.log (1 + ((N : ℝ) - 1) * δ) ≤ ((N : ℝ) - 1) * δ := by
    have := Real.log_le_sub_one_of_pos hx
    linarith
  rw [hδm] at hlog_le ⊢
  rw [div_lt_iff₀ hlog2]
  have hpos : 0 < ε * Real.log 2 := mul_pos hε hlog2
  linarith

/-- 期望损失非负（`softmax ≤ 1`）。 -/
theorem lossGen_nonneg (L : Latin N) (hN : 1 ≤ N) (a : Fin N → Fin N → Fin N → ℝ) :
    0 ≤ lossGen L a := by
  have hN2 : (0 : ℝ) ≤ (((N : ℝ) ^ 2)⁻¹) := by positivity
  rw [lossGen]
  refine mul_nonneg hN2 ?_
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  have hSpos := lossPart_pos hN a x y
  have hp_pos : 0 < lossSoftmax a x y (L.row x y) :=
    div_pos (Real.exp_pos _) hSpos
  have hp_le : lossSoftmax a x y (L.row x y) ≤ 1 := by
    rw [lossSoftmax, div_le_one hSpos]
    exact Finset.single_le_sum (f := fun z => Real.exp (a z x y))
      (fun z _ => (Real.exp_pos _).le) (Finset.mem_univ _)
  have := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) (le_of_lt hp_pos) hp_le
  rw [lossPoint]
  linarith

/-- **A2 第三窗口（完整）**：`0` 是整符号窗口下的下确界（非负 + 任意逼近）。 -/
theorem latin_loss_two_inf_zero (L : Latin N) (hN : 2 ≤ N) :
    (∀ a : Fin N → Fin N → Fin N → ℝ, 0 ≤ lossGen L a) ∧
    (∀ ε : ℝ, 0 < ε → ∃ a : Fin N → Fin N → Fin N → ℝ, lossGen L a < ε) :=
  ⟨fun a => lossGen_nonneg L (by omega) a, latin_loss_two_zero L hN⟩

/-! ## 8. `H(Z|X,Y) = 0`：拉丁表的确定性 -/

/-- 拉丁表诱导的 `(X,Y,Z)` 联合质量：`(N²)⁻¹` 落在 `z = f(x,y)` 上，其余为 `0`。 -/
noncomputable def lossJoint (L : Latin N) (x y z : Fin N) : ℝ :=
  if z = L.row x y then ((N : ℝ) ^ 2)⁻¹ else 0

/-- 联合分布的确定性：质量非零处必有 `z = f(x,y)`。 -/
theorem lossJoint_deterministic (L : Latin N) (x y z : Fin N)
    (h : lossJoint L x y z ≠ 0) : z = L.row x y := by
  unfold lossJoint at h
  split_ifs at h with hne
  · exact hne
  · exact absurd rfl h

/-- 联合分布非负。 -/
theorem lossJoint_nonneg (L : Latin N) (x y z : Fin N) : 0 ≤ lossJoint L x y z := by
  unfold lossJoint
  split_ifs
  · positivity
  · exact le_refl 0

/-- 固定 `(x,y)` 后对 `z` 求和：恰有一个非零项。 -/
theorem lossJoint_sum_z (L : Latin N) (_hN : 1 ≤ N) (x y : Fin N) :
    ∑ z, lossJoint L x y z = ((N : ℝ) ^ 2)⁻¹ := by
  have h1 : ∀ b ∈ (Finset.univ : Finset (Fin N)), b ≠ L.row x y → lossJoint L x y b = 0 := by
    intro b _ hb
    simp [lossJoint, hb]
  have h2 : L.row x y ∉ (Finset.univ : Finset (Fin N)) → lossJoint L x y (L.row x y) = 0 :=
    fun h => absurd (Finset.mem_univ _) h
  rw [Finset.sum_eq_single (L.row x y) h1 h2]
  simp [lossJoint]

/-- 联合分布的总质量为 `1`。 -/
theorem lossJoint_sum (L : Latin N) (hN : 1 ≤ N) :
    ∑ x, ∑ y, ∑ z, lossJoint L x y z = 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNsq_ne : ((N : ℝ) ^ 2) ≠ 0 := by positivity
  simp_rw [lossJoint_sum_z L hN]
  have hy : ∀ x : Fin N, ∑ y : Fin N, ((N : ℝ) ^ 2)⁻¹
      = (N : ℝ) * ((N : ℝ) ^ 2)⁻¹ := by
    intro x
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (∑ x : Fin N, ∑ y : Fin N, ((N : ℝ) ^ 2)⁻¹)
      = ∑ x : Fin N, ((N : ℝ) * ((N : ℝ) ^ 2)⁻¹) := Finset.sum_congr rfl fun x _ => hy x
    _ = (N : ℝ) * ((N : ℝ) * ((N : ℝ) ^ 2)⁻¹) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = 1 := by
          field_simp

/-- **`H(Z|X,Y) = 0`**：拉丁表的确定性（`Z = f(X,Y)`）。
第 5 节已证同一个 `P` 下的最优期望负对数似然仍是 `log₂ N`：
确定性本身不能压低交叉熵，因为有限实分数的 Softmax 无法表达点质量后验。 -/
theorem latin_condEntropy_zero (L : Latin N) (hN : 1 ≤ N) :
    MathlibEnv.condEntropy (fun (s : Fin N × Fin N) (z : Fin N) => lossJoint L s.1 s.2 z) = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNsq_ne : ((N : ℝ) ^ 2) ≠ 0 := by positivity
  have hzero : ∀ (s : Fin N × Fin N) (z : Fin N),
      lossJoint L s.1 s.2 z
        * Real.logb 2 (lossJoint L s.1 s.2 z / ∑ z', lossJoint L s.1 s.2 z') = 0 := by
    intro s z
    rw [lossJoint_sum_z L hN s.1 s.2]
    unfold lossJoint
    split_ifs with h
    · rw [div_self (inv_ne_zero hNsq_ne), Real.logb_one, mul_zero]
    · rw [zero_div]
      simp
  unfold MathlibEnv.condEntropy
  rw [Finset.sum_eq_zero (fun s _ => Finset.sum_eq_zero (fun z _ => hzero s z)), neg_zero]

end MathlibEnv.V5
