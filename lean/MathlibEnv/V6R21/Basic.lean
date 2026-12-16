/-
# MathlibEnv.V6R21.Basic

R21（题书 21 号）**冻结接口**：确定性二元输入机、转移矩阵、平稳分布、一阶/滞后记忆量。

对应题书 §S0 的对象与单位：

* `Machine r`：`r` 个状态，每态对输入 `false`(0) / `true`(1) 各一个确定后继（可重合）；
* `Tmat`：`T_a(i,j) = 1[G_a(i)=j]`；`Pmat = (T_0+T_1)/2`；`Dmat = (T_1−T_0)/2`；
* `StronglyConnected`：两个字母的边合起来强连通；
* `IsStationary`：**行向量**约定 `∑_i π_i P i j = π_j`，`π ≥ 0`、`∑ π = 1`；
* `uVec`：`u = π D`（行向量，分量 `u_j = ∑_i π_i D i j`）；
* `wNormSq`：`‖v‖²_{π⁻¹} = ∑_j v_j²/π_j`；
* `lamM`：`Λ(m) = ‖u P^{m−1}‖²_{π⁻¹}`（`m ≥ 1`）；`firstLag = Λ(1)`。

**字面形式已用 `rfl` 引理钉住**（`Tmat_unfold` 等）；组内不得改用等价写法。

命名空间纪律：本文件占 `MathlibEnv.V6R21`；各组写 `MathlibEnv.V6R21.<组名>` 子命名空间，
一个名字只在一处声明。跨组公用定义**只由本文件或 `Finite.lean` 维护**。

本文件不使用占位证明，也不使用非安全特性。
-/
import Mathlib

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R21

/-- `r` 态确定性机器：每态对输入 `false`(0) / `true`(1) 各一个后继（可重合）。 -/
structure Machine (r : ℕ) where
  /-- 输入 0 的后继。 -/
  step0 : Fin r → Fin r
  /-- 输入 1 的后继。 -/
  step1 : Fin r → Fin r

namespace Machine

variable {r : ℕ}

/-- 按输入 `a` 的确定性转移矩阵 `T_a(i,j) = 1[G_a(i)=j]`。 -/
def Tmat (M : Machine r) (a : Bool) : Matrix (Fin r) (Fin r) ℚ :=
  fun i j => if (if a then M.step1 i else M.step0 i) = j then 1 else 0

/-- `P = (T_0 + T_1)/2`（逐点定义，保持可计算与 `rfl` 可归约）。 -/
def Pmat (M : Machine r) : Matrix (Fin r) (Fin r) ℚ :=
  fun i j => (M.Tmat false i j + M.Tmat true i j) / 2

/-- `D = (T_1 − T_0)/2`（逐点定义）。 -/
def Dmat (M : Machine r) : Matrix (Fin r) (Fin r) ℚ :=
  fun i j => (M.Tmat true i j - M.Tmat false i j) / 2

/-- 一步可达关系（输入 0 或 1 的边）。 -/
def Succ (M : Machine r) (i j : Fin r) : Prop := M.step0 i = j ∨ M.step1 i = j

/-- 强连通：任意两态互相可达（两个字母的边合起来）。 -/
def StronglyConnected (M : Machine r) : Prop := ∀ i j, Relation.ReflTransGen M.Succ i j

/-- 平稳分布（**行向量**约定：`∑_i π_i P i j = π_j`）。 -/
def IsStationary (M : Machine r) (π : Fin r → ℚ) : Prop :=
  (∀ i, 0 ≤ π i) ∧ (∑ i, π i = 1) ∧ ∀ j, ∑ i, π i * M.Pmat i j = π j

/-- 列向量 `u = π D`（分量 `u_j = ∑_i π_i D i j`）。 -/
def uVec (M : Machine r) (π : Fin r → ℚ) : Fin r → ℚ :=
  fun j => ∑ i, π i * M.Dmat i j

/-- `π`-加权平方范数 `‖v‖²_{π⁻¹} = ∑_j v_j² / π_j`。 -/
def wNormSq (π : Fin r → ℚ) (v : Fin r → ℚ) : ℚ := ∑ j, v j ^ 2 / π j

/-- 滞后 `m` 的记忆量 `Λ(m) = ‖u P^{m−1}‖²_{π⁻¹}`（`m ≥ 1`；`m = 0` 时按 `P^0 = I` 计算，仅占位）。 -/
def lamM (M : Machine r) (π : Fin r → ℚ) (m : ℕ) : ℚ :=
  wNormSq π (Matrix.vecMul (M.uVec π) (M.Pmat ^ (m - 1)))

/-- 一阶记忆量 `Λ(1) = ‖u‖²_{π⁻¹}`。 -/
def firstLag (M : Machine r) (π : Fin r → ℚ) : ℚ := wNormSq π (M.uVec π)

/-! ## 字面形式钉（`rfl`；组内不得改用等价写法） -/

/-- 字面钉：`Tmat` 的展开式。 -/
theorem Tmat_unfold (M : Machine r) (a : Bool) (i j : Fin r) :
    M.Tmat a i j = (if (if a then M.step1 i else M.step0 i) = j then 1 else 0) := rfl

/-- 字面钉：`Pmat` 的展开式。 -/
theorem Pmat_unfold (M : Machine r) (i j : Fin r) :
    M.Pmat i j = (M.Tmat false i j + M.Tmat true i j) / 2 := rfl

/-- 字面钉：`Dmat` 的展开式。 -/
theorem Dmat_unfold (M : Machine r) (i j : Fin r) :
    M.Dmat i j = (M.Tmat true i j - M.Tmat false i j) / 2 := rfl

/-- 字面钉：`uVec` 的展开式。 -/
theorem uVec_unfold (M : Machine r) (π : Fin r → ℚ) (j : Fin r) :
    M.uVec π j = ∑ i, π i * M.Dmat i j := rfl

/-- 字面钉：`wNormSq` 的展开式。 -/
theorem wNormSq_unfold {s : ℕ} (π : Fin s → ℚ) (v : Fin s → ℚ) :
    wNormSq π v = ∑ j, v j ^ 2 / π j := rfl

/-- 字面钉：`firstLag` 就是 `Λ(1)`。 -/
theorem firstLag_eq_lamM_one (M : Machine r) (π : Fin r → ℚ) :
    M.firstLag π = M.lamM π 1 := by
  simp [firstLag, lamM]

/-- 一阶量非负（平方和除以正权重）。 -/
theorem firstLag_nonneg (M : Machine r) (π : Fin r → ℚ) (hpos : ∀ i, 0 < π i) :
    0 ≤ M.firstLag π := by
  unfold firstLag wNormSq
  refine Finset.sum_nonneg (fun j _ => ?_)
  exact div_nonneg (sq_nonneg _) (le_of_lt (hpos j))

end Machine

/-- 平凡机：两个字母都是恒等（只作对照，非强连通）。 -/
def trivialMachine (r : ℕ) : Machine r := ⟨id, id⟩

end MathlibEnv.V6R21
