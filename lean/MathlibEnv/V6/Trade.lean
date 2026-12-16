import MathlibEnv.V6.Core

/-!
# `MathlibEnv.V6.Trade`（D1 实例：`L6` 的精确秩）

题书 `plan_v6/17` §D1 第 3 条。表 `L6` 是 `C₃ × C₂` 按 `2u + v` 编号的群表（即 `Z₆`），
在行 `4,5`、列 `4,5` 的 `2×2` 子方上翻转：

|   |0|1|2|3|4|5|
|---|---|---|---|---|---|---|
|0|0|1|2|3|4|5|
|1|1|0|3|2|5|4|
|2|2|3|4|5|0|1|
|3|3|2|5|4|1|0|
|4|4|5|0|1|3|2|
|5|5|4|1|0|2|3|

（`MathlibEnv.Kiro.L6` 就是这张表，见 `l6_eq_kiro_row`。）

## 1. 七项分解

`C₃ × C₂` 的字符表给出**六项**分解

`T₀(a,b,c) = δ_{a+b=c} = (1/6) ∑_{k<6} χ_k(a) χ_k(b) χ̄_k(c)`，

其中 `k = (s,r)` 遍历 `C₃` 的三个字符与 `C₂` 的两个符号。翻转子方是秩一张量
`(e₄ − e₅) ⊗ (e₄ − e₅) ⊗ (e₃ − e₂)`，故 `T_{L6} = T₀ + (该项)`，共**七项**。

字符值落在 `ℚ(ζ₃)`（`ζ = -1/2 + (√3/2)i`，`ζ² + ζ + 1 = 0`）。本文件用有理数对
`a·ζ + b`（`ZetaPair`）表示这些系数，把「216 个坐标的三线性恒等式」降为**有理数计算**，
由内核以 `decide +kernel` 逐格核验（`l6_pair_decomp`），再经环同态 `ZetaPair.toC : ℚ(ζ₃) → ℂ`
搬到复数（`l6_decomp`），得到 `HasRankAtMost L6 7`。

## 2. 秩下界

`commCount L6 = 912 = 19/27 · 6⁴ < 6⁴`（Kiro `L6_commCount`），故由 `rank_gt_of_commCount_ne`
得秩 `> 6`；与上界合起来即 `L6` 的精确复张量秩为 `7`。

本文件不使用占位证明或非安全特性。
-/

open Finset
open scoped BigOperators

namespace MathlibEnv.V6

set_option maxHeartbeats 1600000

/-! ## 1. `ℚ(ζ₃)` 的有理数对模型 -/

/-- `ℚ(ζ₃)` 元素的有理数对表示：值为 `z · ζ + r`，其中 `ζ² + ζ + 1 = 0`。 -/
structure ZetaPair where
  z : ℚ
  r : ℚ
  deriving DecidableEq, Repr

namespace ZetaPair

/-- 乘法：`(a ζ + b)(c ζ + d) = (ad + cb − ac) ζ + (bd − ac)`（用 `ζ² = −1 − ζ`）。 -/
def mul (x y : ZetaPair) : ZetaPair :=
  ⟨x.z * y.r + y.z * x.r - x.z * y.z, x.r * y.r - x.z * y.z⟩

/-- 加法。 -/
def add (x y : ZetaPair) : ZetaPair := ⟨x.z + y.z, x.r + y.r⟩

instance : Mul ZetaPair := ⟨mul⟩
instance : Add ZetaPair := ⟨add⟩
instance : Zero ZetaPair := ⟨⟨0, 0⟩⟩
instance : One ZetaPair := ⟨⟨0, 1⟩⟩

@[simp] theorem mul_z (x y : ZetaPair) : (x * y).z = x.z * y.r + y.z * x.r - x.z * y.z := rfl

@[simp] theorem mul_r (x y : ZetaPair) : (x * y).r = x.r * y.r - x.z * y.z := rfl

@[simp] theorem add_z (x y : ZetaPair) : (x + y).z = x.z + y.z := rfl

@[simp] theorem add_r (x y : ZetaPair) : (x + y).r = x.r + y.r := rfl

@[simp] theorem zero_eq : (0 : ZetaPair) = ⟨0, 0⟩ := rfl

@[simp] theorem one_eq : (1 : ZetaPair) = ⟨0, 1⟩ := rfl

end ZetaPair

/-- 三次本原单位根 `ζ = -1/2 + (√3/2) i`。 -/
noncomputable def zeta3 : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

/-- `ζ² + ζ + 1 = 0`。 -/
theorem zeta3_sq_add : zeta3 ^ 2 + zeta3 + 1 = 0 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [zeta3, Complex.add_re, Complex.one_re, pow_two, Complex.mul_re]
    norm_num
    linarith
  · simp only [zeta3, Complex.add_im, Complex.one_im, pow_two, Complex.mul_im]
    norm_num
    ring

/-- `ζ² = -1 - ζ`。 -/
theorem zeta3_sq : zeta3 ^ 2 = -1 - zeta3 := by
  have h := zeta3_sq_add
  linear_combination h

/-- 把有理数对解释为复数：`a ζ + b ↦ a • ζ + b`。 -/
noncomputable def ZetaPair.toC (x : ZetaPair) : ℂ := (x.z : ℂ) * zeta3 + (x.r : ℂ)

@[simp] theorem ZetaPair.toC_zero : ZetaPair.toC 0 = 0 := by
  simp [ZetaPair.toC]

@[simp] theorem ZetaPair.toC_one : ZetaPair.toC 1 = 1 := by
  simp [ZetaPair.toC]

/-- 有理数对的解释展开式。 -/
theorem ZetaPair.toC_mk (a b : ℚ) : ZetaPair.toC ⟨a, b⟩ = (a : ℂ) * zeta3 + (b : ℂ) := rfl

theorem ZetaPair.toC_add (x y : ZetaPair) : (x + y).toC = x.toC + y.toC := by
  simp only [ZetaPair.add_z, ZetaPair.add_r, ZetaPair.toC]
  push_cast
  ring

@[simp] theorem ZetaPair.toC_mul (x y : ZetaPair) : (x * y).toC = x.toC * y.toC := by
  simp only [ZetaPair.toC, ZetaPair.mul_z, ZetaPair.mul_r]
  push_cast
  linear_combination (-((x.z : ℂ) * (y.z : ℂ))) * zeta3_sq

theorem ZetaPair.toC_ite (p : Prop) [Decidable p] (x y : ZetaPair) :
    (if p then x else y).toC = if p then x.toC else y.toC := by
  split <;> rfl

/-! ## 2. `L6` 表的 `C₃ × C₂`（`2u + v`）坐标 -/

/-- `2u + v` 编号的第 1 坐标 `u = a / 2`。 -/
def l6uPart (a : Fin 6) : Fin 3 := ⟨a.val / 2, by omega⟩

/-- `2u + v` 编号的第 2 坐标 `v = a % 2`。 -/
def l6vPart (a : Fin 6) : Fin 2 := ⟨a.val % 2, by omega⟩

/-- 逆映射 `(u, v) ↦ 2u + v`。 -/
def pairIdx6 (u : Fin 3) (v : Fin 2) : Fin 6 := ⟨2 * u.val + v.val, by omega⟩

/-- `C₃` 的加法。 -/
def l6c3add (x y : Fin 3) : Fin 3 := ⟨(x.val + y.val) % 3, Nat.mod_lt _ (by norm_num)⟩

/-- `C₂` 的加法。 -/
def l6c2add (x y : Fin 2) : Fin 2 := ⟨(x.val + y.val) % 2, Nat.mod_lt _ (by norm_num)⟩

/-- `C₃ × C₂` 群表（`Z₆`），按 `2u + v` 编号。 -/
def l6Base (a b : Fin 6) : Fin 6 :=
  pairIdx6 (l6c3add (l6uPart a) (l6uPart b)) (l6c2add (l6vPart a) (l6vPart b))

/-- `2` 与 `3` 对换（其余不动）。 -/
def l6swap23 (x : Fin 6) : Fin 6 := if x.val = 2 then 3 else if x.val = 3 then 2 else x

/-- `L6` 的表值：`C₃ × C₂` 群表在行 `4,5`、列 `4,5` 的 `2×2` 子方上翻转。 -/
def l6Law (a b : Fin 6) : Fin 6 :=
  if a.val ≥ 4 ∧ b.val ≥ 4 then l6swap23 (l6Base a b) else l6Base a b

/-- 第 0 行为 `0 1 2 3 4 5`（与文档表格一致）。 -/
theorem l6Law_row0 (b : Fin 6) : l6Law 0 b = b := by
  fin_cases b <;> decide

/-- `L6` 的表值与 `MathlibEnv.Kiro.L6` 的行一致（逐格核验，共 `36` 格）。 -/
theorem l6_eq_kiro_row (a b : Fin 6) : MathlibEnv.Kiro.L6.row a b = l6Law a b := by
  fin_cases a <;> fin_cases b <;> decide

/-! ## 3. 字符系数（在 `ℚ(ζ₃)` 中） -/

/-- `ζ^e`（指数按 `3` 取模）。 -/
def cubePow (e : ℕ) : ZetaPair :=
  match e % 3 with
  | 0 => 1
  | 1 => ⟨1, 0⟩
  | _ => ⟨-1, -1⟩

/-- `ζ^{-e}`（指数按 `3` 取模；`ζ^{-1} = ζ²`）。 -/
def cubePowNeg (e : ℕ) : ZetaPair := cubePow (3 - e % 3)

/-- `(-1)^e`。 -/
def signQ (e : ℕ) : ℚ := if e % 2 = 0 then 1 else -1

/-- 有理数乘。 -/
def scaleQ (c : ℚ) (x : ZetaPair) : ZetaPair := ⟨c * x.z, c * x.r⟩

/-- 第 `k` 个字符在行 `a` 上的值，带 `1/6` 归一化（六项之和给出 `δ`）。 -/
def l6CharU (k a : Fin 6) : ZetaPair :=
  scaleQ ((1 / 6 : ℚ) * signQ ((k.val % 2) * (a.val % 2)))
    (cubePow ((k.val / 2) * (a.val / 2)))

/-- 第 `k` 个字符在列 `b` 上的值。 -/
def l6CharV (k b : Fin 6) : ZetaPair :=
  scaleQ (signQ ((k.val % 2) * (b.val % 2))) (cubePow ((k.val / 2) * (b.val / 2)))

/-- 第 `k` 个字符在输出 `c` 上的共轭值。 -/
def l6CharW (k c : Fin 6) : ZetaPair :=
  scaleQ (signQ ((k.val % 2) * (c.val % 2))) (cubePowNeg ((k.val / 2) * (c.val / 2)))

/-- 翻转块的秩一因子 `u`：`[a = 4] - [a = 5]`。 -/
def l6CorrU (a : Fin 6) : ZetaPair := ⟨if a.val = 4 then 1 else if a.val = 5 then -1 else 0, 0⟩

/-- 翻转块的秩一因子 `v`：`[b = 4] - [b = 5]`。 -/
def l6CorrV (b : Fin 6) : ZetaPair := ⟨if b.val = 4 then 1 else if b.val = 5 then -1 else 0, 0⟩

/-- 翻转块的秩一因子 `w`：`[c = 3] - [c = 2]`（输出从 `2` 移到 `3`）。 -/
def l6CorrW (c : Fin 6) : ZetaPair :=
  ⟨-(if c.val = 2 then 1 else if c.val = 3 then -1 else 0), 0⟩

/-- 七项分解的第 `j` 个行因子：`j = 0` 是翻转项，`j = k + 1` 是第 `k` 个字符。 -/
def l6Up (j : Fin 7) (a : Fin 6) : ZetaPair := Fin.cases (l6CorrU a) (fun k => l6CharU k a) j

/-- 七项分解的第 `j` 个列因子。 -/
def l6Vp (j : Fin 7) (b : Fin 6) : ZetaPair := Fin.cases (l6CorrV b) (fun k => l6CharV k b) j

/-- 七项分解的第 `j` 个输出因子。 -/
def l6Wp (j : Fin 7) (c : Fin 6) : ZetaPair := Fin.cases (l6CorrW c) (fun k => l6CharW k c) j

/-! ## 4. 216 个坐标的三线性恒等式（内核 `decide`，全在 `ℚ(ζ₃)` 中计算） -/

/-- **逐格恒等式**：`L6` 的表张量在 `ℚ(ζ₃)` 上等于七项外积之和。
这是 `6^3 = 216` 个多项式恒等式；右侧每一项都是 `(a ζ + b)` 形式的有理数对，
故内核可逐格验证（不涉及不可判定的实数）。 -/
theorem l6_pair_decomp : ∀ a b c : Fin 6,
    (if l6Law a b = c then (1 : ZetaPair) else 0) =
      (l6Up 0 a * l6Vp 0 b) * l6Wp 0 c + (l6Up 1 a * l6Vp 1 b) * l6Wp 1 c +
        (l6Up 2 a * l6Vp 2 b) * l6Wp 2 c + (l6Up 3 a * l6Vp 3 b) * l6Wp 3 c +
        (l6Up 4 a * l6Vp 4 b) * l6Wp 4 c + (l6Up 5 a * l6Vp 5 b) * l6Wp 5 c +
        (l6Up 6 a * l6Vp 6 b) * l6Wp 6 c := by
  decide +kernel

/-! ## 5. 搬到复数：七项分解给出 `HasRankAtMost L6 7` -/

/-- 七项分解的行因子（复数系数）。 -/
noncomputable def L6u (j : Fin 7) (a : Fin 6) : ℂ := (l6Up j a).toC

/-- 七项分解的列因子（复数系数）。 -/
noncomputable def L6v (j : Fin 7) (b : Fin 6) : ℂ := (l6Vp j b).toC

/-- 七项分解的输出因子（复数系数）。 -/
noncomputable def L6w (j : Fin 7) (c : Fin 6) : ℂ := (l6Wp j c).toC

/-- 逐格的复数恒等式（由 `l6_pair_decomp` 经 `ZetaPair.toC` 搬运）。 -/
theorem l6_decomp (a b c : Fin 6) :
    (if MathlibEnv.Kiro.L6.row a b = c then (1 : ℂ) else 0) =
      ∑ j : Fin 7, L6u j a * L6v j b * L6w j c := by
  rw [l6_eq_kiro_row, Fin.sum_univ_seven]
  have h := congrArg ZetaPair.toC (l6_pair_decomp a b c)
  simpa [L6u, L6v, L6w, ZetaPair.toC_ite, ZetaPair.toC_mk, ZetaPair.toC_add,
    ZetaPair.toC_mul] using h

/-- **D1 上界**：`L6` 的表张量复精确秩至多 `7`（显式七项分解）。 -/
theorem l6_rank_le_seven : MathlibEnv.V5.HasRankAtMost MathlibEnv.Kiro.L6 7 :=
  ⟨L6u, L6v, L6w, fun x y z => l6_decomp x y z⟩

/-- **D1 下界**：`L6` 的表张量复精确秩不小于 `7`（交换率 `p = 19/27 < 1`）。 -/
theorem l6_rank_gt_six : ¬ MathlibEnv.V5.HasRankAtMost MathlibEnv.Kiro.L6 6 :=
  MathlibEnv.Kiro.rank_gt_of_commCount_ne MathlibEnv.Kiro.L6
    (by rw [MathlibEnv.Kiro.L6_commCount]; norm_num) 6 le_rfl

/-- **D1 主定理**：`L6` 的复精确张量秩恰为 `7 = 6 + 1`。 -/
theorem l6_rank_eq_seven : (¬ MathlibEnv.V5.HasRankAtMost MathlibEnv.Kiro.L6 6) ∧
    MathlibEnv.V5.HasRankAtMost MathlibEnv.Kiro.L6 7 :=
  ⟨l6_rank_gt_six, l6_rank_le_seven⟩

end MathlibEnv.V6

#print axioms MathlibEnv.V6.zeta3_sq_add
#print axioms MathlibEnv.V6.l6_pair_decomp
#print axioms MathlibEnv.V6.l6_decomp
#print axioms MathlibEnv.V6.l6_rank_le_seven
#print axioms MathlibEnv.V6.l6_rank_gt_six
#print axioms MathlibEnv.V6.l6_rank_eq_seven
