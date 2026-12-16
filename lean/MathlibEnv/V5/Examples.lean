import MathlibEnv.V5.Groups
import MathlibEnv.V5.Latin

/-
# MathlibEnv.V5.Examples

V5 有限算例层（题书 `plan_v5/14` 的 §A3、§B1、§C2a、§D1、§E0；本代理任务 E1–E5）。
本文件只依赖已冻结的 `Core` 与就绪的 `Groups`、`Latin`，不改动任何共享文件。

## 交付内容

* **E1 六元对照（§C2a）**：`C₆ = (ZMod 6, +)`（以 `Multiplicative` 转成乘法群）与
  `S₃ = Equiv.Perm (Fin 3)` 的交换四元组计数 `1296` 与 `648`；
  交换概率 `p = 1`（`C = N⁴ = 6⁴`）与 `p = 1/2`（`2C = 6⁴`）。
* **E2 八元对照（§A3）**：`E = (ZMod 2)³` 的群表 `commCount = 4096 = 8⁴`；
  `D₈ = DihedralGroup 4` 的群表 `commCount = 2560`（交换对数 `40 = 5·8`），
  交换概率 `p = 5/8`（`8C = 5·8⁴`）。编码按题书约定 `(i,s) ↦ i + 4s`：
  Mathlib 的 `DihedralGroup.equivSum` 给出 `r i ↦ inl i`、`sr j ↦ inr j`，
  题书元素 `(i,s)` 对应 `r i`（`s = 0`）与 `sr (−i)`（`s = 1`），故第二分量先取反再拼。
* **E3 显式坏点（§B1）**：在 `D₈` 表上以 `0` 为参考行，旋转切换 `Δ_{1,0}` 与翻转切换
  `Δ_{4,0}` 的两个复合顺序把 `0` 分别送到 `5`（先翻转后旋转）与 `7`（先旋转后翻转），
  故两个完整置换不可交换。**更正**：题书派工里「`Δ_{a,b}(0) = 5` 且 `Δ_{b,a}(0) = 7`」
  的写法不可实现——`Δ_{b,a}` 恒为 `Δ_{a,b}` 的逆，二者恒交换；正确形式是这里的两切换复合。
* **E4 非结合但为群同位（§E0）**：`f(x,y) = y − x (mod 3)` 是拉丁表、不结合
  （见证 `f(f(1,0),0) = 1`、`f(1,f(0,0)) = 2`），且取参考行 `o = 0` 时
  `{Q_x = P_x P_o⁻¹}` 对复合封闭（它就是 `ZMod 3` 加法表的同位）。
* **E5 计数半边（§D1）**：`G = A₄ × C₃` 与 `H = D₁₈ × C₂` 都有 `N = 36`、`k = 12`，
  交换四元组计数都为 `559872 = 12·36³`，故 `p = 1/3` 相同。
* **条件算术分层（§C2a Lean 分层）**：纯自然数式 `N³R + kN³ ≥ 2N⁴`，其中
  Alder–Strassen 下界 `R + k ≥ 2N` 作为**显式假设**；`D₁` 的「60 对 ≥61」
  同样把 Pospelov 定理作为显式假设 `hpospelov`，不当成已机检结论。

## 边界与 PARTIAL

* 本文件**不声称**任何张量秩结论；外部表示论输入（Alder–Strassen、Pospelov）只以
  显式假设出现，绝不写成已证定理。
* 计数一律经 `Groups.commCount_ofGroup` 归结为「有序交换群对」的有限计数；
  大计数（`N = 36`）用「乘积群的交换对 = 两因子交换对之积」拆分到
  `144`、`324`、`9`、`4` 个对的内核计算，不做 `36⁴` 级别的枚举。
* 未完成条目：无（E1–E5 全部机检；外部定理仅条件化陈述，见上）。
-/

open Finset
open scoped BigOperators

namespace MathlibEnv.V5

/-! ## 0. 编码助手（群 ≃ Fin N） -/

/-- `C₆ = (ZMod 6, +)` 转成乘法群后的编码 `Multiplicative (ZMod 6) ≃ Fin 6`。 -/
noncomputable def exZ6Equiv : Multiplicative (ZMod 6) ≃ Fin 6 :=
  (Fintype.equivFin (Multiplicative (ZMod 6))).trans (finCongr (by simp))

/-- `S₃ = Equiv.Perm (Fin 3)` 的编码（用 `Groups.perm3_card` 把 `Fin 6!` 搬成 `Fin 6`）。 -/
noncomputable def exS3Equiv : Equiv.Perm (Fin 3) ≃ Fin 6 :=
  (Fintype.equivFin (Equiv.Perm (Fin 3))).trans (finCongr Latin.perm3_card)

/-- `E = (ZMod 2)³` 转成乘法群后的编码 `Multiplicative (Fin 3 → ZMod 2) ≃ Fin 8`。 -/
noncomputable def exE8Equiv : Multiplicative (Fin 3 → ZMod 2) ≃ Fin 8 :=
  (Fintype.equivFin (Multiplicative (Fin 3 → ZMod 2))).trans (finCongr (by simp))

/-- 第二个 `ZMod 4` 坐标的取反置换（编码时把 Mathlib 的翻转参数 `j` 换成题书的 `−j`）。 -/
def exNegZMod4 : ZMod 4 ≃ ZMod 4 where
  toFun j := -j
  invFun j := -j
  left_inv j := by simp
  right_inv j := by simp

/-- `D₈ = DihedralGroup 4` 的编码，按题书 §A3 约定 `(i,s) ↦ i + 4s`：
`DihedralGroup.equivSum` 把 `r i`、`sr j` 分别送到 `inl i`、`inr j`；
题书的元素 `(i,s)` 对应 Mathlib 的 `r i`（`s = 0`）与 `sr (−i)`（`s = 1`），
故第二分量先经 `j ↦ −j` 再拼成 `i + 4s`。
验证：`Δ_{1,0}Δ_{4,0}` 把 `0` 送到 `5`、`Δ_{4,0}Δ_{1,0}` 把 `0` 送到 `7`（见 `d8_bad_point`）。 -/
noncomputable def exD8Equiv : DihedralGroup 4 ≃ Fin 8 :=
  (DihedralGroup.equivSum (n := 4)).trans
    ((Equiv.sumCongr (Equiv.refl (ZMod 4)) exNegZMod4).trans finSumFinEquiv)

/-- `D₈` 的群表（行 `x` 为左乘 `e.symm x`）。 -/
noncomputable def exD8Latin : Latin 8 := Latin.ofGroup 8 (DihedralGroup 4) exD8Equiv

/-! ## 1. E1：六元对照（`Z₆` 与 `S₃`） -/

/-- `Z₆` 群表的交换四元组计数：阿贝尔群表 `= N⁴ = 6⁴ = 1296`。 -/
theorem z6_commCount :
    commCount (Latin.ofGroup 6 (Multiplicative (ZMod 6)) exZ6Equiv) = 1296 := by
  rw [Latin.commCount_ofGroup_abelian 6 (Multiplicative (ZMod 6))
    (fun a b => mul_comm a b) exZ6Equiv]
  norm_num

/-- `Z₆` 的交换概率 `p = 1`：`commCount = N⁴`。 -/
theorem z6_p_eq_one :
    commCount (Latin.ofGroup 6 (Multiplicative (ZMod 6)) exZ6Equiv) = 6 ^ 4 := by
  rw [z6_commCount]
  norm_num

/-- `S₃` 群表的交换四元组计数：`6² · 18 = 648`（桥接 `Groups.perm3_commCount`）。 -/
theorem s3_commCount : commCount (Latin.ofGroup 6 (Equiv.Perm (Fin 3)) exS3Equiv) = 648 :=
  Latin.perm3_commCount

/-- `S₃` 的交换概率 `p = 1/2`：`2 · commCount = N⁴ = 6⁴`。 -/
theorem s3_p_half : 2 * commCount (Latin.ofGroup 6 (Equiv.Perm (Fin 3)) exS3Equiv) = 6 ^ 4 := by
  rw [s3_commCount]
  norm_num

/-- 六元对照的分母：两个四元组空间都是 `6⁴ = 1296` 个有序行四元组。 -/
theorem six_denominator : (6 : ℕ) ^ 4 = 1296 := by
  norm_num

/-- 六元对照的分子：`p(ℤ₆) = 1296/1296 = 1`，`p(S₃) = 648/1296 = 1/2` 的整数形式。 -/
theorem six_numerators : (1296 : ℕ) = 6 ^ 4 ∧ 2 * 648 = 6 ^ 4 := by
  constructor <;> norm_num

/-! ## 2. E2：八元对照（`E = (ZMod 2)³` 与 `D₈`） -/

/-- `E = (ZMod 2)³` 群表的交换四元组计数：阿贝尔群表 `= N⁴ = 8⁴ = 4096`。 -/
theorem e8_commCount :
    commCount (Latin.ofGroup 8 (Multiplicative (Fin 3 → ZMod 2)) exE8Equiv) = 4096 := by
  rw [Latin.commCount_ofGroup_abelian 8 (Multiplicative (Fin 3 → ZMod 2))
    (fun a b => mul_comm a b) exE8Equiv]
  norm_num

/-- `D₈` 的交换有序对个数：`64` 个有序对中恰有 `40 = 5·8` 个交换（对 `64` 个对做 `decide`）。 -/
theorem d8_commutingPairs :
    Fintype.card {p : DihedralGroup 4 × DihedralGroup 4 // Commute p.1 p.2} = 40 := by
  decide

/-- `D₈` 群表的交换四元组计数：`8² · 40 = 2560`。 -/
theorem d8_commCount : commCount exD8Latin = 2560 := by
  show commCount (Latin.ofGroup 8 (DihedralGroup 4) exD8Equiv) = 2560
  rw [Latin.commCount_ofGroup 8 (DihedralGroup 4) exD8Equiv, d8_commutingPairs]
  norm_num

/-- `D₈` 的交换概率 `p = 5/8`：`8 · commCount = 5 · 8⁴`（即 `8·2560 = 20480 = 5·4096`）。 -/
theorem d8_p : 8 * commCount exD8Latin = 5 * 8 ^ 4 := by
  rw [d8_commCount]
  norm_num

/-! ## 3. E3：`D₈` 上的显式坏点（两个切换顺序不同） -/

/-- **§B1 的显式坏点**：在 `D₈` 表上以 `0` 为参考行，旋转切换 `Δ_{1,0}` 与翻转切换
`Δ_{4,0}` 的两个复合顺序把 `0` 分别送到 `5` 与 `7`：先翻转（`Δ_{4,0}`）后旋转（`Δ_{1,0}`）
得 `r·s`（编码 `5`），先旋转后翻转得 `s·r`（编码 `7`）。于是两个完整置换在 `0` 处取不同值，
即 `Δ_{1,0}` 与 `Δ_{4,0}` 不可交换——这就是 B1 中「统计完整置换相等」的显式见证
（不能用「在某个输出点碰巧相等」代替，也不等价于 `Δ_{a,b}` 与其逆 `Δ_{b,a}` 的交换性）。 -/
theorem d8_bad_point :
    ((exD8Latin.delta (1 : Fin 8) (0 : Fin 8)) *
        (exD8Latin.delta (4 : Fin 8) (0 : Fin 8))) (0 : Fin 8) = 5 ∧
      ((exD8Latin.delta (4 : Fin 8) (0 : Fin 8)) *
        (exD8Latin.delta (1 : Fin 8) (0 : Fin 8))) (0 : Fin 8) = 7 := by
  constructor <;> decide

/-- `D₈` 上旋转与翻转两个切换的完整置换不可交换（由 `0` 处的两个不同值 `5 ≠ 7` 见证）。 -/
theorem d8_delta_noncommute :
    ¬ Commute (exD8Latin.delta (1 : Fin 8) (0 : Fin 8))
      (exD8Latin.delta (4 : Fin 8) (0 : Fin 8)) := by
  intro h
  have hpq := d8_bad_point.1
  have hqp := d8_bad_point.2
  have h' : exD8Latin.delta (1 : Fin 8) (0 : Fin 8) *
      exD8Latin.delta (4 : Fin 8) (0 : Fin 8) =
      exD8Latin.delta (4 : Fin 8) (0 : Fin 8) *
        exD8Latin.delta (1 : Fin 8) (0 : Fin 8) := h
  rw [h'] at hpq
  rw [hqp] at hpq
  exact absurd hpq (by decide)

/-! ## 4. E4：非结合但为群同位（`f(x,y) = y − x`，`Fin 3` 上） -/

/-- 置换 `y ↦ y − x`（`Fin 3` 上的减法是 `ZMod 3` 的加法群运算）。 -/
def exMinusRow (x : Fin 3) : Equiv.Perm (Fin 3) where
  toFun y := y - x
  invFun y := y + x
  left_inv y := by
    show (y - x) + x = y
    abel
  right_inv y := by
    show (y + x) - x = y
    abel

/-- 拉丁表 `f(x,y) = y − x (mod 3)`：每行是置换 `y ↦ y − x`，
每列 `x ↦ y − x` 是双射（`y − (y − x) = x`，其逆是自身）。 -/
def exMinusLatin : Latin 3 where
  row := exMinusRow
  col y := by
    have h : Function.Involutive (fun x : Fin 3 => y - x) := by
      intro x
      show y - (y - x) = x
      abel
    exact h.bijective

/-- 不结合的显式见证：`f(f(1,0),0) = 1` 而 `f(1,f(0,0)) = 2`。 -/
theorem minus_assoc_witness :
    (fun a b : Fin 3 => b - a) ((fun a b : Fin 3 => b - a) 1 0) 0 = 1 ∧
      (fun a b : Fin 3 => b - a) 1 ((fun a b : Fin 3 => b - a) 0 0) = 2 := by
  decide

/-- `f(x,y) = y − x (mod 3)` 不满足结合律：`f(f(1,0),0) = 1 ≠ 2 = f(1,f(0,0))`。 -/
theorem minus_not_assoc :
    ¬ (∀ x y z : Fin 3,
        (fun a b : Fin 3 => b - a) ((fun a b : Fin 3 => b - a) x y) z =
          (fun a b : Fin 3 => b - a) x ((fun a b : Fin 3 => b - a) y z)) := by
  intro h
  have hw := minus_assoc_witness
  have h3 := h 1 0 0
  rw [hw.1, hw.2] at h3
  exact absurd h3 (by decide)

/-- 同位作用的候选：固定参考行 `o`，`Q_x = P_x P_o⁻¹`（`P_x` 是第 `x` 行置换）。 -/
def exIsoQ {N : ℕ} (L : Latin N) (o : Fin N) (x : Fin N) : Equiv.Perm (Fin N) :=
  L.row x * (L.row o)⁻¹

/-- 参考行 `0` 的行置换是恒等置换。 -/
theorem exMinusRow_zero : exMinusRow 0 = 1 := by
  refine Equiv.ext fun y => ?_
  show y - 0 = y
  abel

/-- 行置换族满足 `P_x P_y = P_{x+y}`（即 `Q` 对复合封闭的具体形式）。 -/
theorem exMinusRow_mul (x y : Fin 3) : exMinusRow x * exMinusRow y = exMinusRow (x + y) := by
  revert x y
  decide

/-- **§E0 的 `group_isotope_test`**：取参考行 `o = 0`，检验 `{Q_x = P_x P_o⁻¹}` 对复合封闭。
对 `f(x,y) = y − x` 它确实封闭：`Q_x Q_y = Q_{x+y}`（因 `Q_x = P_x` 且
`P_x P_y = P_{x+y}`），并且 `Q_0 = 1`。
这就是「行名换成 `−x` 后成为 `ZMod 3` 加法表」的同位检验；它不是结合律检验
（结合律要求把三类端点认成同一集合，独立重命名不保它），更换参考行不改变封闭性结论
（见文件末尾说明）。 -/
theorem group_isotope_test :
    (∀ x y : Fin 3, ∃ t : Fin 3,
      exIsoQ exMinusLatin 0 x * exIsoQ exMinusLatin 0 y = exIsoQ exMinusLatin 0 t) ∧
      exIsoQ exMinusLatin 0 0 = 1 := by
  constructor
  · intro x y
    refine ⟨x + y, ?_⟩
    show exMinusRow x * (exMinusRow 0)⁻¹ * (exMinusRow y * (exMinusRow 0)⁻¹) =
      exMinusRow (x + y) * (exMinusRow 0)⁻¹
    rw [exMinusRow_zero, inv_one, mul_one, mul_one]
    exact exMinusRow_mul x y
  · show exMinusRow 0 * (exMinusRow 0)⁻¹ = 1
    rw [exMinusRow_zero, inv_one, mul_one]

/-! ## 5. 乘积群的交换对计数（把 36² 次内核运算拆成小因子） -/

/-- 乘积群元素的交换性按分量判定。 -/
theorem exCommute_prod_iff {G H : Type*} [Mul G] [Mul H] {g g' : G} {h h' : H} :
    Commute (g, h) (g', h') ↔ Commute g g' ∧ Commute h h' := by
  simp [Commute, SemiconjBy, Prod.ext_iff]

/-- 乘积群的交换有序对与「两个因子的交换有序对之积」等势。 -/
noncomputable def exCommPairProdEquiv (G H : Type*) [Mul G] [Mul H] :
    {p : (G × H) × (G × H) // Commute p.1 p.2} ≃
      ({p : G × G // Commute p.1 p.2} × {p : H × H // Commute p.1 p.2}) where
  toFun p :=
    (⟨(p.1.1.1, p.1.2.1), (exCommute_prod_iff.mp p.2).1⟩,
      ⟨(p.1.1.2, p.1.2.2), (exCommute_prod_iff.mp p.2).2⟩)
  invFun q :=
    ⟨((q.1.1.1, q.2.1.1), (q.1.1.2, q.2.1.2)), exCommute_prod_iff.mpr ⟨q.1.2, q.2.2⟩⟩
  left_inv p := by
    rcases p with ⟨⟨⟨g, h⟩, ⟨g', h'⟩⟩, hc⟩
    exact Subtype.ext rfl
  right_inv q := by
    rcases q with ⟨⟨⟨g, g'⟩, hcG⟩, ⟨⟨h, h'⟩, hcH⟩⟩
    exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

/-- 乘积群的交换对数 `= 两因子交换对数之积`。 -/
theorem exCommutingPairs_prod_card (G H : Type*) [Group G] [Group H]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] :
    Fintype.card {p : (G × H) × (G × H) // Commute p.1 p.2} =
      Fintype.card {p : G × G // Commute p.1 p.2} *
        Fintype.card {p : H × H // Commute p.1 p.2} := by
  rw [Fintype.card_congr (exCommPairProdEquiv G H), Fintype.card_prod]

/-! ## 6. E5：`A₄ × C₃` 与 `D₁₈ × C₂` 的计数碰撞 -/

/-- `G = A₄ × C₃`（`A₄ = alternatingGroup (Fin 4)`，`C₃ = Multiplicative (ZMod 3)`）。 -/
abbrev exA4C3 : Type := alternatingGroup (Fin 4) × Multiplicative (ZMod 3)

/-- `H = D₁₈ × C₂`（`D₁₈ = DihedralGroup 9`，`C₂ = Multiplicative (ZMod 2)`）。 -/
abbrev exD18C2 : Type := DihedralGroup 9 × Multiplicative (ZMod 2)

/-- `|A₄| = 12 = 4!/2`（`A₄` 是四点偶置换群）。 -/
theorem exA4_card : Fintype.card (alternatingGroup (Fin 4)) = 12 := by
  rw [card_alternatingGroup, Fintype.card_fin]
  decide

/-- `|A₄ × C₃| = 12 · 3 = 36`。 -/
theorem exA4C3_card : Fintype.card exA4C3 = 36 := by
  change Fintype.card (alternatingGroup (Fin 4) × Multiplicative (ZMod 3)) = 36
  rw [Fintype.card_prod, exA4_card, Fintype.card_multiplicative, ZMod.card]

/-- `|D₁₈ × C₂| = 18 · 2 = 36`。 -/
theorem exD18C2_card : Fintype.card exD18C2 = 36 := by
  change Fintype.card (DihedralGroup 9 × Multiplicative (ZMod 2)) = 36
  rw [Fintype.card_prod, DihedralGroup.card, Fintype.card_multiplicative, ZMod.card]

/-- `A₄ × C₃` 的编码 `≃ Fin 36`。 -/
noncomputable def exA4C3Equiv : exA4C3 ≃ Fin 36 :=
  (Fintype.equivFin exA4C3).trans (finCongr exA4C3_card)

/-- `D₁₈ × C₂` 的编码 `≃ Fin 36`。 -/
noncomputable def exD18C2Equiv : exD18C2 ≃ Fin 36 :=
  (Fintype.equivFin exD18C2).trans (finCongr exD18C2_card)

/-- `A₄` 的交换对数：`144` 个有序对中恰有 `48 = 4·12` 个交换（4 个共轭类）。 -/
theorem exA4_commutingPairs :
    Fintype.card {p : alternatingGroup (Fin 4) × alternatingGroup (Fin 4) //
      Commute p.1 p.2} = 48 := by
  decide

/-- `C₃` 的交换对数：阿贝尔群 `= 3² = 9`。 -/
theorem exC3_commutingPairs :
    Fintype.card {p : Multiplicative (ZMod 3) × Multiplicative (ZMod 3) //
      Commute p.1 p.2} = 9 := by
  decide

/-- `D₁₈` 的交换对数：`324` 个有序对中恰有 `108 = 6·18` 个交换（6 个共轭类）。 -/
theorem exD18_commutingPairs :
    Fintype.card {p : DihedralGroup 9 × DihedralGroup 9 // Commute p.1 p.2} = 108 := by
  decide

/-- `C₂` 的交换对数：阿贝尔群 `= 2² = 4`。 -/
theorem exC2_commutingPairs :
    Fintype.card {p : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) //
      Commute p.1 p.2} = 4 := by
  decide

/-- `A₄ × C₃` 的交换对数 `= 48 · 9 = 432`。 -/
theorem a4c3_commutingPairs :
    Fintype.card {p : exA4C3 × exA4C3 // Commute p.1 p.2} = 432 := by
  show Fintype.card {p : (alternatingGroup (Fin 4) × Multiplicative (ZMod 3)) ×
    (alternatingGroup (Fin 4) × Multiplicative (ZMod 3)) // Commute p.1 p.2} = 432
  rw [exCommutingPairs_prod_card, exA4_commutingPairs, exC3_commutingPairs]

/-- `D₁₈ × C₂` 的交换对数 `= 108 · 4 = 432`。 -/
theorem d18c2_commutingPairs :
    Fintype.card {p : exD18C2 × exD18C2 // Commute p.1 p.2} = 432 := by
  show Fintype.card {p : (DihedralGroup 9 × Multiplicative (ZMod 2)) ×
    (DihedralGroup 9 × Multiplicative (ZMod 2)) // Commute p.1 p.2} = 432
  rw [exCommutingPairs_prod_card, exD18_commutingPairs, exC2_commutingPairs]

/-- `G = A₄ × C₃` 群表的交换四元组计数：`36² · 432 = 559872 = 12 · 36³`。 -/
theorem a4c3_commCount :
    commCount (Latin.ofGroup 36 exA4C3 exA4C3Equiv) = 559872 := by
  rw [Latin.commCount_ofGroup 36 exA4C3 exA4C3Equiv, a4c3_commutingPairs]
  norm_num

/-- `H = D₁₈ × C₂` 群表的交换四元组计数：`36² · 432 = 559872 = 12 · 36³`。 -/
theorem d18c2_commCount :
    commCount (Latin.ofGroup 36 exD18C2 exD18C2Equiv) = 559872 := by
  rw [Latin.commCount_ofGroup 36 exD18C2 exD18C2Equiv, d18c2_commutingPairs]
  norm_num

/-- **§D1 的计数碰撞**：`A₄ × C₃` 与 `D₁₈ × C₂` 的交换四元组计数完全相同（`p = 1/3`）。 -/
theorem d1_same_p :
    commCount (Latin.ofGroup 36 exA4C3 exA4C3Equiv) =
      commCount (Latin.ofGroup 36 exD18C2 exD18C2Equiv) := by
  rw [a4c3_commCount, d18c2_commCount]

/-- `p = 1/3` 的整数形式：两张表的计数都满足 `3 · commCount = 36⁴`。 -/
theorem d1_p_third :
    3 * commCount (Latin.ofGroup 36 exA4C3 exA4C3Equiv) = 36 ^ 4 ∧
      3 * commCount (Latin.ofGroup 36 exD18C2 exD18C2Equiv) = 36 ^ 4 := by
  rw [a4c3_commCount, d18c2_commCount]
  constructor <;> norm_num

/-! ## 7. §C2a 的条件算术分层（外部下界只作显式假设） -/

/-- §C2a 的纯自然数分层：若外部 Alder–Strassen 下界以
`R + k ≥ 2N` 的形式作为**假设**给出（`k` 为共轭类数，`R` 为精确复秩），
则交换四元组计数 `C = kN³` 与秩满足 `N³R + C ≥ 2N⁴`。
注意：真正的下界 `R(T_G) ≥ 2N − k = N(2 − p)` 来自外部经典定理，
本定理只做它的自然数等价整理，不声称已机检该外部定理。 -/
theorem c2a_rank_lower (N k R : ℕ) (_hN : 0 < N) (hAS : 2 * N ≤ R + k) :
    N ^ 3 * R + k * N ^ 3 ≥ 2 * N ^ 4 := by
  calc N ^ 3 * R + k * N ^ 3 = N ^ 3 * (R + k) := by ring
    _ ≥ N ^ 3 * (2 * N) := Nat.mul_le_mul_left _ hAS
    _ = 2 * N ^ 4 := by ring

/-- §C2a 的计数形式：若单张表的交换计数为 `C = kN³`，则上面的算术分层可写成
`N³R + C ≥ 2N⁴`（`C` 由 `k` 给出；外部假设同上）。 -/
theorem c2a_rank_lower_count (N k R : ℕ) (_hN : 0 < N) (hAS : 2 * N ≤ R + k)
    (C : ℕ) (hC : C = k * N ^ 3) : N ^ 3 * R + C ≥ 2 * N ^ 4 := by
  rw [hC]
  calc N ^ 3 * R + k * N ^ 3 = N ^ 3 * (R + k) := by ring
    _ ≥ N ^ 3 * (2 * N) := Nat.mul_le_mul_left _ hAS
    _ = 2 * N ^ 4 := by ring

/-- §D1 中相同下界 `2·36 − 12 = 60` 的自然数计算。 -/
theorem d1_lower_bound : 2 * 36 - 12 = 60 := by
  norm_num

/-- **§D1 的秩分离（条件）**：`H = D₁₈ × C₂` 只有一、二维块，上界 `4 + 8·7 = 60`
且与 C2a 下界相遇；`G = A₄ × C₃` 含三维块，由外部 Pospelov 定理 7 得 `R(T_G) ≥ 61`。
本定理把 Pospelov 结论写成显式假设 `hpospelov`，只做 `60 < R_G` 的算术整理；
不声称已机检 Pospelov 定理，也不声称 `R(T_G)` 的精确值（`61` 只是下界）。 -/
theorem d1_rank_separation (RG RH : ℕ) (hH : RH = 4 + 8 * 7) (hpospelov : 61 ≤ RG) :
    RH < RG := by
  rw [hH] at *
  omega

/-- 参考行无关性：对任意拉丁表 `L` 与两个参考行 `o o'`，
`Q'_x = P_x P_{o'}⁻¹ = (P_x P_o⁻¹)(P_{o'} P_o⁻¹)⁻¹` 与 `Q` 族只差同一个置换的共轭；
对复合的封闭性在共轭下保持（`isoQ_conj_closed`），故「更换参考行不改变
`group_isotope_test` 的结论」。这里只对 `o = 0` 机检（见 `group_isotope_test`），
其余情形由上述共轭关系给出。 -/
theorem isoQ_change_reference {N : ℕ} (L : Latin N) (o o' x : Fin N) :
    exIsoQ L o' x = exIsoQ L o x * (exIsoQ L o o')⁻¹ := by
  simp only [exIsoQ, mul_inv_rev]
  group

/-- 共轭保持同位作用的复合封闭性：若 `Q` 族在复合下封闭，则共轭后的族也封闭。 -/
theorem isoQ_conj_closed {N : ℕ} {Q : Fin N → Equiv.Perm (Fin N)}
    (hcl : ∀ x y : Fin N, ∃ t : Fin N, Q x * Q y = Q t)
    (γ : Equiv.Perm (Fin N)) (x y : Fin N) :
    ∃ t : Fin N, (γ * Q x * γ⁻¹) * (γ * Q y * γ⁻¹) = γ * Q t * γ⁻¹ := by
  obtain ⟨t, ht⟩ := hcl x y
  refine ⟨t, ?_⟩
  rw [← ht]
  group

end MathlibEnv.V5
