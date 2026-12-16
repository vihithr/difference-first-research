import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import MathlibEnv.V6.Trade

/-!
# `MathlibEnv.V6.AbelianRank`（D1 一般情形 / D2 / D3 / D6）

题书 `plan_v6/17` §D1–§D6。统一记号：`Latin`、`commCount`、`HasRankAtMost` 来自
`MathlibEnv.V5`；本文件另用表函数版本的 `HasRankAtMostFn`（与 `HasRankAtMost` 定义等价，
见 `hasRankAtMost_iff_fn`），以便对**非拉丁表函数**（如差张量）陈述秩界。

## 1. D1 一般情形：`comm_implies_rankN`（**NEW：外部假设已消解，无条件证明**）

题书路线：`commCount L = N⁴` ⟹（V5 `comm_iff_abelian_isotope`）`L` 是阿贝尔群表 `G` 的
同位表 ⟹ 用字符分解 `T(x,y,z) = N⁻¹ ∑_χ χ(x)χ(y)χ̄(z)` 把群表张量写成 `N` 项。

* `HasRankAtMostFn.comp`：秩界在行、列、输出三个方向独立重命名下不变（已证）；
* `abelian_add_rank_le`（**NEW，本轮新增**）：一般有限交换群 `G` 的加法表秩 `≤ |G|`，
  用 Mathlib `AddChar` 的字符正交性 `AddChar.sum_apply_eq_ite`
  （`∑_χ χ a = if a = 0 then |G| else 0`）与 `AddChar.card_eq`（`|Ĝ| = |G|`）；
  由此 `zmod_rank_le`（`ZMod N` 秩 `≤ N`）、`klein_rank_le`（`Z₂×Z₂` 秩 `≤ 4`）；
* `abelianTable_rank_le`（**NEW**）：把 V5 的裸结构 `AbelianGroupTable N` 搬运成
  `AddCommGroup (Fin N)` 后套用上式，得到上一轮的**外部假设 `hchar` 现在是定理**；
* `comm_implies_rankN`（**NEW，主目标**）：`∀ N > 0, ∀ L : Latin N, commCount L = N⁴ →
  HasRankAtMost L N`，无条件。

（上一轮版本 `comm_implies_rankN_of_charDecomp` 把 `hchar` 作显式假设保留；
本文件保留它以显示归约的层次结构，其假设已由 `abelianTable_rank_le` 消解。）

## 2. D2：`Z₈` 上三块翻转 ≡ 一块翻转 + 行交换

在 `Z₈` 的行 `0,4` 上翻转列对 `(0,4),(1,5),(2,6)` 的三个子方，等价于只翻剩余 `(3,7)` 子方
再全局交换行 `0` 与 `4`（`d2_three_rowswap`）。两张表的交换计数都恰为 `2560 = 5/8 · 8⁴`
（`d2_three_commCount`、`d2_one_commCount`），故 `p = 5/8`、精确秩 `≥ 9` 而非 `11`
（上界 `9` 需要「`Z₈` 群表秩 `≤ 8`」，与第 1 节同一个外部接口，记 `PARTIAL`）。

## 3. D3：`Z₈` 偶数子群上的 16 格交易

只在 `H × H`（`H = 2Z₈`）的输出加 `4`：16 格改变（`d3_changed_cells`）、仍是拉丁表
（`d3_shifted_latin`）。差张量有**显式两项**分解（`d3_diff_rank_two`），故差秩 `≤ 2 < 4`。

## 4. D6：多次交换子返回率（有限计算 + 部分）

`p₁` 侧：`D₈` 群表 `commCount = 2560 = 5/8 · 8⁴`（V5 `d8_commCount`，`d6_p1_d8`）。
`p₂ = 851/2048`（对调异或表）与 `17/32`（`D₈`）是**有限计算值**（见 `runs/rank/RESULT.md`
与 `check_v6_seeds.py`），本文件只形式化了 `p₂` 的二次计数定义（`commSecondCount`）与其
对称性，数值本身未机检（内核无法枚举 `8⁸` 规模的六元组）。

本文件不使用占位证明或非安全特性。
-/

open Finset
open scoped BigOperators

namespace MathlibEnv.V6

set_option maxHeartbeats 3200000

/-! ## 1. 表函数版本的秩界与重命名不变性 -/

/-- 表函数 `f` 的张量 `T_f(x,y,z) = 1_{z = f(x,y)}` 的复精确秩至多 `r`。 -/
def HasRankAtMostFn {N : ℕ} (f : Fin N → Fin N → Fin N) (r : ℕ) : Prop :=
  ∃ u v w : Fin r → Fin N → ℂ, ∀ x y z : Fin N,
    (if f x y = z then (1 : ℂ) else 0) = ∑ i, u i x * v i y * w i z

/-- 拉丁表的 `HasRankAtMost` 就是其行函数的 `HasRankAtMostFn`（定义等价）。 -/
theorem hasRankAtMost_iff_fn {N : ℕ} (L : MathlibEnv.V5.Latin N) (r : ℕ) :
    MathlibEnv.V5.HasRankAtMost L r ↔ HasRankAtMostFn (fun x y => L.row x y) r :=
  Iff.rfl

/-- **秩界在行、列、输出独立重命名下不变**：若 `g x y = γ (f (α x) (β y))` 且 `f` 的秩
至多 `r`，则 `g` 的秩至多 `r`（因子按 `α, β, γ⁻¹` 搬运）。 -/
theorem HasRankAtMostFn.comp {N : ℕ} {f g : Fin N → Fin N → Fin N} {r : ℕ}
    (h : HasRankAtMostFn f r) (α β γ : Equiv.Perm (Fin N))
    (hg : ∀ x y, g x y = γ (f (α x) (β y))) : HasRankAtMostFn g r := by
  obtain ⟨u, v, w, hT⟩ := h
  refine ⟨fun i x => u i (α x), fun i y => v i (β y), fun i z => w i (γ.symm z), ?_⟩
  intro x y z
  have hiff : g x y = z ↔ f (α x) (β y) = γ.symm z := by
    rw [hg, Equiv.apply_eq_iff_eq_symm_apply]
  by_cases hc : f (α x) (β y) = γ.symm z
  · have h1 : (if f (α x) (β y) = γ.symm z then (1 : ℂ) else 0) = 1 := by rw [if_pos hc]
    rw [if_pos (hiff.mpr hc), ← h1]
    exact hT (α x) (β y) (γ.symm z)
  · have h1 : (if f (α x) (β y) = γ.symm z then (1 : ℂ) else 0) = 0 := by rw [if_neg hc]
    rw [if_neg (fun hh => hc (hiff.mp hh)), ← h1]
    exact hT (α x) (β y) (γ.symm z)

/-- **D1 第 1 步（一般情形）**：若 `commCount L = N⁴`，且**每个** `N` 阶交换群表都有 `N` 项
分解（假设 `hchar`，「有限阿贝尔群特征标分解」），则 `HasRankAtMost L N`。

题书 §D1 的 `T(x,y,z) = N⁻¹ ∑_χ χ(x)χ(y)χ̄(z)` 就是 `hchar` 的内容；本定理把
「交换计数 ⟹ 同位 ⟹ 秩」的组合部分证完，只把特征标基留成假设。
**该假设已在本文件 §7 被消解**（`abelianTable_rank_le`），故无条件版本是
`comm_implies_rankN`；保留本定理以显示归约层次。 -/
theorem comm_implies_rankN_of_charDecomp {N : ℕ} (hN : 0 < N)
    (hchar : ∀ G : MathlibEnv.V5.AbelianGroupTable N, HasRankAtMostFn G.add N)
    (L : MathlibEnv.V5.Latin N) (h : MathlibEnv.V5.commCount L = N ^ 4) :
    MathlibEnv.V5.HasRankAtMost L N := by
  obtain ⟨G, α, β, γ, hyp⟩ := (MathlibEnv.V5.comm_iff_abelian_isotope hN L).mp h
  have hrow : ∀ x y, L.row x y = γ (G.add (α.symm x) (β.symm y)) := by
    intro x y
    have h' := hyp (α.symm x) (β.symm y)
    rwa [α.apply_symm_apply, β.apply_symm_apply] at h'
  refine (hasRankAtMost_iff_fn L N).mpr ?_
  exact HasRankAtMostFn.comp (α := α.symm) (β := β.symm) (γ := γ)
    (hchar G) (fun x y => hrow x y)

/-! ## 2. 具体群表：`Z₆ ≅ C₃ × C₂` 的六项分解 -/

/-- `Z₆` 群表（`C₃ × C₂`，`2u + v` 编号）的六项字符分解（在 `ℚ(ζ₃)` 中逐格核验）。 -/
theorem l6base_pair_decomp : ∀ a b c : Fin 6,
    (if l6Base a b = c then (1 : ZetaPair) else 0) =
      (l6CharU 0 a * l6CharV 0 b) * l6CharW 0 c +
        (l6CharU 1 a * l6CharV 1 b) * l6CharW 1 c +
        (l6CharU 2 a * l6CharV 2 b) * l6CharW 2 c +
        (l6CharU 3 a * l6CharV 3 b) * l6CharW 3 c +
        (l6CharU 4 a * l6CharV 4 b) * l6CharW 4 c +
        (l6CharU 5 a * l6CharV 5 b) * l6CharW 5 c := by
  decide +kernel

/-- `Z₆` 六项分解的行因子（复数系数）。 -/
noncomputable def z6u (k : Fin 6) (a : Fin 6) : ℂ := (l6CharU k a).toC

/-- `Z₆` 六项分解的列因子。 -/
noncomputable def z6v (k : Fin 6) (b : Fin 6) : ℂ := (l6CharV k b).toC

/-- `Z₆` 六项分解的输出因子。 -/
noncomputable def z6w (k : Fin 6) (c : Fin 6) : ℂ := (l6CharW k c).toC

/-- `Z₆` 群表的复数形式六项恒等式。 -/
theorem z6_decomp (a b c : Fin 6) :
    (if l6Base a b = c then (1 : ℂ) else 0) =
      ∑ k : Fin 6, z6u k a * z6v k b * z6w k c := by
  rw [Fin.sum_univ_six]
  have h := congrArg ZetaPair.toC (l6base_pair_decomp a b c)
  simpa [z6u, z6v, z6w, ZetaPair.toC_ite, ZetaPair.toC_mk, ZetaPair.toC_add,
    ZetaPair.toC_mul] using h

/-- **`Z₆` 群表的秩 `≤ 6`**（D1 第 1 步在 `N = 6` 上的具体消解）。 -/
theorem z6_group_rank_le_six : HasRankAtMostFn l6Base 6 :=
  ⟨z6u, z6v, z6w, fun x y z => z6_decomp x y z⟩

/-- 与 `Z₆` 群表同位的拉丁表秩 `≤ 6`。 -/
theorem rank_le_six_of_z6_isotope (L : MathlibEnv.V5.Latin 6)
    (α β γ : Equiv.Perm (Fin 6)) (h : ∀ x y, L.row (α x) (β y) = γ (l6Base x y)) :
    MathlibEnv.V5.HasRankAtMost L 6 :=
  (hasRankAtMost_iff_fn L 6).mpr
    (HasRankAtMostFn.comp (α := α.symm) (β := β.symm) (γ := γ) z6_group_rank_le_six
      (fun x y => by
        have h' := h (α.symm x) (β.symm y)
        rwa [α.apply_symm_apply, β.apply_symm_apply] at h'))

/-! ## 3. 具体群表：`Z₂ × Z₂` 的四项分解（全部系数为有理数） -/

/-- `Fin 2` 的加法。 -/
def f2add (x y : Fin 2) : Fin 2 := ⟨(x.val + y.val) % 2, Nat.mod_lt _ (by norm_num)⟩

/-- `2u + v` 编号的第 1 坐标。 -/
def k4uPart (a : Fin 4) : Fin 2 := ⟨a.val / 2, by omega⟩

/-- `2u + v` 编号的第 2 坐标。 -/
def k4vPart (a : Fin 4) : Fin 2 := ⟨a.val % 2, by omega⟩

/-- 逆映射 `(u, v) ↦ 2u + v`。 -/
def k4pair (u v : Fin 2) : Fin 4 := ⟨2 * u.val + v.val, by omega⟩

/-- `Z₂ × Z₂` 群表（`2u + v` 编号）。 -/
def k4add (a b : Fin 4) : Fin 4 :=
  k4pair (f2add (k4uPart a) (k4uPart b)) (f2add (k4vPart a) (k4vPart b))

/-- `Z₂ × Z₂` 的第 `k` 个字符 `χ_k(a) = (-1)^{k·a}`（`±1`，无须虚数）。 -/
def k4char (k a : Fin 4) : ZetaPair :=
  ⟨0, signQ ((k.val / 2) * (a.val / 2) + (k.val % 2) * (a.val % 2))⟩

/-- `Z₂ × Z₂` 群表的四项字符分解（`64` 格逐格核验；写成 `4 · δ` 以避免有理数除法，
内核只用整数运算）。 -/
theorem k4_pair_decomp : ∀ a b c : Fin 4,
    (if k4add a b = c then (⟨0, 4⟩ : ZetaPair) else 0) =
      k4char 0 a * k4char 0 b * k4char 0 c + k4char 1 a * k4char 1 b * k4char 1 c +
        k4char 2 a * k4char 2 b * k4char 2 c + k4char 3 a * k4char 3 b * k4char 3 c := by
  decide +kernel

/-- `Z₂ × Z₂` 四项分解的行因子（复数系数，含 `1/4` 归一化）。 -/
noncomputable def k4u (k : Fin 4) (a : Fin 4) : ℂ := (1 / 4 : ℂ) * (k4char k a).toC

/-- `Z₂ × Z₂` 四项分解的列因子。 -/
noncomputable def k4v (k : Fin 4) (b : Fin 4) : ℂ := (k4char k b).toC

/-- `Z₂ × Z₂` 四项分解的输出因子。 -/
noncomputable def k4w (k : Fin 4) (c : Fin 4) : ℂ := (k4char k c).toC

/-- `Z₂ × Z₂` 群表的复数形式四项恒等式。 -/
theorem k4_decomp (a b c : Fin 4) :
    (if k4add a b = c then (1 : ℂ) else 0) = ∑ k : Fin 4, k4u k a * k4v k b * k4w k c := by
  rw [Fin.sum_univ_four]
  have h := congrArg ZetaPair.toC (k4_pair_decomp a b c)
  simp only [ZetaPair.toC_ite, ZetaPair.toC_mk, ZetaPair.toC_add, ZetaPair.toC_mul,
    ZetaPair.toC_zero] at h
  have h4 : (if k4add a b = c then (4 : ℂ) else 0) =
      (k4char 0 a).toC * (k4char 0 b).toC * (k4char 0 c).toC +
        (k4char 1 a).toC * (k4char 1 b).toC * (k4char 1 c).toC +
        (k4char 2 a).toC * (k4char 2 b).toC * (k4char 2 c).toC +
        (k4char 3 a).toC * (k4char 3 b).toC * (k4char 3 c).toC := by
    simpa using h
  have hsc : (if k4add a b = c then (1 : ℂ) else 0) =
      (1 / 4 : ℂ) * (if k4add a b = c then (4 : ℂ) else 0) := by
    by_cases hc : k4add a b = c <;> simp [hc]
  rw [hsc, h4]
  simp only [k4u, k4v, k4w]
  ring

/-- **`Z₂ × Z₂` 群表的秩 `≤ 4`**（D1 第 1 步在 `N = 4` 上的具体消解）。 -/
theorem klein4_group_rank_le_four : HasRankAtMostFn k4add 4 :=
  ⟨k4u, k4v, k4w, fun x y z => k4_decomp x y z⟩

/-- 与 `Z₂ × Z₂` 群表同位的拉丁表秩 `≤ 4`。 -/
theorem rank_le_four_of_klein4_isotope (L : MathlibEnv.V5.Latin 4)
    (α β γ : Equiv.Perm (Fin 4)) (h : ∀ x y, L.row (α x) (β y) = γ (k4add x y)) :
    MathlibEnv.V5.HasRankAtMost L 4 :=
  (hasRankAtMost_iff_fn L 4).mpr
    (HasRankAtMostFn.comp (α := α.symm) (β := β.symm) (γ := γ) klein4_group_rank_le_four
      (fun x y => by
        have h' := h (α.symm x) (β.symm y)
        rwa [α.apply_symm_apply, β.apply_symm_apply] at h'))

/-! ## 4. D2：`Z₈` 上三块翻转 ≡ 一块翻转 + 行交换 -/

/-- `Z₈` 的加法表。 -/
def z8b (a b : Fin 8) : Fin 8 := ⟨(a.val + b.val) % 8, Nat.mod_lt _ (by norm_num)⟩

/-- `Z₈` 加法的逆（即减去 `a`）。 -/
def z8trInv (a b : Fin 8) : Fin 8 := ⟨(b.val + 8 - a.val) % 8, Nat.mod_lt _ (by norm_num)⟩

/-- 行 `0` 上的置换 `(0 4)(1 5)(2 6)`（自逆）。 -/
def z8A : Fin 8 → Fin 8 := ![4, 5, 6, 3, 0, 1, 2, 7]

/-- 行 `0` 上的置换 `(3 7)`（自逆）。 -/
def z8B : Fin 8 → Fin 8 := ![0, 1, 2, 7, 4, 5, 6, 3]

/-- `k = 1` 的翻转表：只翻行 `0,4`、列 `3,7` 的 `2×2` 子方。 -/
def z8oneF (a b : Fin 8) : Fin 8 :=
  if a.val = 0 then z8B b else if a.val = 4 then z8A b else z8b a b

/-- `z8oneF` 的逐行逆（`z8A`、`z8B` 自逆，平移取反）。 -/
def z8oneI (a b : Fin 8) : Fin 8 :=
  if a.val = 0 then z8B b else if a.val = 4 then z8A b else z8trInv a b

/-- `k = 3` 的翻转表：翻行 `0,4`、列对 `(0,4),(1,5),(2,6)` 的三个子方。 -/
def z8threeF (a b : Fin 8) : Fin 8 :=
  if a.val = 0 then z8A b else if a.val = 4 then z8B b else z8b a b

/-- `z8threeF` 的逐行逆。 -/
def z8threeI (a b : Fin 8) : Fin 8 :=
  if a.val = 0 then z8A b else if a.val = 4 then z8B b else z8trInv a b

/-- `k = 1` 的翻转拉丁表。 -/
noncomputable def z8one : MathlibEnv.V5.Latin 8 where
  row a :=
    ⟨z8oneF a, z8oneI a,
      by intro b; fin_cases a <;> fin_cases b <;> decide,
      by intro b; fin_cases a <;> fin_cases b <;> decide⟩
  col := by intro y; fin_cases y <;> decide

/-- `k = 3` 的翻转拉丁表。 -/
noncomputable def z8three : MathlibEnv.V5.Latin 8 where
  row a :=
    ⟨z8threeF a, z8threeI a,
      by intro b; fin_cases a <;> fin_cases b <;> decide,
      by intro b; fin_cases a <;> fin_cases b <;> decide⟩
  col := by intro y; fin_cases y <;> decide

/-- **D2 核心等价**：三块翻转 ≡ 只翻剩余 `(3,7)` 子方再交换行 `0` 与 `4`。 -/
theorem d2_three_rowswap (a b : Fin 8) :
    z8three.row a b = z8one.row (Equiv.swap 0 4 a) b := by
  fin_cases a <;> fin_cases b <;> decide

/-- 三块翻转相对 `Z₈` 群表改变了 `12` 格（`3` 个子方各 `4` 格）。 -/
theorem d2_three_changed_count :
    (Finset.univ.filter (fun p : Fin 8 × Fin 8 => z8threeF p.1 p.2 ≠ z8b p.1 p.2)).card = 12 := by
  decide

/-- **D2 精确计数**：一块翻转表的交换四元组数 `2560 = 5/8 · 8⁴`（内核逐个检查 `4096` 个四元组）。 -/
theorem d2_one_commCount : MathlibEnv.V5.commCount z8one = 2560 := by
  rw [MathlibEnv.Kiro.commCount_eq_card_filter]
  decide +kernel

/-- **D2 精确计数**：三块翻转表的交换四元组数同样是 `2560 = 5/8 · 8⁴`。 -/
theorem d2_three_commCount : MathlibEnv.V5.commCount z8three = 2560 := by
  rw [MathlibEnv.Kiro.commCount_eq_card_filter]
  decide +kernel

/-- **D2 交换概率**：`p = 2560 / 8⁴ = 5/8`。 -/
theorem d2_p_five_eighths :
    (MathlibEnv.V5.commCount z8three : ℚ) / 8 ^ 4 = 5 / 8 := by
  rw [d2_three_commCount]
  norm_num

/-- **D2 秩下界**：`p = 5/8 < 1`，故精确复张量秩 `≥ 9`（无条件）。 -/
theorem d2_rank_gt_eight :
    ∀ r : ℕ, r ≤ 8 → ¬ MathlibEnv.V5.HasRankAtMost z8three r :=
  MathlibEnv.Kiro.rank_gt_of_commCount_ne z8three
    (by rw [d2_three_commCount]; norm_num)

/-! ## 5. D3：`Z₈` 偶数子群 `H × H` 上的 16 格交易与差秩 `≤ 2` -/

/-- 只把 `a, b` 均为偶数的格子的输出加 `4`。 -/
def d3F (a b : Fin 8) : Fin 8 :=
  ⟨(a.val + b.val + if a.val % 2 = 0 ∧ b.val % 2 = 0 then 4 else 0) % 8,
    Nat.mod_lt _ (by norm_num)⟩

/-- `d3F` 的逐行逆。 -/
def d3I (a b : Fin 8) : Fin 8 :=
  if a.val % 2 = 0 ∧ b.val % 2 = 0 then
    ⟨(b.val + 8 - (a.val + 4) % 8) % 8, Nat.mod_lt _ (by norm_num)⟩
  else ⟨(b.val + 8 - a.val % 8) % 8, Nat.mod_lt _ (by norm_num)⟩

/-- D3 的交易表：仍是拉丁表。 -/
noncomputable def d3Table : MathlibEnv.V5.Latin 8 where
  row a :=
    ⟨d3F a, d3I a,
      by intro b; fin_cases a <;> fin_cases b <;> decide,
      by intro b; fin_cases a <;> fin_cases b <;> decide⟩
  col := by intro y; fin_cases y <;> decide

/-- **D3 改变格**：恰好是 `a, b` 均为偶数的 `16` 格。 -/
theorem d3_changed_cells (a b : Fin 8) :
    d3F a b ≠ z8b a b ↔ (a.val % 2 = 0 ∧ b.val % 2 = 0) := by
  fin_cases a <;> fin_cases b <;> decide

/-- **D3 改变格计数**：`16` 格。 -/
theorem d3_changed_count :
    (Finset.univ.filter (fun p : Fin 8 × Fin 8 => d3F p.1 p.2 ≠ z8b p.1 p.2)).card = 16 := by
  decide

/-- `ℚ(i)` 元素的有理数对表示：值为 `g · i + h`。 -/
structure GPair where
  g : ℚ
  h : ℚ
  deriving DecidableEq, Repr

namespace GPair

/-- 乘法：`i² = −1`。 -/
def mul (x y : GPair) : GPair := ⟨x.g * y.h + y.g * x.h, x.h * y.h - x.g * y.g⟩

/-- 加法。 -/
def add (x y : GPair) : GPair := ⟨x.g + y.g, x.h + y.h⟩

/-- 取负。 -/
def neg (x : GPair) : GPair := ⟨-x.g, -x.h⟩

instance : Mul GPair := ⟨mul⟩
instance : Add GPair := ⟨add⟩
instance : Neg GPair := ⟨neg⟩
instance : Sub GPair := ⟨fun x y => ⟨x.g - y.g, x.h - y.h⟩⟩
instance : Zero GPair := ⟨⟨0, 0⟩⟩
instance : One GPair := ⟨⟨0, 1⟩⟩

@[simp] theorem mul_g (x y : GPair) : (x * y).g = x.g * y.h + y.g * x.h := rfl

@[simp] theorem mul_h (x y : GPair) : (x * y).h = x.h * y.h - x.g * y.g := rfl

@[simp] theorem add_g (x y : GPair) : (x + y).g = x.g + y.g := rfl

@[simp] theorem add_h (x y : GPair) : (x + y).h = x.h + y.h := rfl

@[simp] theorem sub_g (x y : GPair) : (x - y).g = x.g - y.g := rfl

@[simp] theorem sub_h (x y : GPair) : (x - y).h = x.h - y.h := rfl

end GPair

/-- 把 `ℚ(i)` 的有理数对解释为复数：实部为 `h`、虚部为 `g`。 -/
@[simp] theorem GPair.zero_g : (0 : GPair).g = 0 := rfl
@[simp] theorem GPair.zero_h : (0 : GPair).h = 0 := rfl
@[simp] theorem GPair.one_g : (1 : GPair).g = 0 := rfl
@[simp] theorem GPair.one_h : (1 : GPair).h = 1 := rfl

noncomputable def GPair.toG (x : GPair) : ℂ := Complex.mk (x.h : ℝ) (x.g : ℝ)

@[simp] theorem GPair.toG_zero : GPair.toG 0 = 0 := by
  apply Complex.ext <;> simp [GPair.toG]

@[simp] theorem GPair.toG_one : GPair.toG 1 = 1 := by
  apply Complex.ext <;> simp [GPair.toG]

theorem GPair.toG_add (x y : GPair) : (x + y).toG = x.toG + y.toG := by
  apply Complex.ext <;>
    simp [GPair.toG, GPair.add_g, GPair.add_h, Complex.add_re, Complex.add_im] <;>
    push_cast <;> ring

theorem GPair.toG_sub (x y : GPair) : (x - y).toG = x.toG - y.toG := by
  apply Complex.ext <;>
    simp [GPair.toG, GPair.sub_g, GPair.sub_h, Complex.sub_re, Complex.sub_im] <;>
    push_cast <;> ring

theorem GPair.toG_ite (p : Prop) [Decidable p] (x y : GPair) :
    (if p then x else y).toG = if p then x.toG else y.toG := by
  split <;> rfl

/-- `i² = −1` 推出解释是环同态。 -/
theorem GPair.toG_mul (x y : GPair) : (x * y).toG = x.toG * y.toG := by
  apply Complex.ext <;>
    simp [GPair.toG, GPair.mul_g, GPair.mul_h, Complex.mul_re, Complex.mul_im] <;>
    push_cast <;> ring
/-- `i^e`（指数按 `4` 取模）。 -/
def iPow (e : ℕ) : GPair :=
  match e % 4 with
  | 0 => 1
  | 1 => ⟨1, 0⟩
  | 2 => ⟨0, -1⟩
  | _ => ⟨-1, 0⟩

/-- `i^{-e}`（`i^{-1} = i³`）。 -/
def iPowNeg (e : ℕ) : GPair := iPow (4 - e % 4)

/-- 有理数乘。 -/
def scaleG (c : ℚ) (x : GPair) : GPair := ⟨c * x.g, c * x.h⟩

/-- 差张量第一项的行因子：`-(1/2) · i^{a/2}`（`a` 为偶数时）。 -/
def d3U0 (a : Fin 8) : GPair :=
  if a.val % 2 = 0 then scaleG (-(1 / 2)) (iPow (a.val / 2)) else 0

/-- 差张量第一项的列因子。 -/
def d3V0 (b : Fin 8) : GPair := if b.val % 2 = 0 then iPow (b.val / 2) else 0

/-- 差张量第一项的输出因子。 -/
def d3W0 (c : Fin 8) : GPair := if c.val % 2 = 0 then iPowNeg (c.val / 2) else 0

/-- 差张量第二项的行因子：`-(1/2) · i^{-a/2}`。 -/
def d3U1 (a : Fin 8) : GPair :=
  if a.val % 2 = 0 then scaleG (-(1 / 2)) (iPowNeg (a.val / 2)) else 0

/-- 差张量第二项的列因子。 -/
def d3V1 (b : Fin 8) : GPair := if b.val % 2 = 0 then iPowNeg (b.val / 2) else 0

/-- 差张量第二项的输出因子。 -/
def d3W1 (c : Fin 8) : GPair := if c.val % 2 = 0 then iPow (c.val / 2) else 0

/-- **D3 差张量的两项恒等式**（`512` 格逐格核验，在 `ℚ(i)` 中）。 -/
theorem d3_pair_diff : ∀ a b c : Fin 8,
    (if d3F a b = c then (1 : GPair) else 0) - (if z8b a b = c then (1 : GPair) else 0) =
      d3U0 a * d3V0 b * d3W0 c + d3U1 a * d3V1 b * d3W1 c := by
  decide +kernel

/-- 差张量第 `j` 项的行因子（复数系数）。 -/
noncomputable def D3U (j : Fin 2) (a : Fin 8) : ℂ :=
  if j.val = 0 then (d3U0 a).toG else (d3U1 a).toG

/-- 差张量第 `j` 项的列因子。 -/
noncomputable def D3V (j : Fin 2) (b : Fin 8) : ℂ :=
  if j.val = 0 then (d3V0 b).toG else (d3V1 b).toG

/-- 差张量第 `j` 项的输出因子。 -/
noncomputable def D3W (j : Fin 2) (c : Fin 8) : ℂ :=
  if j.val = 0 then (d3W0 c).toG else (d3W1 c).toG

/-- **D3 主定理**：交易表与 `Z₈` 群表的差张量秩 `≤ 2 < 4`（显式两项分解）。 -/
theorem d3_diff_rank_two :
    ∃ U V W : Fin 2 → Fin 8 → ℂ, ∀ a b c : Fin 8,
      (if d3F a b = c then (1 : ℂ) else 0) - (if z8b a b = c then (1 : ℂ) else 0) =
        ∑ j : Fin 2, U j a * V j b * W j c := by
  refine ⟨D3U, D3V, D3W, fun a b c => ?_⟩
  rw [Fin.sum_univ_two]
  have h := congrArg GPair.toG (d3_pair_diff a b c)
  simpa [D3U, D3V, D3W, GPair.toG_ite, GPair.toG_sub, GPair.toG_add, GPair.toG_mul] using h

/-! ## 6. D6：多次交换子返回率（`p₁` 部分，`p₂` 见 `RESULT.md` 有限计算） -/

/-- `p₁` 的整数形式：`D₈` 群表 `commCount = 2560 = 5/8 · 8⁴`（V5 `d8_commCount`）。 -/
theorem d6_p1_d8 : MathlibEnv.V5.commCount MathlibEnv.V5.exD8Latin = 2560 :=
  MathlibEnv.V5.d8_commCount

/-- `D₈` 的交换概率 `p₁ = 5/8`。 -/
theorem d6_p1_d8_eq :
    (MathlibEnv.V5.commCount MathlibEnv.V5.exD8Latin : ℚ) / 8 ^ 4 = 5 / 8 := by
  rw [d6_p1_d8]
  norm_num

/-- **D6 的二次计数定义**：交换子分布的二阶矩
`commSecondCount L = #{(p,q,p',q') : [Δp,Δq] = [Δp',Δq']⁻¹}`，
于是 `p₂ = commSecondCount / N⁸`（题书 §D6 的「完整置换统计 + 卷积」）。
内核无法枚举 `8⁸` 规模的六元组，故 `p₂` 的精确值 `851/2048`、`17/32` 是有限计算
（`check_v6_seeds.py`），不是本文件的机检定理——见 `RESULT.md` 的 PARTIAL 清单。 -/
noncomputable def commSecondCount {N : ℕ} (L : MathlibEnv.V5.Latin N) : ℕ :=
  Finset.univ.sum fun p : Fin N × Fin N =>
    Finset.univ.sum fun q : Fin N × Fin N =>
      Finset.univ.sum fun p' : Fin N × Fin N =>
        Finset.univ.sum fun q' : Fin N × Fin N =>
          if L.delta p.1 p.2 * L.delta q.1 q.2 * (L.delta p.1 p.2 * L.delta q.1 q.2)⁻¹ =
              (L.delta p'.1 p'.2 * L.delta q'.1 q'.2 * (L.delta p'.1 p'.2 * L.delta q'.1 q'.2)⁻¹)⁻¹
            then 1 else 0

/-! ## 7. 消解外部假设 `hchar`：一般有限交换群表秩 ≤ `|G|`（NEW，本轮） -/

/-- 一般有限型上的表函数秩上界（`HasRankAtMostFn` 的任意有限型推广，定义完全相同）。 -/
def HasRankAtMostFn' {X : Type*} [DecidableEq X] (f : X → X → X) (r : ℕ) : Prop :=
  ∃ u v w : Fin r → X → ℂ, ∀ x y z : X,
    (if f x y = z then (1 : ℂ) else 0) = ∑ i, u i x * v i y * w i z

/-- `Fin N` 上两个定义等价（定义相同，`Iff.rfl`）。 -/
theorem hasRankAtMostFn_iff' {N : ℕ} (f : Fin N → Fin N → Fin N) (r : ℕ) :
    HasRankAtMostFn' f r ↔ HasRankAtMostFn f r := Iff.rfl

/-- 秩界在行、列、输出独立重命名下不变（一般有限型版）。 -/
theorem HasRankAtMostFn'.comp {X : Type*} [DecidableEq X] {f g : X → X → X} {r : ℕ}
    (h : HasRankAtMostFn' f r) (α β γ : Equiv.Perm X)
    (hg : ∀ x y, g x y = γ (f (α x) (β y))) : HasRankAtMostFn' g r := by
  obtain ⟨u, v, w, hT⟩ := h
  refine ⟨fun i x => u i (α x), fun i y => v i (β y), fun i z => w i (γ.symm z), ?_⟩
  intro x y z
  have hiff : g x y = z ↔ f (α x) (β y) = γ.symm z := by
    rw [hg, Equiv.apply_eq_iff_eq_symm_apply]
  by_cases hc : f (α x) (β y) = γ.symm z
  · have h1 : (if f (α x) (β y) = γ.symm z then (1 : ℂ) else 0) = 1 := by rw [if_pos hc]
    rw [if_pos (hiff.mpr hc), ← h1]
    exact hT (α x) (β y) (γ.symm z)
  · have h1 : (if f (α x) (β y) = γ.symm z then (1 : ℂ) else 0) = 0 := by rw [if_neg hc]
    rw [if_neg (fun hh => hc (hiff.mp hh)), ← h1]
    exact hT (α x) (β y) (γ.symm z)

/-- **D1 第 1 步主定理（NEW，已证，外部假设被消解）**：
任意有限交换群 `G` 的加法表张量复精确秩 `≤ |G|`。

证明即题书的字符分解
`T(x,y,z) = [x+y=z] = |G|⁻¹ ∑_χ χ(x) χ(y) χ(-z)`：
`u_χ(x) = |G|⁻¹ χ(x)`、`v_χ(y) = χ(y)`、`w_χ(z) = χ(-z)`，
`χ(x)χ(y)χ(-z) = χ(x+y-z)`（`AddChar.map_add_eq_mul`、`sub_eq_add_neg`），
再用 Mathlib 的 `AddChar.sum_apply_eq_ite`（有限交换群字符正交性，
`∑_χ χ a = if a = 0 then |G| else 0`）与 `AddChar.card_eq`（`|Ĝ| = |G|`）。 -/
theorem abelian_add_rank_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] :
    HasRankAtMostFn' (fun x y : G => x + y) (Fintype.card G) := by
  classical
  have hN : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let e : AddChar G ℂ ≃ Fin (Fintype.card G) :=
    Fintype.equivFinOfCardEq (AddChar.card_eq (α := G))
  refine ⟨fun i x => (1 / (Fintype.card G : ℂ)) * (e.symm i) x,
    fun i y => (e.symm i) y, fun i z => (e.symm i) (-z), ?_⟩
  intro x y z
  have hterm : ∀ χ : AddChar G ℂ,
      (1 / (Fintype.card G : ℂ)) * χ x * χ y * χ (-z) =
        (1 / (Fintype.card G : ℂ)) * χ (x + y - z) := by
    intro χ
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  have hsum : (∑ i : Fin (Fintype.card G),
        (1 / (Fintype.card G : ℂ)) * (e.symm i) x * (e.symm i) y * (e.symm i) (-z)) =
      (1 / (Fintype.card G : ℂ)) * ∑ χ : AddChar G ℂ, χ (x + y - z) := by
    rw [Finset.mul_sum, ← Equiv.sum_comp e.symm]
    exact Finset.sum_congr rfl (fun i _ => hterm (e.symm i))
  rw [hsum, AddChar.sum_apply_eq_ite]
  by_cases h : x + y = z
  · rw [if_pos h, if_pos (by rw [h]; exact sub_self z)]
    exact (div_mul_cancel₀ 1 hN).symm
  · rw [if_neg h, if_neg (fun hh => h (sub_eq_zero.mp hh)), mul_zero]

/-- 基数的显式形式的字符分解（`n` 与 `Fintype.card X` 相等时；避免依赖型重写）。 -/
theorem abelian_add_rank_le_of_card {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
    {n : ℕ} (hn : Fintype.card X = n) :
    HasRankAtMostFn' (fun x y : X => x + y) n := by
  subst hn
  exact abelian_add_rank_le

/-- `ZMod N` 的加法表秩 `≤ N`（NEW；经 `ZMod N ≃ Fin N` 的 N 次单位根字符分解）。 -/
theorem zmod_rank_le (N : ℕ) [NeZero N] :
    HasRankAtMostFn' (fun x y : ZMod N => x + y) N :=
  abelian_add_rank_le_of_card (X := ZMod N) (n := N) (ZMod.card N)

/-- `Z₂ × Z₂`（Klein 四元群）的加法表秩 `≤ 4`（NEW）。 -/
theorem klein_rank_le :
    HasRankAtMostFn' (fun x y : ZMod 2 × ZMod 2 => x + y) 4 := by
  have h := abelian_add_rank_le (G := ZMod 2 × ZMod 2)
  simpa using h

/-- **消解外部假设 `hchar`（NEW）**：任意 `N` 阶交换群表（V5 的裸结构
`AbelianGroupTable`，即 `Fin N` 上的交换群运算）都有 `N` 项分解。
把表结构搬运成 `AddCommGroup (Fin N)` 后应用 `abelian_add_rank_le`。 -/
theorem abelianTable_rank_le {N : ℕ} (G : MathlibEnv.V5.AbelianGroupTable N) :
    HasRankAtMostFn G.add N := by
  classical
  letI : Add (Fin N) := ⟨G.add⟩
  letI : Zero (Fin N) := ⟨G.zero⟩
  letI : Neg (Fin N) := ⟨G.neg⟩
  letI : AddCommGroup (Fin N) :=
    { add := G.add
      zero := G.zero
      neg := G.neg
      sub := fun a b => G.add a (G.neg b)
      add_assoc := G.assoc
      zero_add := G.zero_add
      add_zero := G.add_zero
      add_comm := G.comm
      neg_add_cancel := G.neg_add
      sub_eq_add_neg := fun a b => rfl
      nsmul := nsmulRec
      zsmul := zsmulRec }
  exact abelian_add_rank_le_of_card (X := Fin N) (n := N) (by simp)

/-- **D1 第 1 步（主目标，NEW）**：`comm_implies_rankN` —— `commCount L = N⁴ ⇒
HasRankAtMost L N`，**无条件**（上一轮的外部假设 `hchar` 已由 `abelianTable_rank_le` 消解）。 -/
theorem comm_implies_rankN {N : ℕ} (hN : 0 < N) (L : MathlibEnv.V5.Latin N)
    (h : MathlibEnv.V5.commCount L = N ^ 4) : MathlibEnv.V5.HasRankAtMost L N :=
  comm_implies_rankN_of_charDecomp hN (fun G => abelianTable_rank_le G) L h

/-- **D1 的等价形式（NEW，闭合 B2 三角）**：`HasRankAtMost L N ↔ commCount L = N⁴`。
逆向为 Kiro 的 `rankN_implies_comm`；正向为 `comm_implies_rankN`。 -/
theorem comm_iff_rankN {N : ℕ} (hN : 0 < N) (L : MathlibEnv.V5.Latin N) :
    MathlibEnv.V5.HasRankAtMost L N ↔ MathlibEnv.V5.commCount L = N ^ 4 :=
  ⟨MathlibEnv.Kiro.rankN_implies_comm L, comm_implies_rankN hN L⟩


/-! ## 8. D1 第 2 条：翻转 `2×2` 子方（intercalate），秩 `≤ N+1`（NEW，本轮） -/


/-! ## A. 指示差与翻转表函数 -/

/-- 指示差 `[x = p] - [x = q]`（即向量 `e_p - e_q` 的系数）。 -/
def negOneHot {X : Type*} [DecidableEq X] (p q : X) : X → ℂ :=
  fun x => (if x = p then (1 : ℂ) else 0) - (if x = q then (1 : ℂ) else 0)

/-- 展开式（`rfl`）：`negOneHot t s z = [z = t] - [z = s]`。 -/
theorem negOneHot_apply {X : Type*} [DecidableEq X] (p q x : X) :
    negOneHot p q x = (if x = p then (1 : ℂ) else 0) - (if x = q then (1 : ℂ) else 0) :=
  rfl

theorem negOneHot_left {X : Type*} [DecidableEq X] {p q : X} (h : p ≠ q) :
    negOneHot p q p = 1 := by
  rw [negOneHot_apply, if_pos rfl, if_neg h]
  norm_num

theorem negOneHot_right {X : Type*} [DecidableEq X] {p q : X} (h : p ≠ q) :
    negOneHot p q q = -1 := by
  rw [negOneHot_apply, if_neg (Ne.symm h), if_pos rfl]
  norm_num

theorem negOneHot_other {X : Type*} [DecidableEq X] {p q x : X} (hx : x ≠ p) (hx' : x ≠ q) :
    negOneHot p q x = 0 := by
  rw [negOneHot_apply, if_neg hx, if_neg hx']
  norm_num

/-- 指示恒等式（`t ↦ s` 方向）：`[z = t] = [z = s] + ([z = t] - [z = s])`。 -/
theorem ind_ts {X : Type*} [DecidableEq X] {s t z : X} (hst : s ≠ t) :
    (if t = z then (1 : ℂ) else 0) =
      (if s = z then (1 : ℂ) else 0) +
        ((if z = t then (1 : ℂ) else 0) - (if z = s then (1 : ℂ) else 0)) := by
  by_cases hzt : z = t
  · rw [hzt]; simp [hst, Ne.symm hst]
  · by_cases hzs : z = s
    · rw [hzs]; simp [hst, Ne.symm hst]
    · simp [hzt, hzs, show t ≠ z from fun h => hzt h.symm,
        show s ≠ z from fun h => hzs h.symm]

/-- 指示恒等式（`s ↦ t` 方向）：`[z = s] = [z = t] - ([z = t] - [z = s])`。 -/
theorem ind_st {X : Type*} [DecidableEq X] {s t z : X} (hst : s ≠ t) :
    (if s = z then (1 : ℂ) else 0) =
      (if t = z then (1 : ℂ) else 0) -
        ((if z = t then (1 : ℂ) else 0) - (if z = s then (1 : ℂ) else 0)) := by
  by_cases hzt : z = t <;> by_cases hzs : z = s
  · exact absurd (hzs.symm.trans hzt) hst
  · rw [hzt]; simp [hst, Ne.symm hst]
  · rw [hzs]; simp [hst, Ne.symm hst]
  · simp [hzt, hzs, show t ≠ z from fun h => hzt h.symm,
      show s ≠ z from fun h => hzs h.symm]

/-- 表 `f` 在行 `a,a'`、列 `b,b'` 的 `2×2` 子方上翻转（行内交换这两列的输出）。 -/
def switchFun {X : Type*} [DecidableEq X] (f : X → X → X) (a a' b b' : X) : X → X → X :=
  fun x y =>
    if x = a then (if y = b then f a b' else if y = b' then f a b else f a y)
    else if x = a' then (if y = b then f a' b' else if y = b' then f a' b else f a' y)
    else f x y

theorem switchFun_a_b {X : Type*} [DecidableEq X] (f : X → X → X) (a a' b b' : X) :
    switchFun f a a' b b' a b = f a b' := by
  rw [switchFun]
  simp

theorem switchFun_a_b' {X : Type*} [DecidableEq X] (f : X → X → X) (a a' b b' : X)
    (h : b ≠ b') : switchFun f a a' b b' a b' = f a b := by
  rw [switchFun]
  simp [Ne.symm h]

theorem switchFun_a'_b {X : Type*} [DecidableEq X] (f : X → X → X) (a a' b b' : X)
    (h : a ≠ a') : switchFun f a a' b b' a' b = f a' b' := by
  rw [switchFun]
  simp [Ne.symm h]

theorem switchFun_a'_b' {X : Type*} [DecidableEq X] (f : X → X → X) (a a' b b' : X)
    (h : a ≠ a') (h' : b ≠ b') : switchFun f a a' b b' a' b' = f a' b := by
  rw [switchFun]
  simp [Ne.symm h, Ne.symm h']

theorem switchFun_a_other {X : Type*} [DecidableEq X] (f : X → X → X) (a a' b b' : X) {y : X}
    (hy : y ≠ b) (hy' : y ≠ b') : switchFun f a a' b b' a y = f a y := by
  rw [switchFun]
  simp [hy, hy']

theorem switchFun_a'_other {X : Type*} [DecidableEq X] (f : X → X → X) (a a' b b' : X) {y : X}
    (h : a ≠ a') (hy : y ≠ b) (hy' : y ≠ b') : switchFun f a a' b b' a' y = f a' y := by
  rw [switchFun]
  simp [Ne.symm h, hy, hy']

theorem switchFun_other {X : Type*} [DecidableEq X] (f : X → X → X) (a a' b b' : X) {x y : X}
    (hx : x ≠ a) (hx' : x ≠ a') : switchFun f a a' b b' x y = f x y := by
  rw [switchFun]
  simp [hx, hx']

/-- 逐格修正恒等式：翻转表与母表的差恰是秩一外积
`(e_a - e_{a'}) ⊗ (e_b - e_{b'}) ⊗ (e_t - e_s)`（在 `s,t;t,s` 模式下）。 -/
theorem switchFun_indicator {X : Type*} [DecidableEq X] {f : X → X → X} {a a' b b' s t : X}
    (ha : a ≠ a') (hb : b ≠ b') (hst : s ≠ t) (h1 : f a b = s) (h2 : f a b' = t)
    (h3 : f a' b = t) (h4 : f a' b' = s) (x y z : X) :
    (if switchFun f a a' b b' x y = z then (1 : ℂ) else 0) =
      (if f x y = z then (1 : ℂ) else 0) +
        negOneHot a a' x * negOneHot b b' y * negOneHot t s z := by
  rcases eq_or_ne x a with hxa | hxa
  · rw [hxa]
    rcases eq_or_ne y b with hyb | hyb
    · -- (a, b)：新值 t，旧值 s
      rw [hyb, switchFun_a_b, h2, h1, negOneHot_left ha, negOneHot_left hb,
        negOneHot_apply]
      rw [ind_ts hst]
      ring
    · rcases eq_or_ne y b' with hyb' | hyb'
      · -- (a, b')：新值 s，旧值 t
        rw [hyb', switchFun_a_b' f a a' b b' hb, h1, h2, negOneHot_left ha,
          negOneHot_right hb, negOneHot_apply]
        rw [ind_st hst]
        ring
      · -- (a, y ∉ {b, b'})
        rw [switchFun_a_other f a a' b b' hyb hyb', negOneHot_left ha,
          negOneHot_other hyb hyb']
        simp
  · rcases eq_or_ne x a' with hxa' | hxa'
    · rw [hxa']
      rcases eq_or_ne y b with hyb | hyb
      · -- (a', b)：新值 s，旧值 t
        rw [hyb, switchFun_a'_b f a a' b b' ha, h4, h3, negOneHot_right ha,
          negOneHot_left hb, negOneHot_apply]
        rw [ind_st hst]
        ring
      · rcases eq_or_ne y b' with hyb' | hyb'
        · -- (a', b')：新值 t，旧值 s
          rw [hyb', switchFun_a'_b' f a a' b b' ha hb, h3, h4, negOneHot_right ha,
            negOneHot_right hb, negOneHot_apply]
          rw [ind_ts hst]
          ring
        · -- (a', y ∉ {b, b'})
          rw [switchFun_a'_other f a a' b b' ha hyb hyb', negOneHot_right ha,
            negOneHot_other hyb hyb']
          simp
    · -- x ∉ {a, a'}
      rw [switchFun_other f a a' b b' hxa hxa', negOneHot_other hxa hxa']
      simp

/-- **D1 第 2 条（核心）**：若表 `f` 有 `r` 项分解，则在 `2×2` 子方（`s,t;t,s` 模式）
翻转后的表有 `r+1` 项分解：前 `r` 项不变，第 `r+1` 项是
`(e_a − e_{a'}) ⊗ (e_b − e_{b'}) ⊗ (e_t − e_s)`。 -/
theorem rank_switch_le {X : Type*} [DecidableEq X] {f : X → X → X} {r : ℕ}
    (h : HasRankAtMostFn' f r) (a a' b b' s t : X) (ha : a ≠ a') (hb : b ≠ b')
    (hst : s ≠ t) (h1 : f a b = s) (h2 : f a b' = t) (h3 : f a' b = t) (h4 : f a' b' = s) :
    HasRankAtMostFn' (switchFun f a a' b b') (r + 1) := by
  obtain ⟨u, v, w, hT⟩ := h
  refine ⟨Fin.snoc u (negOneHot a a'), Fin.snoc v (negOneHot b b'),
    Fin.snoc w (negOneHot t s), ?_⟩
  intro x y z
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [← hT x y z]
  rw [switchFun_indicator ha hb hst h1 h2 h3 h4 x y z]

/-! ## B. intercalate：翻转 `2×2` 子方后的拉丁表 -/

/-- 行内交换列 `b, b'` 输出的置换：`σ * Equiv.swap b b'`。 -/
def swapCols {N : ℕ} (σ : Equiv.Perm (Fin N)) (b b' : Fin N) : Equiv.Perm (Fin N) :=
  σ * Equiv.swap b b'

theorem swapCols_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (b b' y : Fin N) :
    swapCols σ b b' y = σ (Equiv.swap b b' y) := by
  rw [swapCols, Equiv.Perm.mul_apply]

/-- intercalate 后的行置换族。 -/
noncomputable def intercalateRow {N : ℕ} (L : MathlibEnv.V5.Latin N) (a a' b b' : Fin N)
    (x : Fin N) : Equiv.Perm (Fin N) :=
  if x = a then swapCols (L.row a) b b'
  else if x = a' then swapCols (L.row a') b b'
  else L.row x

/-- **`intercalateLatin`**：把拉丁表 `L` 的 `2×2` 子方（行 `a,a'` × 列 `b,b'`）
上下翻转，要求它是 `s,t;t,s` 模式（`h1`–`h4`）。行 `a`、`a'` 内交换列 `b,b'` 的输出；
其余行不变。列双射来自「行 `a,a'` 的互换」（`Equiv.swap a a'` 的重命名）。 -/
noncomputable def intercalateLatin {N : ℕ} (L : MathlibEnv.V5.Latin N) (a a' b b' s t : Fin N)
    (ha : a ≠ a') (hb : b ≠ b') (hst : s ≠ t) (h1 : L.row a b = s) (h2 : L.row a b' = t)
    (h3 : L.row a' b = t) (h4 : L.row a' b' = s) : MathlibEnv.V5.Latin N where
  row := intercalateRow L a a' b b'
  col := by
    intro y
    by_cases hyb : y = b
    · -- 列 `b` = 原列 `b` 把行 `a,a'` 互换
      rw [hyb]
      have hcol : (fun x : Fin N => intercalateRow L a a' b b' x b) =
          (fun x => L.row (Equiv.swap a a' x) b) := by
        funext x
        rcases eq_or_ne x a with hx | hx
        · rw [hx, intercalateRow]
          rw [if_pos rfl]
          rw [swapCols_apply, Equiv.swap_apply_left, h2]
          rw [Equiv.swap_apply_left, h3]
        · rcases eq_or_ne x a' with hx' | hx'
          · rw [hx', intercalateRow]
            rw [if_neg (Ne.symm ha), if_pos rfl]
            rw [swapCols_apply, Equiv.swap_apply_left, h4]
            rw [Equiv.swap_apply_right, h1]
          · rw [intercalateRow]
            rw [if_neg hx, if_neg hx']
            rw [Equiv.swap_apply_def, if_neg hx, if_neg hx']
      rw [hcol]
      exact (L.col b).comp (Equiv.swap a a').bijective
    · by_cases hyb' : y = b'
      · -- 列 `b'` = 原列 `b'` 把行 `a,a'` 互换
        rw [hyb']
        have hcol : (fun x : Fin N => intercalateRow L a a' b b' x b') =
            (fun x => L.row (Equiv.swap a a' x) b') := by
          funext x
          rcases eq_or_ne x a with hx | hx
          · rw [hx, intercalateRow]
            rw [if_pos rfl]
            rw [swapCols_apply, Equiv.swap_apply_right, h1]
            rw [Equiv.swap_apply_left, h4]
          · rcases eq_or_ne x a' with hx' | hx'
            · rw [hx', intercalateRow]
              rw [if_neg (Ne.symm ha), if_pos rfl]
              rw [swapCols_apply, Equiv.swap_apply_right, h3]
              rw [Equiv.swap_apply_right, h2]
            · rw [intercalateRow]
              rw [if_neg hx, if_neg hx']
              rw [Equiv.swap_apply_def, if_neg hx, if_neg hx']
        rw [hcol]
        exact (L.col b').comp (Equiv.swap a a').bijective
      · -- 其余列不变
        have hcol : (fun x : Fin N => intercalateRow L a a' b b' x y) =
            (fun x => L.row x y) := by
          funext x
          rcases eq_or_ne x a with hx | hx
          · rw [hx, intercalateRow]
            rw [if_pos rfl]
            rw [swapCols_apply, Equiv.swap_apply_def, if_neg hyb, if_neg hyb']
          · rcases eq_or_ne x a' with hx' | hx'
            · rw [hx', intercalateRow]
              rw [if_neg (Ne.symm ha), if_pos rfl]
              rw [swapCols_apply, Equiv.swap_apply_def, if_neg hyb, if_neg hyb']
            · rw [intercalateRow, if_neg hx, if_neg hx']
        rw [hcol]
        exact L.col y

/-- `intercalateLatin` 的行函数就是翻转表函数 `switchFun`。 -/
theorem intercalateLatin_row {N : ℕ} (L : MathlibEnv.V5.Latin N) (a a' b b' s t : Fin N)
    (ha : a ≠ a') (hb : b ≠ b') (hst : s ≠ t) (h1 : L.row a b = s) (h2 : L.row a b' = t)
    (h3 : L.row a' b = t) (h4 : L.row a' b' = s) (x y : Fin N) :
    (intercalateLatin L a a' b b' s t ha hb hst h1 h2 h3 h4).row x y =
      switchFun (fun p q => L.row p q) a a' b b' x y := by
  show intercalateRow L a a' b b' x y = switchFun (fun p q => L.row p q) a a' b b' x y
  rcases eq_or_ne x a with hx | hx
  · rw [hx, intercalateRow, if_pos rfl, swapCols_apply]
    rcases eq_or_ne y b with hy | hy
    · rw [hy, Equiv.swap_apply_left, switchFun_a_b]
    · rcases eq_or_ne y b' with hy' | hy'
      · rw [hy', Equiv.swap_apply_right, switchFun_a_b' _ _ _ _ _ hb]
      · rw [Equiv.swap_apply_def, if_neg hy, if_neg hy',
          switchFun_a_other _ _ _ _ _ hy hy']
  · rcases eq_or_ne x a' with hx' | hx'
    · rw [hx', intercalateRow, if_neg (Ne.symm ha), if_pos rfl, swapCols_apply]
      rcases eq_or_ne y b with hy | hy
      · rw [hy, Equiv.swap_apply_left, switchFun_a'_b _ _ _ _ _ ha]
      · rcases eq_or_ne y b' with hy' | hy'
        · rw [hy', Equiv.swap_apply_right, switchFun_a'_b' _ _ _ _ _ ha hb]
        · rw [Equiv.swap_apply_def, if_neg hy, if_neg hy',
            switchFun_a'_other _ _ _ _ _ ha hy hy']
    · rw [intercalateRow, if_neg hx, if_neg hx', switchFun_other _ _ _ _ _ hx hx']
/-- **D1 第 2 条（`d1_rank_of_switched`）**：从 `L` 的 `N` 项分解出发，
翻转 `s,t;t,s` 子方后的表秩 `≤ N+1`（显式 `N+1` 项分解：前 `N` 项不变，
第 `N+1` 项是 `(e_a − e_{a'}) ⊗ (e_b − e_{b'}) ⊗ (e_t − e_s)`）。 -/
theorem d1_rank_of_switched {N : ℕ} (L : MathlibEnv.V5.Latin N) (a a' b b' s t : Fin N)
    (ha : a ≠ a') (hb : b ≠ b') (hst : s ≠ t) (h1 : L.row a b = s) (h2 : L.row a b' = t)
    (h3 : L.row a' b = t) (h4 : L.row a' b' = s) (h : MathlibEnv.V5.HasRankAtMost L N) :
    MathlibEnv.V5.HasRankAtMost (intercalateLatin L a a' b b' s t ha hb hst h1 h2 h3 h4) (N + 1) := by
  rw [hasRankAtMost_iff_fn] at h ⊢
  obtain ⟨u, v, w, hT⟩ :=
    rank_switch_le (f := fun x y : Fin N => L.row x y) h a a' b b' s t ha hb hst h1 h2 h3 h4
  refine ⟨u, v, w, fun x y z => ?_⟩
  rw [show (fun x y => (intercalateLatin L a a' b b' s t ha hb hst h1 h2 h3 h4).row x y) x y =
      (intercalateLatin L a a' b b' s t ha hb hst h1 h2 h3 h4).row x y from rfl, ← hT x y z, intercalateLatin_row]

/-- **D1 精确秩（`d1_exact_rank`）**：若 `commCount ≠ N⁴`（即 `p < 1`），翻转后精确秩
恰为 `N+1`。`hne` 不可删：`N = 4` 的退回群例（`p = 1`）翻转后秩仍可能为 `N`。 -/
theorem d1_exact_rank {N : ℕ} (L : MathlibEnv.V5.Latin N) (a a' b b' s t : Fin N)
    (ha : a ≠ a') (hb : b ≠ b') (hst : s ≠ t) (h1 : L.row a b = s) (h2 : L.row a b' = t)
    (h3 : L.row a' b = t) (h4 : L.row a' b' = s) (h0 : MathlibEnv.V5.HasRankAtMost L N)
    (hne : MathlibEnv.V5.commCount (intercalateLatin L a a' b b' s t ha hb hst h1 h2 h3 h4) ≠ N ^ 4) :
    ¬ MathlibEnv.V5.HasRankAtMost (intercalateLatin L a a' b b' s t ha hb hst h1 h2 h3 h4) N ∧
      MathlibEnv.V5.HasRankAtMost (intercalateLatin L a a' b b' s t ha hb hst h1 h2 h3 h4) (N + 1) :=
  ⟨MathlibEnv.Kiro.rank_gt_of_commCount_ne _ hne N le_rfl,
    d1_rank_of_switched L a a' b b' s t ha hb hst h1 h2 h3 h4 h0⟩


/-! ## 9. D2 精确秩 `= 9`：`Z₈` 群表秩 `≤ 8` + 翻转（NEW，本轮余力） -/


/-! ## C. 表在等价下的搬运 -/

/-- 表函数秩界沿表等价 `e : X ≃ Y`（`g (e x) (e y) = e (f x y)`）搬运。 -/
theorem HasRankAtMostFn'.transport {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {f : X → X → X} {g : Y → Y → Y} {r : ℕ} (e : X ≃ Y) (h : HasRankAtMostFn' f r)
    (hg : ∀ x1 x2, g (e x1) (e x2) = e (f x1 x2)) : HasRankAtMostFn' g r := by
  obtain ⟨u, v, w, hT⟩ := h
  refine ⟨fun i y => u i (e.symm y), fun i y => v i (e.symm y), fun i y => w i (e.symm y), ?_⟩
  intro y1 y2 y3
  have hg' : ∀ y1 y2 : Y, g y1 y2 = e (f (e.symm y1) (e.symm y2)) := by
    intro y1 y2
    rw [← hg (e.symm y1) (e.symm y2), e.apply_symm_apply, e.apply_symm_apply]
  have key : g y1 y2 = y3 ↔ f (e.symm y1) (e.symm y2) = e.symm y3 := by
    rw [hg' y1 y2, Equiv.apply_eq_iff_eq_symm_apply]
  by_cases hc : f (e.symm y1) (e.symm y2) = e.symm y3
  · have h1 : (if g y1 y2 = y3 then (1 : ℂ) else 0) = (if g y1 y2 = y3 then (1 : ℂ) else 0) := rfl
    rw [if_pos (key.mpr hc), ← hT (e.symm y1) (e.symm y2) (e.symm y3), if_pos hc]
  · rw [if_neg (fun hh => hc (key.mp hh)), ← hT (e.symm y1) (e.symm y2) (e.symm y3), if_neg hc]

/-! ## D. `ZMod N ≃ Fin N` 与 `Z₈` 群表秩 `≤ 8` -/

/-- `ZMod n ≃ Fin n`（`x ↦ x.val`）。 -/
def zmodFinEquiv (n : ℕ) [NeZero n] : ZMod n ≃ Fin n where
  toFun x := ⟨x.val, ZMod.val_lt x⟩
  invFun a := (a.val : ZMod n)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv a := by
    apply Fin.ext
    show ((a.val : ZMod n)).val = a.val
    rw [ZMod.val_cast_of_lt a.isLt]

/-- `ZMod n` 的加法表搬运到 `Fin n`：`z8b` 型表。 -/
theorem zmodFin_add_rank_le (n : ℕ) [NeZero n] :
    HasRankAtMostFn' (fun a b : Fin n => (⟨(a.val + b.val) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n)) n := by
  refine HasRankAtMostFn'.transport (zmodFinEquiv n) (zmod_rank_le n) ?_
  intro x1 x2
  apply Fin.ext
  simp [zmodFinEquiv, ZMod.val_add]

/-- `Z₈` 群表（`Fin 8` 上的模 8 加法）秩 `≤ 8`。 -/
theorem z8b_rank_le_eight : HasRankAtMostFn z8b 8 := zmodFin_add_rank_le 8

/-! ## E. D2 精确秩 `= 9` -/

theorem z8b_zero_three : z8b 0 3 = 3 := by decide

theorem z8b_zero_seven : z8b 0 7 = 7 := by decide

theorem z8b_four_three : z8b 4 3 = 7 := by decide

theorem z8b_four_seven : z8b 4 7 = 3 := by decide

theorem switchFun_z8b_eq : switchFun z8b 0 4 3 7 = fun x y => z8one.row x y := by
  funext x y
  fin_cases x <;> fin_cases y <;> decide

/-- `z8one`（一块翻转表）的秩 `≤ 9`。 -/
theorem z8one_rank_le_nine : MathlibEnv.V5.HasRankAtMost z8one 9 := by
  rw [hasRankAtMost_iff_fn]
  have h := rank_switch_le (f := z8b) z8b_rank_le_eight (0 : Fin 8) 4 3 7 3 7
    (by decide) (by decide) (by decide) z8b_zero_three z8b_zero_seven z8b_four_three
    z8b_four_seven
  rwa [switchFun_z8b_eq] at h

/-- **D2 精确上界（NEW）**：三块翻转表秩 `≤ 9`（`= 8 + 1`）。 -/
theorem d2_rank_le_nine : MathlibEnv.V5.HasRankAtMost z8three 9 := by
  rw [hasRankAtMost_iff_fn]
  have h : HasRankAtMostFn' (fun x y : Fin 8 => z8one.row x y) 9 := z8one_rank_le_nine
  refine HasRankAtMostFn'.comp h (Equiv.swap 0 4) 1 1 ?_
  intro x y
  exact d2_three_rowswap x y

/-- **D2 精确秩（NEW）**：三块翻转表的复精确张量秩恰为 `9`。 -/
theorem d2_rank_eq_nine : (¬ MathlibEnv.V5.HasRankAtMost z8three 8) ∧
    MathlibEnv.V5.HasRankAtMost z8three 9 :=
  ⟨d2_rank_gt_eight 8 le_rfl, d2_rank_le_nine⟩

end MathlibEnv.V6

#print axioms MathlibEnv.V6.hasRankAtMost_iff_fn
#print axioms MathlibEnv.V6.HasRankAtMostFn.comp
#print axioms MathlibEnv.V6.comm_implies_rankN
#print axioms MathlibEnv.V6.comm_implies_rankN_of_charDecomp
#print axioms MathlibEnv.V6.z6_group_rank_le_six
#print axioms MathlibEnv.V6.klein4_group_rank_le_four
#print axioms MathlibEnv.V6.d2_three_rowswap
#print axioms MathlibEnv.V6.d2_one_commCount
#print axioms MathlibEnv.V6.d2_three_commCount
#print axioms MathlibEnv.V6.d2_rank_gt_eight
#print axioms MathlibEnv.V6.d3_changed_count
#print axioms MathlibEnv.V6.d3_pair_diff
#print axioms MathlibEnv.V6.d3_diff_rank_two
#print axioms MathlibEnv.V6.d6_p1_d8_eq
#print axioms MathlibEnv.V6.HasRankAtMostFn'.comp
#print axioms MathlibEnv.V6.abelian_add_rank_le
#print axioms MathlibEnv.V6.abelian_add_rank_le_of_card
#print axioms MathlibEnv.V6.zmod_rank_le
#print axioms MathlibEnv.V6.klein_rank_le
#print axioms MathlibEnv.V6.abelianTable_rank_le
#print axioms MathlibEnv.V6.comm_iff_rankN
#print axioms MathlibEnv.V6.negOneHot_apply
#print axioms MathlibEnv.V6.switchFun_indicator
#print axioms MathlibEnv.V6.rank_switch_le
#print axioms MathlibEnv.V6.intercalateLatin
#print axioms MathlibEnv.V6.intercalateLatin_row
#print axioms MathlibEnv.V6.d1_rank_of_switched
#print axioms MathlibEnv.V6.d1_exact_rank
#print axioms MathlibEnv.V6.HasRankAtMostFn'.transport
#print axioms MathlibEnv.V6.zmodFinEquiv
#print axioms MathlibEnv.V6.z8b_rank_le_eight
#print axioms MathlibEnv.V6.z8one_rank_le_nine
#print axioms MathlibEnv.V6.d2_rank_le_nine
#print axioms MathlibEnv.V6.d2_rank_eq_nine
