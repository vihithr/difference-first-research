/-
# Track 7: 有限 MDL —— 通用不可压缩计数下界 / 固定参考机不变性 / 最小二进制规则集

本文件在 Lean 4 + Mathlib（v4.36.0）里落实 plan_v3「试验场 7」的三组命题（V7.1–V7.3），
全部是**任意固定解码器**下的组合计数/最短描述长度结论，不涉及可计算性或停机谓词。

关键定义（本文件 namespace 内，均 `noncomputable`，只因用到 `Classical` 的可判定性）：
- `progs L`：长度 `< L` 的二进制程序集合，用 **Σ-型枚举** `Σ l : Fin L, (Fin l → Bool)`
  经 `List.ofFn` 映到 `List Bool`，从而**避开 `List` 没有 `Fintype` 实例**的障碍；
  引理 `mem_progs : p ∈ progs L ↔ p.length < L` 是 Σ-型枚举与「长度 < L」之间的桥。
- `genBy U L`：长度 `< L` 的程序在解码器 `U : List Bool → Option (Fin N → Bool)` 下能生成的
  `N` 比特串集合；`uncompressible U c`：长度 `< N - c` 的程序生成不出的串（不可压缩串）。
- `minDescLen U x`：`Nat.find` 给出的 `U`-最短描述长度。**仅对 `U`-可生成对象有语义**：
  不可生成对象取兜底值 `0`；本文件所有涉及它的引理都带可生成性前提，故该兜底不污染结论。
- `nand a b := !(a && b)`：NAND 门。

定理编号 ↔ 定理名 ↔ 一句话数学内容：
| 编号 | 定理名 | 内容 |
|---|---|---|
| V7.1① | `sum_range_pow_two` | `∑_{l<L} 2^l = 2^L - 1`（ℕ 归纳） |
| V7.1① | `card_sigma_prog` | `#(Σ l : Fin L, Fin l → Bool) = ∑_{l<L} 2^l` |
| V7.1② | `genBy_card_le` | 短程序最多生成 `2^L - 1` 个串（严格鸽笼） |
| V7.1③ | `v7_1_uncompressible_count` | 不可压缩串数 `≥ 2^N - (2^{N-c} - 1)` |
| V7.1③ | `v7_1_uncompressible_alt` | 同一结论的 `2^N - 2^{N-c} + 1` 写法 |
| V7.1③ | `uncompressible_card` | 互补计数：`#uncompressible = 2^N - #genBy` |
| V7.2① | `minDescLen_spec` | 最短描述存在且逐点极小（`Nat.find_spec`/`Nat.find_min'`） |
| V7.2② | `v7_2_translator` | 前缀翻译器 `tr` 使描述长度至多多 `tr.length` |
| V7.3① | `v7_3a_not/and/or/xor` | 四基本算子的 NAND 精确表达（Sheffer 完备性的最小原型） |
| V7.3② | `v7_3b_shannon` | `M < 2^{2^n}` ⇒ 存在 `H` 表达不出的布尔函数（香农计数） |

口径说明与适用边界：
- V7.1 的题面写作「不可压缩串数量 `≥ 2^N - 2^{N-c} + 1`」；本文件主定理以
  `2^N - (2^{N-c} - 1)` 形式陈述（在 `c ≤ N` 下与题面写法逐值相等，见 `v7_1_uncompressible_alt`），
  两种形式都已给出。
- `v7_1_uncompressible_count` / `v7_1_uncompressible_alt` 的 `hc : c ≤ N` 是为对齐题面
  「压缩裕度」语义而**保留的假设**：证明实际未用到它 —— `c > N` 时 `N - c = 0`、`genBy` 为空、
  结论仍真，故这两条定理对一切 `c` 成立（未削弱命题，仅为题面口径而保留假设）。
- `linter.unusedVariables` 只在局部 section `HcKeptForStatement` 内关闭（覆盖 V7.1③ 两条定理），
  不作用于整文件。
- V7.3① 只证**四个基本算子**（`not/and/or/xor`）的 NAND 精确表达，即 Sheffer 完备性的
  最小原型；它**不是**「任意布尔函数均可由 NAND 表达」的完整完备性证明
  （后者需要任意布尔函数的 NAND 网络构造与归纳，本文件未声称也未涉及）。
-/
import Mathlib
import MathlibEnv.Common

open Finset
open scoped BigOperators

namespace MathlibEnv.V3.Track7

noncomputable section

open scoped Classical

variable {N : ℕ}

/-! ## 0. 基础计数：几何和与 Σ-型基数的显式值 -/

/-- V7.1①（几何和，ℕ 上对 `L` 归纳）：`∑_{l < L} 2^l = 2^L - 1`。 -/
theorem sum_range_pow_two (L : ℕ) : ∑ l ∈ Finset.range L, 2 ^ l = 2 ^ L - 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, Nat.pow_succ]
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    omega

/-- `N` 比特串的总数：`#(Fin n → Bool) = 2^n`。 -/
theorem card_fun_fin_bool (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- V7.1①（Σ-型枚举的基数）：`#(Σ l : Fin L, Fin l → Bool) = ∑_{l<L} 2^l`。
长度 `< L` 的程序与 `(l, f) : Σ l : Fin L, (Fin l → Bool)` 一一对应（`List.ofFn`）。 -/
theorem card_sigma_prog (L : ℕ) :
    Fintype.card (Σ l : Fin L, Fin l → Bool) = ∑ l ∈ Finset.range L, 2 ^ l := by
  rw [Fintype.card_sigma]
  have h : ∀ l : Fin L, Fintype.card (Fin (l : ℕ) → Bool) = 2 ^ (l : ℕ) := by
    intro l
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  simp only [h]
  exact Fin.sum_univ_eq_sum_range (fun l => 2 ^ l) L

/-! ## 1. V7.1 通用不可压缩计数下界（严格鸽笼版）

路线：不做 `List` 的 `Fintype`（不存在），而用 Σ-型 `Σ l : Fin L, (Fin l → Bool)` 枚举
长度 `< L` 的程序；`card (image)` 的上界 + Σ-型基数的显式值给出 `2^L - 1`。
主定理用「`genBy` 与 `uncompressible` 互补」把计数转成补集计数。 -/

/-- 长度 `< L` 的二进制程序集合（Σ-型枚举的像）。 -/
def progs (L : ℕ) : Finset (List Bool) :=
  (Finset.univ : Finset (Σ l : Fin L, Fin l → Bool)).image (fun s => List.ofFn s.2)

/-- Σ-型枚举与「长度 `< L`」的桥：`progs L` 恰是长度 `< L` 的全部程序。 -/
theorem mem_progs {L : ℕ} {p : List Bool} : p ∈ progs L ↔ p.length < L := by
  constructor
  · intro hp
    obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hp
    rw [← hs, List.length_ofFn]
    exact s.1.2
  · intro hp
    refine Finset.mem_image.mpr ⟨⟨⟨p.length, hp⟩, fun i => p.get i⟩, Finset.mem_univ _, ?_⟩
    exact List.ofFn_get p

/-- 长度 `< L` 的程序在解码器 `U` 下能生成的 `N` 比特串集合。 -/
def genBy (U : List Bool → Option (Fin N → Bool)) (L : ℕ) : Finset (Fin N → Bool) :=
  (Finset.univ : Finset (Fin N → Bool)).filter (fun x => ∃ p, p.length < L ∧ U p = some x)

/-- V7.1②（严格鸽笼上界）：长度 `< L` 的任意固定解码器最多生成 `2^L - 1` 个不同的串。
证明：`genBy` 的元素经 `some` 单射映入 `progs L` 在 `U` 下的像，故
`#genBy ≤ #(progs L 的像) ≤ #progs L ≤ #(Σ l : Fin L, Fin l → Bool) = ∑_{l<L} 2^l = 2^L - 1`。 -/
theorem genBy_card_le (U : List Bool → Option (Fin N → Bool)) (L : ℕ) :
    (genBy U L).card ≤ 2 ^ L - 1 := by
  have hA : ((progs L).image (fun p => U p)).card ≤ (progs L).card := Finset.card_image_le
  have hprogs : (progs L).card ≤ 2 ^ L - 1 := by
    calc (progs L).card
        ≤ (Finset.univ : Finset (Σ l : Fin L, Fin l → Bool)).card := Finset.card_image_le
      _ = Fintype.card (Σ l : Fin L, Fin l → Bool) := Finset.card_univ
      _ = ∑ l ∈ Finset.range L, 2 ^ l := card_sigma_prog L
      _ = 2 ^ L - 1 := sum_range_pow_two L
  have hinj : Set.InjOn (Option.some : (Fin N → Bool) → Option (Fin N → Bool)) ↑(genBy U L) := by
    intro x _ y _ h
    exact Option.some.inj h
  have himg : (genBy U L).card = ((genBy U L).image Option.some).card :=
    (Finset.card_image_of_injOn hinj).symm
  have hsub : (genBy U L).image Option.some ⊆ (progs L).image (fun p => U p) := by
    intro o ho
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨p, hp, hpU⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_image.mpr ⟨p, mem_progs.mpr hp, hpU⟩
  calc (genBy U L).card = ((genBy U L).image Option.some).card := himg
    _ ≤ ((progs L).image (fun p => U p)).card := Finset.card_le_card hsub
    _ ≤ (progs L).card := hA
    _ ≤ 2 ^ L - 1 := hprogs

/-- 长度 `< N - c` 的程序生成不出的 `N` 比特串（不可压缩串）。 -/
def uncompressible (U : List Bool → Option (Fin N → Bool)) (c : ℕ) : Finset (Fin N → Bool) :=
  (Finset.univ : Finset (Fin N → Bool)).filter (fun x => ∀ p, p.length < N - c → U p ≠ some x)

/-- V7.1③ 的互补计数：`genBy` 与 `uncompressible` 在全集里互补，故
`#uncompressible = 2^N - #genBy`（`Finset.card_sdiff_of_subset`）。 -/
theorem uncompressible_card (U : List Bool → Option (Fin N → Bool)) (c : ℕ) :
    (uncompressible U c).card = 2 ^ N - (genBy U (N - c)).card := by
  have hcompl : uncompressible U c = (Finset.univ : Finset (Fin N → Bool)) \ genBy U (N - c) := by
    ext x
    simp only [uncompressible, genBy, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff]
    constructor
    · intro h hy
      obtain ⟨p, hp, hpU⟩ := hy
      exact h p hp hpU
    · intro h p hp hpU
      exact h ⟨p, hp, hpU⟩
  rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    card_fun_fin_bool]

section HcKeptForStatement

-- 该 option 仅在本 section 内生效：V7.1③ 的 `hc : c ≤ N` 是为对齐题面口径而保留的假设。
set_option linter.unusedVariables false

/-- **V7.1③（通用不可压缩计数下界，严格鸽笼版）**：对任意固定解码器
`U : List Bool → Option (Fin N → Bool)` 与压缩裕度 `c ≤ N`，
长度 `< N - c` 的程序生成不出的 `N` 比特串（不可压缩串）至少有 `2^N - (2^{N-c} - 1)` 个。

即：超过 `1 - 2^{-c}` 比例的 `N` 比特世界无法被长度 `< N - c` 的 `U`-程序压缩。

口径：`hc : c ≤ N` 是为对齐题面「压缩裕度」语义而保留的假设，证明本身未用到它 ——
`c > N` 时 `N - c = 0`、`genBy` 为空，结论仍真，故本定理实际对一切 `c` 成立。 -/
theorem v7_1_uncompressible_count (U : List Bool → Option (Fin N → Bool)) {c : ℕ} (hc : c ≤ N) :
    2 ^ N - (2 ^ (N - c) - 1) ≤ (uncompressible U c).card := by
  rw [uncompressible_card U c]
  exact tsub_le_tsub_left (genBy_card_le U (N - c)) (2 ^ N)

/-- V7.1③（题面写法）：不可压缩串数 `≥ 2^N - 2^{N-c} + 1`（`c ≤ N`）。
与 `v7_1_uncompressible_count` 逐值相等，只是把 `2^N - (2^{N-c} - 1)` 改写为
`2^N - 2^{N-c} + 1`。

口径：同 `v7_1_uncompressible_count`，`hc : c ≤ N` 是对齐题面的语义限定；
证明只经由上一条定理，故对一切 `c` 同样成立。 -/
theorem v7_1_uncompressible_alt (U : List Bool → Option (Fin N → Bool)) {c : ℕ} (hc : c ≤ N) :
    2 ^ N - 2 ^ (N - c) + 1 ≤ (uncompressible U c).card := by
  have h1 : 1 ≤ 2 ^ (N - c) := Nat.one_le_two_pow
  have h2 : 2 ^ (N - c) ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le N c)
  have heq : 2 ^ N - (2 ^ (N - c) - 1) = 2 ^ N - 2 ^ (N - c) + 1 := by omega
  rw [← heq]
  exact v7_1_uncompressible_count U hc

end HcKeptForStatement

/-! ## 2. V7.2 固定参考机不变性（翻译器常数界）

`minDescLen U x` 用 `Nat.find` 定义在谓词 `fun n => ∃ p, p.length = n ∧ U p = some x` 上；
对 `U`-可生成的对象给出「存在且极小」。若 `U` 能通过固定前缀 `tr` 模拟 `V`
（`∀ p, U (tr ++ p) = V p`），则把 `V` 的最短描述前面接上 `tr` 就得到 `U` 的描述，
故 `minDescLen U x ≤ minDescLen V x + tr.length`。 -/

/-- `U` 下长度为 `n` 的描述谓词。 -/
def descPred (U : List Bool → Option (Fin N → Bool)) (x : Fin N → Bool) (n : ℕ) : Prop :=
  ∃ p, p.length = n ∧ U p = some x

/-- `U`-最短描述长度：`Nat.find` 于谓词 `∃ p, p.length = n ∧ U p = some x`。

**语义限制**：仅对 `U`-可生成对象有语义；若 `x` 不是 `U`-可生成的，则取兜底值 `0`
（本文件所有涉及 `minDescLen` 的引理都带可生成性前提，故该兜底不会污染任何结论；
这样定义也避免依赖停机谓词）。 -/
def minDescLen (U : List Bool → Option (Fin N → Bool)) (x : Fin N → Bool) : ℕ :=
  if h : ∃ n, descPred U x n then Nat.find h else 0

/-- `minDescLen` 在可生成情形等于 `Nat.find`。 -/
theorem minDescLen_eq_find (U : List Bool → Option (Fin N → Bool)) (x : Fin N → Bool)
    (h : ∃ n, descPred U x n) : minDescLen U x = Nat.find h := by
  rw [minDescLen]
  exact dite_eq_left h

/-- 极小性的单步形式：任何长度 `p.length` 的描述都不短于 `minDescLen`。 -/
theorem minDescLen_le (U : List Bool → Option (Fin N → Bool)) {x : Fin N → Bool} {p : List Bool}
    (hp : U p = some x) : minDescLen U x ≤ p.length := by
  have h : ∃ n, descPred U x n := ⟨p.length, p, rfl, hp⟩
  rw [minDescLen_eq_find U x h]
  exact Nat.find_min' h ⟨p, rfl, hp⟩

/-- **V7.2①（最短描述的存在性与极小性）**：若 `x` 是 `U`-可生成的，则存在一条长度
恰为 `minDescLen U x` 的描述，且任何描述都不比它短。 -/
theorem minDescLen_spec (U : List Bool → Option (Fin N → Bool)) {x : Fin N → Bool}
    (hx : ∃ p, U p = some x) :
    (∃ p, U p = some x ∧ p.length = minDescLen U x) ∧
      (∀ p, U p = some x → minDescLen U x ≤ p.length) := by
  constructor
  · obtain ⟨p, hp⟩ := hx
    have h : ∃ n, descPred U x n := ⟨p.length, p, rfl, hp⟩
    have hspec : descPred U x (minDescLen U x) := by
      rw [minDescLen_eq_find U x h]
      exact Nat.find_spec h
    obtain ⟨q, hqlen, hqU⟩ := hspec
    exact ⟨q, hqU, hqlen⟩
  · intro p hp
    exact minDescLen_le U hp

/-- **V7.2②（固定参考机不变性 / 翻译器常数界）**：若机器 `U` 可通过固定前缀解释器
`tr : List Bool` 模拟机器 `V`（`∀ p, U (tr ++ p) = V p`），则对每个 `V`-可生成对象 `x`，
`minDescLen U x ≤ minDescLen V x + tr.length`。常数只依赖翻译器 `tr`，与 `x` 无关。 -/
theorem v7_2_translator (U V : List Bool → Option (Fin N → Bool)) (tr : List Bool)
    (htr : ∀ p, U (tr ++ p) = V p) {x : Fin N → Bool} (hx : ∃ p, V p = some x) :
    minDescLen U x ≤ minDescLen V x + tr.length := by
  obtain ⟨p, hpV, hplen⟩ := (minDescLen_spec V hx).1
  have hU : U (tr ++ p) = some x := by rw [htr, hpV]
  have h1 : minDescLen U x ≤ (tr ++ p).length := minDescLen_le U hU
  rw [List.length_append, hplen] at h1
  omega

/-! ## 3. V7.3 最小二进制规则集：四基本算子的 NAND 精确表达 + 香农计数原型

**适用边界**：本节 ① 只证 `not / and / or / xor` 四个基本算子可由 NAND 精确表达
（Sheffer 完备性的最小原型），**不**声称「任意布尔函数都可由 NAND 表达」的完整完备性
（那需要任意布尔函数的 NAND 网络构造与归纳，本文未涉及）。② 是与之独立的计数原型。 -/

/-- NAND 门：`nand a b := !(a && b)`。 -/
def nand (a b : Bool) : Bool := !(a && b)

/-- V7.3①：`not` 的 NAND 表达 `!a = nand a a`。 -/
theorem v7_3a_not (a : Bool) : (!a) = nand a a := by
  cases a <;> rfl

/-- V7.3①：`and` 的 NAND 表达 `a && b = !(nand a b)`（双重否定）。 -/
theorem v7_3a_and (a b : Bool) : (a && b) = !(nand a b) := by
  cases a <;> cases b <;> rfl

/-- V7.3①：`or` 的 NAND 表达 `a || b = nand (nand a a) (nand b b)`（德摩根）。 -/
theorem v7_3a_or (a b : Bool) : (a || b) = nand (nand a a) (nand b b) := by
  cases a <;> cases b <;> rfl

/-- V7.3①：`xor` 的 NAND 表达 `xor a b = (a || b) && nand a b`。 -/
theorem v7_3a_xor (a b : Bool) : Bool.xor a b = ((a || b) && nand a b) := by
  cases a <;> cases b <;> rfl

/-- 布尔函数总数：`#((Fin n → Bool) → Bool) = 2^{2^n}`。 -/
theorem card_fun_bool_bool (n : ℕ) : Fintype.card ((Fin n → Bool) → Bool) = 2 ^ (2 ^ n) := by
  rw [Fintype.card_fun, Fintype.card_bool, card_fun_fin_bool]

/-- **V7.3②（香农计数原型）**：容量 `M < 2^{2^n}` 的任意有限模型/程序族
`H : Fin M → ((Fin n → Bool) → Bool)` 必有表达盲区：存在布尔函数 `g` 不被任何 `H i` 表达。
反证：若 `H` 满射，则 `2^{2^n} = #((Fin n → Bool) → Bool) ≤ #(Fin M) = M`，与 `M < 2^{2^n}` 矛盾。 -/
theorem v7_3b_shannon (n M : ℕ) (H : Fin M → ((Fin n → Bool) → Bool))
    (hM : M < 2 ^ (2 ^ n)) :
    ∃ g : (Fin n → Bool) → Bool, ∀ i : Fin M, H i ≠ g := by
  by_contra h
  have hsurj : Function.Surjective H := by
    intro g
    by_contra hg
    exact h ⟨g, fun i hi => hg ⟨i, hi⟩⟩
  have hle : Fintype.card ((Fin n → Bool) → Bool) ≤ Fintype.card (Fin M) :=
    Fintype.card_le_of_surjective H hsurj
  rw [card_fun_bool_bool, Fintype.card_fin] at hle
  omega

end
end MathlibEnv.V3.Track7
