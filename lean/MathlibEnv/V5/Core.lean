/-
# MathlibEnv.V5.Core

V5 共享底座：在并行派工前冻结的定义与接口。

本文件只放**跨模块共享的定义**（定理尽量放到各交付模块），内容：

* `Vec n`：`n` 位布尔输入向量，在 `F_2 = ZMod 2` 上表示（XOR 即 `+`，AND 即 `*`，
  `z^2 = z`）；`suppCard f`：布尔函数 `f` 的唯一多线性展开（ANF）的非零单项式个数；
* `Fm m`：V5 目标函数 `F_m = R_m ∧ T_m`，`R_m = ∏(x_i∨y_i)`、`T_m = ∨(u_i∧v_i)`，
  定义在 `4m` 个坐标上；`fm_anf_support_card`：`suppCard (Fm m) = 3^m (2^m − 1)`
  （复用 V4 `FlatteningCost.o4_anf_support_card`/`o4_anf_expansion` 与 Ω3 唯一性）；
* `Latin N`：拉丁表（每行是置换、每列是双射），`delta`、`commCount`、`HasRankAtMost`、
  `Wset`、`InSecondClosure`（A1/B1/B2 的共享接口）；
* `Blocks m`：`[m]` 的一个分块（非空、两两不交、覆盖），`numBlocks`、`blockSize`、
  `ForwardTerms`（Ω4.3-U/S 的共享接口）。

外部/交叉引用：`MathlibEnv.V4.Omega.{Composition,FlatteningCost,Feedback}` 中的 ANF 唯一性、
`fcZ/fcANF` 支撑精确计数、Möbius 系数与二项和计数。不使用 `sorry`/`axiom`/`native_decide`/
`unsafe`。
-/
import MathlibEnv.V4.Core
import MathlibEnv.V4.Omega.Composition
import MathlibEnv.V4.Omega.FlatteningCost
import MathlibEnv.V4.Omega.Feedback

open Finset
open scoped BigOperators

namespace MathlibEnv.V5

/-! ## 1. 输入向量与 ANF 支撑 -/

/-- `n` 位布尔输入，以 `F_2 = ZMod 2` 表示。 -/
abbrev Vec (n : ℕ) := Fin n → ZMod 2

/-- 布尔函数的 ANF 支撑大小：唯一多线性展开中系数非零的单项式个数。 -/
noncomputable def suppCard {n : ℕ} (f : Vec n → ZMod 2) : ℕ :=
  (MathlibEnv.V4.Omega.anfSupport f).card

/-- 有显式 ANF 表示时，`suppCard` 等于该表示的大小。 -/
theorem suppCard_eq_of_evalANF {n : ℕ} {f : Vec n → ZMod 2} {s : Finset (Finset (Fin n))}
    (h : MathlibEnv.V4.Omega.evalANF s = f) : suppCard f = s.card := by
  unfold suppCard
  rw [← MathlibEnv.V4.Omega.anfSupport_unique h]

/-! ## 2. `F_m` 与它的 ANF 支撑 -/

/-- `4m` 坐标的一个显式枚举：`(x,y,u,v)` 四段各 `m` 位。 -/
noncomputable def fcIdxFinEquiv (m : ℕ) :
    ((Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Fin m)) ≃ Fin (4 * m) :=
  ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv).trans
    (finCongr (by ring))

/-- V5 目标函数 `F_m = R_m ∧ T_m`，定义在 `Fin (4m)` 的 `x|y|u|v` 四段坐标上。 -/
noncomputable def Fm (m : ℕ) (x : Vec (4 * m)) : ZMod 2 :=
  MathlibEnv.V4.Omega.fcZ (m := m) (fun i => x (fcIdxFinEquiv m i))

/-- 单位置换元下 ANF 求值的搬运：`evalANF s` 复合坐标等价 = 把 `s` 的每个单项式
按等价搬运后再求值。 -/
theorem evalANF_image_map_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (s : Finset (Finset ι)) (x : κ → ZMod 2) :
    MathlibEnv.V4.Omega.evalANF
        (s.image (fun a => Finset.map e.toEmbedding a)) x =
      MathlibEnv.V4.Omega.evalANF s (fun i => x (e i)) := by
  simp only [MathlibEnv.V4.Omega.evalANF]
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.prod_map]
    simp
  · intro a _ b _ hab
    ext i
    have h : e i ∈ Finset.map e.toEmbedding a ↔ e i ∈ Finset.map e.toEmbedding b := by
      rw [show Finset.map e.toEmbedding a = Finset.map e.toEmbedding b from hab]
    simpa only [Finset.mem_map, Equiv.toEmbedding_apply, EmbeddingLike.apply_eq_iff_eq,
      exists_eq_right] using h

/-- `F_m` 的 ANF 支撑恰为 `3^m (2^m − 1)`。 -/
theorem fm_anf_support_eq (m : ℕ) :
    MathlibEnv.V4.Omega.anfSupport (Fm m) =
      (MathlibEnv.V4.Omega.fcANF m).image
        (fun a => Finset.map (fcIdxFinEquiv m).toEmbedding a) := by
  have h : MathlibEnv.V4.Omega.evalANF
      ((MathlibEnv.V4.Omega.fcANF m).image
        (fun a => Finset.map (fcIdxFinEquiv m).toEmbedding a)) = Fm m := by
    funext x
    rw [evalANF_image_map_equiv]
    simpa only [Fm] using
      congrFun (MathlibEnv.V4.Omega.o4_anf_expansion m) (fun i => x (fcIdxFinEquiv m i))
  exact (MathlibEnv.V4.Omega.anfSupport_unique h).symm

/-- `F_m` 的 ANF 支撑大小：`3^m (2^m − 1)`。 -/
theorem fm_suppCard (m : ℕ) : suppCard (Fm m) = 3 ^ m * (2 ^ m - 1) := by
  unfold suppCard
  rw [fm_anf_support_eq]
  rw [Finset.card_image_of_injOn]
  · exact MathlibEnv.V4.Omega.o4_anf_support_card m
  · intro a _ b _ hab
    exact Finset.map_injective (fcIdxFinEquiv m).toEmbedding hab

/-! ## 3. 拉丁表接口（A1/B1/B2） -/

/-- 三元组：`0 ↦ 行`、`1 ↦ 列`、`2 ↦ 输出`。 -/
abbrev Triple (N : ℕ) := Fin 3 → Fin N

/-- 拉丁表：每行是输出的置换、每列是行的置换（`Equiv.Perm` 乘法按右侧先作用）。 -/
structure Latin (N : ℕ) where
  row : Fin N → Equiv.Perm (Fin N)
  col : ∀ y : Fin N, Function.Bijective (fun x : Fin N => row x y)

namespace Latin

variable {N : ℕ}

/-- 从行 `b` 切到行 `a` 引发的相对变化 `Δ_{a,b} = P_a ∘ P_b^{-1}`。 -/
def delta (L : Latin N) (a b : Fin N) : Equiv.Perm (Fin N) := L.row a * (L.row b)⁻¹

/-- 相对变化在输出点上的作用：`Δ_{a,b}(f(b,y)) = f(a,y)`。 -/
theorem delta_apply (L : Latin N) (a b y : Fin N) :
    L.delta a b (L.row b y) = L.row a y := by
  simp [delta]

/-- 表值：`f(x,y) = row x y`。 -/
def val (L : Latin N) (x y : Fin N) : Fin N := L.row x y

/-- 合法三元组集合 `W_f`。 -/
noncomputable def Wset (L : Latin N) : Finset (Triple N) :=
  Finset.univ.filter (fun t => L.row (t 0) (t 1) = t 2)

/-- 二阶（至多二元窗口）闭包：每个至多二元窗口各自存在合法见证。 -/
def InSecondClosure (L : Latin N) (t : Triple N) : Prop :=
  ∀ S : Finset (Fin 3), S.card ≤ 2 → ∃ t' ∈ L.Wset, ∀ i ∈ S, t' i = t i

/-- 二阶闭包作为 `Finset`。 -/
noncomputable def Wset2 (L : Latin N) : Finset (Triple N) := by
  classical
  exact Finset.univ.filter (fun t => L.InSecondClosure t)

end Latin

/-- 有序行四元组中相对变化可交换的个数
`C = #{q : Δ_{q₁,q₂} Δ_{q₃,q₄} = Δ_{q₃,q₄} Δ_{q₁,q₂}}`。 -/
noncomputable def commCount {N : ℕ} (L : Latin N) : ℕ := by
  classical
  exact Fintype.card {q : Fin N × Fin N × Fin N × Fin N //
    Commute (L.delta q.1 q.2.1) (L.delta q.2.2.1 q.2.2.2)}

/-- 张量 `T_f(x,y,z) = 1_{z = f(x,y)}` 的复（精确）双线性秩至多 `r`。 -/
def HasRankAtMost {N : ℕ} (L : Latin N) (r : ℕ) : Prop :=
  ∃ u v w : Fin r → Fin N → ℂ, ∀ x y z : Fin N,
    (if L.row x y = z then (1 : ℂ) else 0) = ∑ i, u i x * v i y * w i z

/-! ## 4. 分块接口（Ω4.3-U/S） -/

/-- `[m]` 的一个分块：`k` 个非空块，两两不交，覆盖全部 `m` 个位置。 -/
structure Blocks (m : ℕ) where
  k : ℕ
  blk : Fin k → Finset (Fin m)
  nonempty : ∀ i, (blk i).Nonempty
  disjoint : ∀ i j, i ≠ j → Disjoint (blk i) (blk j)
  cover : Finset.univ.biUnion blk = Finset.univ

namespace Blocks

variable {m : ℕ}

/-- 块数。 -/
def numBlocks (I : Blocks m) : ℕ := I.k

/-- 第 `i` 块的宽度。 -/
def blockSize (I : Blocks m) (i : Fin I.k) : ℕ := (I.blk i).card

/-- 第 1 批线路条数中按块求和的两项：
`∑_I 3^{|I|} + ∑_J (2^{|J|} − 1)`（`I` 为第一类块族，`J` 为第二类块族）。 -/
noncomputable def ForwardTerms (I J : Blocks m) : ℕ :=
  (∑ i, 3 ^ (I.blk i).card) + ∑ j, (2 ^ (J.blk j).card - 1)

/-- 分块块的尺寸和等于 `m`。 -/
theorem sum_blockSize (I : Blocks m) : (∑ i, (I.blk i).card) = m := by
  have hdisj : ((Finset.univ : Finset (Fin I.k)) : Set (Fin I.k)).PairwiseDisjoint I.blk := by
    intro i _ j _ hij
    exact I.disjoint i j hij
  have h := Finset.card_biUnion (s := Finset.univ) (t := I.blk) hdisj
  rw [I.cover, Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

end Blocks

end MathlibEnv.V5

