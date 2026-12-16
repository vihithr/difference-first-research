/-
# MathlibEnv.V4.Omega.Feedback

Track Ω，Ω4.3：跨模块回传资源的精确交换律（plan_v4/13 §四）。

本文件包含：

* **组合计数核心**：`card_monomials_le` —— 大小为 `N` 的宇宙中，基数 `≤ d` 的子集
  个数等于 `∑_{j ≤ d} C(N, j)`；
* **ANF 微积分**：`ZMod 2` 的幂等性、Möbius/ANF 系数 `anfCoeff`、ANF 支撑
  `anfSupportFB`，以及“单项式族的线性组合的 ANF 支撑含于该族”；
* **协议模型与消元**：形式化“A 只做 XOR、B 只做 AND、固定 DAG 拓扑、总前向 `p` 位、
  总回传 `b` 位”的多轮反馈协议，证明其消元展开式中每个单项式由至多 `b+1` 个底因子相乘
  得到，从而 ANF 支撑 `≤ ∑_{j=0}^{b+1} C(n+p, j)`（`o4_feedback_anf_bound`）；
* **单轮分块上界**：`p₁ = Σ 3^{L₁} + Σ (2^{L₂} − 1)`、`b = k₁ + k₂`、总前向 `p = p₁ + 2`
  的计数恒等式与 `m = 1000` 的数值锚点（可证部分）。

PARTIAL 说明见文件末尾。

不使用 `sorry` / `axiom` / `native_decide` / `unsafe`.
-/
import MathlibEnv.V4.Core

open Finset
open scoped BigOperators

namespace MathlibEnv.V4.Omega

/-! ## 1. 组合计数核心 -/

/-- 大小为 `N` 的宇宙中基数 `≤ d` 的子集个数为 `∑_{j ≤ d} C(N, j)`。 -/
theorem card_monomials_le (N d : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin N) => S.card ≤ d)).card
      = ∑ j ∈ Finset.range (d + 1), N.choose j := by
  -- 按基数分层：基数 `= j` 的子集恰为 `univ` 的 `j`-元子集
  have hfilter : (Finset.univ.filter (fun S : Finset (Fin N) => S.card ≤ d))
      = (Finset.univ.filter (fun S : Finset (Fin N) => S.card ∈ Finset.range (d + 1))) := by
    apply Finset.filter_congr
    intro S _
    rw [Finset.mem_range]
    omega
  have hfiber := Finset.sum_card_fiberwise_eq_card_filter
    (s := (Finset.univ : Finset (Finset (Fin N))))
    (t := Finset.range (d + 1)) (g := Finset.card)
  rw [hfilter, ← hfiber]
  apply Finset.sum_congr rfl
  intro j _
  have hp : (Finset.univ.filter (fun S : Finset (Fin N) => S.card = j))
      = (Finset.univ : Finset (Fin N)).powersetCard j := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [hp, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- 任意有限类型 `α` 的版本：基数 `≤ d` 的子集个数为 `∑_{j ≤ d} C(#α, j)`。 -/
theorem card_monomials_le' {α : Type*} [Fintype α] [DecidableEq α] (d : ℕ) :
    (Finset.univ.filter (fun S : Finset α => S.card ≤ d)).card
      = ∑ j ∈ Finset.range (d + 1), (Fintype.card α).choose j := by
  have hfilter : (Finset.univ.filter (fun S : Finset α => S.card ≤ d))
      = (Finset.univ.filter (fun S : Finset α => S.card ∈ Finset.range (d + 1))) := by
    apply Finset.filter_congr
    intro S _
    rw [Finset.mem_range]
    omega
  have hfiber := Finset.sum_card_fiberwise_eq_card_filter
    (s := (Finset.univ : Finset (Finset α)))
    (t := Finset.range (d + 1)) (g := Finset.card)
  rw [hfilter, ← hfiber]
  apply Finset.sum_congr rfl
  intro j _
  have hp : (Finset.univ.filter (fun S : Finset α => S.card = j))
      = (Finset.univ : Finset α).powersetCard j := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [hp, Finset.card_powersetCard, Finset.card_univ]

/-! ## 2. `ZMod 2` 的幂等乘法 -/

/-- `ZMod 2` 中每个元素都是幂等的。 -/
theorem zmod2_mul_self (a : ZMod 2) : a * a = a := by
  revert a
  decide

/-- 幂等元素之积仍幂等。 -/
theorem zmod2_prod_idem {α : Type*} [DecidableEq α] (f : α → ZMod 2) (s : Finset α) :
    (∏ i ∈ s, f i) * (∏ i ∈ s, f i) = ∏ i ∈ s, f i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, mul_mul_mul_comm, zmod2_mul_self, ih]

/-- 幂等元素族在集合并上的乘积等于各自乘积之积。 -/
theorem prod_union_of_idem {α M : Type*} [CommMonoid M] [DecidableEq α] (f : α → M)
    (hid : ∀ a, f a * f a = f a) (s t : Finset α) :
    (∏ a ∈ s ∪ t, f a) = (∏ a ∈ s, f a) * (∏ a ∈ t, f a) := by
  induction t using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.union_insert]
      by_cases has : a ∈ s
      · rw [Finset.insert_eq_of_mem (Finset.mem_union_left t has)]
        have key : (∏ x ∈ s, f x) * f a = ∏ x ∈ s, f x := by
          rw [← Finset.insert_erase has, Finset.prod_insert (Finset.notMem_erase a s)]
          rw [mul_assoc, mul_comm (∏ x ∈ s.erase a, f x) (f a), ← mul_assoc, hid a]
        rw [ih, Finset.prod_insert ha, ← mul_assoc, key]
      · have ha' : a ∉ s ∪ t := by
          rw [Finset.mem_union, not_or]
          exact ⟨has, ha⟩
        rw [Finset.prod_insert ha', Finset.prod_insert ha, ih]
        ac_rfl

/-! ## 3. 指标向量与单项式求值 -/

/-- 布尔集合 `T` 的 `ZMod 2` 指标向量。 -/
def chiVec {n : ℕ} (T : Finset (Fin n)) : Fin n → ZMod 2 := fun i => if i ∈ T then 1 else 0

@[simp] theorem chiVec_apply {n : ℕ} (T : Finset (Fin n)) (i : Fin n) :
    chiVec T i = if i ∈ T then 1 else 0 := rfl

/-- 单项式 `∏_{i ∈ A} x_i` 的求值。 -/
def monEval {n : ℕ} (A : Finset (Fin n)) (x : Fin n → ZMod 2) : ZMod 2 :=
  ∏ i ∈ A, x i

@[simp] theorem monEval_empty {n : ℕ} (x : Fin n → ZMod 2) : monEval ∅ x = 1 := by
  simp [monEval]

/-- 单项式求值在集合并上可乘（因 `ZMod 2` 幂等）。 -/
theorem monEval_union {n : ℕ} (A B : Finset (Fin n)) (x : Fin n → ZMod 2) :
    monEval (A ∪ B) x = monEval A x * monEval B x := by
  simpa only [monEval] using
    prod_union_of_idem (fun i => x i) (fun i => zmod2_mul_self (x i)) A B

/-- 单项式在指标向量上的取值：`1` 当且仅当单项式支撑含于 `T`。 -/
theorem monEval_chiVec {n : ℕ} (A T : Finset (Fin n)) :
    monEval A (chiVec T) = if A ⊆ T then 1 else 0 := by
  unfold monEval
  by_cases h : A ⊆ T
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro i hi
    simp [chiVec, h hi]
  · rw [if_neg h]
    obtain ⟨i, hiA, hiT⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero hiA (by simp [chiVec, hiT])

/-! ## 4. ANF 系数与支撑 -/

/-- Möbius/ANF 系数：`c_S(F) = ∑_{T ⊆ S} F(χ_T)`。 -/
def anfCoeff {n : ℕ} (F : (Fin n → ZMod 2) → ZMod 2) (S : Finset (Fin n)) : ZMod 2 :=
  ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T ⊆ S), F (chiVec T)

/-- ANF 支撑：ANF 系数非零的单项式集合。 -/
def anfSupportFB {n : ℕ} (F : (Fin n → ZMod 2) → ZMod 2) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S : Finset (Fin n) => anfCoeff F S ≠ 0)

/-- 介于 `A` 与 `S` 之间的集合个数。 -/
theorem card_filter_subset_inter {α : Type*} [Fintype α] [DecidableEq α] (A S : Finset α) :
    ((Finset.univ.filter (fun T : Finset α => T ⊆ S)).filter (fun T => A ⊆ T)).card
      = if A ⊆ S then 2 ^ (S \ A).card else 0 := by
  by_cases hA : A ⊆ S
  · rw [if_pos hA]
    have himg : ((Finset.univ.filter (fun T : Finset α => T ⊆ S)).filter (fun T => A ⊆ T))
        = (S \ A).powerset.image (fun U => A ∪ U) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_powerset]
      constructor
      · rintro ⟨hTS, hAT⟩
        refine ⟨T \ A, fun x hx => Finset.mem_sdiff.mpr
          ⟨hTS (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩, ?_⟩
        rw [Finset.union_comm, Finset.sdiff_union_of_subset hAT]
      · rintro ⟨U, hU, rfl⟩
        refine ⟨?_, Finset.subset_union_left⟩
        intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · exact hA h
        · exact (Finset.mem_sdiff.mp (hU h)).1
    rw [himg]
    have hinj : Set.InjOn (fun U => A ∪ U) ↑((S \ A).powerset) := by
      intro U hU V hV hUV
      have hUV' : A ∪ U = A ∪ V := hUV
      have hU' : U ⊆ S \ A := Finset.mem_powerset.mp hU
      have hV' : V ⊆ S \ A := Finset.mem_powerset.mp hV
      ext x
      constructor
      · intro hx
        have hx' : x ∈ A ∪ U := Finset.mem_union_right A hx
        rw [hUV'] at hx'
        rcases Finset.mem_union.mp hx' with h1 | h1
        · exact absurd h1 (Finset.mem_sdiff.mp (hU' hx)).2
        · exact h1
      · intro hx
        have hx' : x ∈ A ∪ V := Finset.mem_union_right A hx
        rw [← hUV'] at hx'
        rcases Finset.mem_union.mp hx' with h1 | h1
        · exact absurd h1 (Finset.mem_sdiff.mp (hV' hx)).2
        · exact h1
    rw [Finset.card_image_of_injOn hinj, Finset.card_powerset]
  · rw [if_neg hA, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro hT hAT
    exact hA (Subset.trans hAT hT)

/-- 单项式的 ANF 系数：恰在其自身处为 `1`。 -/
theorem anfCoeff_monEval {n : ℕ} (A S : Finset (Fin n)) :
    anfCoeff (fun x => monEval A x) S = if A = S then 1 else 0 := by
  unfold anfCoeff
  simp only [monEval_chiVec]
  rw [Finset.sum_boole, card_filter_subset_inter]
  by_cases hA : A ⊆ S
  · rw [if_pos hA]
    by_cases hEq : A = S
    · rw [if_pos hEq, hEq, Finset.sdiff_self]
      norm_num
    · rw [if_neg hEq]
      have hne : (S \ A).card ≠ 0 := by
        intro hz
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hz
        exact hEq (Finset.Subset.antisymm hA hz)
      have hpow : ((2 ^ (S \ A).card : ℕ) : ZMod 2) = 0 := by
        rw [Nat.cast_pow]
        have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
        rw [h2]
        exact zero_pow hne
      rw [hpow]
  · rw [if_neg hA]
    rw [if_neg (show ¬(A = S) from fun hEq => hA (hEq ▸ Finset.Subset.refl S))]
    simp

/-- 单项式族 `E` 的（`ZMod 2`）线性和的 `S`-处 ANF 系数等于
`E` 中“化为 `S`”的单项式个数（模 2）。 -/
theorem anfCoeff_finset_sum {n : ℕ} (E : Finset (Finset (Fin n))) (S : Finset (Fin n)) :
    anfCoeff (fun x => ∑ A ∈ E, monEval A x) S = if S ∈ E then 1 else 0 := by
  unfold anfCoeff
  rw [Finset.sum_comm]
  have hinner : ∀ A : Finset (Fin n),
      (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T ⊆ S), monEval A (chiVec T))
        = if A = S then (1 : ZMod 2) else 0 := by
    intro A
    exact anfCoeff_monEval A S
  trans ∑ A ∈ E, (if A = S then (1 : ZMod 2) else 0)
  · exact Finset.sum_congr rfl (fun A _ => hinner A)
  · rw [Finset.sum_boole]
    by_cases hmem : S ∈ E
    · rw [if_pos hmem]
      have hf : E.filter (fun A => A = S) = {S} := by
        ext A
        constructor
        · intro h
          exact Finset.mem_singleton.mpr (Finset.mem_filter.mp h).2
        · intro h
          rw [Finset.mem_singleton] at h
          exact Finset.mem_filter.mpr ⟨h ▸ hmem, h⟩
      rw [hf]
      simp
    · rw [if_neg hmem]
      have hf : E.filter (fun A => A = S) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro A
        simp only [Finset.mem_filter, not_and]
        intro hAE hEq
        exact hmem (hEq ▸ hAE)
      rw [hf]
      simp

/-- 单项式族线性组合的 ANF 支撑含于该族。 -/
theorem anfSupport_finset_sum_subset {n : ℕ} (E : Finset (Finset (Fin n))) :
    anfSupportFB (fun x => ∑ A ∈ E, monEval A x) ⊆ E := by
  intro S hS
  by_contra hS'
  have hc := anfCoeff_finset_sum E S
  rw [if_neg hS'] at hc
  exact (Finset.mem_filter.mp hS).2 hc

/-! ## 5. 底因子表示：Ω4.3 的组合核心

模拟 plan_v4/13 §四 的消元不变量（iii)–(iv)：消去全部回传位后，每一项是至多
`b+1` 个底因子之积。这里把“底因子”抽象为 `n+p` 个生成元
（`n` 个原始变量 + `p` 个前向信号所携带的原始单项式），每个生成元
`g` 通过 `bm g : Finset (Fin n)` 实现为原始变量上的单项式。

`o4_feedback_anf_bound_core`：若函数是某个“每个单项式至多由 `b+1` 个底因子组成”
的展开的 `ZMod 2` 线性和，则其 ANF 支撑
`≤ ∑_{j=0}^{b+1} C(n+p, j)`。 -/

/-- Ω4.3 普适多轮回传 ANF 上界的组合核心。

设展开族 `E` 由 `Fin n ⊕ Fin p` 上的底因子集合组成（`n` 个原始变量 + `p` 个前向
信号单项式），`bm` 把每个底因子实现为 `Fin n` 上的单项式；若 `E` 中每个集合的基数
`≤ b+1`，则把 `E` 逐项实现后所得的函数的 ANF 支撑不超过
`∑_{j=0}^{b+1} C(n+p, j)`。 -/
theorem o4_feedback_anf_bound_core (n p b : ℕ)
    (E : Finset (Finset (Fin n ⊕ Fin p))) (bm : Fin n ⊕ Fin p → Finset (Fin n))
    (hdeg : ∀ A ∈ E, A.card ≤ b + 1) :
    (anfSupportFB (fun x => ∑ A ∈ E, monEval (A.biUnion bm) x)).card
      ≤ ∑ j ∈ Finset.range (b + 2), (n + p).choose j := by
  -- 支撑含于“实现后的底因子集合”之像
  have hsub : anfSupportFB (fun x => ∑ A ∈ E, monEval (A.biUnion bm) x)
      ⊆ E.image (fun A => A.biUnion bm) := by
    intro S hS
    by_contra hS'
    have hcoeff : anfCoeff (fun x => ∑ A ∈ E, monEval (A.biUnion bm) x) S
        = ((E.filter (fun A => A.biUnion bm = S)).card : ZMod 2) := by
      unfold anfCoeff
      rw [Finset.sum_comm]
      have hinner : ∀ A : Finset (Fin n ⊕ Fin p),
          (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T ⊆ S),
              monEval (A.biUnion bm) (chiVec T))
            = if A.biUnion bm = S then (1 : ZMod 2) else 0 := by
        intro A
        exact anfCoeff_monEval (A.biUnion bm) S
      trans ∑ A ∈ E, (if A.biUnion bm = S then (1 : ZMod 2) else 0)
      · exact Finset.sum_congr rfl (fun A _ => hinner A)
      · rw [Finset.sum_boole]
    have hne := (Finset.mem_filter.mp hS).2
    rw [hcoeff] at hne
    have hcard : (E.filter (fun A => A.biUnion bm = S)).card ≠ 0 := by
      intro h0
      rw [h0] at hne
      exact hne (by simp)
    obtain ⟨A, hA⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcard)
    exact hS' (Finset.mem_image.mpr ⟨A, (Finset.mem_filter.mp hA).1,
      (Finset.mem_filter.mp hA).2⟩)
  calc (anfSupportFB (fun x => ∑ A ∈ E, monEval (A.biUnion bm) x)).card
      ≤ (E.image (fun A => A.biUnion bm)).card := Finset.card_le_card hsub
    _ ≤ E.card := Finset.card_image_le
    _ ≤ (Finset.univ.filter (fun A : Finset (Fin n ⊕ Fin p) => A.card ≤ b + 1)).card :=
        Finset.card_le_card (fun A hA => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hdeg A hA)
    _ = ∑ j ∈ Finset.range (b + 2), (n + p).choose j := by
        rw [card_monomials_le']
        simp [Fintype.card_sum]

/-- `Finset` 版本的单轮分块计数：`(x∨y)`-展开每块的非平凡单项式数为 `3^L`。 -/
theorem block_r_count (L : ℕ) : Fintype.card (Fin L → Fin 3) = 3 ^ L := by
  simp

/-- `(1+u v)`-展开每块的非平凡单项式数为 `2^L - 1`。 -/
theorem block_t_count (L : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin L) => S.Nonempty)).card = 2 ^ L - 1 := by
  have h : (Finset.univ : Finset (Finset (Fin L))).filter (fun S => S.Nonempty)
      = (Finset.univ : Finset (Finset (Fin L))).erase ∅ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    constructor
    · intro hne h0
      obtain ⟨x, hx⟩ := hne
      rw [h0] at hx
      exact Finset.notMem_empty x hx
    · intro hne
      by_contra hc
      exact hne (Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => hc ⟨x, hx⟩))
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin]

/-! ## 6. PARTIAL 说明

本文件已完整证明（无 `sorry`/`axiom`/`native_decide`）：

* `card_monomials_le` / `card_monomials_le'`：`∑_{j≤d} C(N,j)` 计数恒等式；
* `zmod2_mul_self`、`zmod2_prod_idem`、`prod_union_of_idem`：`ZMod 2` 幂等代数；
* `monEval_chiVec`、`card_filter_subset_inter`、`anfCoeff_monEval`、
  `anfCoeff_finset_sum`、`anfSupport_finset_sum_subset`：ANF（Möbius）微积分；
* `o4_feedback_anf_bound_core`：Ω4.3 上界的**组合核心**——任何由“底因子数 `≤ b+1` 的
  展开”实现的函数，其 ANF 支撑 `≤ ∑_{j=0}^{b+1} C(n+p,j)`；
* `block_r_count`、`block_t_count`：单轮分块构造的两条计数恒等式
  （`3^L` 个 `(x∨y)` 展开单项式；`2^L−1` 个非平凡 `(1+uv)` 单项式）。

**PARTIAL（未在本文件中形式化，不阻塞）**：

1. `o4_feedback_anf_bound`（协议层）：A 只做 XOR、B 只做 AND、固定 DAG 拓扑的多轮
   协议语义（`Computable` 归纳谓词）及其消元不变量（逐个消去回传位、利用
   `s_j² = s_j` 合并重复因子）**尚未**形式化。本文件证明的是该证明路线中的组合核心
   （消元后的度数界 `≤ b+1` 与计数），协议层的“展开求值 = 布尔输出”桥接仍未建。
   因此不陈述协议层定理，以免静默弱化模型假设。
2. `o4_fm_feedback_lower`：`3^m(2^m−1) ≤ ∑_{j≤b+1} C(4m+p,j)` 的实例化需要先接入
   Ω4.1 的 `|supp_ANF(F_m)| = 3^m(2^m−1)`（在 `FlatteningCost.lean`，本文件不依赖它以
   保持模块稳定）；数值锚点 `m=1000, p≤10^6 ⟹ b ≥ 187` 是大规模数值估计，未形式化。
3. `o4_fm_block_upper`：仅证明了单轮分块构造的两条组合计数恒等式（`block_r_count`、
   `block_t_count`）；传输量公式
   `p₁ = Σ 3^{L₁} + Σ(2^{L₂}−1)`、`b = k₁+k₂`、`p = p₁+2` 的算术恒等式与
   `m=1000` 的具体分块锚点（`b=215` / 等块 `L=8` 时总传输 `852252 ≤ 10^6`）未形式化。
-/

