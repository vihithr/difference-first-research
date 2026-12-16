/-
# MathlibEnv.V6R22.LagBridge

R22（题书 22 号）**冻结接口**：把有限状态机上的“读头递推”接到旧 `V6R21.Basic` 的
`Machine.lamM`。

设计要点（题书 §2.2）：

* 任意有限类型 `Q` 上只做代数：`s0 s1 : Q → Q`，平稳权 `π : Q → ℚ`；
* `QAdvance f q = (∑_{p: s0 p = q} f p + ∑_{p: s1 p = q} f p)/2`，`QU π q = (∑_{p: s1 p=q} π p − ∑_{p: s0 p=q} π p)/2`；
* 读头 `g : ℕ → Q → ℚ` 满足 `QU π = π · g 1` 与 `QAdvance (π · g m) = π · g (m+1)`，
  则对任意 `e : Q ≃ Fin r`，`toMachine e s0 s1` 的 `lamM` 等于 `∑ q, π q * (g m q)^2`；
* 强连通与平稳性也沿 `e` 搬运，最终一次接旧接口，不展开大矩阵。

字面形式用 `rfl` 引理钉住。本文件不使用占位证明或非安全特性。
-/
import Mathlib
import MathlibEnv.V6R21.Basic

set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R22

open MathlibEnv.V6R21 (Machine)
open MathlibEnv.V6R21.Machine (wNormSq)

/-! ## 一、`Machine` 侧的推进与读头准则 -/

section MachineSide

variable {r : ℕ}

/-- 一步推进：行向量 `f` 右乘 `P`。 -/
def advance (M : Machine r) (f : Fin r → ℚ) : Fin r → ℚ :=
  fun q => ∑ p, f p * M.Pmat p q

/-- 从 `u = πD` 出发的迭代：`iterVec M π n = u P^n`（`n = m - 1`）。 -/
def iterVec (M : Machine r) (π : Fin r → ℚ) : ℕ → Fin r → ℚ
  | 0 => M.uVec π
  | n + 1 => advance M (iterVec M π n)

@[simp] theorem iterVec_zero (M : Machine r) (π : Fin r → ℚ) :
    iterVec M π 0 = M.uVec π := rfl

@[simp] theorem iterVec_succ (M : Machine r) (π : Fin r → ℚ) (n : ℕ) :
    iterVec M π (n + 1) = advance M (iterVec M π n) := rfl

/-- `advance` 的逐点展开。 -/
theorem advance_apply (M : Machine r) (f : Fin r → ℚ) (q : Fin r) :
    advance M f q = ∑ p, f p * M.Pmat p q := rfl

/-- 用两张转移表的原像和表示 `advance`。 -/
theorem advance_eq_preimage_sum (M : Machine r) (f : Fin r → ℚ) (q : Fin r) :
    advance M f q =
      ((∑ p, if M.step0 p = q then f p else 0) +
        (∑ p, if M.step1 p = q then f p else 0)) / 2 := by
  unfold advance
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Machine.Pmat_unfold, Machine.Tmat_unfold, Machine.Tmat_unfold]
  split_ifs <;> simp_all <;> ring

/-- 用两张转移表的原像差表示 `uVec`。 -/
theorem uVec_eq_preimage_diff (M : Machine r) (π : Fin r → ℚ) (q : Fin r) :
    M.uVec π q =
      ((∑ p, if M.step1 p = q then π p else 0) -
        (∑ p, if M.step0 p = q then π p else 0)) / 2 := by
  rw [Machine.uVec_unfold]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Machine.Dmat_unfold, Machine.Tmat_unfold, Machine.Tmat_unfold]
  split_ifs <;> simp_all <;> ring

/-- `advance` 就是右乘 `P`：`advance M f = f ᵥ* M.Pmat`（逐点 `rfl`）。 -/
theorem advance_eq_vecMul (M : Machine r) (f : Fin r → ℚ) :
    advance M f = Matrix.vecMul f M.Pmat := by
  funext q
  rw [Matrix.vecMul_apply_eq_sum]
  rfl

/-- `iterVec` 就是 `u` 右乘矩阵幂。 -/
theorem vecMul_pow_eq_iterVec (M : Machine r) (π : Fin r → ℚ) (n : ℕ) :
    Matrix.vecMul (M.uVec π) (M.Pmat ^ n) = iterVec M π n := by
  induction n with
  | zero => simp [iterVec]
  | succ n ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih, iterVec_succ, advance_eq_vecMul]

/-- `lamM` 的迭代形式（对 `m ≥ 1` 即 `iterVec (m-1)`；`m = 0` 时两边都按 `P^0 = I`）。 -/
theorem lamM_eq_iterVec (M : Machine r) (π : Fin r → ℚ) (m : ℕ) :
    M.lamM π m = wNormSq π (iterVec M π (m - 1)) := by
  unfold Machine.lamM
  rw [vecMul_pow_eq_iterVec]

/-- **读头准则**：若 `u = π · g 1` 且 `π · g m` 经一步推进成 `π · g (m+1)`，
则 `lamM π m = ∑ q, π q * (g m q)^2`（`m ≥ 1`）。 -/
theorem lamM_eq_of_readhead (M : Machine r) (π : Fin r → ℚ) (g : ℕ → Fin r → ℚ)
    (hpos : ∀ q, π q ≠ 0)
    (h1 : M.uVec π = fun q => π q * g 1 q)
    (hstep : ∀ m : ℕ, 1 ≤ m → advance M (fun q => π q * g m q) = fun q => π q * g (m + 1) q) :
    ∀ m : ℕ, 1 ≤ m → M.lamM π m = ∑ q, π q * (g m q) ^ 2 := by
  have hiter : ∀ n : ℕ, iterVec M π n = fun q => π q * g (n + 1) q := by
    intro n
    induction n with
    | zero =>
      simp only [iterVec_zero]
      exact h1
    | succ n ih =>
      rw [iterVec_succ, ih]
      exact hstep (n + 1) (by omega)
  intro m _hm
  rw [lamM_eq_iterVec, hiter (m - 1)]
  have hm' : m - 1 + 1 = m := by omega
  rw [hm']
  unfold wNormSq
  refine Finset.sum_congr rfl (fun q _ => ?_)
  have hq := hpos q
  field_simp [hq]

end MachineSide

/-! ## 二、抽象有限状态类型 `Q` 与搬运 -/

section AbstractQ

variable {Q : Type*} [Fintype Q] [DecidableEq Q]
variable {r : ℕ}

/-- 抽象一步推进：`(A_0 f + A_1 f)/2`。 -/
def QAdvance (s0 s1 : Q → Q) (f : Q → ℚ) : Q → ℚ :=
  fun q =>
    ((∑ p, if s0 p = q then f p else 0) +
      (∑ p, if s1 p = q then f p else 0)) / 2

/-- 抽象 `u = πD`：`(A_1 π − A_0 π)/2`。 -/
def QU (s0 s1 : Q → Q) (π : Q → ℚ) : Q → ℚ :=
  fun q =>
    ((∑ p, if s1 p = q then π p else 0) -
      (∑ p, if s0 p = q then π p else 0)) / 2

/-- 抽象平稳性（行向量约定）。 -/
def QIsStationary (s0 s1 : Q → Q) (π : Q → ℚ) : Prop :=
  ∀ q, (∑ p, π p * (if s0 p = q then (1 : ℚ) else 0) +
      ∑ p, π p * (if s1 p = q then (1 : ℚ) else 0)) / 2 = π q

/-- 抽象强连通（两个字母的边合起来）。 -/
def QStronglyConnected (s0 s1 : Q → Q) : Prop :=
  ∀ p q : Q, Relation.ReflTransGen (fun a b => s0 a = b ∨ s1 a = b) p q

/-- 沿等价 `e : Q ≃ Fin r` 搬运出的机器。 -/
def toMachine (e : Q ≃ Fin r) (s0 s1 : Q → Q) : Machine r :=
  ⟨fun i => e (s0 (e.symm i)), fun i => e (s1 (e.symm i))⟩

/-- 沿 `e` 搬运平稳权。 -/
def pushPi (e : Q ≃ Fin r) (π : Q → ℚ) : Fin r → ℚ := fun i => π (e.symm i)

/-- 沿 `e` 搬运函数。 -/
def pushF (e : Q ≃ Fin r) (f : Q → ℚ) : Fin r → ℚ := fun i => f (e.symm i)

@[simp] theorem toMachine_step0 (e : Q ≃ Fin r) (s0 s1 : Q → Q) (i : Fin r) :
    (toMachine e s0 s1).step0 i = e (s0 (e.symm i)) := rfl

@[simp] theorem toMachine_step1 (e : Q ≃ Fin r) (s0 s1 : Q → Q) (i : Fin r) :
    (toMachine e s0 s1).step1 i = e (s1 (e.symm i)) := rfl

@[simp] theorem pushPi_apply (e : Q ≃ Fin r) (π : Q → ℚ) (i : Fin r) :
    pushPi e π i = π (e.symm i) := rfl

@[simp] theorem pushF_apply (e : Q ≃ Fin r) (f : Q → ℚ) (i : Fin r) :
    pushF e f i = f (e.symm i) := rfl

@[simp] theorem pushPi_e (e : Q ≃ Fin r) (π : Q → ℚ) (q : Q) :
    pushPi e π (e q) = π q := by simp [pushPi]

@[simp] theorem pushF_e (e : Q ≃ Fin r) (f : Q → ℚ) (q : Q) :
    pushF e f (e q) = f q := by simp [pushF]

/-- 求和沿 `e` 换元（正向）。 -/
theorem sum_Q_eq_sum_Fin (e : Q ≃ Fin r) (f : Q → ℚ) :
    (∑ q : Q, f q) = ∑ i : Fin r, f (e.symm i) := by
  rw [← Fintype.sum_equiv e f (fun i => f (e.symm i))]
  intro q
  simp

/-- 求和沿 `e` 换元（反向，方便把 `Fin r` 上的和拉回 `Q`）。 -/
theorem sum_Fin_eq_sum_Q (e : Q ≃ Fin r) (f : Fin r → ℚ) :
    (∑ i : Fin r, f i) = ∑ q : Q, f (e q) := by
  rw [← Fintype.sum_equiv e (fun q => f (e q)) f]
  intro q
  simp

/-- 搬运 `advance`：`advance (toMachine e s0 s1) (pushF e f) (e q) = QAdvance s0 s1 f q`。 -/
theorem advance_push (e : Q ≃ Fin r) (s0 s1 : Q → Q) (f : Q → ℚ) (q : Q) :
    advance (toMachine e s0 s1) (pushF e f) (e q) = QAdvance s0 s1 f q := by
  rw [advance_eq_preimage_sum]
  have h0 : (∑ p : Fin r, if (toMachine e s0 s1).step0 p = e q then pushF e f p else 0)
      = ∑ x : Q, if s0 x = q then f x else 0 := by
    rw [sum_Fin_eq_sum_Q e]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp
  have h1 : (∑ p : Fin r, if (toMachine e s0 s1).step1 p = e q then pushF e f p else 0)
      = ∑ x : Q, if s1 x = q then f x else 0 := by
    rw [sum_Fin_eq_sum_Q e]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp
  rw [h0, h1]
  rfl

/-- 搬运 `uVec`。 -/
theorem uVec_push (e : Q ≃ Fin r) (s0 s1 : Q → Q) (π : Q → ℚ) (q : Q) :
    (toMachine e s0 s1).uVec (pushPi e π) (e q) = QU s0 s1 π q := by
  rw [uVec_eq_preimage_diff]
  have h0 : (∑ p : Fin r, if (toMachine e s0 s1).step0 p = e q then pushPi e π p else 0)
      = ∑ x : Q, if s0 x = q then π x else 0 := by
    rw [sum_Fin_eq_sum_Q e]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp
  have h1 : (∑ p : Fin r, if (toMachine e s0 s1).step1 p = e q then pushPi e π p else 0)
      = ∑ x : Q, if s1 x = q then π x else 0 := by
    rw [sum_Fin_eq_sum_Q e]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp
  rw [h0, h1]
  rfl

/-- 强连通沿 `e` 搬运。 -/
theorem toMachine_stronglyConnected (e : Q ≃ Fin r) (s0 s1 : Q → Q)
    (h : QStronglyConnected s0 s1) : (toMachine e s0 s1).StronglyConnected := by
  intro i j
  obtain ⟨a, rfl⟩ := e.surjective i
  obtain ⟨b, rfl⟩ := e.surjective j
  have hq : Relation.ReflTransGen (fun x y => s0 x = y ∨ s1 x = y) a b := h a b
  -- 先沿 `e` 把关系送到 `Fin r`
  have h' : Relation.ReflTransGen
      (fun x y : Fin r => (toMachine e s0 s1).step0 x = y ∨ (toMachine e s0 s1).step1 x = y)
      (e a) (e b) := by
    induction hq with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      refine ih.tail ?_
      rcases hbc with hbc | hbc
      · left; simp [toMachine, hbc]
      · right; simp [toMachine, hbc]
  change Relation.ReflTransGen
    (fun x y : Fin r => (toMachine e s0 s1).step0 x = y ∨ (toMachine e s0 s1).step1 x = y)
    (e a) (e b)
  exact h'

/-- 搬运后的 `Pmat` 在 `e` 下的逐点展开。 -/
theorem Pmat_toMachine_apply (e : Q ≃ Fin r) (s0 s1 : Q → Q) (q q' : Q) :
    (toMachine e s0 s1).Pmat (e q) (e q') =
      ((if s0 q = q' then (1 : ℚ) else 0) + (if s1 q = q' then (1 : ℚ) else 0)) / 2 := by
  unfold Machine.Pmat Machine.Tmat toMachine
  simp only [Equiv.symm_apply_apply]
  have h0 : (e (s0 q) = e q') ↔ s0 q = q' := e.injective.eq_iff
  have h1 : (e (s1 q) = e q') ↔ s1 q = q' := e.injective.eq_iff
  by_cases h0' : s0 q = q' <;> by_cases h1' : s1 q = q' <;> simp [h0, h1, h0', h1']

/-- 平稳性沿 `e` 搬运。 -/
theorem toMachine_isStationary (e : Q ≃ Fin r) (s0 s1 : Q → Q) (π : Q → ℚ)
    (hpos : ∀ q, 0 ≤ π q) (hsum : ∑ q, π q = 1) (hstat : QIsStationary s0 s1 π) :
    (toMachine e s0 s1).IsStationary (pushPi e π) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact hpos (e.symm i)
  · rw [sum_Fin_eq_sum_Q e]
    simpa [pushPi] using hsum
  · intro j
    obtain ⟨j', rfl⟩ := e.surjective j
    rw [sum_Fin_eq_sum_Q e, pushPi_e]
    have hterm : ∀ q : Q,
        pushPi e π (e q) * (toMachine e s0 s1).Pmat (e q) (e j') =
          π q * ((if s0 q = j' then (1 : ℚ) else 0) + (if s1 q = j' then (1 : ℚ) else 0)) / 2 := by
      intro q
      rw [pushPi_e, Pmat_toMachine_apply]
      ring
    rw [Finset.sum_congr rfl (fun q _ => hterm q)]
    rw [← hstat j']
    rw [← Finset.sum_div]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    ring

/-- **抽象读头准则**：在 `Q` 上验证读头递推，即得搬运后机器的 `lamM` 公式。 -/
theorem lamM_eq_of_readheadQ (e : Q ≃ Fin r) (s0 s1 : Q → Q) (π : Q → ℚ)
    (g : ℕ → Q → ℚ) (hpos : ∀ q, π q ≠ 0)
    (h1 : ∀ q, QU s0 s1 π q = π q * g 1 q)
    (hstep : ∀ m : ℕ, 1 ≤ m → ∀ q, QAdvance s0 s1 (fun p => π p * g m p) q = π q * g (m + 1) q) :
    ∀ m : ℕ, 1 ≤ m →
      (toMachine e s0 s1).lamM (pushPi e π) m = ∑ q : Q, π q * (g m q) ^ 2 := by
  intro m hm
  have hmain := lamM_eq_of_readhead (toMachine e s0 s1) (pushPi e π)
    (fun m i => g m (e.symm i)) ?hpos' ?h1' ?hstep'
  · rw [hmain m hm, sum_Fin_eq_sum_Q e]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    simp [pushPi]
  · intro i
    exact hpos (e.symm i)
  · funext i
    have := uVec_push e s0 s1 π (e.symm i)
    simpa [pushPi, pushF] using this.trans (h1 (e.symm i))
  · intro m hm
    funext i
    have h2 := hstep m hm (e.symm i)
    have hthis : advance (toMachine e s0 s1) (pushF e (fun p => π p * g m p)) i
        = QAdvance s0 s1 (fun p => π p * g m p) (e.symm i) := by
      simpa using advance_push e s0 s1 (fun p => π p * g m p) (e.symm i)
    -- 目标：advance M (π' · g m) = π' · g (m+1)
    have hleft : advance (toMachine e s0 s1) (fun i => pushPi e π i * g m (e.symm i))
        = advance (toMachine e s0 s1) (pushF e (fun p => π p * g m p)) := rfl
    rw [hleft, hthis, h2]
    rfl

end AbstractQ

/-! ## 三、有限支撑的 `tsum`（供无限和命题使用） -/

/-- 若 `f : ℕ → ℝ` 在 `M` 之后恒为零，则可求和。 -/
theorem summable_of_eventually_zero {f : ℕ → ℝ} {M : ℕ}
    (h : ∀ m, M ≤ m → f m = 0) : Summable f := by
  classical
  exact summable_of_ne_finset_zero (s := Finset.range M) (fun b hb => h b (by simpa using hb))

/-- 若 `f : ℕ → ℝ` 在 `M` 之后恒为零，则可求和且 `tsum` 等于前 `M` 项和。 -/
theorem summable_and_tsum_eq_sum_of_eventually_zero {f : ℕ → ℝ} {M : ℕ}
    (h : ∀ m, M ≤ m → f m = 0) : Summable f ∧ (∑' m, f m) = ∑ m ∈ Finset.range M, f m := by
  refine ⟨summable_of_eventually_zero h, ?_⟩
  exact tsum_eq_sum (s := Finset.range M) (fun b hb => h b (by simpa using hb))

/-! ## 四、字面形式钉 -/

section QUnfold

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

@[simp] theorem QAdvance_unfold (s0 s1 : Q → Q) (f : Q → ℚ) (q : Q) :
    QAdvance s0 s1 f q =
      ((∑ p, if s0 p = q then f p else 0) +
        (∑ p, if s1 p = q then f p else 0)) / 2 := rfl

@[simp] theorem QU_unfold (s0 s1 : Q → Q) (π : Q → ℚ) (q : Q) :
    QU s0 s1 π q =
      ((∑ p, if s1 p = q then π p else 0) -
        (∑ p, if s0 p = q then π p else 0)) / 2 := rfl

end QUnfold

end MathlibEnv.V6R22






