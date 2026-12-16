/-
# MathlibEnv.Track4c_CrossEntropy

Track 4 续证模块（并行小队 track4c）：
* **T4.5**（知识蒸馏混合交叉熵最优目标定理）
* **T4.4**（自回归序列交叉熵链式分解，一般长度 `T`）

底座全部来自 `MathlibEnv.Common`（`IsPMF`、`entropy`、`crossEntropy`、`klDiv`、
`klDiv_nonneg`、`klDiv_eq_zero_iff`、`crossEntropy_eq_entropy_add_kl`）。
熵一律以 bit 为单位：`Real.logb 2`。
-/
import MathlibEnv.Common

open Finset
open scoped BigOperators
open Classical

set_option linter.style.haveILetI false

namespace MathlibEnv.Track4c

section Distill

variable {ι : Type*} [Fintype ι]

/-! ## 1. T4.5：知识蒸馏混合交叉熵最优目标定理 -/

/-- 蒸馏学生模型：`M = (1 - α) • P + α • P_T`。 -/
noncomputable def distillMix (P PT : ι → ℝ) (α : ℝ) : ι → ℝ :=
  fun i => (1 - α) * P i + α * PT i

/-- 混合分布是概率分布（凸组合）。 -/
theorem distillMix_isPMF (P PT : ι → ℝ) (hP : IsPMF P) (hPT : IsPMF PT) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : IsPMF (distillMix P PT α) where
  nonneg i := by
    have h1 : 0 ≤ 1 - α := by linarith
    have ha := mul_nonneg h1 (hP.nonneg i)
    have hb := mul_nonneg hα0 (hPT.nonneg i)
    simp only [distillMix]
    linarith
  sum_eq_one := by
    have hsa : (∑ i, (1 - α) * P i) = (1 - α) * ∑ i, P i := by
      rw [Finset.mul_sum]
    have hsb : (∑ i, α * PT i) = α * ∑ i, PT i := by
      rw [Finset.mul_sum]
    simp only [distillMix, Finset.sum_add_distrib, hsa, hsb, hP.sum_eq_one, hPT.sum_eq_one]
    ring

/-- 交叉熵对第一个变量线性。 -/
theorem crossEntropy_distillMix_linear (P PT Q : ι → ℝ) (α : ℝ) :
    (1 - α) * crossEntropy P Q + α * crossEntropy PT Q
      = crossEntropy (distillMix P PT α) Q := by
  have hsum : (∑ i, ((1 - α) * P i + α * PT i) * Real.logb 2 (Q i))
      = (1 - α) * (∑ i, P i * Real.logb 2 (Q i))
        + α * (∑ i, PT i * Real.logb 2 (Q i)) := by
    have hsplit : (∑ i, ((1 - α) * P i + α * PT i) * Real.logb 2 (Q i))
        = (∑ i, (1 - α) * (P i * Real.logb 2 (Q i)))
          + ∑ i, α * (PT i * Real.logb 2 (Q i)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [hsplit, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold crossEntropy distillMix
  rw [hsum]
  ring

/-- **T4.5 主恒等式**：`(1-α)H(P,Q) + αH(P_T,Q) = H(M) + D_KL(M ‖ Q)`。 -/
theorem crossEntropy_distillMix_eq_entropy_add_kl (P PT Q : ι → ℝ) (hP : IsPMF P)
    (hPT : IsPMF PT) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hQpos : ∀ i, distillMix P PT α i ≠ 0 → 0 < Q i) :
    (1 - α) * crossEntropy P Q + α * crossEntropy PT Q
      = entropy (distillMix P PT α) + klDiv (distillMix P PT α) Q := by
  have hM : IsPMF (distillMix P PT α) := distillMix_isPMF P PT hP hPT hα0 hα1
  have hMsum : ∑ i, distillMix P PT α i = 1 := hM.sum_eq_one
  rw [crossEntropy_distillMix_linear P PT Q α,
    crossEntropy_eq_entropy_add_kl _ _ hQpos]

/-- **T4.5 最优性**：学生 `Q` 的交叉熵不小于混合分布熵 `H(M)`。 -/
theorem entropy_distillMix_le_crossEntropy (P PT Q : ι → ℝ) (hP : IsPMF P)
    (hPT : IsPMF PT) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hQ : IsPMF Q)
    (hQpos : ∀ i, distillMix P PT α i ≠ 0 → 0 < Q i) :
    entropy (distillMix P PT α) ≤ crossEntropy (distillMix P PT α) Q := by
  have hM : IsPMF (distillMix P PT α) := distillMix_isPMF P PT hP hPT hα0 hα1
  rw [crossEntropy_eq_entropy_add_kl _ _ hQpos]
  have := klDiv_nonneg (distillMix P PT α) Q hM hQ hQpos
  linarith

/-- **T4.5 最优性刻画**：等号成立当且仅当学生 `Q` 在 `M` 的支撑上与 `M` 一致
（即唯一最优学生 `Q* = M`，在 `M` 的支撑上意义下唯一）。 -/
theorem crossEntropy_distillMix_eq_entropy_iff (P PT Q : ι → ℝ) (hP : IsPMF P)
    (hPT : IsPMF PT) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hQ : IsPMF Q)
    (hQpos : ∀ i, distillMix P PT α i ≠ 0 → 0 < Q i) :
    crossEntropy (distillMix P PT α) Q = entropy (distillMix P PT α)
      ↔ ∀ i, distillMix P PT α i ≠ 0 → Q i = distillMix P PT α i := by
  have hM : IsPMF (distillMix P PT α) := distillMix_isPMF P PT hP hPT hα0 hα1
  rw [crossEntropy_eq_entropy_add_kl _ _ hQpos, add_eq_left]
  rw [klDiv_eq_zero_iff (distillMix P PT α) Q hM hQ hQpos]
  exact ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩

/-- **T4.5 最优学生存在**：`Q = M` 达到最小交叉熵 `H(M)`。 -/
theorem crossEntropy_distillMix_self (P PT : ι → ℝ) (hP : IsPMF P) (hPT : IsPMF PT)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    crossEntropy (distillMix P PT α) (distillMix P PT α) = entropy (distillMix P PT α) := by
  have hM : IsPMF (distillMix P PT α) := distillMix_isPMF P PT hP hPT hα0 hα1
  have hQpos : ∀ i, distillMix P PT α i ≠ 0 → 0 < distillMix P PT α i := fun i hi =>
    lt_of_le_of_ne (hM.nonneg i) (Ne.symm hi)
  refine (crossEntropy_distillMix_eq_entropy_iff P PT _ hP hPT hα0 hα1 hM hQpos).mpr ?_
  intro i _
  rfl

/-! ## 2. T4.4：自回归序列交叉熵链式分解（一般长度 T）

编码方案：T 长词空间 Vec α T = Fin T → α（Vec 为本文件内的 bbrev）。
* 前缀投影 	runc T t : Vec α T → Vec α t：x ↦ fun i : Fin t => x (Fin.castLE h i)；
  由 Lean 4 的定义性证明无关性，投影对 h 的证明项不敏感（	runc_irrel := rfl）。
* 前缀边缘 margAt P t h pre = ∑ x, if trunc T t x = pre then P x else 0
  （指示函数求和形式：对后缀求和天然由 if 消去，无需 Fin.append/后缀双射）。
* 由 snoc 双射 Vec α (T+1) ≃ Vec α T × α（snocEquiv）与重指标引理
  sum_vec_succ，每步归纳都把末位拆出（这是链式法则 + H(X_T | X_{<T}) 的编码方式）。
* 条件行 condRow P t pre = margAt P (t+1) (snoc pre a) / margAt P t pre；
  链项 chainTerm P Q t = ∑_{pre} margAt P t pre * D_KL(condRow P t pre ‖ Q t pre)。
核心是 klDiv_arProb_chain（D_KL(P‖Q) = ∑_t 链项，对 T 归纳），
再由 Common.crossEntropy_eq_entropy_add_kl 得到交叉熵版本。
-/

abbrev Vec (α : Type) (n : ℕ) : Type := Fin n → α

section NoInst
variable {α : Type}

def trunc {n : ℕ} (k : ℕ) (hk : k ≤ n) (x : Vec α n) : Vec α k :=
  fun i => x (Fin.castLE hk i)

theorem trunc_irrel {n k : ℕ} (hk hk' : k ≤ n) (x : Vec α n) :
    trunc k hk x = trunc k hk' x := rfl

theorem trunc_top {n : ℕ} (x : Vec α n) : trunc n (le_refl n) x = x := by
  funext i; exact congrArg x (Fin.ext rfl)

theorem trunc_snoc {n k : ℕ} (p : Vec α n) (a : α) (hk : k ≤ n) (hk1 : k ≤ n + 1) :
    trunc k hk1 (Fin.snoc p a) = trunc k hk p := by
  funext i
  have hi : Fin.castLE hk1 i = (Fin.castLE hk i).castSucc := Fin.ext rfl
  simp only [trunc, hi, Fin.snoc_castSucc]

theorem trunc_init {n k : ℕ} (x : Vec α (n + 1)) (hk : k ≤ n) (hk1 : k ≤ n + 1) :
    trunc k hk1 x = trunc k hk (Fin.init x) := by
  funext i
  simp only [trunc, Fin.init]
  exact congrArg x (Fin.ext rfl)

/-- 词的前 `t` 位（`t : Fin n`）。 -/
def pref {n : ℕ} (x : Vec α n) (t : Fin n) : Vec α t.val :=
  trunc t.val (Nat.le_of_lt t.isLt) x

theorem pref_castSucc {n : ℕ} (x : Vec α (n + 1)) (t : Fin n) :
    pref x (Fin.castSucc t) = pref (Fin.init x) t := by
  simp only [pref, Fin.val_castSucc]
  exact trunc_init x (Nat.le_of_lt t.isLt) (Nat.le_of_lt (Fin.castSucc t).isLt)

theorem pref_last {n : ℕ} (x : Vec α (n + 1)) :
    pref x (Fin.last n) = Fin.init x := by
  funext i
  simp only [pref, Fin.val_last, trunc, Fin.init]
  exact congrArg x (Fin.ext rfl)

def snocEquiv (n : ℕ) : (Vec α n × α) ≃ Vec α (n + 1) where
  toFun q := Fin.snoc q.1 q.2
  invFun x := (Fin.init x, x (Fin.last n))
  left_inv q := by simp
  right_inv x := by simp

end NoInst

section Core
variable {α : Type} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
theorem sum_vec_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Vec α (n + 1) → M) :
    (∑ x : Vec α (n + 1), f x) = ∑ p : Vec α n, ∑ a : α, f (Fin.snoc p a) := by
  have h1 : (∑ x : Vec α (n + 1), f x)
      = ∑ q : Vec α n × α, f (Fin.snoc q.1 q.2) := by
    refine Fintype.sum_equiv (snocEquiv (α := α) n).symm (fun x => f x)
      (fun q => f (Fin.snoc q.1 q.2)) ?_
    intro x
    have hx : Fin.snoc ((snocEquiv (α := α) n).symm x).1
        ((snocEquiv (α := α) n).symm x).2 = x := by
      simp [snocEquiv]
    rw [hx]
  rw [h1, Fintype.sum_prod_type]

noncomputable def margAt {n : ℕ} (P : Vec α n → ℝ) (k : ℕ) (hk : k ≤ n)
    (pre : Vec α k) : ℝ :=
  ∑ x : Vec α n, if trunc k hk x = pre then P x else 0

theorem margAt_top {n : ℕ} (P : Vec α n → ℝ) (pre : Vec α n) :
    margAt P n (le_refl n) pre = P pre := by
  have htr : ∀ x : Vec α n, trunc n (le_refl n) x = x := fun x => trunc_top x
  unfold margAt
  rw [show (∑ x : Vec α n, (if trunc n (le_refl n) x = pre then P x else 0))
      = ∑ x : Vec α n, (if x = pre then P x else 0) from
    Finset.sum_congr rfl (fun x _ => by rw [htr x])]
  rw [Finset.sum_ite_eq']
  simp

/-- 取掉最后一位得到的边缘分布。 -/
noncomputable def initMarg {n : ℕ} (P : Vec α (n + 1) → ℝ) : Vec α n → ℝ :=
  fun p => ∑ a : α, P (Fin.snoc p a)

omit [DecidableEq α] in
theorem initMarg_isPMF {n : ℕ} {P : Vec α (n + 1) → ℝ} (hP : IsPMF P) :
    IsPMF (initMarg P) where
  nonneg p := Finset.sum_nonneg fun a _ => hP.nonneg (Fin.snoc p a)
  sum_eq_one := by
    have h : (∑ p : Vec α n, initMarg P p) = ∑ x : Vec α (n + 1), P x := by
      rw [sum_vec_succ n (fun x => P x)]
      rfl
    rw [h, hP.sum_eq_one]

theorem margAt_initMarg {n k : ℕ} (P : Vec α (n + 1) → ℝ) (hk : k ≤ n)
    (pre : Vec α k) :
    margAt (initMarg P) k hk pre = margAt P k (le_trans hk (Nat.le_succ n)) pre := by
  show (∑ x : Vec α n, if trunc k hk x = pre then initMarg P x else 0)
      = ∑ y : Vec α (n + 1),
        if trunc k (le_trans hk (Nat.le_succ n)) y = pre then P y else 0
  rw [sum_vec_succ n (fun y : Vec α (n + 1) =>
    if trunc k (le_trans hk (Nat.le_succ n)) y = pre then P y else 0)]
  have htr2 : ∀ (p : Vec α n) (a : α),
      trunc k (le_trans hk (Nat.le_succ n)) (Fin.snoc p a) = trunc k hk p :=
    fun p a => trunc_snoc p a hk _
  simp only [htr2]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  by_cases hp : trunc k hk p = pre
  · simp only [hp, ite_true]
    rfl
  · simp only [hp, ite_false, Finset.sum_const_zero]

theorem margAt_last {n : ℕ} (P : Vec α (n + 1) → ℝ) (pre : Vec α n) :
    margAt P n (Nat.le_succ n) pre = initMarg P pre := by
  have h := margAt_initMarg (P := P) (k := n) (hk := le_refl n) (pre := pre)
  rw [margAt_top] at h
  exact h.symm

/-! ## 条件行与自回归乘积 -/

/-- 第 `t` 位在给定前缀下的条件分布 `P(· | x_{<t})`（零边缘时取 0）。 -/
noncomputable def condRow {n : ℕ} (P : Vec α n → ℝ) (t : Fin n) (pre : Vec α t.val) :
    α → ℝ :=
  fun a => margAt P (t.val + 1) (Nat.succ_le_of_lt t.isLt) (Fin.snoc pre a)
    / margAt P t.val (Nat.le_of_lt t.isLt) pre

noncomputable def condRow_last {n : ℕ} (P : Vec α (n + 1) → ℝ) (pre : Vec α n) : α → ℝ :=
  fun a => P (Fin.snoc pre a) / initMarg P pre

theorem condRow_last_eq {n : ℕ} (P : Vec α (n + 1) → ℝ) (pre : Vec α n) (a : α) :
    condRow P (Fin.last n) pre a = condRow_last P pre a := by
  unfold condRow condRow_last
  simp only [Fin.val_last]
  rw [margAt_top, margAt_last]

/-- 自回归乘积模型 `Q(x) = ∏_t Q_t(x_t | x_{<t})`。 -/
noncomputable def arProb {n : ℕ} (Q : ∀ t : Fin n, Vec α t.val → α → ℝ) (x : Vec α n) : ℝ :=
  ∏ t : Fin n, Q t (pref x t) (x t)

/-- 链式分解的第 `t` 项：`E_P[D_KL(P(·|x_{<t}) ‖ Q_t(x_{<t}))]`。 -/
noncomputable def chainTerm {n : ℕ} (P : Vec α n → ℝ)
    (Q : ∀ t : Fin n, Vec α t.val → α → ℝ) (t : Fin n) : ℝ :=
  ∑ pre : Vec α t.val,
    margAt P t.val (Nat.le_of_lt t.isLt) pre * klDiv (condRow P t pre) (Q t pre)

omit [Fintype α] [DecidableEq α] in
theorem arProb_succ {n : ℕ} (Q : ∀ t : Fin (n + 1), Vec α t.val → α → ℝ)
    (x : Vec α (n + 1)) :
    arProb Q x = arProb (fun t : Fin n => Q (Fin.castSucc t)) (Fin.init x)
      * Q (Fin.last n) (Fin.init x) (x (Fin.last n)) := by
  unfold arProb
  rw [Fin.prod_univ_castSucc]
  have h1 : (∏ i : Fin n, Q i.castSucc (pref x i.castSucc) (x i.castSucc))
      = ∏ i : Fin n, Q i.castSucc (pref (Fin.init x) i) ((Fin.init x) i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [pref_castSucc]
    rfl
  rw [h1, pref_last]

/-! ## 链式分解的辅助恒等式 -/

/-- 非末位的链项对前缀边缘稳定。 -/
theorem condRow_castSucc {n : ℕ} (P : Vec α (n + 1) → ℝ) (s : Fin n)
    (pre : Vec α s.val) :
    condRow P (Fin.castSucc s) pre = condRow (initMarg P) s pre := by
  funext a
  unfold condRow
  simp only [Fin.val_castSucc, margAt_initMarg (P := P)]

theorem chainTerm_castSucc {n : ℕ} (P : Vec α (n + 1) → ℝ)
    (Q : ∀ t : Fin (n + 1), Vec α t.val → α → ℝ) (s : Fin n) :
    chainTerm P Q (Fin.castSucc s)
      = chainTerm (initMarg P) (fun t : Fin n => Q (Fin.castSucc t)) s := by
  unfold chainTerm
  refine Finset.sum_congr rfl fun pre _ => ?_
  rw [condRow_castSucc P s pre]
  simp only [margAt_initMarg (P := P), Fin.val_castSucc]

/-- 末位链项写成以 `initMarg` 为权的显式双重和。 -/
theorem chainTerm_last {n : ℕ} (P : Vec α (n + 1) → ℝ) (hP : ∀ x, 0 ≤ P x)
    (Q : ∀ t : Fin (n + 1), Vec α t.val → α → ℝ) :
    chainTerm P Q (Fin.last n) = ∑ p : Vec α n, ∑ a : α,
      P (Fin.snoc p a) * Real.logb 2 ((P (Fin.snoc p a) / initMarg P p) / Q (Fin.last n) p a) := by
  have h1 : chainTerm P Q (Fin.last n) = ∑ pre : Vec α n, initMarg P pre *
      klDiv (condRow_last P pre) (Q (Fin.last n) pre) := by
    simp only [chainTerm, Fin.val_last]
    refine Finset.sum_congr rfl fun pre _ => ?_
    rw [margAt_last]
    rw [show condRow P (Fin.last n) pre = condRow_last P pre from
      funext fun a => condRow_last_eq P pre a]
  rw [h1]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold klDiv condRow_last
  by_cases hD : initMarg P p = 0
  · have hA : ∀ a : α, P (Fin.snoc p a) = 0 := by
      intro a
      have hle := Finset.single_le_sum (f := fun b => P (Fin.snoc p b))
        (fun b _ => hP (Fin.snoc p b)) (Finset.mem_univ a)
      have hzero : (∑ b : α, P (Fin.snoc p b)) = 0 := hD
      have hnn := hP (Fin.snoc p a)
      linarith
    simp only [hD, hA, zero_mul, Finset.sum_const_zero]
  · have hDpos : 0 < initMarg P p := by
      have hnn : 0 ≤ initMarg P p :=
        Finset.sum_nonneg fun a _ => hP (Fin.snoc p a)
      exact lt_of_le_of_ne hnn (Ne.symm hD)
    have hfactor : ∀ a : α, P (Fin.snoc p a) *
          Real.logb 2 ((P (Fin.snoc p a) / initMarg P p) / Q (Fin.last n) p a)
        = initMarg P p * ((P (Fin.snoc p a) / initMarg P p)
            * Real.logb 2 ((P (Fin.snoc p a) / initMarg P p) / Q (Fin.last n) p a)) := by
      intro a
      field_simp
    rw [Finset.sum_congr rfl (fun a _ => hfactor a), ← Finset.mul_sum]

/-- 步骤恒等式：`D_KL(P ‖ Q) = D_KL(P_{<T} ‖ Q_{<T}) + 末位链项`。 -/
theorem klDiv_step {n : ℕ} (P : Vec α (n + 1) → ℝ) (hP : IsPMF P)
    (Q : ∀ t : Fin (n + 1), Vec α t.val → α → ℝ)
    (hQpos : ∀ (t : Fin (n + 1)) (pre : Vec α t.val) (a : α), 0 < Q t pre a) :
    klDiv P (arProb Q)
      = klDiv (initMarg P) (arProb (fun t : Fin n => Q (Fin.castSucc t)))
        + chainTerm P Q (Fin.last n) := by
  set Q' : ∀ t : Fin n, Vec α t.val → α → ℝ := fun t => Q (Fin.castSucc t) with hQ'
  have hsum : klDiv P (arProb Q) = ∑ p : Vec α n, ∑ a : α,
      P (Fin.snoc p a)
        * Real.logb 2 (P (Fin.snoc p a) / (arProb Q' p * Q (Fin.last n) p a)) := by
    unfold klDiv
    rw [sum_vec_succ n (fun x : Vec α (n + 1) => P x * Real.logb 2 (P x / arProb Q x))]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => ?_
    rw [arProb_succ Q (Fin.snoc p a)]
    simp only [Fin.init_snoc, Fin.snoc_last, hQ']
  have hterm : ∀ (p : Vec α n) (a : α),
      P (Fin.snoc p a)
          * Real.logb 2 (P (Fin.snoc p a) / (arProb Q' p * Q (Fin.last n) p a))
        = P (Fin.snoc p a)
            * Real.logb 2 ((P (Fin.snoc p a) / initMarg P p) / Q (Fin.last n) p a)
          + P (Fin.snoc p a) * Real.logb 2 (initMarg P p / arProb Q' p) := by
    intro p a
    by_cases hA : P (Fin.snoc p a) = 0
    · simp only [hA, zero_mul, add_zero]
    · have hAp : 0 < P (Fin.snoc p a) := lt_of_le_of_ne (hP.nonneg _) (Ne.symm hA)
      have hDpos : 0 < initMarg P p := by
        have hle := Finset.single_le_sum (f := fun b => P (Fin.snoc p b))
          (fun b _ => hP.nonneg (Fin.snoc p b)) (Finset.mem_univ a)
        have hD : initMarg P p = ∑ b : α, P (Fin.snoc p b) := rfl
        rw [hD]
        linarith
      have hDne : initMarg P p ≠ 0 := hDpos.ne'
      have hBne : arProb Q' p ≠ 0 := by
        apply ne_of_gt
        unfold arProb
        exact Finset.prod_pos fun t _ => hQpos (Fin.castSucc t) (pref p t) (p t)
      have hCne : Q (Fin.last n) p a ≠ 0 := ne_of_gt (hQpos _ _ _)
      have hx : P (Fin.snoc p a) / (arProb Q' p * Q (Fin.last n) p a)
          = ((P (Fin.snoc p a) / initMarg P p) / Q (Fin.last n) p a)
            * (initMarg P p / arProb Q' p) := by
        field_simp
      rw [hx, Real.logb_mul (div_ne_zero (div_ne_zero hA hDne) hCne)
        (div_ne_zero hDne hBne)]
      ring
  have hsplit : (∑ p : Vec α n, ∑ a : α, P (Fin.snoc p a)
        * Real.logb 2 (P (Fin.snoc p a) / (arProb Q' p * Q (Fin.last n) p a)))
      = (∑ p : Vec α n, ∑ a : α, P (Fin.snoc p a)
          * Real.logb 2 ((P (Fin.snoc p a) / initMarg P p) / Q (Fin.last n) p a))
        + ∑ p : Vec α n, ∑ a : α,
            P (Fin.snoc p a) * Real.logb 2 (initMarg P p / arProb Q' p) := by
    calc (∑ p : Vec α n, ∑ a : α, P (Fin.snoc p a)
          * Real.logb 2 (P (Fin.snoc p a) / (arProb Q' p * Q (Fin.last n) p a)))
        = ∑ p : Vec α n, ∑ a : α,
            (P (Fin.snoc p a)
                * Real.logb 2 ((P (Fin.snoc p a) / initMarg P p) / Q (Fin.last n) p a)
              + P (Fin.snoc p a) * Real.logb 2 (initMarg P p / arProb Q' p)) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => hterm p a
      _ = ∑ p : Vec α n,
            ((∑ a : α, P (Fin.snoc p a)
                * Real.logb 2 ((P (Fin.snoc p a) / initMarg P p) / Q (Fin.last n) p a))
              + ∑ a : α, P (Fin.snoc p a) * Real.logb 2 (initMarg P p / arProb Q' p)) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_add_distrib
      _ = _ := Finset.sum_add_distrib
  have hfirst : (∑ p : Vec α n, ∑ a : α, P (Fin.snoc p a)
        * Real.logb 2 ((P (Fin.snoc p a) / initMarg P p) / Q (Fin.last n) p a))
      = chainTerm P Q (Fin.last n) := (chainTerm_last P hP.nonneg Q).symm
  have hsecond : (∑ p : Vec α n, ∑ a : α,
        P (Fin.snoc p a) * Real.logb 2 (initMarg P p / arProb Q' p))
      = klDiv (initMarg P) (arProb Q') := by
    unfold klDiv
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_mul]
    rfl
  rw [hsum, hsplit, hfirst, hsecond]
  ring

/-- **T4.4 核心（KL 链式分解）**：自回归乘积模型下
`D_KL(P ‖ Q) = ∑_t E_P[D_KL(P(·|x_{<t}) ‖ Q_t(x_{<t}))]`。 -/
theorem klDiv_arProb_chain (n : ℕ) (P : Vec α n → ℝ) (hP : IsPMF P)
    (Q : ∀ t : Fin n, Vec α t.val → α → ℝ)
    (hQpos : ∀ (t : Fin n) (pre : Vec α t.val) (a : α), 0 < Q t pre a) :
    klDiv P (arProb Q) = ∑ t : Fin n, chainTerm P Q t := by
  induction n with
  | zero =>
    haveI : Subsingleton (Vec α 0) := ⟨fun a b => funext fun i => i.elim0⟩
    have hP1 : ∀ x : Vec α 0, P x = 1 := by
      intro x
      have hsum : (∑ b : Vec α 0, P b) = P x := by
        refine Finset.sum_eq_single (s := Finset.univ) (f := P) x ?_ ?_
        · intro b _ hb
          exact absurd (Subsingleton.elim b x) hb
        · intro hc
          exact absurd (Finset.mem_univ x) hc
      rw [← hsum]
      exact hP.sum_eq_one
    have hA1 : ∀ x : Vec α 0, arProb Q x = 1 := by
      intro x
      unfold arProb
      exact Finset.prod_empty
    have hzero : (∑ t : Fin 0, chainTerm P Q t) = 0 := by simp
    rw [hzero]
    unfold klDiv
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [hP1 x, hA1 x]
    simp
  | succ n ih =>
    rw [klDiv_step P hP Q hQpos]
    rw [ih (initMarg P) (initMarg_isPMF hP) (fun t : Fin n => Q (Fin.castSucc t))
      (fun t pre a => hQpos (Fin.castSucc t) pre a)]
    rw [Fin.sum_univ_castSucc]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    exact (chainTerm_castSucc P Q t).symm

/-- **T4.4（自回归序列交叉熵链式分解）**：任意长度 `T`、任意联合分布 `P`（不假设独立）
与满足乘积形式的自回归模型 `Q`：
`H(P, Q) = H(P) + ∑_t E_P[D_KL(P(·|x_{<t}) ‖ Q_t(x_{<t}))]`。 -/
theorem crossEntropy_arProb_chain (n : ℕ) (P : Vec α n → ℝ) (hP : IsPMF P)
    (Q : ∀ t : Fin n, Vec α t.val → α → ℝ)
    (hQpos : ∀ (t : Fin n) (pre : Vec α t.val) (a : α), 0 < Q t pre a) :
    crossEntropy P (arProb Q) = entropy P + ∑ t : Fin n, chainTerm P Q t := by
  have hq : ∀ i, P i ≠ 0 → 0 < arProb Q i := by
    intro i _
    unfold arProb
    exact Finset.prod_pos fun t _ => hQpos t _ _
  rw [crossEntropy_eq_entropy_add_kl P (arProb Q) hq]
  rw [klDiv_arProb_chain n P hP Q hQpos]

/-- **T4.4 显式形式**（把每项 `D_KL` 展成对 `α` 的求和）。 -/
theorem crossEntropy_arProb_chain_explicit (n : ℕ) (P : Vec α n → ℝ) (hP : IsPMF P)
    (Q : ∀ t : Fin n, Vec α t.val → α → ℝ)
    (hQpos : ∀ (t : Fin n) (pre : Vec α t.val) (a : α), 0 < Q t pre a) :
    crossEntropy P (arProb Q) = entropy P + ∑ t : Fin n, ∑ pre : Vec α t.val,
      margAt P t.val (Nat.le_of_lt t.isLt) pre *
        ∑ a : α, condRow P t pre a * Real.logb 2 (condRow P t pre a / Q t pre a) := by
  rw [crossEntropy_arProb_chain n P hP Q hQpos]
  congr 1

/-! ## 自回归模型是概率分布 -/

omit [DecidableEq α] in
theorem arProb_isPMF {n : ℕ} (Q : ∀ t : Fin n, Vec α t.val → α → ℝ)
    (hQnonneg : ∀ (t : Fin n) (pre : Vec α t.val) (a : α), 0 ≤ Q t pre a)
    (hQsum : ∀ (t : Fin n) (pre : Vec α t.val), ∑ a : α, Q t pre a = 1) :
    IsPMF (arProb Q) where
  nonneg x := by
    unfold arProb
    exact Finset.prod_nonneg fun t _ => hQnonneg t _ _
  sum_eq_one := by
    induction n with
    | zero =>
      haveI : Unique (Vec α 0) :=
        ⟨⟨fun i => i.elim0⟩, fun a => funext fun i => i.elim0⟩
      simp [arProb]
    | succ n ih =>
      rw [show (∑ x : Vec α (n + 1), arProb Q x)
          = ∑ p : Vec α n, ∑ a : α, arProb Q (Fin.snoc p a) from sum_vec_succ n _]
      have hsplit : ∀ (p : Vec α n) (a : α),
          arProb Q (Fin.snoc p a)
            = arProb (fun t : Fin n => Q (Fin.castSucc t)) p * Q (Fin.last n) p a := by
        intro p a
        rw [arProb_succ Q (Fin.snoc p a)]
        simp only [Fin.init_snoc, Fin.snoc_last]
      simp only [hsplit]
      have hrow : ∀ p : Vec α n,
          (∑ a : α, arProb (fun t : Fin n => Q (Fin.castSucc t)) p * Q (Fin.last n) p a)
            = arProb (fun t : Fin n => Q (Fin.castSucc t)) p := by
        intro p
        rw [← Finset.mul_sum, hQsum (Fin.last n) p, mul_one]
      rw [Finset.sum_congr rfl (fun p _ => hrow p)]
      exact ih (fun t : Fin n => Q (Fin.castSucc t))
        (fun t pre a => hQnonneg (Fin.castSucc t) pre a)
        (fun t pre => hQsum (Fin.castSucc t) pre)

end Core



end Distill

end MathlibEnv.Track4c
