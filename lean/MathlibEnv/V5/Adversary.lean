import MathlibEnv.V5.Protocol

/-
# MathlibEnv.V5.Adversary

Ω4.3-X：模型内反例与边界审计（题书 `plan_v5/15` §2.2、§3 红队对照、§6）。

本文件**不**证主定理，只交付可复现的 Lean 级见证与边界，以及一个对 `b = 0` 协议的
一般性计数结论。所有协议都是冻结接口 `MathlibEnv.V5.Protocol` 的具体实例。

## 内容

1. **`b+1` 不能改成 `b` 的见证**（题书 §2.2）：`h₁ = x₁`，`z₁ = h₁x₂`，`h₂ = z₁`，
   `z₂ = h₁h₂x₃`，输出 `z₂`。证 `eval = x₁x₂x₃`，`suppCard = 1`；但输出的唯一
   ANF 项在基础因子库 `(x₁,x₂,x₃,M₁,M₂)` 中需要 **3 = b+1** 个基础因子，而 `b = 2`。
   同时诚实记录：题书的**计数**界在 `k = b` 与 `k = b+1` 两种写法下都 ≥ 1，
   所以计数层分不出这个见证；分离发生在「基础因子个数」层（3 > b）。

2. **复用不重复收费**：`h₁` 被两条后续正向消息各引用一次，`cost` 仍只按**消息条数**
   计（`Protocol.cost_eq` 是 `rfl` 级），并核对 `eval` 与真值表一致、`suppCard ≤ 2`
   满足 `feedback_support_le` 的数值实例。

3. **空支撑 / 常零消息**：一般地，`fconst = false` 的 B→A 消息值为 `0`；
   `fconst = true ∧ fxs = ∅ ∧ fdeps = ∅` 的 B→A 消息值为 `1`；再用一条小协议
   `funext`/`decide` 验证。另给题书 §3 红队对照的纯 `ZMod 2` 数值反例：
   `1 + ∏_J D_J` 不能改成 `∏_J (1 + D_J)`（`m = 2` 时真值 `1`、错误局部乘积 `0`）。

4. **`b = 0` 的一般结论**：对任意 `P : Protocol n`（`P.b = 0`），
   `suppCard (P.eval) ≤ 1 + n + P.forward`，于是题书 `k = b+1 = 1` 的界
   `∑_{j ≤ b+1} C(n+p,j) = 1 + n + p` 成立。这是「所有 `b = 0` 协议都满足界」的
   一般命题（不是枚举数据，也不是对 `b ≥ 1` 的断言）。

## 抽样范围与未证事项（PARTIAL 说明）

题书 §6 的完整有限搜索（`n = 3..5`、`p,b ≤ 2` 的全部消息配置）在本文件里**没有**
做成 `decide` 数据：`suppCard` 由 `Classical.choose`（`anfSupport`）定义，含
选择项、不是可计算函数，无法用 `decide` 直接枚举；且配置规模（数万条协议 × 逐点
求值）超出内核预算。因此第 4 项的交付是：3 个具体协议（`zigzagP`、`reuseP`、
`constP`）的逐位求值与支撑，加上对 `b = 0` 的**一般**定理；**未**声称对
`b ≥ 1` 的所有协议证明了界（那是 `Eliminate.lean` 的任务），也**未**声称
多轮红利在有限规模下存在或不存在。

全文不含未证占位：没有占位公理、没有不可信编译开关，所有结论都由 `decide`、`ring`、`omega` 等内核可检验的步骤完成。
-/
open Finset
open scoped BigOperators symmDiff

namespace MathlibEnv.V5

namespace Adversary

/-! ## 0. 支撑运算的通用引理 -/

/-- `ZMod 2` 中非零次幂幂等：`a ^ k = a`（`k > 0`）。用于把展开后的单项式规范化。 -/
theorem zmod2_pow_pos {a : ZMod 2} {k : ℕ} (hk : 0 < k) : a ^ k = a := by
  rcases MathlibEnv.V4.Omega.zmod2_eq_zero_or_one a with rfl | rfl
  · rw [zero_pow (Nat.pos_iff_ne_zero.mp hk)]
  · rw [one_pow]

/-- 在 `ZMod 2` 中平方幂等。 -/
theorem zmod2_pow_two (a : ZMod 2) : a ^ 2 = a := by
  rw [sq, zmod2_idem]

/-- 在 `ZMod 2` 中立方幂等。 -/
theorem zmod2_pow_three (a : ZMod 2) : a ^ 3 = a := by
  rw [pow_three, zmod2_idem, zmod2_idem]

/-- ANF 支撑在加法下的对称差公式：`anfSupport (f+g) = anfSupport f ∆ anfSupport g`。 -/
theorem anfSupport_add {n : ℕ} (f g : Vec n → ZMod 2) :
    MathlibEnv.V4.Omega.anfSupport (fun x => f x + g x)
      = MathlibEnv.V4.Omega.anfSupport f ∆ MathlibEnv.V4.Omega.anfSupport g := by
  have h : MathlibEnv.V4.Omega.evalANF (ι := Fin n)
      (MathlibEnv.V4.Omega.anfSupport f ∆ MathlibEnv.V4.Omega.anfSupport g)
      = fun x => f x + g x := by
    funext x
    rw [MathlibEnv.V4.Omega.evalANF_symmDiff,
      congrFun (MathlibEnv.V4.Omega.evalANF_anfSupport f) x,
      congrFun (MathlibEnv.V4.Omega.evalANF_anfSupport g) x]
  exact (MathlibEnv.V4.Omega.anfSupport_unique h).symm

/-- 支撑在加法下至多相加。 -/
theorem suppCard_add_le {n : ℕ} (f g : Vec n → ZMod 2) :
    suppCard (fun x => f x + g x) ≤ suppCard f + suppCard g := by
  have h := anfSupport_add f g
  unfold suppCard
  rw [h]
  calc (MathlibEnv.V4.Omega.anfSupport f ∆ MathlibEnv.V4.Omega.anfSupport g).card
      ≤ (MathlibEnv.V4.Omega.anfSupport f ∪ MathlibEnv.V4.Omega.anfSupport g).card :=
        Finset.card_le_card Finset.symmDiff_subset_union
    _ ≤ (MathlibEnv.V4.Omega.anfSupport f).card +
          (MathlibEnv.V4.Omega.anfSupport g).card :=
        Finset.card_union_le _ _

/-- 零函数的支撑为 `0`。 -/
theorem suppCard_zero {n : ℕ} : suppCard (fun _ : Vec n => (0 : ZMod 2)) = 0 := by
  have h : MathlibEnv.V4.Omega.evalANF (ι := Fin n)
      (∅ : Finset (Finset (Fin n))) = (fun _ : Vec n => (0 : ZMod 2)) := by
    funext x
    simp [MathlibEnv.V4.Omega.evalANF]
  rw [suppCard_eq_of_evalANF h]
  simp

/-- 单个单项式（任意坐标子集）的 ANF 支撑恰为该集合本身。 -/
theorem anfSupport_monomial {n : ℕ} (S : Finset (Fin n)) :
    MathlibEnv.V4.Omega.anfSupport (fun x : Vec n => ∏ a ∈ S, x a)
      = ({S} : Finset (Finset (Fin n))) := by
  have h : MathlibEnv.V4.Omega.evalANF (ι := Fin n) ({S} : Finset (Finset (Fin n)))
      = fun x : Vec n => ∏ a ∈ S, x a := by
    funext x
    simp [MathlibEnv.V4.Omega.evalANF]
  exact (MathlibEnv.V4.Omega.anfSupport_unique h).symm

/-- 单个单项式的支撑为 `1`。 -/
theorem suppCard_monomial {n : ℕ} (S : Finset (Fin n)) :
    suppCard (fun x : Vec n => ∏ a ∈ S, x a) = 1 := by
  unfold suppCard
  rw [anfSupport_monomial]
  simp

/-- 单坐标函数的支撑为 `1`。 -/
theorem suppCard_coord {n : ℕ} (a : Fin n) :
    suppCard (fun x : Vec n => x a) = 1 := by
  simpa using suppCard_monomial ({a} : Finset (Fin n))

/-- 常函数的支撑至多 `1`（`0` 或 `1`）。 -/
theorem suppCard_const_le {n : ℕ} (c : ZMod 2) :
    suppCard (fun _ : Vec n => c) ≤ 1 := by
  rcases MathlibEnv.V4.Omega.zmod2_eq_zero_or_one c with rfl | rfl
  · rw [suppCard_zero]
    exact Nat.zero_le 1
  · have h : MathlibEnv.V4.Omega.evalANF (ι := Fin n)
        ({∅} : Finset (Finset (Fin n))) = (fun _ : Vec n => (1 : ZMod 2)) := by
      funext x
      simp [MathlibEnv.V4.Omega.evalANF]
    rw [suppCard_eq_of_evalANF h]
    simp

/-- 乘以常数（`0` 或 `1`）不增加支撑。 -/
theorem suppCard_const_mul_le {n : ℕ} (c : ZMod 2) (g : Vec n → ZMod 2) :
    suppCard (fun x => c * g x) ≤ suppCard g := by
  rcases MathlibEnv.V4.Omega.zmod2_eq_zero_or_one c with rfl | rfl
  · have h : (fun x : Vec n => (0 : ZMod 2) * g x) = fun _ => 0 := by
      funext x
      rw [zero_mul]
    rw [h, suppCard_zero]
    exact Nat.zero_le _
  · have h : (fun x : Vec n => (1 : ZMod 2) * g x) = g := by
      funext x
      rw [one_mul]
    rw [h]

/-- 有限和的支撑不超过各支撑之和。 -/
theorem suppCard_finset_sum_le {n : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (g : ι → Vec n → ZMod 2) :
    suppCard (fun x : Vec n => ∑ i ∈ s, g i x) ≤ ∑ i ∈ s, suppCard (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h : (fun x : Vec n => ∑ i ∈ (∅ : Finset ι), g i x) = fun _ => 0 := by
        funext x
        simp
      rw [h, suppCard_zero]
      simp
  | insert a s ha ih =>
      have hsplit : (fun x : Vec n => ∑ i ∈ insert a s, g i x)
          = fun x => g a x + ∑ i ∈ s, g i x := by
        funext x
        rw [Finset.sum_insert ha]
      rw [hsplit, Finset.sum_insert ha]
      calc suppCard (fun x : Vec n => g a x + ∑ i ∈ s, g i x)
          ≤ suppCard (g a) + suppCard (fun x : Vec n => ∑ i ∈ s, g i x) :=
            suppCard_add_le _ _
        _ ≤ suppCard (g a) + ∑ i ∈ s, suppCard (g i) := Nat.add_le_add_left ih _

/-! ## 1. 空支撑 / 常零消息的通用语义 -/

/-- `fconst = false` 的 B→A 消息值恒为 `0`（常零消息可以统一取空支撑）。 -/
theorem val_fwd_eq_zero {n : ℕ} (P : Protocol n) (j : P.Fwd) (x : Vec n)
    (hj : P.fconst j = false) : P.val x (Sum.inl j) = 0 := by
  rw [Protocol.val_fwd, hj]
  simp [bit]

/-- `fconst = true ∧ fxs = ∅ ∧ fdeps = ∅` 的 B→A 消息值恒为 `1`（空积是 `1`）。 -/
theorem val_fwd_eq_one {n : ℕ} (P : Protocol n) (j : P.Fwd) (x : Vec n)
    (h1 : P.fconst j = true) (h2 : P.fxs j = ∅) (h3 : P.fdeps j = ∅) :
    P.val x (Sum.inl j) = 1 := by
  rw [Protocol.val_fwd, h1, h2, h3]
  simp [bit]

/-! ## 2. 见证协议：`h₁ = x₁, z₁ = h₁x₂, h₂ = z₁, z₂ = h₁h₂x₃, out = z₂`

时间轴：`h₁`（回传 0）在时刻 0，`z₁`（正向 0）在 1，`h₂`（回传 1）在 2，
`z₂`（正向 1）在 3；都在末端 A 输出之前。`Fwd = Fin 2`：`0 ↦ z₁`、`1 ↦ z₂`。 -/

/-- 题书 §2.2 的见证协议：`p = 2`，`b = 2`，输出 `z₂ = x₁x₂x₃`。 -/
abbrev zigzagP : Protocol 3 where
  Fwd := Fin 2
  instF := inferInstance
  decF := inferInstance
  b := 2
  ftime := ![1, 3]
  btime := ![0, 2]
  fconst := ![true, true]
  fxs := ![({1} : Finset (Fin 3)), ({2} : Finset (Fin 3))]
  fdeps := ![({0} : Finset (Fin 2)), (Finset.univ : Finset (Fin 2))]
  bconst := fun _ => false
  bxs := ![({0} : Finset (Fin 3)), (∅ : Finset (Fin 3))]
  bdeps := ![(∅ : Finset (Fin 2)), ({0} : Finset (Fin 2))]
  oconst := false
  oxs := ∅
  odeps := ({1} : Finset (Fin 2))
  btime_mono := by
    intro i i' h
    fin_cases i <;> fin_cases i' <;> simp_all
  fwd_dep_lt := by
    intro j i hi
    fin_cases j <;> fin_cases i <;> simp_all
  bck_dep_lt := by
    intro i j hj
    fin_cases i <;> fin_cases j <;> simp_all

/-- 逐位求值：`eval zigzagP = x₁x₂x₃`（8 个输入逐一核对）。 -/
theorem zigzag_val_bck0 (x : Vec 3) : zigzagP.val x (Sum.inr 0) = x 0 := by
  rw [Protocol.val_bck]
  change bit false + (∑ a ∈ ({0} : Finset (Fin 3)), x a)
      + ∑ j ∈ (∅ : Finset (Fin 2)), zigzagP.val x (Sum.inl j) = x 0
  simp [bit]

theorem zigzag_val_fwd0 (x : Vec 3) : zigzagP.val x (Sum.inl 0) = x 1 * x 0 := by
  rw [Protocol.val_fwd]
  change bit true * (∏ a ∈ ({1} : Finset (Fin 3)), x a)
      * ∏ i ∈ ({0} : Finset (Fin 2)), zigzagP.val x (Sum.inr i) = x 1 * x 0
  rw [bit_true, one_mul, Finset.prod_singleton, Finset.prod_singleton, zigzag_val_bck0]

theorem zigzag_val_bck1 (x : Vec 3) : zigzagP.val x (Sum.inr 1) = x 1 * x 0 := by
  rw [Protocol.val_bck]
  change bit false + (∑ a ∈ (∅ : Finset (Fin 3)), x a)
      + ∑ j ∈ ({0} : Finset (Fin 2)), zigzagP.val x (Sum.inl j) = x 1 * x 0
  simp only [bit_false, Finset.sum_empty, zero_add]
  rw [Finset.sum_singleton, zigzag_val_fwd0]

theorem zigzag_val_fwd1 (x : Vec 3) : zigzagP.val x (Sum.inl 1) = x 0 * x 1 * x 2 := by
  rw [Protocol.val_fwd]
  change bit true * (∏ a ∈ ({2} : Finset (Fin 3)), x a)
      * ∏ i ∈ (Finset.univ : Finset (Fin 2)), zigzagP.val x (Sum.inr i) = x 0 * x 1 * x 2
  rw [bit_true, one_mul, Finset.prod_singleton, Fin.prod_univ_two, zigzag_val_bck0,
    zigzag_val_bck1]
  have h : (x 0 * (x 1 * x 0) : ZMod 2) = x 0 * x 1 := by
    rw [mul_comm (x 1) (x 0), <- mul_assoc, zmod2_idem]
  rw [h]
  ring

/-- 逐位求值：`eval zigzagP = x₁x₂x₃`（8 个输入逐一核对）。 -/
theorem zigzag_eval_apply (x : Vec 3) : zigzagP.eval x = x 0 * x 1 * x 2 := by
  rw [Protocol.eval]
  change bit false + (∑ a ∈ (∅ : Finset (Fin 3)), x a)
      + ∑ j ∈ ({1} : Finset (Fin 2)), zigzagP.val x (Sum.inl j) = x 0 * x 1 * x 2
  simp only [bit_false, Finset.sum_empty, zero_add]
  rw [Finset.sum_singleton, zigzag_val_fwd1]

/-- 把输出写成单个单项式（3 个原始坐标）。 -/
theorem zigzag_eval_monomial :
    zigzagP.eval = fun x : Vec 3 => ∏ a ∈ (Finset.univ : Finset (Fin 3)), x a := by
  funext x
  rw [zigzag_eval_apply, Fin.prod_univ_three]

/-- 输出只有一项：`suppCard (x₁x₂x₃) = 1`。 -/
theorem zigzag_suppCard : suppCard zigzagP.eval = 1 := by
  rw [zigzag_eval_monomial, suppCard_monomial]

/-- 该单项式的 ANF 支撑是 `{{x₁,x₂,x₃}}`：它需要 3 个基础因子。 -/
theorem zigzag_anfSupport :
    MathlibEnv.V4.Omega.anfSupport zigzagP.eval
      = ({Finset.univ} : Finset (Finset (Fin 3))) := by
  rw [zigzag_eval_monomial, anfSupport_monomial]

/-- 计数字段：`p = 2, b = 2`。 -/
theorem zigzag_cost : zigzagP.forward = 2 ∧ zigzagP.back = 2 := by
  constructor
  · simp [Protocol.forward]
  · rfl

/-- 题书 §2.2「为什么不是次数法」一段的模型内见证：输出项需要 `b+1` 个基础因子
（`3 > b = 2`）。若把题书的 `b+1` 错改成 `b`，这个协议的输出项就无法由允许的
基础因子个数生成；`suppCard = 1` 同时说明「原始次数」不是正确的计量口径。 -/
theorem bad_bound_witness :
    ∃ (P : Protocol 3) (f : Vec 3 → ZMod 2),
      P.Realizes f ∧ suppCard f = 1 ∧ P.back = 2 ∧ P.forward = 2 ∧
      (∃ t ∈ MathlibEnv.V4.Omega.anfSupport f, P.back < t.card) := by
  refine ⟨zigzagP, zigzagP.eval, fun x => rfl, zigzag_suppCard, rfl, ?_, ?_⟩
  · simp [Protocol.forward]
  · rw [zigzag_anfSupport]
    exact ⟨Finset.univ, by simp, by simp [Protocol.back]⟩

/-- 数值对比（诚实记录）：题书 §2.2 的计数界在 `k = b = 2`（`∑_{j<3}`，得 `16`）与
`k = b + 1 = 3`（`∑_{j<4}`，得 `26`）两种写法下都 `≥ 1`，
所以题书 §2.2 的**计数**界在这个见证上分不出 `b` 与 `b+1`；分离只在
「基础因子个数」层（`3 > b = 2`，见 `bad_bound_witness`）。 -/
theorem bad_bound_count_no_separation :
    (∑ j ∈ Finset.range (2 + 1), Nat.choose (3 + 2) j) = 16 ∧
    (∑ j ∈ Finset.range (2 + 2), Nat.choose (3 + 2) j) = 26 := by
  decide

/-! ## 3. 复用不重复收费：`h₁` 被两条正向消息引用 -/

/-- 复用协议：`b = 1`（`h₁ = x₁`），`p = 2`（`z₁ = h₁x₂`、`z₂ = h₁x₃`），
输出 `z₁ ⊕ z₂ = x₁(x₂ ⊕ x₃)`。`h₁` 被两条后续消息各引用一次，但只发一次。 -/
abbrev reuseP : Protocol 3 where
  Fwd := Fin 2
  instF := inferInstance
  decF := inferInstance
  b := 1
  ftime := ![1, 1]
  btime := ![0]
  fconst := ![true, true]
  fxs := ![({1} : Finset (Fin 3)), ({2} : Finset (Fin 3))]
  fdeps := ![({0} : Finset (Fin 1)), ({0} : Finset (Fin 1))]
  bconst := fun _ => false
  bxs := ![({0} : Finset (Fin 3))]
  bdeps := ![(∅ : Finset (Fin 2))]
  oconst := false
  oxs := ∅
  odeps := (Finset.univ : Finset (Fin 2))
  btime_mono := by
    intro i i' h
    fin_cases i <;> fin_cases i' <;> simp_all
  fwd_dep_lt := by
    intro j i hi
    fin_cases j <;> fin_cases i <;> simp_all
  bck_dep_lt := by
    intro i j hj
    fin_cases i <;> fin_cases j <;> simp_all

/-- 复用协议的求值：`eval reuseP = x₀x₁ ⊕ x₀x₂`（真值表核对）。 -/
theorem reuseP_val_bck0 (x : Vec 3) : reuseP.val x (Sum.inr 0) = x 0 := by
  rw [Protocol.val_bck]
  change bit false + (∑ a ∈ ({0} : Finset (Fin 3)), x a)
      + ∑ j ∈ (∅ : Finset (Fin 2)), reuseP.val x (Sum.inl j) = x 0
  simp [bit]

theorem reuseP_val_fwd0 (x : Vec 3) : reuseP.val x (Sum.inl 0) = x 1 * x 0 := by
  rw [Protocol.val_fwd]
  change bit true * (∏ a ∈ ({1} : Finset (Fin 3)), x a)
      * ∏ i ∈ ({0} : Finset (Fin 1)), reuseP.val x (Sum.inr i) = x 1 * x 0
  rw [bit_true, one_mul, Finset.prod_singleton, Finset.prod_singleton, reuseP_val_bck0]

theorem reuseP_val_fwd1 (x : Vec 3) : reuseP.val x (Sum.inl 1) = x 2 * x 0 := by
  rw [Protocol.val_fwd]
  change bit true * (∏ a ∈ ({2} : Finset (Fin 3)), x a)
      * ∏ i ∈ ({0} : Finset (Fin 1)), reuseP.val x (Sum.inr i) = x 2 * x 0
  rw [bit_true, one_mul, Finset.prod_singleton, Finset.prod_singleton, reuseP_val_bck0]

/-- 复用协议的求值：`eval reuseP = x₀x₁ ⊕ x₀x₂`（真值表核对）。 -/
theorem reuseP_eval_apply (x : Vec 3) : reuseP.eval x = x 0 * x 1 + x 0 * x 2 := by
  rw [Protocol.eval]
  change bit false + (∑ a ∈ (∅ : Finset (Fin 3)), x a)
      + ∑ j ∈ (Finset.univ : Finset (Fin 2)), reuseP.val x (Sum.inl j)
      = x 0 * x 1 + x 0 * x 2
  simp only [bit_false, Finset.sum_empty, zero_add]
  rw [Fin.sum_univ_two, reuseP_val_fwd0, reuseP_val_fwd1]
  ring

/-- 收费只按**消息条数**：`cost = p + b = 2 + 1`（`Protocol.cost_eq` 是 `rfl` 级）；
`h₁` 出现两次不重复收费。 -/
theorem reuseP_cost : reuseP.cost = 3 := by
  rw [Protocol.cost_eq]
  simp [Protocol.forward, Protocol.back]

/-- 复用协议的支撑：两个单项式 `x₀x₁`、`x₀x₂`，故 `suppCard ≤ 2`。 -/
theorem reuseP_suppCard_le : suppCard reuseP.eval ≤ 2 := by
  have h : reuseP.eval
      = fun x : Vec 3 => (∏ a ∈ ({0, 1} : Finset (Fin 3)), x a)
          + ∏ a ∈ ({0, 2} : Finset (Fin 3)), x a := by
    funext x
    rw [reuseP_eval_apply]
    rw [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)]
  rw [h]
  calc suppCard (fun x : Vec 3 => (∏ a ∈ ({0, 1} : Finset (Fin 3)), x a)
        + ∏ a ∈ ({0, 2} : Finset (Fin 3)), x a)
      ≤ suppCard (fun x : Vec 3 => ∏ a ∈ ({0, 1} : Finset (Fin 3)), x a)
        + suppCard (fun x : Vec 3 => ∏ a ∈ ({0, 2} : Finset (Fin 3)), x a) :=
        suppCard_add_le _ _
    _ = 2 := by rw [suppCard_monomial, suppCard_monomial]

/-- 数值实例：复用协议满足题书 `feedback_support_le` 的计数界（`2 ≤ 1+5 = 6`）。 -/
theorem reuseP_support_le_instance :
    suppCard reuseP.eval
      ≤ ∑ j ∈ Finset.range (reuseP.back + 2), Nat.choose (3 + reuseP.forward) j := by
  have hle := reuseP_suppCard_le
  have hb : reuseP.back + 2 = 3 := rfl
  have hf : 3 + reuseP.forward = 5 := rfl
  rw [hb, hf]
  have hsum : (∑ j ∈ Finset.range 3, Nat.choose 5 j) = 16 := by decide
  rw [hsum]
  omega

/-! ## 4. 常零 / 常一消息的具体协议验证 -/

/-- 小协议：`b = 0`，三条 B→A 消息
`0 ↦ 常零（fconst=false）`、`1 ↦ 常一（fconst=true, fxs=∅, fdeps=∅）`、
`2 ↦ x₀`；输出取消息 1（恒 `1`）。 -/
abbrev constP : Protocol 1 where
  Fwd := Fin 3
  instF := inferInstance
  decF := inferInstance
  b := 0
  ftime := ![0, 0, 0]
  btime := fun i => Fin.elim0 i
  fconst := ![false, true, true]
  fxs := ![(∅ : Finset (Fin 1)), (∅ : Finset (Fin 1)), ({0} : Finset (Fin 1))]
  fdeps := fun _ => ∅
  bconst := fun i => Fin.elim0 i
  bxs := fun i => Fin.elim0 i
  bdeps := fun i => Fin.elim0 i
  oconst := false
  oxs := ∅
  odeps := ({1} : Finset (Fin 3))
  btime_mono := by
    intro i
    exact Fin.elim0 i
  fwd_dep_lt := by
    intro j i
    exact Fin.elim0 i
  bck_dep_lt := by
    intro i
    exact Fin.elim0 i

/-- 常零消息的值为 `0`。 -/
theorem constP_val_zero (x : Vec 1) : constP.val x (Sum.inl 0) = 0 :=
  val_fwd_eq_zero constP 0 x rfl

/-- 常一消息（`fconst = true`，原坐标与依赖都空）的值为 `1`。 -/
theorem constP_val_one (x : Vec 1) : constP.val x (Sum.inl 1) = 1 :=
  val_fwd_eq_one constP 1 x rfl rfl rfl

/-- 小协议输出恒 `1`（`funext` 验证）。 -/
theorem constP_eval_apply (x : Vec 1) : constP.eval x = 1 := by
  rw [Protocol.eval]
  simp only [constP, Finset.sum_singleton, Finset.sum_empty, bit_false, zero_add]
  rw [constP_val_one]

/-- 输出恒 `1`。 -/
theorem constP_eval : constP.eval = fun _ : Vec 1 => 1 := funext constP_eval_apply

/-- 恒 `1` 函数的支撑为 `1`（对应空单项式）。 -/
theorem constP_suppCard : suppCard constP.eval = 1 := by
  have h : MathlibEnv.V4.Omega.anfSupport constP.eval
      = ({∅} : Finset (Finset (Fin 1))) := by
    rw [constP_eval]
    exact anfSupport_monomial ∅
  unfold suppCard
  rw [h]
  simp

/-- 题书 §3 红队对照的纯 `ZMod 2` 数值反例：`m = 2`，`x = (1,1)`，`y = (0,0)`，
`u = v = (1,0)` 时真值 `1`，而错误地拆成逐块的 `∏_J (1 + D_J)` 得 `0`。 -/
theorem one_add_prod_counterexample :
    (∏ i : Fin 2, ((![(1 : ZMod 2), 1] : Vec 2) i + (![(0 : ZMod 2), 0] : Vec 2) i
        + (![(1 : ZMod 2), 1] : Vec 2) i * (![(0 : ZMod 2), 0] : Vec 2) i))
      * (1 + ∏ i : Fin 2, (1 + (![(1 : ZMod 2), 0] : Vec 2) i * (![(1 : ZMod 2), 0] : Vec 2) i))
      = 1 ∧
    (∏ i : Fin 2, ((![(1 : ZMod 2), 1] : Vec 2) i + (![(0 : ZMod 2), 0] : Vec 2) i
        + (![(1 : ZMod 2), 1] : Vec 2) i * (![(0 : ZMod 2), 0] : Vec 2) i))
      * (∏ i : Fin 2, (1 + (1 + (![(1 : ZMod 2), 0] : Vec 2) i
          * (![(1 : ZMod 2), 0] : Vec 2) i)))
      = 0 := by
  simp only [Fin.prod_univ_two, Fin.cons_zero, Fin.cons_succ]
  decide

/-! ## 5. `b = 0` 的一般计数结论 -/

/-- `b = 0` 时每条 B→A 消息没有回传依赖，其值就是「常数位 × 原始单项式」。 -/
theorem b0_val_fwd {n : ℕ} (P : Protocol n) (hb : P.b = 0) (j : P.Fwd) (x : Vec n) :
    P.val x (Sum.inl j) = bit (P.fconst j) * ∏ a ∈ P.fxs j, x a := by
  haveI : IsEmpty (Fin P.b) := by
    rw [hb]
    infer_instance
  have hdeps : P.fdeps j = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr (fun i _ => isEmptyElim i)
  rw [Protocol.val_fwd, hdeps]
  simp

/-- `b = 0` 时 `eval` 是「常数 + 输入仿射 + 常数乘原始单项式」的三块和。 -/
theorem b0_eval_eq {n : ℕ} (P : Protocol n) (hb : P.b = 0) (x : Vec n) :
    P.eval x = bit P.oconst + (∑ a ∈ P.oxs, x a)
      + ∑ j ∈ P.odeps, (bit (P.fconst j) * ∏ a ∈ P.fxs j, x a) := by
  rw [Protocol.eval]
  have hsum : (∑ j ∈ P.odeps, P.val x (Sum.inl j))
      = ∑ j ∈ P.odeps, (bit (P.fconst j) * ∏ a ∈ P.fxs j, x a) :=
    Finset.sum_congr rfl (fun j _ => b0_val_fwd P hb j x)
  rw [hsum]

/-- 仿射输入部分的支撑不超过坐标个数。 -/
theorem suppCard_coord_sum_le {n : ℕ} (s : Finset (Fin n)) :
    suppCard (fun x : Vec n => ∑ a ∈ s, x a) ≤ s.card := by
  calc suppCard (fun x : Vec n => ∑ a ∈ s, x a)
      ≤ ∑ a ∈ s, suppCard (fun x : Vec n => x a) :=
        suppCard_finset_sum_le s (fun a x => x a)
    _ = ∑ a ∈ s, 1 := by
        apply Finset.sum_congr rfl
        intro a _
        rw [suppCard_coord]
    _ = s.card := (Finset.card_eq_sum_ones s).symm

/-- 正向消息和的支撑不超过正向消息条数 `p`。 -/
theorem suppCard_fwd_sum_le {n : ℕ} (P : Protocol n) :
    suppCard (fun x : Vec n =>
        ∑ j ∈ P.odeps, (bit (P.fconst j) * ∏ a ∈ P.fxs j, x a)) ≤ P.forward := by
  calc suppCard (fun x : Vec n =>
        ∑ j ∈ P.odeps, (bit (P.fconst j) * ∏ a ∈ P.fxs j, x a))
      ≤ ∑ j ∈ P.odeps,
          suppCard (fun x : Vec n => bit (P.fconst j) * ∏ a ∈ P.fxs j, x a) :=
        suppCard_finset_sum_le P.odeps _
    _ ≤ ∑ j ∈ P.odeps, 1 := by
        apply Finset.sum_le_sum
        intro j _
        calc suppCard (fun x : Vec n => bit (P.fconst j) * ∏ a ∈ P.fxs j, x a)
            ≤ suppCard (fun x : Vec n => ∏ a ∈ P.fxs j, x a) :=
              suppCard_const_mul_le _ _
          _ = 1 := suppCard_monomial _
    _ = P.odeps.card := (Finset.card_eq_sum_ones P.odeps).symm
    _ ≤ P.forward := by
        have h := Finset.card_le_univ P.odeps
        simpa [Protocol.forward] using h

/-- **`b = 0` 的支撑上界**：`suppCard (P.eval) ≤ 1 + n + P.forward`。 -/
theorem b0_suppCard_le {n : ℕ} (P : Protocol n) (hb : P.b = 0) :
    suppCard (P.eval) ≤ 1 + n + P.forward := by
  have hdecomp : P.eval = fun x : Vec n =>
      (bit P.oconst + (∑ a ∈ P.oxs, x a))
        + ∑ j ∈ P.odeps, (bit (P.fconst j) * ∏ a ∈ P.fxs j, x a) :=
    funext (b0_eval_eq P hb)
  have hAB : suppCard (fun x : Vec n => bit P.oconst + (∑ a ∈ P.oxs, x a)) ≤ 1 + n := by
    calc suppCard (fun x : Vec n => bit P.oconst + (∑ a ∈ P.oxs, x a))
        ≤ suppCard (fun _ : Vec n => bit P.oconst)
            + suppCard (fun x : Vec n => ∑ a ∈ P.oxs, x a) := suppCard_add_le _ _
      _ ≤ 1 + P.oxs.card :=
          Nat.add_le_add (suppCard_const_le _) (suppCard_coord_sum_le P.oxs)
      _ ≤ 1 + n := by
          have hcard : P.oxs.card ≤ n := by
            have h := Finset.card_le_univ P.oxs
            simpa using h
          omega
  calc suppCard P.eval
      = suppCard (fun x : Vec n =>
          (bit P.oconst + (∑ a ∈ P.oxs, x a))
            + ∑ j ∈ P.odeps, (bit (P.fconst j) * ∏ a ∈ P.fxs j, x a)) := by rw [hdecomp]
    _ ≤ suppCard (fun x : Vec n => bit P.oconst + (∑ a ∈ P.oxs, x a))
          + suppCard (fun x : Vec n =>
              ∑ j ∈ P.odeps, (bit (P.fconst j) * ∏ a ∈ P.fxs j, x a)) :=
        suppCard_add_le _ _
    _ ≤ (1 + n) + P.forward := Nat.add_le_add hAB (suppCard_fwd_sum_le P)

/-- **`b = 0` 时题书 `k = b+1` 的计数界**（`n + p` 选取至多一项的和）：
`suppCard (P.eval) ≤ ∑_{j ≤ b+1} C(n+p, j) = 1 + (n + p)`。 -/
theorem b0_support_le {n : ℕ} (P : Protocol n) (hb : P.b = 0) :
    suppCard (P.eval)
      ≤ ∑ j ∈ Finset.range (P.back + 2), Nat.choose (n + P.forward) j := by
  have hle := b0_suppCard_le P hb
  have hb' : P.back = 0 := hb
  rw [hb']
  have hsum : (∑ j ∈ Finset.range (0 + 2), Nat.choose (n + P.forward) j)
      = 1 + (n + P.forward) := by
    rw [Nat.zero_add, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp
  rw [hsum]
  omega

/-! ## 6. 抽样数据汇总（具体实例，非枚举） -/

/-- 三个具体协议的规模与支撑记录（可重放数据；不是全部协议族的枚举结论）。 -/
theorem sampled_protocols_data :
    zigzagP.forward = 2 ∧ zigzagP.back = 2 ∧ suppCard zigzagP.eval = 1 ∧
    reuseP.forward = 2 ∧ reuseP.back = 1 ∧ suppCard reuseP.eval ≤ 2 ∧
    constP.forward = 3 ∧ constP.back = 0 ∧ suppCard constP.eval = 1 := by
  refine ⟨zigzag_cost.1, zigzag_cost.2, zigzag_suppCard, ?_, rfl, reuseP_suppCard_le, ?_,
    rfl, constP_suppCard⟩
  · simp [Protocol.forward]
  · simp [Protocol.forward]


/-! ## 7. 真值表核对与计数界实例 -/

/-- 见证协议在全部 8 个输入上的真值表（`decide` 逐位核对 `x₀ ∧ x₁ ∧ x₂`）。 -/
theorem zigzag_truth_table :
    zigzagP.eval (![0, 0, 0] : Vec 3) = 0 ∧
    zigzagP.eval (![1, 0, 0] : Vec 3) = 0 ∧
    zigzagP.eval (![0, 1, 0] : Vec 3) = 0 ∧
    zigzagP.eval (![0, 0, 1] : Vec 3) = 0 ∧
    zigzagP.eval (![1, 1, 0] : Vec 3) = 0 ∧
    zigzagP.eval (![1, 0, 1] : Vec 3) = 0 ∧
    zigzagP.eval (![0, 1, 1] : Vec 3) = 0 ∧
    zigzagP.eval (![1, 1, 1] : Vec 3) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [zigzag_eval_apply] <;> decide

/-- 复用协议的真值表抽查（`decide`）：`x₀(x₁ ⊕ x₂)`。 -/
theorem reuseP_truth_table :
    reuseP.eval (![1, 1, 0] : Vec 3) = 1 ∧
    reuseP.eval (![1, 0, 1] : Vec 3) = 1 ∧
    reuseP.eval (![1, 1, 1] : Vec 3) = 0 ∧
    reuseP.eval (![0, 1, 1] : Vec 3) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [reuseP_eval_apply] <;> decide

/-- 见证协议的计数界数值实例：`suppCard = 1 ≤ ∑_{j<4} C(5,j) = 26`。 -/
theorem zigzag_support_le_instance :
    suppCard zigzagP.eval
      ≤ ∑ j ∈ Finset.range (zigzagP.back + 2), Nat.choose (3 + zigzagP.forward) j := by
  have hle : suppCard zigzagP.eval = 1 := zigzag_suppCard
  have hb : zigzagP.back + 2 = 4 := rfl
  have hf : 3 + zigzagP.forward = 5 := rfl
  rw [hb, hf]
  have hsum : (∑ j ∈ Finset.range 4, Nat.choose 5 j) = 26 := by decide
  rw [hsum]
  omega

/-- 小协议是 `b = 0` 一般定理的直接实例：`suppCard = 1 ≤ 1 + (1 + 3) = 5`。 -/
theorem constP_support_le_instance :
    suppCard constP.eval
      ≤ ∑ j ∈ Finset.range (constP.back + 2), Nat.choose (1 + constP.forward) j :=
  b0_support_le constP rfl

end Adversary

end MathlibEnv.V5
