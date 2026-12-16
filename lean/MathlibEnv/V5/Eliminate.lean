/-
# MathlibEnv.V5.Eliminate

Ω4.3-L：任意轮往返下界的「逆序消去」证明。

主定理（题书 `plan_v5/15` §2.3、§8.1）：

`suppCard (eval P) ≤ ∑_{j ≤ back P + 1} C(n + forward P, j)`

## 证明结构

1. 底因子库：`baseF : Fin n ⊕ P.Fwd → Vec n → ZMod 2`，
   `inl a ↦ x_a`（原坐标），`inr j ↦ ∏_{a ∈ P.fxs j} x_a`（第 `j` 条 B→A 消息的原始单项式）。
2. 回传函数 `Hfun i = val (inr i)`；正向函数由 `val_fwd` 是「至多一个底因子 × 回传子集」。
3. 函数空间 `V i s`：由 `gen U J = (∏_{u∈U} baseF u) * ∏_{j∈J} Hfun j` 张成，
   其中 `|U| ≤ s`、`J ⊆ {0,…,i-1}`。**关键不变量**（`V_step`）：消去第 `i` 个回传后
   底因子数至多 `+1`，即 `V (i+1) s ≤ V i (s+1)`。
4. `Hfun i ∈ V i 1`（`Hfun_mem_V`）：由 `val_bck` 展开 + 时序传递引理
   `bck_dep_lt_chain`（`j ∈ bdeps i ∧ i' ∈ fdeps j ⟹ i' < i`）。
5. `eval P ∈ V b 1`（`eval_mem_Vb`），迭代 3 得 `eval P ∈ V 0 (b+1)`：
   每个生成元都是至多 `b+1` 个底因子的乘积，即某个坐标单项式。
6. 用 ANF 唯一性（`anfSupport_unique`）把支撑装进「至多 `b+1` 个底因子子集的坐标像」，
   再用二项和计数 `card_monomials_le'`。

**量词纪律**：主定理对**任意** `P : Protocol n` 成立（任意轮数的固定无环时序），
不依赖三批形状；三批只在 `Blocks.lean` 的上界一侧用到。

不使用 `sorry`/`axiom`/`native_decide`/`unsafe`。
-/
import MathlibEnv.V5.Protocol
import MathlibEnv.V4.Omega.Feedback

open Finset
open scoped BigOperators symmDiff

namespace MathlibEnv.V5

open MathlibEnv.V4.Omega (anfSupport evalANF anfSupport_unique evalANF_symmDiff
  evalANF_anfSupport card_monomials_le')

variable {n : ℕ}

/-! ## 1. ANF 支撑的基本演算 -/

/-- 零函数的 ANF 支撑为空。 -/
theorem anfSupport_zero_fun : anfSupport (fun _ : Vec n => (0 : ZMod 2)) = ∅ := by
  have h : evalANF (∅ : Finset (Finset (Fin n))) = (fun _ : Vec n => (0 : ZMod 2)) := by
    funext x
    simp [evalANF]
  exact (anfSupport_unique h).symm

/-- 支撑对加法次可加。 -/
theorem anfSupport_add_subset (f g : Vec n → ZMod 2) :
    anfSupport (f + g) ⊆ anfSupport f ∪ anfSupport g := by
  have h : evalANF (anfSupport f ∆ anfSupport g) = f + g := by
    funext x
    rw [evalANF_symmDiff, evalANF_anfSupport, evalANF_anfSupport]
    rfl
  rw [← anfSupport_unique h]
  exact Finset.symmDiff_subset_union

/-- 支撑对纯量乘封闭（`ZMod 2` 的纯量只有 `0,1`）。 -/
theorem anfSupport_smul_subset (c : ZMod 2) (f : Vec n → ZMod 2) :
    anfSupport (c • f) ⊆ anfSupport f := by
  rcases MathlibEnv.V4.zmod2_eq_zero_or_one c with hc | hc
  · subst hc
    rw [zero_smul]
    show anfSupport (fun _ : Vec n => (0 : ZMod 2)) ⊆ anfSupport f
    rw [anfSupport_zero_fun]
    exact Finset.empty_subset _
  · subst hc
    rw [one_smul]

/-! ## 2. 底因子库与函数空间 `V i s` -/

/-- 底因子库：原坐标或某条 B→A 消息的原始单项式。 -/
noncomputable def baseF (P : Protocol n) (u : Fin n ⊕ P.Fwd) : Vec n → ZMod 2 :=
  match u with
  | Sum.inl a => fun x => x a
  | Sum.inr j => fun x => ∏ a ∈ P.fxs j, x a

/-- 底因子的坐标支撑。 -/
def baseFx (P : Protocol n) (u : Fin n ⊕ P.Fwd) : Finset (Fin n) :=
  match u with
  | Sum.inl a => {a}
  | Sum.inr j => P.fxs j

/-- 底因子是其坐标支撑上的单项式。 -/
theorem baseF_apply (P : Protocol n) (u : Fin n ⊕ P.Fwd) (x : Vec n) :
    baseF P u x = ∏ a ∈ baseFx P u, x a := by
  cases u with
  | inl a => simp [baseF, baseFx]
  | inr j => rfl

/-- 底因子子集的坐标像。 -/
noncomputable def coords (P : Protocol n) (U : Finset (Fin n ⊕ P.Fwd)) : Finset (Fin n) :=
  U.biUnion (baseFx P)

/-- 底因子乘积是坐标像上的单项式（`ZMod 2` 幂等）。 -/
theorem prod_baseF (P : Protocol n) (U : Finset (Fin n ⊕ P.Fwd)) (x : Vec n) :
    (∏ u ∈ U, baseF P u x) = ∏ a ∈ coords P U, x a := by
  induction U using Finset.induction with
  | empty => simp [coords]
  | insert u U hu ih =>
      rw [Finset.prod_insert hu, ih]
      simp only [coords, Finset.biUnion_insert]
      rw [baseF_apply P u x]
      exact (MathlibEnv.V4.Omega.prod_union_of_idem (fun a => x a)
        (fun a => zmod2_idem (x a)) (baseFx P u) (U.biUnion (baseFx P))).symm

/-- 回传消息作为输入的函数。 -/
noncomputable def Hfun (P : Protocol n) : Fin P.b → Vec n → ZMod 2 :=
  fun i x => P.val x (Sum.inr i)

/-- 函数空间 `V i s` 的生成元：`|U| ≤ s` 个底因子之积乘上 `J ⊆ {0,…,i-1}` 中的回传函数之积。 -/
noncomputable def gen (P : Protocol n) (U : Finset (Fin n ⊕ P.Fwd))
    (J : Finset (Fin P.b)) : Vec n → ZMod 2 :=
  fun x => (∏ u ∈ U, baseF P u x) * ∏ j ∈ J, Hfun P j x

/-- `gen` 在 `J = ∅` 时就是坐标单项式。 -/
theorem gen_empty_right (P : Protocol n) (U : Finset (Fin n ⊕ P.Fwd)) :
    gen P U ∅ = evalANF {coords P U} := by
  funext x
  simp only [gen, Finset.prod_empty, mul_one, evalANF, prod_baseF, Finset.sum_singleton]

/-- `gen` 的 ANF 支撑恰为其坐标像（单点集）。 -/
theorem anfSupport_gen_empty (P : Protocol n) (U : Finset (Fin n ⊕ P.Fwd)) :
    anfSupport (gen P U ∅) = {coords P U} := by
  have h : evalANF ({coords P U} : Finset (Finset (Fin n))) = gen P U ∅ :=
    (gen_empty_right P U).symm
  exact (anfSupport_unique h).symm

/-- 右侧插入回传因子。 -/
theorem gen_insert_right (P : Protocol n) (U : Finset (Fin n ⊕ P.Fwd))
    (J : Finset (Fin P.b)) (j : Fin P.b) (hj : j ∉ J) :
    gen P U (insert j J) = gen P U J * Hfun P j := by
  funext x
  simp only [gen, Pi.mul_apply, Finset.prod_insert hj]
  ring

/-- 两个生成元之积仍是生成元（`ZMod 2` 幂等 ⇒ 集合取并）。 -/
theorem gen_mul_gen (P : Protocol n) (U U' : Finset (Fin n ⊕ P.Fwd))
    (J J' : Finset (Fin P.b)) :
    (gen P U J * gen P U' J' : Vec n → ZMod 2) = gen P (U ∪ U') (J ∪ J') := by
  funext x
  simp only [Pi.mul_apply, gen]
  have h1 : (∏ u ∈ U, baseF P u x) * (∏ u ∈ U', baseF P u x) =
      ∏ u ∈ U ∪ U', baseF P u x :=
    (MathlibEnv.V4.Omega.prod_union_of_idem (fun u => baseF P u x)
      (fun u => zmod2_idem (baseF P u x)) U U').symm
  have h2 : (∏ j ∈ J, Hfun P j x) * (∏ j ∈ J', Hfun P j x) =
      ∏ j ∈ J ∪ J', Hfun P j x :=
    (MathlibEnv.V4.Omega.prod_union_of_idem (fun j => Hfun P j x)
      (fun j => zmod2_idem (Hfun P j x)) J J').symm
  calc ((∏ u ∈ U, baseF P u x) * ∏ j ∈ J, Hfun P j x) *
        ((∏ u ∈ U', baseF P u x) * ∏ j ∈ J', Hfun P j x)
      = ((∏ u ∈ U, baseF P u x) * (∏ u ∈ U', baseF P u x)) *
        ((∏ j ∈ J, Hfun P j x) * (∏ j ∈ J', Hfun P j x)) := by ring
    _ = (∏ u ∈ U ∪ U', baseF P u x) * ∏ j ∈ J ∪ J', Hfun P j x := by rw [h1, h2]

/-- 函数空间 `V i s`。 -/
noncomputable def V (P : Protocol n) (i s : ℕ) : Submodule (ZMod 2) (Vec n → ZMod 2) :=
  Submodule.span (ZMod 2)
    (Set.range (fun q : {U : Finset (Fin n ⊕ P.Fwd) // U.card ≤ s} ×
        {J : Finset (Fin P.b) // ∀ j ∈ J, j.val < i} =>
      (gen P q.1.1 q.2.1 : Vec n → ZMod 2)))

/-- 生成元属于对应的 `V`。 -/
theorem gen_mem_V (P : Protocol n) {i s : ℕ} {U : Finset (Fin n ⊕ P.Fwd)}
    {J : Finset (Fin P.b)} (hU : U.card ≤ s) (hJ : ∀ j ∈ J, j.val < i) :
    gen P U J ∈ V P i s :=
  Submodule.subset_span ⟨(⟨U, hU⟩, ⟨J, hJ⟩), rfl⟩

/-- `V` 对底因子数单调。 -/
theorem V_mono_s (P : Protocol n) (i s : ℕ) : V P i s ≤ V P i (s + 1) := by
  refine Submodule.span_mono ?_
  rintro _ ⟨q, rfl⟩
  exact ⟨(⟨q.1.1, le_trans q.1.2 (Nat.le_succ s)⟩, q.2), rfl⟩

/-- `V` 对回传上界单调。 -/
theorem V_mono_i (P : Protocol n) (i s : ℕ) : V P i s ≤ V P (i + 1) s := by
  refine Submodule.span_mono ?_
  rintro _ ⟨q, rfl⟩
  exact ⟨(q.1, ⟨q.2.1, fun j hj => Nat.lt_succ_of_lt (q.2.2 j hj)⟩), rfl⟩

/-! ## 3. 回传函数落在 `V i 1` -/

/-- 回传消息的展开式（作为函数等式）。 -/
theorem Hfun_expand (P : Protocol n) (i : Fin P.b) :
    Hfun P i = (fun _ => bit (P.bconst i)) + (∑ a ∈ P.bxs i, (fun x : Vec n => x a)) +
      ∑ j ∈ P.bdeps i, (fun x : Vec n => P.val x (Sum.inl j)) := by
  funext x
  simp only [Hfun, Pi.add_apply, Finset.sum_apply]
  rw [Protocol.val_bck]

/-- 常函数属于 `V`。 -/
theorem const_mem_V (P : Protocol n) (c : Bool) (i s : ℕ) :
    (fun _ : Vec n => bit c) ∈ V P i s := by
  have h : (fun _ : Vec n => bit c) = bit c • (gen P ∅ ∅ : Vec n → ZMod 2) := by
    funext x
    simp [gen]
  rw [h]
  exact Submodule.smul_mem _ _ (gen_mem_V P (Nat.zero_le s) (by simp))

/-- 坐标函数属于 `V`（`1 ≤ s`）。 -/
theorem coord_mem_V (P : Protocol n) (a : Fin n) (i s : ℕ) (hs : 1 ≤ s) :
    (fun x : Vec n => x a) ∈ V P i s := by
  have h : (fun x : Vec n => x a) = gen P {Sum.inl a} ∅ := by
    funext x
    simp [gen, baseF]
  rw [h]
  exact gen_mem_V P (by simpa using hs) (by simp)

/-- 底因子在左部（原坐标）的取值。 -/
theorem baseF_inl (P : Protocol n) (a : Fin n) (x : Vec n) :
    baseF P (Sum.inl a) x = x a := rfl

/-- 底因子在右部（正向消息单项式）的取值。 -/
theorem baseF_inr (P : Protocol n) (j : P.Fwd) (x : Vec n) :
    baseF P (Sum.inr j) x = ∏ a ∈ P.fxs j, x a := rfl

/-- 正向消息（按定义展开为「纯量 × 生成元」）属于 `V`。 -/
theorem fwd_mem_V (P : Protocol n) (j : P.Fwd) {i s : ℕ} (hs : 1 ≤ s)
    (hd : ∀ i' ∈ P.fdeps j, i'.val < i) :
    (fun x : Vec n => P.val x (Sum.inl j)) ∈ V P i s := by
  have h : (fun x : Vec n => P.val x (Sum.inl j)) =
      bit (P.fconst j) • (gen P {Sum.inr j} (P.fdeps j) : Vec n → ZMod 2) := by
    funext x
    rw [Protocol.val_fwd]
    simp only [Pi.smul_apply, gen, Finset.prod_singleton, baseF_inr, Hfun]
    ring
  rw [h]
  refine Submodule.smul_mem _ _ (gen_mem_V P ?_ hd)
  simpa using hs

/-- 任一回传函数属于 `V i 1`（`i` 为其编号）：逆序消元的不变量起点。 -/
theorem Hfun_mem_V (P : Protocol n) (i : Fin P.b) : Hfun P i ∈ V P i.val 1 := by
  rw [Hfun_expand]
  refine Submodule.add_mem _ (Submodule.add_mem _ (const_mem_V P _ _ 1) ?_) ?_
  · refine Submodule.sum_mem _ (fun a _ => coord_mem_V P a i.val 1 le_rfl)
  · refine Submodule.sum_mem _ (fun j hj => fwd_mem_V P j le_rfl ?_)
    intro i' hi'
    exact Protocol.bck_dep_lt_chain P hj hi'

/-! ## 4. 消元一步：`V (i+1) s ≤ V i (s+1)` -/

/-- 乘以一个（`|U| ≤ s` 的）生成元后，空间底的因子数增加 `s`；用于消元。 -/
theorem mul_gen_mem_V (P : Protocol n) {i s t : ℕ} {U : Finset (Fin n ⊕ P.Fwd)}
    {J' : Finset (Fin P.b)} (hU : U.card ≤ s) (hJ' : ∀ j ∈ J', j.val < i)
    {h : Vec n → ZMod 2} (hh : h ∈ V P i t) :
    gen P U J' * h ∈ V P i (s + t) := by
  refine Submodule.span_induction
    (p := fun h _ => gen P U J' * h ∈ V P i (s + t)) ?_ ?_ ?_ ?_ hh
  · rintro h ⟨q, rfl⟩
    have hgen : (gen P U J' * gen P q.1.1 q.2.1 : Vec n → ZMod 2)
        = gen P (U ∪ q.1.1) (J' ∪ q.2.1) := gen_mul_gen P U q.1.1 J' q.2.1
    rw [hgen]
    refine gen_mem_V P ?_ ?_
    · calc (U ∪ q.1.1).card ≤ U.card + q.1.1.card := Finset.card_union_le _ _
        _ ≤ s + t := Nat.add_le_add hU q.1.2
    · intro j hj
      rcases Finset.mem_union.mp hj with h1 | h1
      · exact hJ' j h1
      · exact q.2.2 j h1
  · rw [mul_zero]
    exact Submodule.zero_mem _
  · rintro x y _ _ ihx ihy
    rw [mul_add]
    exact Submodule.add_mem _ ihx ihy
  · rintro c x _ ih
    have hsm : gen P U J' * (c • x) = c • (gen P U J' * x) := by
      funext xx
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsm]
    exact Submodule.smul_mem _ _ ih

/-- **消元一步**：消去编号 `i` 的回传，底因子数上界 `+1`。 -/
theorem V_step (P : Protocol n) (i : Fin P.b) (s : ℕ) :
    V P (i.val + 1) s ≤ V P i.val (s + 1) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨q, rfl⟩
  obtain ⟨⟨U, hU⟩, ⟨J, hJ⟩⟩ := q
  change gen P U J ∈ V P i.val (s + 1)
  by_cases hmem : i ∈ J
  · have hJ' : ∀ j ∈ J.erase i, j.val < i.val := by
      intro j hj
      have hjJ : j ∈ J := Finset.mem_of_mem_erase hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hlt := hJ j hjJ
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
      · exact h
      · exact absurd (Fin.ext h) hji
    have hgen : gen P U J = gen P U (J.erase i) * Hfun P i := by
      conv_lhs => rw [← Finset.insert_erase hmem]
      exact gen_insert_right P U (J.erase i) i (Finset.notMem_erase i J)
    rw [hgen]
    exact mul_gen_mem_V P hU hJ' (Hfun_mem_V P i)
  · have hJ'' : ∀ j ∈ J, j.val < i.val := by
      intro j hj
      have hlt := hJ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
      · exact h
      · exact absurd (Fin.ext h ▸ hj) hmem
    exact V_mono_s P i.val s (gen_mem_V P hU hJ'')

/-- `V_step` 的 `ℕ` 编号版本，便于算术改写。 -/
theorem V_step' (P : Protocol n) {i : ℕ} (hi : i < P.b) (s : ℕ) :
    V P (i + 1) s ≤ V P i (s + 1) :=
  V_step P ⟨i, hi⟩ s

/-! ## 5. 输出落在 `V b 1`，并迭代消去全部回传 -/

/-- 输出作为函数等式。 -/
theorem eval_expand (P : Protocol n) :
    P.eval = (fun _ => bit P.oconst) + (∑ a ∈ P.oxs, (fun x : Vec n => x a)) +
      ∑ j ∈ P.odeps, (fun x : Vec n => P.val x (Sum.inl j)) := by
  funext x
  simp only [Protocol.eval, Pi.add_apply, Finset.sum_apply]

/-- 输出属于 `V b 1`。 -/
theorem eval_mem_Vb (P : Protocol n) : P.eval ∈ V P P.b 1 := by
  rw [eval_expand]
  refine Submodule.add_mem _ (Submodule.add_mem _ (const_mem_V P _ _ 1) ?_) ?_
  · exact Submodule.sum_mem _ (fun a _ => coord_mem_V P a P.b 1 le_rfl)
  · refine Submodule.sum_mem _ (fun j _ => fwd_mem_V P j le_rfl ?_)
    intro i' _
    exact i'.isLt

/-- 迭代消元：`V b 1 ≤ V 0 (b+1)`。 -/
theorem V_iterate (P : Protocol n) :
    V P P.b 1 ≤ V P 0 (P.b + 1) := by
  have h : ∀ k ≤ P.b, V P P.b 1 ≤ V P (P.b - k) (k + 1) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        have hk' : k ≤ P.b := Nat.le_of_succ_le hk
        have hstep : V P (P.b - k) (k + 1) ≤ V P (P.b - (k + 1)) (k + 1 + 1) := by
          have hlt : P.b - k - 1 < P.b := by omega
          have hrec := V_step' P hlt (k + 1)
          rw [show P.b - k - 1 + 1 = P.b - k from by omega,
            show P.b - k - 1 = P.b - (k + 1) from by omega] at hrec
          exact hrec
        exact le_trans (ih hk') hstep
  have hlast := h P.b le_rfl
  rwa [show P.b - P.b = 0 from by omega] at hlast

/-! ## 6. 主定理 -/

/-- **Ω4.3-L（任意轮下界）**：对任意协议 `P`，输出函数的 ANF 支撑不超过
`∑_{j ≤ b+1} C(n+p, j)`，其中 `b = back P`、`p = forward P`。 -/
theorem feedback_support_le (P : Protocol n) :
    suppCard P.eval ≤ ∑ j ∈ Finset.range (P.back + 2), Nat.choose (n + P.forward) j := by
  classical
  set d : ℕ := P.b + 1 with hd
  set E0 : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset {U : Finset (Fin n ⊕ P.Fwd) // U.card ≤ d}).image
      (fun q => coords P q.1) with hE0
  have hmem : P.eval ∈ V P 0 d := by
    have := V_iterate P
    exact this (eval_mem_Vb P)
  have hsub : anfSupport P.eval ⊆ E0 := by
    refine Submodule.span_induction
      (p := fun g _ => anfSupport g ⊆ E0) ?_ ?_ ?_ ?_ hmem
    · rintro g ⟨q, rfl⟩
      change anfSupport (gen P q.1.1 q.2.1) ⊆ E0
      have hJempty : q.2.1 = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr
          (fun j hj => absurd (q.2.2 j hj) (Nat.not_lt_zero j.val))
      have hgen : gen P q.1.1 q.2.1 = gen P q.1.1 ∅ := by rw [hJempty]
      rw [hgen, anfSupport_gen_empty]
      intro A hA
      rw [Finset.mem_singleton] at hA
      rw [hA]
      exact Finset.mem_image.mpr ⟨⟨q.1.1, q.1.2⟩, Finset.mem_univ _, rfl⟩
    · show anfSupport (fun _ : Vec n => (0 : ZMod 2)) ⊆ E0
      rw [anfSupport_zero_fun]
      exact Finset.empty_subset _
    · intro x y _ _ hx hy
      exact subset_trans (anfSupport_add_subset x y) (Finset.union_subset hx hy)
    · intro c x _ hx
      exact subset_trans (anfSupport_smul_subset c x) hx
  calc suppCard P.eval = (anfSupport P.eval).card := rfl
    _ ≤ E0.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset {U : Finset (Fin n ⊕ P.Fwd) // U.card ≤ d}).card :=
        Finset.card_image_le
    _ = (Finset.univ.filter (fun U : Finset (Fin n ⊕ P.Fwd) => U.card ≤ d)).card := by
        simp only [Finset.card_univ, Fintype.card_subtype]
    _ = ∑ j ∈ Finset.range (d + 1), (Fintype.card (Fin n ⊕ P.Fwd)).choose j :=
        card_monomials_le' d
    _ = ∑ j ∈ Finset.range (P.back + 2), Nat.choose (n + P.forward) j := by
        have hcard : Fintype.card (Fin n ⊕ P.Fwd) = n + P.forward := by
          rw [Fintype.card_sum, Fintype.card_fin]
          rfl
        have hd2 : d + 1 = P.back + 2 := by
          simp [hd, Protocol.back]
        rw [hcard, hd2]

/-- **`F_m` 任意轮下界（整数形式）**：若 `P` 在预算 `cost P ≤ Q` 内实现 `F_m`，
则其回传位数必满足 `3^m(2^m−1) ≤ ∑_{j ≤ back P + 1} C(4m+Q, j)`。 -/
theorem fm_any_lower {m Q : ℕ} (hm : 1 ≤ m) (P : Protocol (4 * m)) (hP : P.Realizes (Fm m))
    (hc : P.cost ≤ Q) :
    3 ^ m * (2 ^ m - 1) ≤ ∑ j ∈ Finset.range (P.back + 2), Nat.choose (4 * m + Q) j := by
  have hsupp : suppCard (Fm m) = suppCard P.eval := by
    unfold suppCard
    rw [show Fm m = P.eval from funext (fun x => (hP x).symm)]
  rw [← fm_suppCard m, hsupp]
  refine le_trans (feedback_support_le P) ?_
  refine Finset.sum_le_sum (fun j _ => ?_)
  have hcost : P.forward + P.back ≤ Q := hc
  exact Nat.choose_le_choose j (by omega)

end MathlibEnv.V5


