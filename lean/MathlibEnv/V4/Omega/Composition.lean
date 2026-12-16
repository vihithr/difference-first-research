/-
# MathlibEnv.V4.Omega.Composition

Track Ω3：两种不完备语言的组合（A = 异或+常数，B = 合取+常数）。

* `evalANF` 代数标准形（ANF）求值，`o3_anf_unique`：任意布尔函数有唯一的 ANF 支撑
  （存在性由 `evalANF` 的单射 + 定义域/值域基数相等得到；单射性用特征向量 + 对称差上的最小支撑论证）；
* `o3_affine_then_meet`：A 输出仿射函数、B 末端合取 ⟺ 仿射子空间指示函数（双向）；
  `o3_affine_then_meet_or2`：两位 OR 有三个真点，不是仿射子空间指示函数；
* `o3_meet_then_affine_complete`：B 输出单项式、A 末端异或 ⟹ 所有布尔函数；
* `OneWay` 单向桥语义；`o3_min_wires_eq_high_support`：最少 B→A 桥数 = ANF 高次项数；
* `o3_shared_wires`：一套桥服务一族目标时，最少桥数 = 各目标高次支撑的并集大小；
* `o3_capacity_exact`：`≤ k` 条桥恰好生成
  `2^{n+1} · ∑_{i ≤ min k d} C(d, i)` 个函数（`d = 2^n - n - 1`），
  并给出 `Fin 2`、`Fin 3` 的具体计数。

本文件只依赖 Mathlib 与 V4 Core；不使用 `sorry`/`axiom`/`native_decide`/`unsafe`。
`#print axioms` 仅依赖 `propext, Classical.choice, Quot.sound`。

## 状态（PARTIAL 记录）

* 全部主条目（`o3_anf_unique`、`o3_affine_then_meet`、`o3_meet_then_affine_complete`、
  `o3_min_wires_eq_high_support`、`o3_shared_wires`、`o3_capacity_exact`）均**完整证明**，
  无 `sorry`；`o3_capacity_exact` 含一般公式 `2^{n+1}·∑_{i≤min k d} C(d,i)` 与
  `Fin 2`/`Fin 3` 的具体数值（`decide`）。
* **设计说明（不是 partial，但与本文件外的草案措辞不同）**：`OneWay k f` 的语义取
  “B 送出有限个单项式（以支撑集 `R` 索引，`R.card ≤ k`），A 读原坐标的仿射部分 `(S,c)`、
  异或收到的全部桥，固定布线、无反馈”。重复桥在特征二中相消且对最小值无益，故用集合
  索引不损失一般性；未使用 `Fin k` 寄存器式线路。
* **未形式化（PARTIAL）**：Ω3.1 表格中“A 单独恰 `2^{n+1}` 个仿射函数”“B 单独恰
  `2^n+1` 个（单项式或常零）”两条**计数**（函数刻画已有 `IsAffineFn` / `IsMonomial`，
  但未证基数）；“无方向切分下互补函数合并、计数减半”未形式化。
* `MeetClass` 用仿射因子参数 `(S,b)` 的有限族表示 A 的输出（每个仿射函数恰对应一个
  `affineFactor S b`），与“任意有限个仿射函数再合取”等价。
-/
import MathlibEnv.V4.Core

open Finset
open scoped BigOperators symmDiff

namespace MathlibEnv.V4.Omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## 1. 代数标准形（ANF）：接口与唯一性 -/

/-- ANF 求值：`∑_{a ∈ s} ∏_{j ∈ a} x j`。 -/
def evalANF (s : Finset (Finset ι)) (x : ι → ZMod 2) : ZMod 2 :=
  ∑ a ∈ s, ∏ j ∈ a, x j

/-- 高次代价：支撑中阶数至少二的项数（B → A 单向桥的计费口径）。 -/
def highCost (s : Finset (Finset ι)) : ℕ :=
  (s.filter (fun a => 2 ≤ a.card)).card

/-- 特征（0/1）向量。 -/
def indic (T : Finset ι) : ι → ZMod 2 := fun j => if j ∈ T then 1 else 0

/-- 在特征向量 `indic T` 处的 ANF 取值：`∑_{a ∈ s, a ⊆ T} 1`。 -/
def evalInd (s : Finset (Finset ι)) (T : Finset ι) : ZMod 2 :=
  ∑ a ∈ s, if a ⊆ T then 1 else 0

@[simp] theorem zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  revert z
  decide

theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z
  decide

/-- 在特征向量上，单项式取 `1` 当且仅当支撑包含于 `T`。 -/
theorem prod_indic (a T : Finset ι) :
    (∏ j ∈ a, indic T j) = if a ⊆ T then 1 else 0 := by
  by_cases h : a ⊆ T
  · rw [if_pos h]
    exact Finset.prod_eq_one (fun j hj => by simp [indic, h hj])
  · rw [if_neg h]
    have hex : ∃ j, j ∈ a ∧ j ∉ T := by
      by_contra hc
      apply h
      intro j hj
      by_contra hjT
      exact hc ⟨j, hj, hjT⟩
    obtain ⟨j, hj, hjT⟩ := hex
    rw [← Finset.insert_erase hj, Finset.prod_insert (Finset.notMem_erase j a)]
    simp [indic, hjT]

theorem evalANF_indic (s : Finset (Finset ι)) (T : Finset ι) :
    evalANF s (indic T) = evalInd s T := by
  simp only [evalANF, evalInd]
  exact Finset.sum_congr rfl (fun a _ => prod_indic a T)

/-- 对称差上的求和 = 两个求和在特征二下的和。 -/
theorem sum_symmDiff (s t : Finset (Finset ι)) (f : Finset ι → ZMod 2) :
    (∑ a ∈ s ∆ t, f a) = (∑ a ∈ s, f a) + (∑ a ∈ t, f a) := by
  have h1 : (∑ a ∈ s, f a) =
      (∑ a ∈ s \ t, f a) + (∑ a ∈ s ∩ t, f a) := by
    rw [← Finset.sum_union (s₁ := s \ t) (s₂ := s ∩ t) (f := f)
      (Finset.disjoint_sdiff_inter s t), Finset.sdiff_union_inter]
  have h2 : (∑ a ∈ t, f a) =
      (∑ a ∈ t \ s, f a) + (∑ a ∈ t ∩ s, f a) := by
    rw [← Finset.sum_union (s₁ := t \ s) (s₂ := t ∩ s) (f := f)
      (Finset.disjoint_sdiff_inter t s), Finset.sdiff_union_inter]
  have hz : (∑ a ∈ t ∩ s, f a) = (∑ a ∈ s ∩ t, f a) := by
    rw [Finset.inter_comm]
  have hdisj : Disjoint (s \ t) (t \ s) :=
    (Finset.sdiff_disjoint (s := t) (t := s)).mono_right Finset.sdiff_subset
  have h3 : (∑ a ∈ s ∆ t, f a) =
      (∑ a ∈ s \ t, f a) + (∑ a ∈ t \ s, f a) := by
    rw [Finset.symmDiff_def, Finset.sum_union hdisj]
  rw [h3, h1, h2, hz]
  calc
    (∑ a ∈ s \ t, f a) + (∑ a ∈ t \ s, f a) =
        (∑ a ∈ s \ t, f a) + (∑ a ∈ t \ s, f a) +
          ((∑ a ∈ s ∩ t, f a) + (∑ a ∈ s ∩ t, f a)) := by
      rw [zmod2_add_self, add_zero]
    _ = ((∑ a ∈ s \ t, f a) + (∑ a ∈ s ∩ t, f a)) +
          ((∑ a ∈ t \ s, f a) + (∑ a ∈ s ∩ t, f a)) := by
      abel

/-- 对称差上的 ANF 求值 = 两个 ANF 求值之和。 -/
theorem evalANF_symmDiff (s t : Finset (Finset ι)) (x : ι → ZMod 2) :
    evalANF (s ∆ t) x = evalANF s x + evalANF t x :=
  sum_symmDiff s t (fun a => ∏ j ∈ a, x j)


theorem evalInd_symmDiff (s s' : Finset (Finset ι)) (T : Finset ι) :
    evalInd s T + evalInd s' T = evalInd (s ∆ s') T := by
  rw [evalInd]
  exact (sum_symmDiff s s' (fun a => if a ⊆ T then (1 : ZMod 2) else 0)).symm

/-- ANF 求值映射是单射：两个支撑若给出同一函数则相等。 -/
theorem evalANF_injective : Function.Injective (evalANF (ι := ι)) := by
  intro s s' h
  by_contra hne
  obtain ⟨T, hT, hmin⟩ :=
    Finset.exists_min_image (s ∆ s') Finset.card (Finset.symmDiff_nonempty.mpr hne)
  have hsingle : (∑ a ∈ s ∆ s', (if a ⊆ T then (1 : ZMod 2) else 0)) = 1 := by
    rw [Finset.sum_eq_single T]
    · simp
    · intro b hb hbT
      by_cases hsub : b ⊆ T
      · exact absurd (Finset.eq_of_subset_of_card_le hsub (hmin b hb)) hbT
      · simp [hsub]
    · intro hTmem
      exact absurd hT hTmem
  have hval : evalInd s T + evalInd s' T = 1 := by
    rw [evalInd_symmDiff]
    exact hsingle
  have hzero : evalInd s T + evalInd s' T = 0 := by
    rw [← evalANF_indic s T, ← evalANF_indic s' T, h]
    exact zmod2_add_self _
  rw [hzero] at hval
  exact zero_ne_one hval

/-- 定义域（ANF 支撑）与值域（布尔函数）基数相同。 -/
theorem anf_card_eq :
    Fintype.card (Finset (Finset ι)) = Fintype.card ((ι → ZMod 2) → ZMod 2) := by
  simp only [Fintype.card_finset, Fintype.card_fun, ZMod.card]

theorem evalANF_bijective : Function.Bijective (evalANF (ι := ι)) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨evalANF_injective, anf_card_eq⟩

/-- **主定理（ANF 存在唯一性）**：每个布尔函数有唯一的 ANF 支撑。 -/
theorem o3_anf_unique (f : (ι → ZMod 2) → ZMod 2) :
    ∃! s : Finset (Finset ι), evalANF s = f := by
  obtain ⟨s, hs⟩ := evalANF_bijective.surjective f
  refine ⟨s, hs, ?_⟩
  intro s' hs'
  exact evalANF_injective (hs'.trans hs.symm)

/-- `f` 的 ANF 支撑。 -/
noncomputable def anfSupport (f : (ι → ZMod 2) → ZMod 2) : Finset (Finset ι) :=
  Classical.choose (o3_anf_unique f).exists

theorem evalANF_anfSupport (f : (ι → ZMod 2) → ZMod 2) :
    evalANF (anfSupport f) = f :=
  Classical.choose_spec (o3_anf_unique f).exists

theorem anfSupport_unique {f : (ι → ZMod 2) → ZMod 2} {s : Finset (Finset ι)}
    (h : evalANF s = f) : s = anfSupport f :=
  (o3_anf_unique f).unique h (evalANF_anfSupport f)

theorem highCost_anfSupport (f : (ι → ZMod 2) → ZMod 2) :
    highCost (anfSupport f) = ((anfSupport f).filter (fun a => 2 ≤ a.card)).card := rfl

/-! ## 2. 组合语言：A 输出仿射函数，B 末端合取 -/

/-- 仿射函数：`x ↦ ∑ j ∈ S, x j + c`。 -/
def IsAffineFn (g : (ι → ZMod 2) → ZMod 2) : Prop :=
  ∃ (S : Finset ι) (c : ZMod 2), ∀ x, g x = (∑ j ∈ S, x j) + c

/-- 特征二下 `a + c = 1 ↔ a = c + 1`。 -/
theorem zmod2_add_eq_one_iff (a c : ZMod 2) : a + c = 1 ↔ a = c + 1 := by
  constructor
  · intro h
    calc a = (a + c) + c := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = 1 + c := by rw [h]
      _ = c + 1 := by rw [add_comm]
  · intro h
    rw [h, add_assoc, add_comm 1 c, ← add_assoc, zmod2_add_self, zero_add]

/-- 由仿射条件 `x·S = b` 得到的仿射函数 `x ↦ x·S + (b+1)`（取值为 1 当且仅当条件成立）。 -/
def affineFactor (S : Finset ι) (b : ZMod 2) (x : ι → ZMod 2) : ZMod 2 :=
  (∑ j ∈ S, x j) + (b + 1)

theorem isAffineFn_affineFactor (S : Finset ι) (b : ZMod 2) :
    IsAffineFn (affineFactor S b) :=
  ⟨S, b + 1, fun _ => rfl⟩

theorem affineFactor_eq_one_iff (S : Finset ι) (b : ZMod 2) (x : ι → ZMod 2) :
    affineFactor S b x = 1 ↔ (∑ j ∈ S, x j) = b := by
  unfold affineFactor
  rw [zmod2_add_eq_one_iff, add_assoc, zmod2_add_self, add_zero]

/-- 特征二下的乘积指示：`∏ z i = 1` 当且仅当所有因子为 1。 -/
theorem prod_eq_ite_one {α : Type*} (s : Finset α) (z : α → ZMod 2) :
    (∏ i ∈ s, z i) = if ∀ i ∈ s, z i = 1 then 1 else 0 := by
  by_cases h : ∀ i ∈ s, z i = 1
  · rw [if_pos h]
    exact Finset.prod_eq_one (fun i hi => h i hi)
  · rw [if_neg h]
    rw [Classical.not_forall] at h
    obtain ⟨i, hi⟩ := h
    rw [not_imp] at hi
    obtain ⟨hims, hne⟩ := hi
    rcases zmod2_eq_zero_or_one (z i) with h0 | h1
    · exact Finset.prod_eq_zero hims h0
    · exact absurd h1 hne

/-- A 输出有限多个仿射函数（参数 `(S, b)` 表示 `affineFactor S b`），B 末端合取。 -/
def MeetClass (f : (ι → ZMod 2) → ZMod 2) : Prop :=
  ∃ (sys : Finset (Finset ι × ZMod 2)),
    ∀ x, f x = ∏ p ∈ sys, affineFactor p.1 p.2 x

/-- 有限仿射方程组 `x·a = b` 的解集指示函数（方程组不相容时恒零）。 -/
def IsAffineIndicator (f : (ι → ZMod 2) → ZMod 2) : Prop :=
  ∃ (sys : Finset (Finset ι × ZMod 2)),
    ∀ x, f x = if ∀ p ∈ sys, (∑ j ∈ p.1, x j) = p.2 then 1 else 0

theorem meetClass_iff_affineIndicator (f : (ι → ZMod 2) → ZMod 2) :
    MeetClass f ↔ IsAffineIndicator f := by
  constructor
  · rintro ⟨sys, hsys⟩
    refine ⟨sys, fun x => ?_⟩
    rw [hsys x, prod_eq_ite_one]
    have hcond : (∀ p ∈ sys, affineFactor p.1 p.2 x = 1) ↔
        (∀ p ∈ sys, (∑ j ∈ p.1, x j) = p.2) := by
      exact ⟨fun h p hp => (affineFactor_eq_one_iff p.1 p.2 x).mp (h p hp),
        fun h p hp => (affineFactor_eq_one_iff p.1 p.2 x).mpr (h p hp)⟩
    by_cases hc : ∀ p ∈ sys, affineFactor p.1 p.2 x = 1
    · rw [if_pos hc, if_pos (hcond.mp hc)]
    · rw [if_neg hc, if_neg (fun hh => hc (hcond.mpr hh))]
  · rintro ⟨sys, hsys⟩
    refine ⟨sys, fun x => ?_⟩
    rw [hsys x, prod_eq_ite_one]
    have hcond : (∀ p ∈ sys, affineFactor p.1 p.2 x = 1) ↔
        (∀ p ∈ sys, (∑ j ∈ p.1, x j) = p.2) := by
      exact ⟨fun h p hp => (affineFactor_eq_one_iff p.1 p.2 x).mp (h p hp),
        fun h p hp => (affineFactor_eq_one_iff p.1 p.2 x).mpr (h p hp)⟩
    by_cases hc : ∀ p ∈ sys, affineFactor p.1 p.2 x = 1
    · rw [if_pos hc, if_pos (hcond.mp hc)]
    · rw [if_neg hc, if_neg (fun hh => hc (hcond.mpr hh))]

/-- **Ω3.1（A→B 方向）双向刻画**：合取仿射函数类 = 仿射子空间指示函数类。 -/
theorem o3_affine_then_meet (f : (ι → ZMod 2) → ZMod 2) :
    MeetClass f ↔ IsAffineIndicator f :=
  meetClass_iff_affineIndicator f

/-! ## 3. 组合语言：B 输出单项式，A 末端异或 -/

/-- 单项式函数：`x ↦ ∏ j ∈ a, x j`（`a = ∅` 为空积，即常 1）。 -/
def IsMonomial (g : (ι → ZMod 2) → ZMod 2) : Prop :=
  ∃ a : Finset ι, ∀ x, g x = ∏ j ∈ a, x j

/-- B 输出有限多个单项式（以支撑集 `W` 索引）、A 末端异或所得的类。 -/
def XorClass (f : (ι → ZMod 2) → ZMod 2) : Prop :=
  ∃ (W : Finset (Finset ι)), ∀ x, f x = ∑ a ∈ W, ∏ j ∈ a, x j

/-- ANF 解码：把支撑集重新读成“单项式之异或”。 -/
theorem evalANF_eq_xorClass (s : Finset (Finset ι)) :
    XorClass (evalANF s) :=
  ⟨s, fun _ => rfl⟩

/-- **Ω3.1（B→A 方向）完备性**：异或任意多个单项式可生成所有布尔函数。 -/
theorem o3_meet_then_affine_complete (f : (ι → ZMod 2) → ZMod 2) : XorClass f :=
  ⟨anfSupport f, fun x => (congrFun (evalANF_anfSupport f) x).symm⟩

/-- 零函数与常值 1 都在合取类中（矛盾方程组 / 空方程组）。 -/
theorem meetClass_zero : MeetClass (fun _ : ι → ZMod 2 => 0) := by
  refine ⟨{((∅ : Finset ι), 0), (∅, 1)}, fun x => ?_⟩
  rw [Finset.prod_insert (by simp), Finset.prod_singleton]
  simp [affineFactor]

theorem meetClass_one : MeetClass (fun _ : ι → ZMod 2 => 1) := by
  refine ⟨∅, fun x => ?_⟩
  simp

/-! ## 3'. 负例：两位 OR 不是仿射子空间指示函数 -/

/-- 两位 OR（在特征二上 `x ∨ y = x + y + xy`）。 -/
def or2 : (Fin 2 → ZMod 2) → ZMod 2 := fun x => x 0 + x 1 + x 0 * x 1

/-- 坐标 `0` 处的单位向量（`Fin 2` 上）。 -/
def e1 : Fin 2 → ZMod 2 := fun i => if i = 0 then 1 else 0

/-- 坐标 `1` 处的单位向量（`Fin 2` 上）。 -/
def e2 : Fin 2 → ZMod 2 := fun i => if i = 1 then 1 else 0

theorem fun_add_self (x : ι → ZMod 2) : x + x = 0 := by
  funext i
  simp [Pi.add_apply, zmod2_add_self]

/-- 仿射子空间指示函数的三元封闭性：三个 `1` 点的和仍是 `1` 点。 -/
theorem affineIndicator_ternary {f : (ι → ZMod 2) → ZMod 2} (hf : IsAffineIndicator f)
    {x y z : ι → ZMod 2} (hx : f x = 1) (hy : f y = 1) (hz : f z = 1) :
    f (x + y + z) = 1 := by
  obtain ⟨sys, hsys⟩ := hf
  have key : ∀ (w : ι → ZMod 2), f w = 1 → ∀ p ∈ sys, (∑ j ∈ p.1, w j) = p.2 := by
    intro w hw p hp
    by_contra hne
    have hc : ¬ ∀ p ∈ sys, (∑ j ∈ p.1, w j) = p.2 := fun hall => hne (hall p hp)
    have hzw : f w = 0 := by
      rw [hsys w]
      exact if_neg hc
    rw [hzw] at hw
    exact zero_ne_one hw
  have hxyz : ∀ p ∈ sys, (∑ j ∈ p.1, (x + y + z) j) = p.2 := by
    intro p hp
    have hx1 := key x hx p hp
    have hy1 := key y hy p hp
    have hz1 := key z hz p hp
    have hsum : (∑ j ∈ p.1, (x + y + z) j) =
        (∑ j ∈ p.1, x j) + (∑ j ∈ p.1, y j) + (∑ j ∈ p.1, z j) := by
      simp only [Pi.add_apply, Finset.sum_add_distrib]
    rw [hsum, hx1, hy1, hz1, add_assoc, zmod2_add_self, add_zero]
  rw [hsys]
  exact if_pos hxyz

/-- 两位 OR 有三个真点，不是仿射子空间的指示函数，故 A→B 方向不完备。 -/
theorem o3_affine_then_meet_or2 : ¬ IsAffineIndicator (or2) := by
  intro h
  have h1 : or2 e1 = 1 := by simp [or2, e1]
  have h2 : or2 e2 = 1 := by simp [or2, e2]
  have h3 : or2 (e1 + e2) = 1 := by
    simp [or2, e1, e2, Pi.add_apply]
  have h4 := affineIndicator_ternary (ι := Fin 2) h h1 h2 h3
  rw [show e1 + e2 + (e1 + e2) = 0 from fun_add_self (e1 + e2)] at h4
  have h0 : or2 (0 : Fin 2 → ZMod 2) = 0 := by simp [or2]
  rw [h0] at h4
  exact zero_ne_one h4

/-! ## 4. 单向桥：最少桥数 = 高次项数 -/

/-- 高次单项式支撑（阶数至少二）。 -/
def highSupport (s : Finset (Finset ι)) : Finset (Finset ι) :=
  s.filter (fun a => 2 ≤ a.card)

theorem highCost_eq_card_highSupport (s : Finset (Finset ι)) :
    highCost s = (highSupport s).card := rfl

/-- 由仿射数据 `(S, c)` 构造的低次 ANF 支撑。 -/
def affineSupport (S : Finset ι) (c : ZMod 2) : Finset (Finset ι) :=
  (if c = 1 then {(∅ : Finset ι)} else ∅) ∪ S.image (fun j => ({j} : Finset ι))

/-- 低次构造的低次性：每个支撑的阶数至多一。 -/
theorem affineSupport_low (S : Finset ι) (c : ZMod 2) :
    ∀ a ∈ affineSupport S c, a.card ≤ 1 := by
  intro a ha
  rw [affineSupport, Finset.mem_union] at ha
  rcases ha with h | h
  · by_cases hc : c = 1
    · rw [if_pos hc, Finset.mem_singleton] at h
      subst h
      simp
    · rw [if_neg hc] at h
      exact absurd h (Finset.notMem_empty a)
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    simp

/-- 低次支撑的 ANF 求值就是仿射函数。 -/
theorem evalANF_affineSupport (S : Finset ι) (c : ZMod 2) (x : ι → ZMod 2) :
    evalANF (affineSupport S c) x = (∑ j ∈ S, x j) + c := by
  have hdisj : Disjoint (if c = 1 then ({(∅ : Finset ι)} : Finset (Finset ι)) else ∅)
      (S.image (fun j => ({j} : Finset ι))) := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    have hb0 : b ≠ ∅ := by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
      simp
    have ha0 : a = ∅ := by
      by_cases hc : c = 1
      · rw [if_pos hc] at ha
        simpa using ha
      · rw [if_neg hc] at ha
        exact absurd ha (Finset.notMem_empty a)
    exact hb0 (hab.symm.trans ha0)
  have hsum : evalANF (affineSupport S c) x =
      evalANF (if c = 1 then ({(∅ : Finset ι)} : Finset (Finset ι)) else ∅) x +
        evalANF (S.image (fun j => ({j} : Finset ι))) x := by
    rw [affineSupport]
    simp only [evalANF]
    rw [Finset.sum_union hdisj]
  have hA : evalANF (if c = 1 then ({(∅ : Finset ι)} : Finset (Finset ι)) else ∅) x =
      if c = 1 then 1 else 0 := by
    by_cases hc : c = 1
    · rw [if_pos hc, if_pos hc]
      simp only [evalANF]
      rw [Finset.sum_singleton]
      simp
    · rw [if_neg hc, if_neg hc]
      simp only [evalANF]
      rw [Finset.sum_empty]
  have hB : evalANF (S.image (fun j => ({j} : Finset ι))) x = ∑ j ∈ S, x j := by
    simp only [evalANF]
    rw [Finset.sum_image (f := fun a => ∏ j ∈ a, x j) (g := fun j => ({j} : Finset ι))
      (fun a _ b _ hab => Finset.singleton_injective hab)]
    exact Finset.sum_congr rfl (fun j _ => by simp)
  rw [hsum, hA, hB]
  by_cases hc : c = 1
  · rw [if_pos hc, hc, add_comm]
  · rw [if_neg hc]
    rcases zmod2_eq_zero_or_one c with h0 | h1
    · rw [h0, zero_add, add_zero]
    · exact absurd h1 hc

/-- 低次支撑中出现的单点坐标。 -/
def singletonPart (L : Finset (Finset ι)) : Finset ι :=
  Finset.univ.filter (fun j => ({j} : Finset ι) ∈ L)

/-- 低次支撑中是否出现空集（常数项）。 -/
def emptyPart (L : Finset (Finset ι)) : ZMod 2 :=
  if (∅ : Finset ι) ∈ L then 1 else 0

/-- 低次支撑由 `(singletonPart, emptyPart)` 完全决定。 -/
theorem low_decomp (L : Finset (Finset ι)) (hL : ∀ a ∈ L, a.card ≤ 1) :
    L = affineSupport (singletonPart L) (emptyPart L) := by
  have hcard : ∀ a ∈ L, a.card = 0 ∨ a.card = 1 := by
    intro a ha
    have := hL a ha
    omega
  by_cases he : (∅ : Finset ι) ∈ L
  · have h1 : emptyPart L = 1 := by
      rw [emptyPart, if_pos he]
    rw [h1, affineSupport, if_pos rfl]
    ext a
    simp only [singletonPart, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro ha
      rcases hcard a ha with h0 | h1
      · left
        exact Finset.card_eq_zero.mp h0
      · right
        obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
        exact ⟨j, ha, rfl⟩
    · intro h
      rcases h with h | ⟨j, hj, hja⟩
      · rw [h]
        exact he
      · exact hja ▸ hj
  · have h0 : emptyPart L = 0 := by
      rw [emptyPart, if_neg he]
    rw [h0, affineSupport, if_neg (zero_ne_one : (0 : ZMod 2) ≠ 1), Finset.empty_union]
    ext a
    simp only [singletonPart, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro ha
      rcases hcard a ha with h0 | h1
      · exfalso
        exact he (Finset.card_eq_zero.mp h0 ▸ ha)
      · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
        exact ⟨j, ha, rfl⟩
    · intro h
      obtain ⟨j, hj, hja⟩ := h
      exact hja ▸ hj

/-- 任意低次支撑的 ANF 求值是仿射函数。 -/
theorem evalANF_low_affine (L : Finset (Finset ι)) (hL : ∀ a ∈ L, a.card ≤ 1)
    (x : ι → ZMod 2) :
    evalANF L x = (∑ j ∈ singletonPart L, x j) + emptyPart L := by
  conv_lhs => rw [low_decomp L hL]
  exact evalANF_affineSupport _ _ _

theorem isAffineFn_evalANF_low (L : Finset (Finset ι)) (hL : ∀ a ∈ L, a.card ≤ 1) :
    IsAffineFn (evalANF L) :=
  ⟨singletonPart L, emptyPart L, fun x => evalANF_low_affine L hL x⟩

/-- 每个仿射函数都有低次的 ANF 支撑。 -/
theorem exists_lowSupport_of_affine {g : (ι → ZMod 2) → ZMod 2} (hg : IsAffineFn g) :
    ∃ L : Finset (Finset ι), (∀ a ∈ L, a.card ≤ 1) ∧ evalANF L = g := by
  obtain ⟨S, c, h⟩ := hg
  refine ⟨affineSupport S c, affineSupport_low S c, ?_⟩
  funext x
  rw [evalANF_affineSupport]
  exact (h x).symm

/-- 单向 B→A 桥协议：B 送最多 `k` 个单项式（支撑集 `R`），A 读原坐标（仿射 `(S,c)`）
并异或收到的桥。固定布线、无反馈；未使用的桥不必发送。 -/
def OneWay (k : ℕ) (f : (ι → ZMod 2) → ZMod 2) : Prop :=
  ∃ (R : Finset (Finset ι)) (S : Finset ι) (c : ZMod 2),
    R.card ≤ k ∧ ∀ x, f x = (∑ j ∈ S, x j) + c + ∑ a ∈ R, ∏ j ∈ a, x j

/-- 若高次支撑包含于桥集 `W`，则用 `W` 即可实现该函数。 -/
theorem oneWay_of_highSupport_subset {f : (ι → ZMod 2) → ZMod 2} {W : Finset (Finset ι)}
    (h : highSupport (anfSupport f) ⊆ W) :
    ∃ (R : Finset (Finset ι)) (S : Finset ι) (c : ZMod 2),
      R ⊆ W ∧ ∀ x, f x = (∑ j ∈ S, x j) + c + ∑ a ∈ R, ∏ j ∈ a, x j := by
  let s := anfSupport f
  let H := highSupport s
  let L := s.filter (fun a => ¬ 2 ≤ a.card)
  have hH : H = s.filter (fun a => 2 ≤ a.card) := rfl
  have hunion : H ∪ L = s := by
    rw [hH]
    exact Finset.filter_union_filter_not_eq (p := fun a => 2 ≤ a.card) s
  have hdisj : Disjoint H L := by
    rw [hH]
    exact Finset.disjoint_filter_filter_not s s (fun a => 2 ≤ a.card)
  have hlow : ∀ a ∈ L, a.card ≤ 1 := by
    intro a ha
    rw [Finset.mem_filter] at ha
    omega
  refine ⟨H, singletonPart L, emptyPart L, h, fun x => ?_⟩
  have hfs : evalANF s x = f x := congrFun (evalANF_anfSupport f) x
  rw [← hfs, ← hunion]
  have hsplit : evalANF (H ∪ L) x = evalANF H x + evalANF L x := by
    simp only [evalANF]
    rw [Finset.sum_union hdisj]
  rw [hsplit, evalANF_low_affine L hlow x]
  change evalANF H x + ((∑ j ∈ singletonPart L, x j) + emptyPart L) =
    (∑ j ∈ singletonPart L, x j) + emptyPart L + evalANF H x
  abel

/-- 任何单向协议的桥集都必须包含目标的高次支撑。 -/
theorem highSupport_subset_of_protocol {f : (ι → ZMod 2) → ZMod 2} {W : Finset (Finset ι)}
    {S : Finset ι} {c : ZMod 2} (R : Finset (Finset ι)) (hR : R ⊆ W)
    (hf : ∀ x, f x = (∑ j ∈ S, x j) + c + ∑ a ∈ R, ∏ j ∈ a, x j) :
    highSupport (anfSupport f) ⊆ W := by
  have hg : IsAffineFn (fun x => (∑ j ∈ S, x j) + c) := ⟨S, c, fun _ => rfl⟩
  obtain ⟨L, hLlow, hLeq⟩ := exists_lowSupport_of_affine hg
  have hfD : evalANF (L ∆ R) = f := by
    funext x
    rw [evalANF_symmDiff, congrFun hLeq x]
    exact (hf x).symm
  have hs : anfSupport f = L ∆ R := (anfSupport_unique hfD).symm
  rw [hs]
  intro a ha
  rw [highSupport, Finset.mem_filter] at ha
  obtain ⟨haD, hacard⟩ := ha
  rw [Finset.symmDiff_def, Finset.mem_union] at haD
  rcases haD with hd | hd
  · obtain ⟨haL, _⟩ := Finset.mem_sdiff.mp hd
    have := hLlow a haL
    omega
  · exact hR (Finset.mem_sdiff.mp hd).1

theorem highCost_le_of_OneWay {k : ℕ} {f : (ι → ZMod 2) → ZMod 2} (h : OneWay k f) :
    highCost (anfSupport f) ≤ k := by
  obtain ⟨R, S, c, hRk, hf⟩ := h
  have hsub : highSupport (anfSupport f) ⊆ R :=
    highSupport_subset_of_protocol (f := f) (W := R) (S := S) (c := c) R (fun _ ha => ha) hf
  calc highCost (anfSupport f) = (highSupport (anfSupport f)).card := rfl
    _ ≤ R.card := Finset.card_le_card hsub
    _ ≤ k := hRk

theorem oneWay_of_highCost_le {k : ℕ} {f : (ι → ZMod 2) → ZMod 2}
    (h : highCost (anfSupport f) ≤ k) : OneWay k f := by
  obtain ⟨R, S, c, hRsub, hf⟩ :=
    oneWay_of_highSupport_subset (f := f) (W := highSupport (anfSupport f)) (fun _ ha => ha)
  refine ⟨R, S, c, ?_, hf⟩
  calc R.card ≤ (highSupport (anfSupport f)).card := Finset.card_le_card hRsub
    _ = highCost (anfSupport f) := rfl
    _ ≤ k := h

/-- **Ω3.2（最少桥数）**：最少 B→A 单向桥数 = ANF 支撑中阶数至少二的项数。 -/
theorem o3_min_wires_eq_high_support (k : ℕ) (f : (ι → ZMod 2) → ZMod 2) :
    OneWay k f ↔ highCost (anfSupport f) ≤ k :=
  ⟨highCost_le_of_OneWay, oneWay_of_highCost_le⟩

/-- 跨线接口（供 Ω4 使用）：若显式给了 `f` 的 ANF 支撑证书 `s`，则桥数下界可直接读出。 -/
theorem o3_oneWay_iff_highCost (k : ℕ) (s : Finset (Finset ι)) :
    OneWay k (evalANF s) ↔ highCost s ≤ k := by
  rw [o3_min_wires_eq_high_support,
    show anfSupport (evalANF s) = s from (anfSupport_unique (f := evalANF s) rfl).symm]

/-! ## 5. 共享桥：一套桥服务一族目标 -/

/-- 一套共享桥 `W` 同时服务一族目标：每个目标有自己的仿射部分与异或子集 `R ⊆ W`。 -/
def SharedProtocol {μ : Type*} (W : Finset (Finset ι))
    (f : μ → (ι → ZMod 2) → ZMod 2) : Prop :=
  ∀ t, ∃ (R : Finset (Finset ι)) (S : Finset ι) (c : ZMod 2),
    R ⊆ W ∧ ∀ x, f t x = (∑ j ∈ S, x j) + c + ∑ a ∈ R, ∏ j ∈ a, x j

/-- 任何共享协议都必须包含每个目标的高次支撑。 -/
theorem shared_needed {μ : Type*} (W : Finset (Finset ι))
    (f : μ → (ι → ZMod 2) → ZMod 2) (h : SharedProtocol W f) (t : μ) :
    highSupport (anfSupport (f t)) ⊆ W := by
  obtain ⟨R, S, c, hR, hf⟩ := h t
  exact highSupport_subset_of_protocol (f := f t) (W := W) (S := S) (c := c) R hR hf

/-- 所有目标高次支撑之并作为桥集可行。 -/
theorem shared_union_works {μ : Type*} [Fintype μ] [DecidableEq μ]
    (f : μ → (ι → ZMod 2) → ZMod 2) :
    SharedProtocol (Finset.univ.biUnion (fun t => highSupport (anfSupport (f t)))) f := by
  intro t
  have hmem : highSupport (anfSupport (f t)) ⊆
      Finset.univ.biUnion (fun s => highSupport (anfSupport (f s))) :=
    Finset.subset_biUnion_of_mem (fun s => highSupport (anfSupport (f s)))
      (Finset.mem_univ t)
  obtain ⟨R, S, c, hRsub, hf⟩ :=
    oneWay_of_highSupport_subset (f := f t)
      (W := Finset.univ.biUnion (fun s => highSupport (anfSupport (f s)))) hmem
  exact ⟨R, S, c, hRsub, hf⟩

/-- **Ω3.2（共享桥）**：一套桥服务多个目标时，最少桥数恰为各目标高次支撑的并集大小。 -/
theorem o3_shared_wires {μ : Type*} [Fintype μ] [DecidableEq μ]
    (f : μ → (ι → ZMod 2) → ZMod 2) :
    (∀ W, SharedProtocol W f →
        (Finset.univ.biUnion (fun t => highSupport (anfSupport (f t)))).card ≤ W.card) ∧
      SharedProtocol (Finset.univ.biUnion (fun t => highSupport (anfSupport (f t)))) f := by
  constructor
  · intro W hW
    exact Finset.card_le_card (Finset.biUnion_subset.2 (fun t _ => shared_needed W f hW t))
  · exact shared_union_works f

/-! ## 6. 容量计数：`≤ k` 条桥可生成的函数个数 -/

set_option maxRecDepth 20000

/-- 「`≤ k` 条桥可生成」与「ANF 高次项数 `≤ k`」之间的典范双射。 -/
noncomputable def oneWaySuppEquiv (n k : ℕ) :
    {f : (Fin n → ZMod 2) → ZMod 2 // OneWay k f} ≃
      {s : Finset (Finset (Fin n)) // highCost s ≤ k} where
  toFun f := ⟨anfSupport f.1, (o3_min_wires_eq_high_support k f.1).mp f.2⟩
  invFun s :=
    ⟨evalANF s.1,
      (o3_min_wires_eq_high_support k (evalANF s.1)).mpr (by
        rw [show anfSupport (evalANF s.1) = s.1 from
          (anfSupport_unique (f := evalANF s.1) (s := s.1) rfl).symm]
        exact s.2)⟩
  left_inv f := by
    apply Subtype.ext
    exact evalANF_anfSupport f.1
  right_inv s := by
    apply Subtype.ext
    exact (anfSupport_unique (f := evalANF s.1) (s := s.1) rfl).symm

/-- 单向协议容量计数到 ANF 支撑计数的归约。 -/
theorem o3_capacity_transport (n k : ℕ) :
    Nat.card {f : (Fin n → ZMod 2) → ZMod 2 // OneWay k f} =
      Nat.card {s : Finset (Finset (Fin n)) // highCost s ≤ k} :=
  Nat.card_congr (oneWaySuppEquiv n k)

/-- 支撑计数化为可计算的有限过滤。 -/
theorem card_supports_eq (n k : ℕ) :
    Nat.card {s : Finset (Finset (Fin n)) // highCost s ≤ k} =
      (Finset.univ.filter (fun s : Finset (Finset (Fin n)) => highCost s ≤ k)).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-! ### 具体小规模：`Fin 2`（`d = 2^2 - 2 - 1 = 1`，公式 `2^3 · ∑_{i≤min k 1} C(1,i)`） -/

theorem o3_capacity_fin2_zero :
    Nat.card {f : (Fin 2 → ZMod 2) → ZMod 2 // OneWay 0 f} = 8 := by
  rw [o3_capacity_transport, card_supports_eq]
  decide

theorem o3_capacity_fin2_one :
    Nat.card {f : (Fin 2 → ZMod 2) → ZMod 2 // OneWay 1 f} = 16 := by
  rw [o3_capacity_transport, card_supports_eq]
  decide

/-! ### 具体小规模：`Fin 3`（`d = 2^3 - 3 - 1 = 4`，公式 `2^4 · ∑_{i≤min k 4} C(4,i)`） -/

theorem o3_capacity_fin3_zero :
    Nat.card {f : (Fin 3 → ZMod 2) → ZMod 2 // OneWay 0 f} = 16 := by
  rw [o3_capacity_transport, card_supports_eq]
  decide

theorem o3_capacity_fin3_one :
    Nat.card {f : (Fin 3 → ZMod 2) → ZMod 2 // OneWay 1 f} = 80 := by
  rw [o3_capacity_transport, card_supports_eq]
  decide

theorem o3_capacity_fin3_two :
    Nat.card {f : (Fin 3 → ZMod 2) → ZMod 2 // OneWay 2 f} = 176 := by
  rw [o3_capacity_transport, card_supports_eq]
  decide

theorem o3_capacity_fin3_three :
    Nat.card {f : (Fin 3 → ZMod 2) → ZMod 2 // OneWay 3 f} = 240 := by
  rw [o3_capacity_transport, card_supports_eq]
  decide

theorem o3_capacity_fin3_four :
    Nat.card {f : (Fin 3 → ZMod 2) → ZMod 2 // OneWay 4 f} = 256 := by
  rw [o3_capacity_transport, card_supports_eq]
  decide

/-! ### 一般容量公式：`2^{n+1} · ∑_{i ≤ min k d} C(d, i)`，`d = 2^n - n - 1` -/

/-- 低次支撑：每个单项式阶数至多一。 -/
abbrev IsLow (L : Finset (Finset ι)) : Prop := ∀ a ∈ L, a.card ≤ 1

/-- 高次支撑：每个单项式阶数至少二。 -/
abbrev IsHigh (R : Finset (Finset ι)) : Prop := ∀ a ∈ R, 2 ≤ a.card

theorem isLow_filter (s : Finset (Finset ι)) :
    IsLow (s.filter (fun a => ¬ 2 ≤ a.card)) := by
  intro a ha
  rw [Finset.mem_filter] at ha
  omega

theorem isHigh_filter (s : Finset (Finset ι)) :
    IsHigh (s.filter (fun a => 2 ≤ a.card)) := by
  intro a ha
  rw [Finset.mem_filter] at ha
  exact ha.2

theorem filter_high_union {L R : Finset (Finset ι)} (hL : IsLow L) (hR : IsHigh R) :
    (L ∪ R).filter (fun a => 2 ≤ a.card) = R := by
  ext a
  rw [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨ha | ha, hhi⟩
    · exact absurd (hL a ha) (by omega)
    · exact ha
  · intro ha
    exact ⟨Or.inr ha, hR a ha⟩

theorem filter_low_union {L R : Finset (Finset ι)} (hL : IsLow L) (hR : IsHigh R) :
    (L ∪ R).filter (fun a => ¬ 2 ≤ a.card) = L := by
  ext a
  rw [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨ha | ha, hlo⟩
    · exact ha
    · exact absurd (hR a ha) hlo
  · intro ha
    exact ⟨Or.inl ha, by have := hL a ha; omega⟩

theorem highCost_union_low_high {L R : Finset (Finset ι)} (hL : IsLow L) (hR : IsHigh R) :
    highCost (L ∪ R) = R.card := by
  rw [highCost_eq_card_highSupport, highSupport, filter_high_union hL hR]

/-- 低次支撑集合。 -/
def lowFinsets (n : ℕ) : Finset (Finset (Finset (Fin n))) :=
  Finset.univ.filter (fun L => IsLow L)

/-- 高次且大小至多 `k` 的支撑集合。 -/
def highSmallFinsets (n k : ℕ) : Finset (Finset (Finset (Fin n))) :=
  Finset.univ.filter (fun R => IsHigh R ∧ R.card ≤ k)

theorem mem_lowFinsets {n : ℕ} {L : Finset (Finset (Fin n))} :
    L ∈ lowFinsets n ↔ IsLow L := by
  simp [lowFinsets]

theorem mem_highSmallFinsets {n k : ℕ} {R : Finset (Finset (Fin n))} :
    R ∈ highSmallFinsets n k ↔ IsHigh R ∧ R.card ≤ k := by
  simp [highSmallFinsets]

theorem singletonPart_affineSupport (S : Finset ι) (c : ZMod 2) :
    singletonPart (affineSupport S c) = S := by
  ext j
  rw [singletonPart, Finset.mem_filter]
  constructor
  · rintro ⟨-, hj⟩
    rw [affineSupport, Finset.mem_union] at hj
    rcases hj with h | h
    · by_cases hc : c = 1
      · rw [if_pos hc, Finset.mem_singleton] at h
        have hc0 : ({j} : Finset ι).card = 0 := by rw [h]; simp
        rw [Finset.card_singleton] at hc0
        omega
      · rw [if_neg hc] at h
        exact absurd h (Finset.notMem_empty _)
    · obtain ⟨j', hjS, hjj⟩ := Finset.mem_image.mp h
      have hjj' : j' = j := Finset.singleton_injective hjj
      rw [← hjj']
      exact hjS
  · intro hj
    exact ⟨Finset.mem_univ _, by
      rw [affineSupport, Finset.mem_union]
      exact Or.inr (Finset.mem_image.mpr ⟨j, hj, rfl⟩)⟩

theorem emptyPart_affineSupport (S : Finset ι) (c : ZMod 2) :
    emptyPart (affineSupport S c) = c := by
  have hmem : (∅ : Finset ι) ∈ affineSupport S c ↔ c = 1 := by
    rw [affineSupport, Finset.mem_union]
    constructor
    · rintro (h | h)
      · by_cases hc : c = 1
        · exact hc
        · rw [if_neg hc] at h
          exact absurd h (Finset.notMem_empty _)
      · obtain ⟨j, _, hjj⟩ := Finset.mem_image.mp h
        have hne : ({j} : Finset ι).Nonempty := ⟨j, Finset.mem_singleton_self j⟩
        rw [hjj] at hne
        exact absurd hne Finset.not_nonempty_empty
    · intro hc
      exact Or.inl (by rw [if_pos hc]; exact Finset.mem_singleton_self _)
  rw [emptyPart]
  by_cases hc : c = 1
  · rw [if_pos (hmem.mpr hc), hc]
  · rcases zmod2_eq_zero_or_one c with h0 | h1
    · rw [if_neg (fun h => hc (hmem.mp h)), h0]
    · exact absurd h1 hc

/-- 低次支撑与「仿射数据」`(S, c)` 的双射。 -/
noncomputable def lowEquiv (n : ℕ) :
    {L : Finset (Finset (Fin n)) // IsLow L} ≃ (Finset (Fin n) × ZMod 2) where
  toFun L := (singletonPart L.1, emptyPart L.1)
  invFun p := ⟨affineSupport p.1 p.2, affineSupport_low p.1 p.2⟩
  left_inv L := by
    apply Subtype.ext
    exact (low_decomp L.1 L.2).symm
  right_inv p := by
    apply Prod.ext
    · exact singletonPart_affineSupport p.1 p.2
    · exact emptyPart_affineSupport p.1 p.2

theorem card_lowFinsets (n : ℕ) : (lowFinsets n).card = 2 ^ (n + 1) := by
  have h1 : (lowFinsets n).card =
      Fintype.card {L : Finset (Finset (Fin n)) // IsLow L} := by
    rw [lowFinsets, Fintype.card_subtype]
  rw [h1, Fintype.card_congr (lowEquiv n), Fintype.card_prod, Fintype.card_finset,
    Fintype.card_fin, ZMod.card, pow_succ]

/-- `H` 的幂集中大小至多 `k` 的子集个数 = `∑_{i ≤ k} C(#H, i)`。 -/
theorem card_powerset_filter_card_le {α : Type*} [DecidableEq α] (H : Finset α) (k : ℕ) :
    (H.powerset.filter (fun R => R.card ≤ k)).card =
      ∑ i ∈ Finset.range (k + 1), H.card.choose i := by
  have hpair : ((Finset.range (k + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun i => H.powersetCard i) := by
    intro i _ j _ hij
    change Disjoint (H.powersetCard i) (H.powersetCard j)
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    rw [Finset.mem_powersetCard] at ha hb
    apply hij
    rw [← ha.2, ← hb.2, hab]
  have hunion : H.powerset.filter (fun R => R.card ≤ k) =
      (Finset.range (k + 1)).biUnion (fun i => H.powersetCard i) := by
    ext R
    rw [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powerset]
    constructor
    · intro hR
      refine ⟨R.card, by rw [Finset.mem_range]; omega, ?_⟩
      rw [Finset.mem_powersetCard]
      exact ⟨hR.1, rfl⟩
    · rintro ⟨i, hi, hR⟩
      rw [Finset.mem_powersetCard] at hR
      rw [Finset.mem_range] at hi
      exact ⟨hR.1, by omega⟩
  rw [hunion, Finset.card_biUnion hpair]
  exact Finset.sum_congr rfl (fun i _ => Finset.card_powersetCard i H)

/-- 支撑按「低次部分 × 高次部分」分解后的计数。 -/
theorem card_supports_highCost_le (n k : ℕ) :
    (Finset.univ.filter (fun s : Finset (Finset (Fin n)) => highCost s ≤ k)).card =
      (lowFinsets n).card * (highSmallFinsets n k).card := by
  rw [← Finset.card_product]
  apply Finset.card_bij
    (fun s _ => (s.filter (fun a => ¬ 2 ≤ a.card), s.filter (fun a => 2 ≤ a.card)))
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rw [Finset.mem_product]
    constructor
    · rw [mem_lowFinsets]
      exact isLow_filter s
    · rw [mem_highSmallFinsets]
      exact ⟨isHigh_filter s, by show highCost s ≤ k; exact hs⟩
  · intro s1 _ s2 _ heq
    have hp1 : s1.filter (fun a => ¬ 2 ≤ a.card) = s2.filter (fun a => ¬ 2 ≤ a.card) :=
      congrArg (fun p : Finset (Finset (Fin n)) × Finset (Finset (Fin n)) => p.1) heq
    have hp2 : s1.filter (fun a => 2 ≤ a.card) = s2.filter (fun a => 2 ≤ a.card) :=
      congrArg (fun p : Finset (Finset (Fin n)) × Finset (Finset (Fin n)) => p.2) heq
    have e1 : s1.filter (fun a => ¬ 2 ≤ a.card) ∪ s1.filter (fun a => 2 ≤ a.card) = s1 := by
      rw [Finset.union_comm]
      exact Finset.filter_union_filter_not_eq (p := fun a => 2 ≤ a.card) s1
    have e2 : s2.filter (fun a => ¬ 2 ≤ a.card) ∪ s2.filter (fun a => 2 ≤ a.card) = s2 := by
      rw [Finset.union_comm]
      exact Finset.filter_union_filter_not_eq (p := fun a => 2 ≤ a.card) s2
    calc s1 = s1.filter (fun a => ¬ 2 ≤ a.card) ∪ s1.filter (fun a => 2 ≤ a.card) := e1.symm
      _ = s2.filter (fun a => ¬ 2 ≤ a.card) ∪ s2.filter (fun a => 2 ≤ a.card) := by rw [hp1, hp2]
      _ = s2 := e2
  · rintro ⟨L, R⟩ hp
    rw [Finset.mem_product] at hp
    obtain ⟨hL0, hR0⟩ := hp
    have hL : L ∈ lowFinsets n := hL0
    have hR : R ∈ highSmallFinsets n k := hR0
    have hLl : IsLow L := mem_lowFinsets.mp hL
    have hRh : IsHigh R := (mem_highSmallFinsets.mp hR).1
    have hRk : R.card ≤ k := (mem_highSmallFinsets.mp hR).2
    refine ⟨L ∪ R, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [highCost_union_low_high hLl hRh]
      exact hRk
    · show ((L ∪ R).filter (fun a => ¬ 2 ≤ a.card), (L ∪ R).filter (fun a => 2 ≤ a.card)) = (L, R)
      rw [filter_low_union hLl hRh, filter_high_union hLl hRh]

/-- `Finset (Fin n)` 中的低次单项式恰为 `∅` 与单点集，共 `n+1` 个。 -/
theorem card_lowMonos (n : ℕ) :
    (Finset.univ.filter (fun a : Finset (Fin n) => a.card ≤ 1)).card = n + 1 := by
  have hset : (Finset.univ.filter (fun a : Finset (Fin n) => a.card ≤ 1)) =
      insert (∅ : Finset (Fin n))
        ((Finset.univ : Finset (Fin n)).image (fun j => ({j} : Finset (Fin n)))) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image]
    constructor
    · intro ha
      have hc : a.card = 0 ∨ a.card = 1 := by omega
      rcases hc with h | h
      · left
        exact Finset.card_eq_zero.mp h
      · right
        obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h
        exact ⟨j, rfl⟩
    · rintro (h | ⟨j, rfl⟩)
      · rw [h]
        simp
      · simp
  rw [hset, Finset.card_insert_of_notMem]
  · rw [Finset.card_image_of_injective]
    · simp
    · exact Finset.singleton_injective
  · intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    have hne : ({j} : Finset (Fin n)).Nonempty := ⟨j, Finset.mem_singleton_self j⟩
    rw [hj] at hne
    exact absurd hne Finset.not_nonempty_empty

/-- 高次单项式个数 `d = 2^n - n - 1`。 -/
theorem card_highMonos (n : ℕ) :
    (Finset.univ.filter (fun a : Finset (Fin n) => 2 ≤ a.card)).card = 2 ^ n - n - 1 := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Finset (Fin n)))) (p := fun a => 2 ≤ a.card)
  have hlow : (Finset.univ.filter (fun a : Finset (Fin n) => ¬ 2 ≤ a.card)).card = n + 1 := by
    rw [← card_lowMonos]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, hlow] at hpart
  omega

/-- 超大次数的项数至多 `k` 的高次支撑个数 = `∑_{i ≤ k} C(d, i)`（`d = 2^n - n - 1`）。 -/
theorem card_highSmallFinsets (n k : ℕ) :
    (highSmallFinsets n k).card =
      ∑ i ∈ Finset.range (k + 1), (2 ^ n - n - 1).choose i := by
  have hset : highSmallFinsets n k =
      (Finset.univ.filter (fun a : Finset (Fin n) => 2 ≤ a.card)).powerset.filter
        (fun R => R.card ≤ k) := by
    ext R
    simp only [highSmallFinsets, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powerset]
    constructor
    · rintro ⟨hR, hk⟩
      refine ⟨?_, hk⟩
      intro a ha
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hR a ha⟩
    · rintro ⟨hsub, hk⟩
      refine ⟨?_, hk⟩
      intro a ha
      have hf := hsub ha
      rw [Finset.mem_filter] at hf
      exact hf.2
  rw [hset, card_powerset_filter_card_le, card_highMonos]

/-- `∑_{i ≤ k} C(d,i) = ∑_{i ≤ min k d} C(d,i)`：超过 `d` 的二项式系数为零。 -/
theorem sum_choose_range_min (d k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), d.choose i) =
      ∑ i ∈ Finset.range (min k d + 1), d.choose i := by
  symm
  apply Finset.sum_subset
  · exact Finset.range_mono (by omega)
  · intro i hi hni
    rw [Finset.mem_range] at hi hni
    have hlt : d < i := by
      by_cases h : k ≤ d
      · rw [min_eq_left h] at hni
        omega
      · rw [min_eq_right (by omega)] at hni
        omega
    exact Nat.choose_eq_zero_of_lt hlt

/-- **Ω3.2（容量精确公式）**：`≤ k` 条 B→A 单向桥恰好生成
`2^{n+1} · ∑_{i=0}^{min k d} C(d,i)` 个布尔函数，`d = 2^n - n - 1`。 -/
theorem o3_capacity_exact (n k : ℕ) :
    Nat.card {f : (Fin n → ZMod 2) → ZMod 2 // OneWay k f} =
      2 ^ (n + 1) * ∑ i ∈ Finset.range (min k (2 ^ n - n - 1) + 1),
        (2 ^ n - n - 1).choose i := by
  rw [o3_capacity_transport, card_supports_eq, card_supports_highCost_le, card_lowFinsets,
    card_highSmallFinsets, sum_choose_range_min]

end MathlibEnv.V4.Omega
