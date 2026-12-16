/-
# MathlibEnv.V4.Omega.FlatteningCost

Track Ω，Ω4 部分（二）：任务族 `F_m = R_m ∧ T_m` 在**扁平** DNF / CNF / ANF
三种语言下的精确代价。

输入布局：共 `4m` 个位置，按和类型编码为
`fcIdx m = (Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Fin m)`：
`fcXi i = Sum.inl (Sum.inl i)` 是 `x_i`，`fcYi i = Sum.inl (Sum.inr i)` 是 `y_i`，
`fcUi i = Sum.inr (Sum.inl i)` 是 `u_i`，`fcVi i = Sum.inr (Sum.inr i)` 是 `v_i`。
和类型编码使四组位置在构造子上自动互不相交，避免坐标算术。

* `R_m = ⋀_i (x_i ∨ y_i)`（`fcR`），`T_m = ⋁_i (u_i ∧ v_i)`（`fcT`），`F_m = R_m ∧ T_m`（`fcF`）；
* `F_2` 多项式：`fcRz = ∏_i (x_i + y_i + x_i y_i)`，`fcTz = 1 + ∏_i (1 + u_i v_i)`，`fcZ = fcRz * fcTz`；
  在布尔点 `fcBit x` 上与 `F_m` 真值一致（`o4_flat_boolean`）。
* ANF 支撑的显式构造 `fcANF m`：每个 `(x_i,y_i)` 对非空选择（3 种）乘上非空
  `u` 指标集 `S`（`2^m − 1` 种），故 `#(fcANF m) = 3^m (2^m − 1)`；
  由展开恒等式 `evalANF (fcANF m) = fcZ`（`o4_anf_expansion`）与 Composition 中
  已证的 ANF 唯一性，得到 `o4_anf_support_exact` / `o4_anf_exact`。

ANF 框架（`evalANF`、`anfSupport`、唯一性 `o3_anf_unique`）复用
`MathlibEnv.V4.Omega.Composition`。

本文件只依赖 Mathlib 与 V4 既有模块；不使用 `sorry`/`axiom`/`native_decide`/`unsafe`。
-/
import MathlibEnv.V4.Omega.Composition

open Finset
open scoped BigOperators

namespace MathlibEnv.V4.Omega

/-! ## 0. 输入布局与函数族 -/

/-- `4m` 个输入位置：`(x,y)` 块与 `(u,v)` 块的和类型。 -/
abbrev fcIdx (m : ℕ) : Type := (Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Fin m)

/-- `ZMod 2` 上的赋值向量。 -/
abbrev fcVec (m : ℕ) : Type := fcIdx m → ZMod 2

/-- 布尔赋值。 -/
abbrev fcPt (m : ℕ) : Type := fcIdx m → Bool

/-- `x_i` 的位置。 -/
def fcXi {m : ℕ} (i : Fin m) : fcIdx m := Sum.inl (Sum.inl i)

/-- `y_i` 的位置。 -/
def fcYi {m : ℕ} (i : Fin m) : fcIdx m := Sum.inl (Sum.inr i)

/-- `u_i` 的位置。 -/
def fcUi {m : ℕ} (i : Fin m) : fcIdx m := Sum.inr (Sum.inl i)

/-- `v_i` 的位置。 -/
def fcVi {m : ℕ} (i : Fin m) : fcIdx m := Sum.inr (Sum.inr i)

/-- 读取 `x_i`。 -/
def fcX {m : ℕ} {α : Type*} (x : fcIdx m → α) (i : Fin m) : α := x (fcXi i)

/-- 读取 `y_i`。 -/
def fcY {m : ℕ} {α : Type*} (x : fcIdx m → α) (i : Fin m) : α := x (fcYi i)

/-- 读取 `u_i`。 -/
def fcU {m : ℕ} {α : Type*} (x : fcIdx m → α) (i : Fin m) : α := x (fcUi i)

/-- 读取 `v_i`。 -/
def fcV {m : ℕ} {α : Type*} (x : fcIdx m → α) (i : Fin m) : α := x (fcVi i)

/-- `R_m = ⋀_i (x_i ∨ y_i)`。 -/
def fcR {m : ℕ} (x : fcPt m) : Prop := ∀ i, fcX x i = true ∨ fcY x i = true

/-- `T_m = ⋁_i (u_i ∧ v_i)`。 -/
def fcT {m : ℕ} (x : fcPt m) : Prop := ∃ i, fcU x i = true ∧ fcV x i = true

/-- `F_m = R_m ∧ T_m`。 -/
def fcF {m : ℕ} (x : fcPt m) : Prop := fcR x ∧ fcT x

/-- 布尔赋值转 `ZMod 2` 的 0/1 向量。 -/
def fcBit {m : ℕ} (x : fcPt m) : fcVec m := fun j => if x j then 1 else 0

/-! ## 1. `F_2` 上的多项式表达 -/

/-- `R_m` 的 `F_2` 多项式：`∏_i (x_i + y_i + x_i y_i)`。 -/
def fcRz {m : ℕ} (x : fcVec m) : ZMod 2 := ∏ i, (fcX x i + fcY x i + fcX x i * fcY x i)

/-- `T_m` 的 `F_2` 多项式：`1 + ∏_i (1 + u_i v_i)`。 -/
def fcTz {m : ℕ} (x : fcVec m) : ZMod 2 := 1 + ∏ i, (1 + fcU x i * fcV x i)

/-- `F_m` 的 `F_2` 多项式：`R_m · T_m`。 -/
def fcZ {m : ℕ} (x : fcVec m) : ZMod 2 := fcRz x * fcTz x

/-! ## 2. `ZMod 2` 小工具与布尔点上的取值 -/

/-- `ZMod 2` 乘法单位判定。 -/
theorem zmod2_mul_eq_one_iff (a b : ZMod 2) : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

/-- 布尔真值判定与 `ZMod 2` 的 `1` 一致。 -/
theorem fcBit_eq_one_iff (b : Bool) : ((if b then (1 : ZMod 2) else 0) = 1) ↔ b = true := by
  cases b <;> simp

/-- 两个布尔值相等当且仅当它们的"等于真"命题等价。 -/
theorem fcBool_eq_of_iff {a b : Bool} (h : (a = true) ↔ (b = true)) : a = b := by
  cases a <;> cases b <;> simp_all

/-- 布尔算术：`x∨y = x + y + xy` 的 `0/1` 版本。 -/
theorem fc_bool_or (a b : Bool) :
    ((if a then (1 : ZMod 2) else 0) + (if b then 1 else 0)
        + (if a then 1 else 0) * (if b then 1 else 0))
      = (if (a || b) then (1 : ZMod 2) else 0) := by
  cases a <;> cases b <;> decide

/-- 布尔算术：`T` 因子的 `0/1` 版本。 -/
theorem fc_bool_and (a b : Bool) :
    1 + (if a then (1 : ZMod 2) else 0) * (if b then 1 else 0)
      = (if (a = true ∧ b = true) then (0 : ZMod 2) else 1) := by
  cases a <;> cases b <;> decide

/-- `R_m` 在布尔点上的值。 -/
theorem fcRz_bit {m : ℕ} (x : fcPt m) : fcRz (fcBit x) = 1 ↔ fcR x := by
  classical
  rw [fcRz]
  have h : ∀ i : Fin m,
      (fcX (fcBit x) i + fcY (fcBit x) i + fcX (fcBit x) i * fcY (fcBit x) i)
        = (if fcX x i || fcY x i then (1 : ZMod 2) else 0) := by
    intro i
    by_cases h0 : x (fcXi i) = true <;> by_cases h1 : x (fcYi i) = true <;>
      simp [fcX, fcY, fcBit, h0, h1]
  simp only [h]
  rw [prod_eq_ite_one]
  by_cases hR : fcR x
  · have hcond : ∀ i ∈ (univ : Finset (Fin m)),
        (if fcX x i || fcY x i then (1 : ZMod 2) else 0) = 1 := by
      intro i _
      obtain hh | hh := hR i
      · rw [if_pos (by simp [hh])]
      · rw [if_pos (by simp [hh])]
    rw [if_pos hcond]
    exact ⟨fun _ => hR, fun _ => rfl⟩
  · have hnot : ¬ ∀ i ∈ (univ : Finset (Fin m)),
        (if fcX x i || fcY x i then (1 : ZMod 2) else 0) = 1 := by
      intro hall
      apply hR
      intro i
      have hi := hall i (mem_univ i)
      cases hX : fcX x i <;> cases hY : fcY x i
      · rw [hX, hY] at hi
        simp at hi
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
    rw [if_neg hnot]
    exact ⟨fun h => absurd h zero_ne_one, fun h => absurd h hR⟩

/-- `T_m` 在布尔点上的值。 -/
theorem fcTz_bit {m : ℕ} (x : fcPt m) : fcTz (fcBit x) = 1 ↔ fcT x := by
  classical
  rw [fcTz]
  have h : ∀ i : Fin m,
      (1 + fcU (fcBit x) i * fcV (fcBit x) i)
        = (if fcU x i = true ∧ fcV x i = true then (0 : ZMod 2) else 1) := by
    intro i
    by_cases h2 : x (fcUi i) = true <;> by_cases h3 : x (fcVi i) = true <;>
      simp [fcU, fcV, fcBit, h2, h3]
  simp only [h]
  rw [prod_eq_ite_one]
  by_cases hT : fcT x
  · have hnot : ¬ ∀ i ∈ (univ : Finset (Fin m)),
        (if fcU x i = true ∧ fcV x i = true then (0 : ZMod 2) else 1) = 1 := by
      intro hall
      have hi := hall (Classical.choose hT) (mem_univ _)
      rw [if_pos ⟨(Classical.choose_spec hT).1, (Classical.choose_spec hT).2⟩] at hi
      exact zero_ne_one hi
    rw [if_neg hnot]
    exact ⟨fun _ => hT, fun _ => by decide⟩
  · have hone : ∀ i ∈ (univ : Finset (Fin m)),
        (if fcU x i = true ∧ fcV x i = true then (0 : ZMod 2) else 1) = 1 := by
      intro i _
      rw [if_neg]
      intro hcon
      exact hT ⟨i, hcon.1, hcon.2⟩
    rw [if_pos hone]
    exact ⟨fun h => absurd h (by decide : ¬ ((1 : ZMod 2) + 1 = 1)), fun h => absurd h hT⟩

/-- **布尔语义一致**：`fcZ` 在布尔点 `fcBit x` 上取 `1` 当且仅当 `F_m` 为真。 -/
theorem o4_flat_boolean (m : ℕ) (x : fcPt m) : fcZ (fcBit x) = 1 ↔ fcF x := by
  rw [fcZ, zmod2_mul_eq_one_iff, fcRz_bit, fcTz_bit, fcF]

/-! ## 3. ANF 单项式的显式参数化 -/

/-- 每个 `(x,y)` 对的三种非空选择：只取 `y`、只取 `x`、两者都取。 -/
def fcPairSet : Finset (Bool × Bool) := {(false, true), (true, false), (true, true)}

/-- `x` 部分的单项式：每个 `i` 按 `f i`（非空选择）取。 -/
def fcXMonF {m : ℕ} (f : Fin m → Bool × Bool) : Finset (fcIdx m) :=
  ((univ : Finset (Fin m)).biUnion fun i =>
      (if (f i).1 then ({fcXi i} : Finset (fcIdx m)) else ∅))
    ∪ ((univ : Finset (Fin m)).biUnion fun i =>
      (if (f i).2 then ({fcYi i} : Finset (fcIdx m)) else ∅))

/-- `u` 部分的单项式：`S` 中每对 `(u_i, v_i)` 都取。 -/
def fcUMon {m : ℕ} (S : Finset (Fin m)) : Finset (fcIdx m) :=
  S.biUnion fun i => ({fcUi i, fcVi i} : Finset (fcIdx m))

/-- 参数 `(f, S)` 对应的完整单项式。 -/
def fcMonF {m : ℕ} (f : Fin m → Bool × Bool) (S : Finset (Fin m)) : Finset (fcIdx m) :=
  fcXMonF f ∪ fcUMon S

/-- 参数集：`f ∈ ∏_i fcPairSet` 与非空 `S`。 -/
def fcParam (m : ℕ) : Finset ((Fin m → Bool × Bool) × Finset (Fin m)) :=
  Fintype.piFinset (fun _ : Fin m => fcPairSet) ×ˢ
    ((univ : Finset (Finset (Fin m))).filter (fun S => S.Nonempty))

/-- `F_m` 的 ANF 支撑显式构造（参数化的全部单项式）。 -/
def fcANF (m : ℕ) : Finset (Finset (fcIdx m)) :=
  (fcParam m).image (fun p => fcMonF p.1 p.2)

/-! ### 3.1 坐标隶属与单射性 -/

theorem fcXi_mem_xblock {m : ℕ} (f : Fin m → Bool × Bool) (i : Fin m) :
    fcXi i ∈ ((univ : Finset (Fin m)).biUnion fun i' =>
      (if (f i').1 then ({fcXi i'} : Finset (fcIdx m)) else ∅)) ↔ (f i).1 = true := by
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨i', -, hi'⟩
    by_cases hc : (f i').1
    · rw [if_pos hc, Finset.mem_singleton] at hi'
      have hii : i = i' := by simpa [fcXi] using hi'
      rw [← hii] at hc
      exact hc
    · rw [if_neg hc] at hi'
      exact absurd hi' (Finset.notMem_empty _)
  · intro h
    exact ⟨i, mem_univ i, by rw [if_pos h, Finset.mem_singleton]⟩

theorem fcYi_mem_yblock {m : ℕ} (f : Fin m → Bool × Bool) (i : Fin m) :
    fcYi i ∈ ((univ : Finset (Fin m)).biUnion fun i' =>
      (if (f i').2 then ({fcYi i'} : Finset (fcIdx m)) else ∅)) ↔ (f i).2 = true := by
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨i', -, hi'⟩
    by_cases hc : (f i').2
    · rw [if_pos hc, Finset.mem_singleton] at hi'
      have hii : i = i' := by simpa [fcYi] using hi'
      rw [← hii] at hc
      exact hc
    · rw [if_neg hc] at hi'
      exact absurd hi' (Finset.notMem_empty _)
  · intro h
    exact ⟨i, mem_univ i, by rw [if_pos h, Finset.mem_singleton]⟩

theorem fcXi_notMem_yblock {m : ℕ} (f : Fin m → Bool × Bool) (i : Fin m) :
    fcXi i ∉ ((univ : Finset (Fin m)).biUnion fun i' =>
      (if (f i').2 then ({fcYi i'} : Finset (fcIdx m)) else ∅)) := by
  rw [Finset.mem_biUnion]
  rintro ⟨i', -, hi'⟩
  by_cases hc : (f i').2
  · rw [if_pos hc, Finset.mem_singleton] at hi'
    simp [fcXi, fcYi] at hi'
  · rw [if_neg hc] at hi'
    exact absurd hi' (Finset.notMem_empty _)

theorem fcYi_notMem_xblock {m : ℕ} (f : Fin m → Bool × Bool) (i : Fin m) :
    fcYi i ∉ ((univ : Finset (Fin m)).biUnion fun i' =>
      (if (f i').1 then ({fcXi i'} : Finset (fcIdx m)) else ∅)) := by
  rw [Finset.mem_biUnion]
  rintro ⟨i', -, hi'⟩
  by_cases hc : (f i').1
  · rw [if_pos hc, Finset.mem_singleton] at hi'
    simp [fcXi, fcYi] at hi'
  · rw [if_neg hc] at hi'
    exact absurd hi' (Finset.notMem_empty _)

theorem fcXi_mem_xMon {m : ℕ} (f : Fin m → Bool × Bool) (i : Fin m) :
    fcXi i ∈ fcXMonF f ↔ (f i).1 = true := by
  rw [fcXMonF, Finset.mem_union, fcXi_mem_xblock]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (fcXi_notMem_yblock f i)
  · intro h
    exact Or.inl h

theorem fcYi_mem_xMon {m : ℕ} (f : Fin m → Bool × Bool) (i : Fin m) :
    fcYi i ∈ fcXMonF f ↔ (f i).2 = true := by
  rw [fcXMonF, Finset.mem_union, fcYi_mem_yblock]
  constructor
  · rintro (h | h)
    · exact absurd h (fcYi_notMem_xblock f i)
    · exact h
  · intro h
    exact Or.inr h

theorem fcUi_mem_uMon {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :
    fcUi i ∈ fcUMon S ↔ i ∈ S := by
  rw [fcUMon, Finset.mem_biUnion]
  constructor
  · rintro ⟨i', hi', h⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · have hii : i = i' := by simpa [fcUi] using h
      rw [hii]
      exact hi'
    · simp [fcUi, fcVi] at h
  · intro h
    exact ⟨i, h, by simp⟩

theorem fcVi_mem_uMon {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :
    fcVi i ∈ fcUMon S ↔ i ∈ S := by
  rw [fcUMon, Finset.mem_biUnion]
  constructor
  · rintro ⟨i', hi', h⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · simp [fcUi, fcVi] at h
    · have hii : i = i' := by simpa [fcVi] using h
      rw [hii]
      exact hi'
  · intro h
    exact ⟨i, h, by simp⟩

theorem fcXi_notMem_uMon {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :
    fcXi i ∉ fcUMon S := by
  rw [fcUMon, Finset.mem_biUnion]
  rintro ⟨i', -, hi'⟩
  rw [Finset.mem_insert, Finset.mem_singleton] at hi'
  rcases hi' with h | h <;> simp [fcXi, fcUi, fcVi] at h

theorem fcYi_notMem_uMon {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :
    fcYi i ∉ fcUMon S := by
  rw [fcUMon, Finset.mem_biUnion]
  rintro ⟨i', -, hi'⟩
  rw [Finset.mem_insert, Finset.mem_singleton] at hi'
  rcases hi' with h | h <;> simp [fcYi, fcUi, fcVi] at h

theorem fcUi_notMem_xMon {m : ℕ} (f : Fin m → Bool × Bool) (i : Fin m) :
    fcUi i ∉ fcXMonF f := by
  rw [fcXMonF, Finset.mem_union]
  rintro (h | h)
  · rw [Finset.mem_biUnion] at h
    obtain ⟨i', -, hi'⟩ := h
    by_cases hc : (f i').1
    · rw [if_pos hc, Finset.mem_singleton] at hi'
      simp [fcXi, fcUi] at hi'
    · rw [if_neg hc] at hi'
      exact absurd hi' (Finset.notMem_empty _)
  · rw [Finset.mem_biUnion] at h
    obtain ⟨i', -, hi'⟩ := h
    by_cases hc : (f i').2
    · rw [if_pos hc, Finset.mem_singleton] at hi'
      simp [fcYi, fcUi] at hi'
    · rw [if_neg hc] at hi'
      exact absurd hi' (Finset.notMem_empty _)

theorem fcVi_notMem_xMon {m : ℕ} (f : Fin m → Bool × Bool) (i : Fin m) :
    fcVi i ∉ fcXMonF f := by
  rw [fcXMonF, Finset.mem_union]
  rintro (h | h)
  · rw [Finset.mem_biUnion] at h
    obtain ⟨i', -, hi'⟩ := h
    by_cases hc : (f i').1
    · rw [if_pos hc, Finset.mem_singleton] at hi'
      simp [fcXi, fcVi] at hi'
    · rw [if_neg hc] at hi'
      exact absurd hi' (Finset.notMem_empty _)
  · rw [Finset.mem_biUnion] at h
    obtain ⟨i', -, hi'⟩ := h
    by_cases hc : (f i').2
    · rw [if_pos hc, Finset.mem_singleton] at hi'
      simp [fcYi, fcVi] at hi'
    · rw [if_neg hc] at hi'
      exact absurd hi' (Finset.notMem_empty _)

theorem fcMonF_mem_x {m : ℕ} (f : Fin m → Bool × Bool) (S : Finset (Fin m)) (i : Fin m) :
    fcXi i ∈ fcMonF f S ↔ (f i).1 = true := by
  rw [fcMonF, Finset.mem_union, fcXi_mem_xMon]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (fcXi_notMem_uMon S i)
  · intro h
    exact Or.inl h

theorem fcMonF_mem_y {m : ℕ} (f : Fin m → Bool × Bool) (S : Finset (Fin m)) (i : Fin m) :
    fcYi i ∈ fcMonF f S ↔ (f i).2 = true := by
  rw [fcMonF, Finset.mem_union, fcYi_mem_xMon]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (fcYi_notMem_uMon S i)
  · intro h
    exact Or.inl h

theorem fcMonF_mem_u {m : ℕ} (f : Fin m → Bool × Bool) (S : Finset (Fin m)) (i : Fin m) :
    fcUi i ∈ fcMonF f S ↔ i ∈ S := by
  rw [fcMonF, Finset.mem_union, fcUi_mem_uMon]
  constructor
  · rintro (h | h)
    · exact absurd h (fcUi_notMem_xMon f i)
    · exact h
  · intro h
    exact Or.inr h

theorem fcMonF_mem_v {m : ℕ} (f : Fin m → Bool × Bool) (S : Finset (Fin m)) (i : Fin m) :
    fcVi i ∈ fcMonF f S ↔ i ∈ S := by
  rw [fcMonF, Finset.mem_union, fcVi_mem_uMon]
  constructor
  · rintro (h | h)
    · exact absurd h (fcVi_notMem_xMon f i)
    · exact h
  · intro h
    exact Or.inr h

/-- 参数化 `(f, S) ↦ 单项式` 是单射。 -/
theorem fcMonF_injective (m : ℕ) :
    Function.Injective
      (fun p : (Fin m → Bool × Bool) × Finset (Fin m) => fcMonF p.1 p.2) := by
  rintro ⟨f, S⟩ ⟨f', S'⟩ h
  change fcMonF f S = fcMonF f' S' at h
  have hS : S = S' := by
    ext i
    have h2 : fcUi i ∈ fcMonF f S ↔ fcUi i ∈ fcMonF f' S' := by rw [h]
    rwa [fcMonF_mem_u f S i, fcMonF_mem_u f' S' i] at h2
  have hf : f = f' := by
    funext i
    have e0 : fcXi i ∈ fcMonF f S ↔ fcXi i ∈ fcMonF f' S' := by rw [h]
    rw [fcMonF_mem_x f S i, fcMonF_mem_x f' S' i] at e0
    have e1 : fcYi i ∈ fcMonF f S ↔ fcYi i ∈ fcMonF f' S' := by rw [h]
    rw [fcMonF_mem_y f S i, fcMonF_mem_y f' S' i] at e1
    exact Prod.ext (fcBool_eq_of_iff e0) (fcBool_eq_of_iff e1)
  rw [hf, hS]

theorem fc_pairSet_card : fcPairSet.card = 3 := by decide

theorem fc_piFinset_card (m : ℕ) :
    (Fintype.piFinset (fun _ : Fin m => fcPairSet)).card = 3 ^ m := by
  rw [Fintype.card_piFinset]
  simp [fc_pairSet_card]

theorem fc_nonempty_subsets_card (m : ℕ) :
    ((univ : Finset (Finset (Fin m))).filter (fun S => S.Nonempty)).card = 2 ^ m - 1 := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Finset (Fin m)))) (p := fun S : Finset (Fin m) => S.Nonempty)
  have hempty : (univ.filter (fun S : Finset (Fin m) => ¬ S.Nonempty)) = {∅} := by
    ext S
    simp [Finset.nonempty_iff_ne_empty]
  have hcard : (univ : Finset (Finset (Fin m))).card = 2 ^ m := by
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  rw [hempty, Finset.card_singleton, hcard] at h
  omega

theorem fcParam_card (m : ℕ) : (fcParam m).card = 3 ^ m * (2 ^ m - 1) := by
  rw [fcParam, Finset.card_product, fc_piFinset_card, fc_nonempty_subsets_card]

/-- **ANF 支撑构造的基数**：`3^m (2^m − 1)`。 -/
theorem o4_anf_support_card (m : ℕ) : (fcANF m).card = 3 ^ m * (2 ^ m - 1) := by
  rw [fcANF, Finset.card_image_of_injOn]
  · exact fcParam_card m
  · intro p _ q _ hpq
    exact fcMonF_injective m hpq

/-! ## 4. 展开恒等式：`evalANF (fcANF m) = fcZ` -/

theorem fcPairSet_sum {m : ℕ} (x : fcVec m) (i : Fin m) :
    (∑ c ∈ fcPairSet,
        ((if c.1 then fcX x i else 1) * (if c.2 then fcY x i else 1)))
      = fcX x i + fcY x i + fcX x i * fcY x i := by
  simp only [fcPairSet]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [fcX, fcY]
  ring

theorem fc_prod_xblock {m : ℕ} (x : fcVec m) (f : Fin m → Bool × Bool) :
    (∏ j ∈ ((univ : Finset (Fin m)).biUnion fun i =>
        (if (f i).1 then ({fcXi i} : Finset (fcIdx m)) else ∅)), x j)
      = ∏ i, (if (f i).1 then fcX x i else 1) := by
  have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin m)))
      (fun i => (if (f i).1 then ({fcXi i} : Finset (fcIdx m)) else ∅)) := by
    intro i _ i' _ hne
    show Disjoint (if (f i).1 then ({fcXi i} : Finset (fcIdx m)) else ∅)
      (if (f i').1 then ({fcXi i'} : Finset (fcIdx m)) else ∅)
    by_cases h1 : (f i).1 <;> by_cases h2 : (f i').1
    · rw [if_pos h1, if_pos h2, Finset.disjoint_singleton_left]
      simpa [fcXi] using hne
    · rw [if_pos h1, if_neg h2]; simp
    · rw [if_neg h1, if_pos h2]; simp
    · rw [if_neg h1, if_neg h2]; simp
  rw [Finset.prod_biUnion hdisj]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : (f i).1
  · rw [if_pos h, Finset.prod_singleton, if_pos h]
    rfl
  · rw [if_neg h, Finset.prod_empty, if_neg h]

theorem fc_prod_yblock {m : ℕ} (x : fcVec m) (f : Fin m → Bool × Bool) :
    (∏ j ∈ ((univ : Finset (Fin m)).biUnion fun i =>
        (if (f i).2 then ({fcYi i} : Finset (fcIdx m)) else ∅)), x j)
      = ∏ i, (if (f i).2 then fcY x i else 1) := by
  have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin m)))
      (fun i => (if (f i).2 then ({fcYi i} : Finset (fcIdx m)) else ∅)) := by
    intro i _ i' _ hne
    show Disjoint (if (f i).2 then ({fcYi i} : Finset (fcIdx m)) else ∅)
      (if (f i').2 then ({fcYi i'} : Finset (fcIdx m)) else ∅)
    by_cases h1 : (f i).2 <;> by_cases h2 : (f i').2
    · rw [if_pos h1, if_pos h2, Finset.disjoint_singleton_left]
      simpa [fcYi] using hne
    · rw [if_pos h1, if_neg h2]; simp
    · rw [if_neg h1, if_pos h2]; simp
    · rw [if_neg h1, if_neg h2]; simp
  rw [Finset.prod_biUnion hdisj]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : (f i).2
  · rw [if_pos h, Finset.prod_singleton, if_pos h]
    rfl
  · rw [if_neg h, Finset.prod_empty, if_neg h]

theorem fc_prod_uMon {m : ℕ} (x : fcVec m) (S : Finset (Fin m)) :
    (∏ j ∈ fcUMon S, x j) = ∏ i ∈ S, fcU x i * fcV x i := by
  have hdisj : Set.PairwiseDisjoint (↑S)
      (fun i => ({fcUi i, fcVi i} : Finset (fcIdx m))) := by
    intro i _ i' _ hne
    show Disjoint ({fcUi i, fcVi i} : Finset (fcIdx m)) {fcUi i', fcVi i'}
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_insert, Finset.mem_singleton] at hj1 hj2
    rcases hj1 with rfl | rfl <;> rcases hj2 with h | h
    · exact hne (by simpa [fcUi] using h)
    · simp [fcUi, fcVi] at h
    · simp [fcUi, fcVi] at h
    · exact hne (by simpa [fcVi] using h)
  rw [fcUMon, Finset.prod_biUnion hdisj]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_pair (by simp [fcUi, fcVi])]
  rfl

theorem fc_xblock_disjoint_yblock {m : ℕ} (f : Fin m → Bool × Bool) :
    Disjoint ((univ : Finset (Fin m)).biUnion fun i =>
        (if (f i).1 then ({fcXi i} : Finset (fcIdx m)) else ∅))
      ((univ : Finset (Fin m)).biUnion fun i =>
        (if (f i).2 then ({fcYi i} : Finset (fcIdx m)) else ∅)) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  rw [Finset.mem_biUnion] at hj1 hj2
  obtain ⟨i, -, hi⟩ := hj1
  obtain ⟨i', -, hi'⟩ := hj2
  by_cases hc : (f i).1
  · rw [if_pos hc, Finset.mem_singleton] at hi
    rw [hi] at hi'
    by_cases hc' : (f i').2
    · rw [if_pos hc', Finset.mem_singleton] at hi'
      simp [fcXi, fcYi] at hi'
    · rw [if_neg hc'] at hi'
      exact absurd hi' (Finset.notMem_empty _)
  · rw [if_neg hc] at hi
    exact absurd hi (Finset.notMem_empty _)

theorem fcXMonF_disjoint_fcUMon {m : ℕ} (f : Fin m → Bool × Bool)
    (S : Finset (Fin m)) : Disjoint (fcXMonF f) (fcUMon S) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  rw [fcXMonF, Finset.mem_union] at hj1
  rcases hj1 with hj1 | hj1
  · rw [Finset.mem_biUnion] at hj1
    obtain ⟨i, -, hi⟩ := hj1
    by_cases hc : (f i).1
    · rw [if_pos hc, Finset.mem_singleton] at hi
      rw [hi] at hj2
      rw [fcUMon, Finset.mem_biUnion] at hj2
      obtain ⟨i', -, hi'⟩ := hj2
      rw [Finset.mem_insert, Finset.mem_singleton] at hi'
      rcases hi' with h | h <;> simp [fcXi, fcUi, fcVi] at h
    · rw [if_neg hc] at hi
      exact absurd hi (Finset.notMem_empty _)
  · rw [Finset.mem_biUnion] at hj1
    obtain ⟨i, -, hi⟩ := hj1
    by_cases hc : (f i).2
    · rw [if_pos hc, Finset.mem_singleton] at hi
      rw [hi] at hj2
      rw [fcUMon, Finset.mem_biUnion] at hj2
      obtain ⟨i', -, hi'⟩ := hj2
      rw [Finset.mem_insert, Finset.mem_singleton] at hi'
      rcases hi' with h | h <;> simp [fcYi, fcUi, fcVi] at h
    · rw [if_neg hc] at hi
      exact absurd hi (Finset.notMem_empty _)

theorem fc_prod_monF {m : ℕ} (x : fcVec m) (f : Fin m → Bool × Bool)
    (S : Finset (Fin m)) :
    (∏ j ∈ fcMonF f S, x j)
      = (∏ i, ((if (f i).1 then fcX x i else 1) * (if (f i).2 then fcY x i else 1)))
        * (∏ i ∈ S, fcU x i * fcV x i) := by
  rw [fcMonF, Finset.prod_union (fcXMonF_disjoint_fcUMon f S), fc_prod_uMon]
  rw [fcXMonF, Finset.prod_union (fc_xblock_disjoint_yblock f)]
  rw [fc_prod_xblock, fc_prod_yblock]
  rw [← Finset.prod_mul_distrib]

theorem fcRz_eq_sum {m : ℕ} (x : fcVec m) :
    fcRz x = ∑ f ∈ Fintype.piFinset (fun _ : Fin m => fcPairSet),
      ∏ i, ((if (f i).1 then fcX x i else 1) * (if (f i).2 then fcY x i else 1)) := by
  have h : (∏ i, (fcX x i + fcY x i + fcX x i * fcY x i))
      = ∏ i, (∑ c ∈ fcPairSet,
          ((if c.1 then fcX x i else 1) * (if c.2 then fcY x i else 1))) := by
    apply Finset.prod_congr rfl
    intro i _
    exact (fcPairSet_sum x i).symm
  rw [fcRz, h, Finset.prod_univ_sum]

theorem fcTz_eq_sum {m : ℕ} (x : fcVec m) :
    fcTz x = ∑ S ∈ ((univ : Finset (Finset (Fin m))).filter (fun S => S.Nonempty)),
      ∏ i ∈ S, fcU x i * fcV x i := by
  classical
  have h : (∏ i, (1 + fcU x i * fcV x i))
      = ∑ S ∈ (univ : Finset (Fin m)).powerset, ∏ i ∈ S, fcU x i * fcV x i := by
    rw [show (∏ i, (1 + fcU x i * fcV x i))
        = ∏ i ∈ (univ : Finset (Fin m)), (fcU x i * fcV x i + 1) from
      Finset.prod_congr rfl (fun i _ => by rw [add_comm])]
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro t _
    simp
  rw [fcTz, h, Finset.powerset_univ]
  set A := ∑ S ∈ (univ.filter (fun S : Finset (Fin m) => S.Nonempty)),
    ∏ i ∈ S, fcU x i * fcV x i with hA
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (univ : Finset (Finset (Fin m))))
    (p := fun S : Finset (Fin m) => S.Nonempty)
    (f := fun S => ∏ i ∈ S, fcU x i * fcV x i)
  have hempty : (univ.filter (fun S : Finset (Fin m) => ¬ S.Nonempty)) = {∅} := by
    ext S
    simp [Finset.nonempty_iff_ne_empty]
  rw [hempty, Finset.sum_singleton, Finset.prod_empty] at hsplit
  rw [show (∑ S ∈ (univ : Finset (Finset (Fin m))), ∏ i ∈ S, fcU x i * fcV x i)
      = A + 1 from hsplit.symm]
  calc (1 : ZMod 2) + (A + 1) = (1 + 1) + A := by abel
    _ = 0 + A := by rw [zmod2_add_self]
    _ = A := by rw [zero_add]

/-- **展开恒等式**：显式构造的支撑正是 `fcZ` 的 ANF 支撑。 -/
theorem o4_anf_expansion (m : ℕ) : evalANF (fcANF m) = fcZ (m := m) := by
  funext x
  rw [fcANF, evalANF]
  rw [Finset.sum_image
    (g := fun p : (Fin m → Bool × Bool) × Finset (Fin m) => fcMonF p.1 p.2)
    (f := fun s => ∏ j ∈ s, x j)
    (fun p _ q _ h => fcMonF_injective m h)]
  rw [Finset.sum_congr rfl (fun p _ => fc_prod_monF x p.1 p.2)]
  rw [fcParam, Finset.sum_product]
  dsimp only
  rw [fcZ, fcRz_eq_sum, fcTz_eq_sum, Finset.sum_mul_sum]

/-- **`o4_anf_support_exact`（支撑精确）**：`F_m` 的 ANF 非零单项式恰为 `3^m (2^m − 1)` 个。 -/
theorem o4_anf_support_exact (m : ℕ) :
    (anfSupport (fcZ (m := m))).card = 3 ^ m * (2 ^ m - 1) := by
  have h : fcANF m = anfSupport (fcZ (m := m)) :=
    anfSupport_unique (o4_anf_expansion m)
  rw [← h, o4_anf_support_card]

/-- 扁平 ANF 代价：ANF 支撑的大小（唯一 ANF 中的非零项数）。 -/
noncomputable def flatANFcost (m : ℕ) (f : fcVec m → ZMod 2) : ℕ := (anfSupport f).card

/-- **`o4_anf_exact`**：`F_m` 的扁平 ANF 代价精确为 `3^m (2^m − 1)`。 -/
theorem o4_anf_exact (m : ℕ) : flatANFcost m (fcZ (m := m)) = 3 ^ m * (2 ^ m - 1) := by
  rw [flatANFcost, o4_anf_support_exact]

/-! ## 5. 交付状态（完整证明 vs PARTIAL）

### 已完整证明（0 error，无 sorry/axiom/native_decide）

* `o4_flat_boolean`：`fcZ (fcBit x) = 1 ↔ F_m x`，即 `F_2` 多项式 `fcZ` 与布尔函数 `F_m`
  在布尔点 `fcBit x` 上一致。
* `o4_anf_support_card`：显式 ANF 支撑 `fcANF m`（每个 `(x_i,y_i)` 对的 3 种非空选择 ×
  非空 `u` 指标集 `S`）的基数恰为 `3^m (2^m − 1)`；参数化 `(f,S) ↦ fcMonF f S` 是单射
  （`fcMonF_injective`），故 image 的基数等于参数集基数。
* `o4_anf_expansion`：**无抵消**展开恒等式 `evalANF (fcANF m) = fcZ`。由
  `x∨y = x+y+xy`（`fcPairSet_sum`）、`T_m = 1 + ∏_i(1+u_i v_i)`（`fcTz_eq_sum`）以及
  乘积展开（`Finset.prod_univ_sum`、`Finset.sum_mul_sum`）给出；这同时证明显式展开中
  所有 `3^m(2^m−1)` 个单项式两两不同、互不抵消。
* `o4_anf_support_exact` / `o4_anf_exact`：由 Composition 中已证的 ANF 唯一性
  （`anfSupport_unique`，唯一性来自 `evalANF_injective`）与上述展开恒等式，得到 `F_m`
  的 ANF 支撑（唯一 ANF 中的非零项集）基数**精确等于** `3^m (2^m − 1)`；因此扁平 ANF
  代价 `flatANFcost` 的最小值 = `3^m(2^m−1)`。这是真正的下界，不是有限枚举校验。

### PARTIAL（本文件未交付，留待后续）

* `o4_dnf_exact`（扁平 DNF 最少项数 = `m·2^m`）：**未形式化**。所需的"极小真点"刻画
  （每对 `(x,y)` 恰取一个、仅一对 `(u,v)` 同为真、其余全假）、"任意项不能覆盖两个不同
  极小真点"的反链引理、以及项数下界与匹配构造，均未在本文件中出现。本文件仅提供其
  语义依赖的 `fcR` / `fcT` / `fcF` 与布尔点编码 `fcBit`。
* `o4_cnf_exact`（扁平 CNF 最少子句数 = `2^m + m`）：**未形式化**。极大假点的两类族
  （恰一对 `(x,y)` 全假且其余位全真；或所有 `(x,y)` 全真且每对 `(u,v)` 恰一真）的计数
  与"每子句至多挡住一个极大假点"的下界均未形式化。
* `o4_layered_upper`：由协作文件 `MathlibEnv/V4/Omega/Flattening.lean` 负责，本文件不涉及。
* 有限枚举（小 `m` 的 `decide` 校验）未纳入终版：`fcANF` 的 `decide` 归约在该 Mathlib
  版本下不收敛，故不把"枚举检查"当作证明；`3^m(2^m−1)` 的精确性由上述一般证明给出。

本文件所有定理量词均为全称（对任意 `m : ℕ`）；`m = 0` 时公式也成立
（`3^0(2^0−1) = 0`，此时 `F_0 ≡ 假`，ANF 支撑为空）。
-/

end MathlibEnv.V4.Omega
