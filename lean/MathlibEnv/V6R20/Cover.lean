import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

/-!
# V6R20 Cover：预测逼近的覆盖结构与结构刚性（题书 20 号 §R1–R2、§R8 有限词）

自包含模块（无共享底本），命名空间 `MathlibEnv.V6R20.Cover`。全部用有限类型与有理数，
不触及实数测度。内容分四块：

* **R0 模型**：动作字母表 `A`、源机 `Source X A`（`x0, step, read`）、学生机
  `Student Q A`；词的联合运行 `runFrom/run`、联合可达对 `JointReach`、
  最坏前缀误差 `dInf`（有限可达对上的 `Finset.sup'`）。`dInf_word_le_iff` 把
  `d∞ ≤ ε` 钉回题书原量词「所有有限词」。
* **R1**：`factor_of_twice_error_lt_gap` —— 全前缀误差 ≤ ε 且 `2ε < γ`（γ 为分离读数差
  的正下界）时，存在**唯一**保初态、保各标号转移的满射 `π : Q → X`，且逐状态读数误差 ≤ ε；
  箭头方向从可能有冗余的学生到最小真机。`eqCounter_sharp` 给出 `2ε = γ` 的反例
  （读数 `1/4, 3/4`，学生恒报 `1/2`，误差恰 `γ/2`，无满射）。
* **R2**：`CoverData`（允许重叠的闭覆盖：覆盖 + 每块读数中心 + `F_a(B_q) ⊆ B_{G_a q}`）；
  `COn_eq_CCover` —— 最少块数恰等于在线价 `C_on`（两个方向都真正构造机器/覆盖）；
  `CHom_eq_CDisjoint` —— 禁止重叠就退化成固定分组价 `C_hom`；
  `CSnap_le_COn_le_CHom` —— R0 约定 5 的三项价格链。
* **R8 有限词部分（完整推导，无隔离假设）**：
  `exists_short_arrival`（鸽巢：每个联合可达状态对都有长度 ≤ `|X||Q|−1` 的到达词）、
  `word_prob_ge`（到达词真实概率 ≥ `α^{长度}`）、`binary_pinsker`（二元 Pinsker
  `KL(p‖q) ≥ 2(p−q)²`，二阶导数 + 单调性机检）、`meanCondKL`（长 `T` 串的**真实期望**
  平均条件 KL，定义为真实词概率加权的有限和，不是样本估计）、`meanCondKL_ge`
  （`E_T ≥ 2α^{|X||Q|−1}d∞²/T`）、`r8_kappa_bound_full`（`E_T` 足够小则 `2·d∞<γ`，
  **不再有** `hPinsker` 假设）、`r8_kappa_bound_full_surjection`（接 R1 得唯一结构满射）。
  `r8_attack_example` / `counter_meanCondKL` 是攻击例：`m` 位连续 1 计数器顶端报
  `3/4` 其余 `1/2`，`d∞ = 1/4` 与 `m` 无关，而 `T=m+1` 时真实期望
  `E_T = 2^{-m}·bernKL(3/4,1/2)/(m+1)`（即题书的 `2^{-m}(1−h₂(3/4))/(m+1)`）指数衰减——
  所以「只把最小发射概率换成常数」不能推出普遍多项式界。

说明：R8 的 `E_T` 必须是**真实期望**（真实前缀分布 + 真实词喂学生），本模块不声称
任何实用样本保证；`ln 2` 用正有理占位量 `L` 表示，属于「显式假设隔离」。
-/

namespace MathlibEnv.V6R20.Cover

universe u

variable {A X Q : Type u}

/-- 源机（真机）：初态、按动作字母表的确定更新、有理数读数。 -/
structure Source (X A : Type u) where
  x0 : X
  step : X → A → X
  read : X → ℚ

/-- 学生机：初态、确定更新、有理数读数。 -/
structure Student (Q A : Type u) where
  q0 : Q
  step : Q → A → Q
  read : Q → ℚ

namespace Source

variable (S : Source X A)

/-- 从状态 `x` 出发读完词 `h` 后的状态。 -/
def runFrom (x : X) (h : List A) : X := h.foldl S.step x

@[simp] theorem runFrom_nil (x : X) : S.runFrom x [] = x := rfl

@[simp] theorem runFrom_cons (x : X) (a : A) (h : List A) :
    S.runFrom x (a :: h) = S.runFrom (S.step x a) h := List.foldl_cons

theorem runFrom_append (x : X) (h h' : List A) :
    S.runFrom x (h ++ h') = S.runFrom (S.runFrom x h) h' := List.foldl_append

/-- 从初态出发读完词 `h` 后的状态。 -/
def run (h : List A) : X := S.runFrom S.x0 h

@[simp] theorem run_nil : S.run [] = S.x0 := rfl

theorem run_append (h h' : List A) : S.run (h ++ h') = S.runFrom (S.run h) h' :=
  List.foldl_append

theorem run_cons (a : A) (h : List A) : S.run (a :: h) = S.runFrom (S.step S.x0 a) h :=
  List.foldl_cons

/-- 状态可达：存在某个有限词把它从初态走到。 -/
def Reachable (x : X) : Prop := ∃ h : List A, S.run h = x

theorem reachable_x0 : S.Reachable S.x0 := ⟨[], rfl⟩

end Source

namespace Student

variable (T : Student Q A)

/-- 从状态 `q` 出发读完词 `h` 后的状态。 -/
def runFrom (q : Q) (h : List A) : Q := h.foldl T.step q

@[simp] theorem runFrom_nil (q : Q) : T.runFrom q [] = q := rfl

@[simp] theorem runFrom_cons (q : Q) (a : A) (h : List A) :
    T.runFrom q (a :: h) = T.runFrom (T.step q a) h := List.foldl_cons

theorem runFrom_append (q : Q) (h h' : List A) :
    T.runFrom q (h ++ h') = T.runFrom (T.runFrom q h) h' := List.foldl_append

/-- 从初态出发读完词 `h` 后的状态。 -/
def run (h : List A) : Q := T.runFrom T.q0 h

@[simp] theorem run_nil : T.run [] = T.q0 := rfl

theorem run_append (h h' : List A) : T.run (h ++ h') = T.runFrom (T.run h) h' :=
  List.foldl_append

theorem run_cons (a : A) (h : List A) : T.run (a :: h) = T.runFrom (T.step T.q0 a) h :=
  List.foldl_cons

/-- 状态可达：存在某个有限词把它从初态走到。 -/
def Reachable (q : Q) : Prop := ∃ h : List A, T.run h = q

theorem reachable_q0 : T.Reachable T.q0 := ⟨[], rfl⟩

end Student

/-- 联合可达对：同一有限词把真机走到 `x`、把学生走到 `q`。 -/
def JointReach (S : Source X A) (T : Student Q A) (x : X) (q : Q) : Prop :=
  ∃ h : List A, S.run h = x ∧ T.run h = q

theorem jointReach_zero (S : Source X A) (T : Student Q A) :
    JointReach S T S.x0 T.q0 := ⟨[], rfl, rfl⟩

namespace JointReach

variable (S : Source X A) (T : Student Q A)

theorem step {x : X} {q : Q} {a : A} (h : JointReach S T x q) :
    JointReach S T (S.step x a) (T.step q a) := by
  obtain ⟨w, hx, hq⟩ := h
  exact ⟨w ++ [a], by rw [Source.run_append, hx]; rfl,
    by rw [Student.run_append, hq]; rfl⟩

end JointReach

variable [Fintype X] [Fintype Q] [Fintype A]

/-- 联合可达对的有限集（只枚举有限类型上的可能对再筛选）。 -/
noncomputable def reachablePairs (S : Source X A) (T : Student Q A) : Finset (X × Q) := by
  classical
  exact Finset.univ.filter (fun p : X × Q => JointReach S T p.1 p.2)

theorem mem_reachablePairs {S : Source X A} {T : Student Q A} {x : X} {q : Q} :
    (x, q) ∈ reachablePairs S T ↔ JointReach S T x q := by
  classical
  simp [reachablePairs]

theorem reachablePairs_nonempty (S : Source X A) (T : Student Q A) :
    (reachablePairs S T).Nonempty :=
  ⟨(S.x0, T.q0), mem_reachablePairs.mpr (jointReach_zero S T)⟩

/-- 状态对上的读数误差。 -/
def pairErr (S : Source X A) (T : Student Q A) (p : X × Q) : ℚ := |S.read p.1 - T.read p.2|

/-- 最坏前缀误差 `d∞`：在联合可达对上取最大读数误差。 -/
noncomputable def dInf (S : Source X A) (T : Student Q A) : ℚ :=
  (reachablePairs S T).sup' (reachablePairs_nonempty S T) (pairErr S T)

theorem pairErr_le_dInf {S : Source X A} {T : Student Q A} {x : X} {q : Q}
    (h : JointReach S T x q) : pairErr S T (x, q) ≤ dInf S T :=
  Finset.le_sup' _ (mem_reachablePairs.mpr h)

theorem dInf_nonneg (S : Source X A) (T : Student Q A) : 0 ≤ dInf S T :=
  le_trans (abs_nonneg _) (pairErr_le_dInf (jointReach_zero S T))

/-- `d∞ ≤ e` 等价于"所有联合可达对上的误差 ≤ e"。 -/
theorem dInf_le_iff {S : Source X A} {T : Student Q A} {e : ℚ} :
    dInf S T ≤ e ↔ ∀ (x : X) (q : Q), JointReach S T x q → pairErr S T (x, q) ≤ e := by
  constructor
  · intro h x q hx
    exact le_trans (pairErr_le_dInf hx) h
  · intro h
    exact Finset.sup'_le _ _ (fun p hp => h p.1 p.2 (mem_reachablePairs.mp hp))

/-- `d∞ ≤ e` 等价于"每个有限词的读数误差 ≤ e"（题书 R0 的原始量词）。 -/
theorem dInf_word_le_iff {S : Source X A} {T : Student Q A} {e : ℚ} :
    dInf S T ≤ e ↔ ∀ h : List A, |S.read (S.run h) - T.read (T.run h)| ≤ e := by
  rw [dInf_le_iff]
  constructor
  · intro h w
    exact h _ _ ⟨w, rfl, rfl⟩
  · rintro h x q ⟨w, hx, hq⟩
    subst hx
    subst hq
    exact h w

/-! ## R1　误差小于最小分离差一半时，学生必然带冗余满射到最小真机 -/

section R1

/-- R1 核心引理：两段历史落到同一个学生状态，则对任何共同后缀，两个真读数之差
至多 `2ε`；若 `2ε < γ`（`γ` 是任意正分离下界），它们必须落到同一个真状态。 -/
theorem same_student_state_forces_same_source
    (S : Source X A) (T : Student Q A) (ε γ : ℚ)
    (hErr : ∀ h : List A, |S.read (S.run h) - T.read (T.run h)| ≤ ε)
    (hSep : ∀ x y : X, x ≠ y →
      ∃ w : List A, γ ≤ |S.read (S.runFrom x w) - S.read (S.runFrom y w)|)
    (h2 : 2 * ε < γ)
    {h h' : List A} (heq : T.run h = T.run h') : S.run h = S.run h' := by
  by_contra hne
  obtain ⟨w, hw⟩ := hSep (S.run h) (S.run h') hne
  have hTweq : T.runFrom (T.run h) w = T.runFrom (T.run h') w := by rw [heq]
  have h1 : |S.read (S.runFrom (S.run h) w) - T.read (T.runFrom (T.run h) w)| ≤ ε := by
    have hh := hErr (h ++ w)
    rwa [Source.run_append, Student.run_append] at hh
  have h1' : |S.read (S.runFrom (S.run h') w) - T.read (T.runFrom (T.run h) w)| ≤ ε := by
    have hh := hErr (h' ++ w)
    rw [Source.run_append, Student.run_append] at hh
    rwa [← hTweq] at hh
  have htri : |S.read (S.runFrom (S.run h) w) - S.read (S.runFrom (S.run h') w)| ≤
      |S.read (S.runFrom (S.run h) w) - T.read (T.runFrom (T.run h) w)|
        + |S.read (S.runFrom (S.run h') w) - T.read (T.runFrom (T.run h) w)| := by
    have hab := abs_add_le
      (S.read (S.runFrom (S.run h) w) - T.read (T.runFrom (T.run h) w))
      (T.read (T.runFrom (T.run h) w) - S.read (S.runFrom (S.run h') w))
    rw [show S.read (S.runFrom (S.run h) w) - T.read (T.runFrom (T.run h) w)
          + (T.read (T.runFrom (T.run h) w) - S.read (S.runFrom (S.run h') w))
        = S.read (S.runFrom (S.run h) w) - S.read (S.runFrom (S.run h') w) by ring] at hab
    rwa [abs_sub_comm (T.read (T.runFrom (T.run h) w))
      (S.read (S.runFrom (S.run h') w))] at hab
  linarith

/-- 学生状态到真状态的候选映射：取任一到达该学生状态的词，走真机。 -/
noncomputable def factorMap (S : Source X A) (T : Student Q A)
    (hT : ∀ q : Q, ∃ h : List A, T.run h = q) (q : Q) : X :=
  S.run (Classical.choose (hT q))

/-- `factorMap` 的良定义：任一到达 `q` 的词给出的真状态都相同。 -/
theorem factorMap_spec
    (S : Source X A) (T : Student Q A) (ε γ : ℚ)
    (hErr : ∀ h : List A, |S.read (S.run h) - T.read (T.run h)| ≤ ε)
    (hSep : ∀ x y : X, x ≠ y →
      ∃ w : List A, γ ≤ |S.read (S.runFrom x w) - S.read (S.runFrom y w)|)
    (h2 : 2 * ε < γ)
    (hT : ∀ q : Q, ∃ h : List A, T.run h = q)
    {q : Q} {h : List A} (hh : T.run h = q) :
    factorMap S T hT q = S.run h := by
  unfold factorMap
  apply same_student_state_forces_same_source S T ε γ hErr hSep h2
  rw [Classical.choose_spec (hT q), hh]

/-- 构造出的映射保初态。 -/
theorem factorMap_root
    (S : Source X A) (T : Student Q A) (ε γ : ℚ)
    (hErr : ∀ h : List A, |S.read (S.run h) - T.read (T.run h)| ≤ ε)
    (hSep : ∀ x y : X, x ≠ y →
      ∃ w : List A, γ ≤ |S.read (S.runFrom x w) - S.read (S.runFrom y w)|)
    (h2 : 2 * ε < γ)
    (hT : ∀ q : Q, ∃ h : List A, T.run h = q) :
    factorMap S T hT T.q0 = S.x0 := by
  have h := factorMap_spec S T ε γ hErr hSep h2 hT (h := ([] : List A)) (q := T.q0) rfl
  simpa using h

/-- 构造出的映射保各标号转移。 -/
theorem factorMap_step
    (S : Source X A) (T : Student Q A) (ε γ : ℚ)
    (hErr : ∀ h : List A, |S.read (S.run h) - T.read (T.run h)| ≤ ε)
    (hSep : ∀ x y : X, x ≠ y →
      ∃ w : List A, γ ≤ |S.read (S.runFrom x w) - S.read (S.runFrom y w)|)
    (h2 : 2 * ε < γ)
    (hT : ∀ q : Q, ∃ h : List A, T.run h = q)
    (q : Q) (a : A) :
    factorMap S T hT (T.step q a) = S.step (factorMap S T hT q) a := by
  obtain ⟨h, hh⟩ := hT q
  have hstep : T.run (h ++ [a]) = T.step q a := by
    rw [Student.run_append, hh]
    rfl
  rw [factorMap_spec S T ε γ hErr hSep h2 hT hstep, Source.run_append]
  rw [Source.runFrom_cons, Source.runFrom_nil]
  rw [factorMap_spec S T ε γ hErr hSep h2 hT hh]

/-- 构造出的映射是满射（真机状态可达时）。 -/
theorem factorMap_surjective
    (S : Source X A) (T : Student Q A) (ε γ : ℚ)
    (hErr : ∀ h : List A, |S.read (S.run h) - T.read (T.run h)| ≤ ε)
    (hSep : ∀ x y : X, x ≠ y →
      ∃ w : List A, γ ≤ |S.read (S.runFrom x w) - S.read (S.runFrom y w)|)
    (h2 : 2 * ε < γ)
    (hT : ∀ q : Q, ∃ h : List A, T.run h = q)
    (hS : ∀ x : X, ∃ h : List A, S.run h = x) :
    Function.Surjective (factorMap S T hT) := by
  intro x
  obtain ⟨h, hh⟩ := hS x
  exact ⟨T.run h, by
    rw [factorMap_spec S T ε γ hErr hSep h2 hT (h := h) rfl, hh]⟩

/-- 构造出的映射读数误差 ≤ ε。 -/
theorem factorMap_read_error
    (S : Source X A) (T : Student Q A) (ε γ : ℚ)
    (hErr : ∀ h : List A, |S.read (S.run h) - T.read (T.run h)| ≤ ε)
    (hSep : ∀ x y : X, x ≠ y →
      ∃ w : List A, γ ≤ |S.read (S.runFrom x w) - S.read (S.runFrom y w)|)
    (h2 : 2 * ε < γ)
    (hT : ∀ q : Q, ∃ h : List A, T.run h = q) :
    ∀ q : Q, |T.read q - S.read (factorMap S T hT q)| ≤ ε := by
  intro q
  obtain ⟨h, hh⟩ := hT q
  rw [factorMap_spec S T ε γ hErr hSep h2 hT hh]
  have he := hErr h
  rw [hh] at he
  simpa [abs_sub_comm] using he

/-- 保初态、保标号的映射沿词作用与真机一致。 -/
theorem map_runFrom_hom
    (S : Source X A) (T : Student Q A) (f : Q → X)
    (hf : ∀ (q : Q) (a : A), f (T.step q a) = S.step (f q) a)
    (q : Q) (h : List A) : f (T.runFrom q h) = S.runFrom (f q) h := by
  induction h generalizing q with
  | nil => simp [Student.runFrom, Source.runFrom]
  | cons a l ih =>
      rw [Student.runFrom_cons, ih (T.step q a), hf q a, Source.runFrom_cons]

/-- 满足初态与转移条件的映射唯一（学生状态可达时）。 -/
theorem factorMap_unique
    (S : Source X A) (T : Student Q A) (ε γ : ℚ)
    (hErr : ∀ h : List A, |S.read (S.run h) - T.read (T.run h)| ≤ ε)
    (hSep : ∀ x y : X, x ≠ y →
      ∃ w : List A, γ ≤ |S.read (S.runFrom x w) - S.read (S.runFrom y w)|)
    (h2 : 2 * ε < γ)
    (hT : ∀ q : Q, ∃ h : List A, T.run h = q)
    (π : Q → X) (h0 : π T.q0 = S.x0)
    (hstep : ∀ (q : Q) (a : A), π (T.step q a) = S.step (π q) a) :
    π = factorMap S T hT := by
  funext q
  obtain ⟨h, hh⟩ := hT q
  have hq : π q = S.run h := by
    have hrun : π (T.run h) = S.run h := by
      have hhom := map_runFrom_hom S T π hstep T.q0 h
      simp only [Student.run] at hhom ⊢
      rw [hhom, h0]
      rfl
    rwa [hh] at hrun
  rw [hq]
  exact (factorMap_spec S T ε γ hErr hSep h2 hT hh).symm

/-- **R1**：全前缀误差 ≤ ε、`2ε < γ`（γ 为最小分离读数差的正下界）时，存在**唯一**
保初态、保各标号转移的满射 `π : Q → X`，且逐状态读数误差 ≤ ε。
箭头方向：从可能有冗余的学生到最小真机。 -/
theorem factor_of_twice_error_lt_gap
    (S : Source X A) (T : Student Q A) (ε γ : ℚ)
    (hS : ∀ x : X, ∃ h : List A, S.run h = x)
    (hT : ∀ q : Q, ∃ h : List A, T.run h = q)
    (hErr : ∀ h : List A, |S.read (S.run h) - T.read (T.run h)| ≤ ε)
    (hSep : ∀ x y : X, x ≠ y →
      ∃ w : List A, γ ≤ |S.read (S.runFrom x w) - S.read (S.runFrom y w)|)
    (h2 : 2 * ε < γ) :
    ∃! π : Q → X, π T.q0 = S.x0 ∧
      (∀ (q : Q) (a : A), π (T.step q a) = S.step (π q) a) ∧
      Function.Surjective π ∧
      (∀ q : Q, |T.read q - S.read (π q)| ≤ ε) := by
  refine ⟨factorMap S T hT, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact factorMap_root S T ε γ hErr hSep h2 hT
  · exact factorMap_step S T ε γ hErr hSep h2 hT
  · exact factorMap_surjective S T ε γ hErr hSep h2 hT hS
  · exact factorMap_read_error S T ε γ hErr hSep h2 hT
  · rintro π ⟨h0, hstep, -, -⟩
    exact factorMap_unique S T ε γ hErr hSep h2 hT π h0 hstep

/-- R1 的 `d∞` 版本：假设写成最坏前缀误差 ≤ ε。 -/
theorem factor_of_twice_dInf_lt_gap
    (S : Source X A) (T : Student Q A) (ε γ : ℚ)
    (hS : ∀ x : X, ∃ h : List A, S.run h = x)
    (hT : ∀ q : Q, ∃ h : List A, T.run h = q)
    (hErr : dInf S T ≤ ε)
    (hSep : ∀ x y : X, x ≠ y →
      ∃ w : List A, γ ≤ |S.read (S.runFrom x w) - S.read (S.runFrom y w)|)
    (h2 : 2 * ε < γ) :
    ∃! π : Q → X, π T.q0 = S.x0 ∧
      (∀ (q : Q) (a : A), π (T.step q a) = S.step (π q) a) ∧
      Function.Surjective π ∧
      (∀ q : Q, |T.read q - S.read (π q)| ≤ ε) :=
  factor_of_twice_error_lt_gap S T ε γ hS hT
    ((dInf_word_le_iff).mp hErr) hSep h2

end R1

/-! ## R1 的等号反例：`2ε = γ` 时满射可以不存在 -/

/-- 两态真机：读数分别为 `1/4`、`3/4`；动作直接指定下一态。 -/
def eqCounterSource : Source (Fin 2) (Fin 2) where
  x0 := 0
  step := fun _ a => a
  read := fun x => if x = 0 then 1 / 4 else 3 / 4

/-- 单态学生机：恒报 `1/2`。 -/
def eqCounterStudent : Student (Fin 1) (Fin 2) where
  q0 := 0
  step := fun _ _ => 0
  read := fun _ => 1 / 2

theorem eqCounter_jointReach (x : Fin 2) :
    JointReach eqCounterSource eqCounterStudent x 0 :=
  ⟨[x], by simp [Source.run, eqCounterSource], by simp [Student.run, eqCounterStudent]⟩

theorem eqCounter_dInf_le : dInf eqCounterSource eqCounterStudent ≤ 1 / 4 := by
  rw [dInf_le_iff]
  intro x q _
  fin_cases x <;> fin_cases q <;> norm_num [pairErr, eqCounterSource, eqCounterStudent]

theorem eqCounter_dInf_ge : (1 / 4 : ℚ) ≤ dInf eqCounterSource eqCounterStudent := by
  have h := pairErr_le_dInf (S := eqCounterSource) (T := eqCounterStudent)
    (x := 1) (q := 0) (eqCounter_jointReach 1)
  norm_num [pairErr, eqCounterSource, eqCounterStudent] at h ⊢
  exact h

/-- 反例的最坏误差恰为 `1/4`。 -/
theorem eqCounter_dInf : dInf eqCounterSource eqCounterStudent = 1 / 4 :=
  le_antisymm eqCounter_dInf_le eqCounter_dInf_ge

/-- 反例真机的最小分离读数差为 `1/2`（不同状态读数本身差 `1/2`）。 -/
theorem eqCounter_separation :
    ∀ x y : Fin 2, x ≠ y → ∃ w : List (Fin 2), (1 / 2 : ℚ) ≤
      |eqCounterSource.read (eqCounterSource.runFrom x w) -
        eqCounterSource.read (eqCounterSource.runFrom y w)| := by
  intro x y hxy
  fin_cases x <;> fin_cases y
  · exact absurd rfl hxy
  · exact ⟨[], by norm_num [Source.runFrom, eqCounterSource]⟩
  · exact ⟨[], by norm_num [Source.runFrom, eqCounterSource]⟩
  · exact absurd rfl hxy

/-- 单态学生不可能满射到两态真机。 -/
theorem eqCounter_no_surjection : ¬ ∃ π : Fin 1 → Fin 2, Function.Surjective π := by
  rintro ⟨π, hπ⟩
  have hcard := Fintype.card_le_of_surjective π hπ
  rw [Fintype.card_fin, Fintype.card_fin] at hcard
  omega

/-- **等号不能放宽**：`2ε = γ` 时（这里 `ε = 1/4`、`γ = 1/2`）R1 的结论失效：
误差恰为 `γ/2`，但不存在到真机的满射。 -/
theorem eqCounter_sharp :
    dInf eqCounterSource eqCounterStudent = 1 / 4 ∧
    (2 : ℚ) * (1 / 4) = 1 / 2 ∧
    (∀ x y : Fin 2, x ≠ y → ∃ w : List (Fin 2), (1 / 2 : ℚ) ≤
      |eqCounterSource.read (eqCounterSource.runFrom x w) -
        eqCounterSource.read (eqCounterSource.runFrom y w)|) ∧
    ¬ ∃ π : Fin 1 → Fin 2, Function.Surjective π :=
  ⟨eqCounter_dInf, by norm_num, eqCounter_separation, eqCounter_no_surjection⟩

/-! ## R2　允许重叠的闭覆盖 -/

section R2

/-- `R2` 的覆盖数据：块 `B_q`、每块读数中心 `c_q`、动作后继 `G_a`。
块允许重叠；`covers` 要求覆盖 `X`，`center_ok` 要求每块读数落在中心 `ε` 内，
`stable` 要求 `F_a(B_q) ⊆ B_{G_a q}`。 -/
structure CoverData (S : Source X A) (ε : ℚ) (Q : Type u) where
  root : Q
  block : Q → Set X
  center : Q → ℚ
  next : Q → A → Q
  root_mem : S.x0 ∈ block root
  covers : ∀ x : X, ∃ q : Q, x ∈ block q
  center_ok : ∀ (q : Q) (x : X), x ∈ block q → |S.read x - center q| ≤ ε
  stable : ∀ (q : Q) (a : A) (x : X), x ∈ block q → S.step x a ∈ block (next q a)

namespace CoverData

variable {S : Source X A} {ε : ℚ} {Q : Type u}

/-- 覆盖数据对应的学生机：以 `root` 为初态、`next` 为转移、`center` 为读数。 -/
def toStudent (D : CoverData S ε Q) : Student Q A :=
  { q0 := D.root, step := D.next, read := D.center }

/-- 归纳主引理：块内的真状态沿词走下去始终落在对应块的像里。 -/
theorem mem_runFrom (D : CoverData S ε Q) :
    ∀ (q : Q) (x : X), x ∈ D.block q → ∀ h : List A,
      S.runFrom x h ∈ D.block (D.toStudent.runFrom q h)
  | q, x, hx, [] => by simpa [Source.runFrom, Student.runFrom] using hx
  | q, x, hx, a :: l => by
      have hstep : S.step x a ∈ D.block (D.next q a) := D.stable q a x hx
      simpa [Source.runFrom, Student.runFrom, CoverData.toStudent] using
        mem_runFrom D (D.next q a) (S.step x a) hstep l

/-- 覆盖数据给出的学生机最坏误差 `≤ ε`。 -/
theorem dInf_toStudent_le (D : CoverData S ε Q) [Fintype Q] : dInf S D.toStudent ≤ ε := by
  rw [dInf_word_le_iff]
  intro h
  have hmem := D.mem_runFrom D.root S.x0 D.root_mem h
  have hc := D.center_ok (D.toStudent.run h) (S.run h) hmem
  simpa [CoverData.toStudent, Student.run, Source.run] using hc

end CoverData

/-- 从带初态的学生机读出覆盖数据：`B_q = {x_h : q_h = q}`。
需要真机所有状态可达（题书 R0 的"只计可达状态"约定）。 -/
noncomputable def CoverData.ofStudent (S : Source X A) (T : Student Q A) {ε : ℚ}
    (hS : ∀ x : X, ∃ h : List A, S.run h = x) (hε : dInf S T ≤ ε) : CoverData S ε Q where
  root := T.q0
  block := fun q => {x : X | JointReach S T x q}
  center := T.read
  next := T.step
  root_mem := jointReach_zero S T
  covers := by
    intro x
    obtain ⟨h, hh⟩ := hS x
    exact ⟨T.run h, h, hh, rfl⟩
  center_ok := by
    intro q x hx
    exact le_trans (pairErr_le_dInf hx) hε
  stable := by
    intro q a x hx
    exact JointReach.step S T hx

/-- 学生机 + 有限状态类型打包，便于论及状态数。 -/
structure StudentPackage (A : Type u) where
  Q : Type u
  fintype : Fintype Q
  student : Student Q A

namespace StudentPackage

variable (P : StudentPackage A)

/-- 状态数。 -/
def card : ℕ :=
  letI : Fintype P.Q := P.fintype
  Fintype.card P.Q

/-- 对源机 `S` 的最坏误差 `d∞`。 -/
noncomputable def err (S : Source X A) : ℚ :=
  letI : Fintype P.Q := P.fintype
  dInf S P.student

/-- 从打包的学生机读出覆盖数据（`R2` 的正向）。 -/
noncomputable def toCoverData (P : StudentPackage A) (S : Source X A) {ε : ℚ}
    (hS : ∀ x : X, ∃ h : List A, S.run h = x) (hε : P.err S ≤ ε) : CoverData S ε P.Q := by
  letI : Fintype P.Q := P.fintype
  have h : dInf S P.student ≤ ε := hε
  exact CoverData.ofStudent S P.student hS h

end StudentPackage

/-- 覆盖数据 + 有限块指标集打包。 -/
structure CoverPackage (S : Source X A) (ε : ℚ) where
  Q : Type u
  fintype : Fintype Q
  data : CoverData S ε Q

namespace CoverPackage

variable {S : Source X A} {ε : ℚ} (P : CoverPackage S ε)

/-- 块数。 -/
def card : ℕ :=
  letI : Fintype P.Q := P.fintype
  Fintype.card P.Q

/-- 覆盖数据诱导的学生机的最坏误差（由 `dInf_toStudent_le` 控制）。 -/
noncomputable def err : ℚ :=
  letI : Fintype P.Q := P.fintype
  dInf S P.data.toStudent

theorem err_le (P : CoverPackage S ε) : P.err ≤ ε := by
  letI : Fintype P.Q := P.fintype
  exact P.data.dInf_toStudent_le

end CoverPackage

/-- 在线价 `C_on` 的候选集：存在至多 `k` 个状态、`d∞ ≤ ε` 的学生机。 -/
def onCostSet (S : Source X A) (ε : ℚ) : Set ℕ :=
  {k | ∃ P : StudentPackage A, P.card ≤ k ∧ P.err S ≤ ε}

/-- 覆盖价 `C_cover` 的候选集：存在至多 `k` 个块的闭覆盖数据。 -/
def coverCostSet (S : Source X A) (ε : ℚ) : Set ℕ :=
  {k | ∃ P : CoverPackage S ε, P.card ≤ k}

/-- 在线价 `C_on(ε)`：最小学生状态数。 -/
noncomputable def COn (S : Source X A) (ε : ℚ) : ℕ := sInf (onCostSet S ε)

/-- 覆盖价 `C_cover(ε)`：最小块数（允许重叠）。 -/
noncomputable def CCover (S : Source X A) (ε : ℚ) : ℕ := sInf (coverCostSet S ε)

/-- 逐 `k` 的等价：至多 `k` 态学生机 ⟺ 至多 `k` 块的闭覆盖。 -/
theorem online_le_iff_cover_le (S : Source X A) (ε : ℚ)
    (hS : ∀ x : X, ∃ h : List A, S.run h = x) (k : ℕ) :
    (∃ P : StudentPackage A, P.card ≤ k ∧ P.err S ≤ ε) ↔
    (∃ P : CoverPackage S ε, P.card ≤ k) := by
  constructor
  · rintro ⟨P, hcard, herr⟩
    refine ⟨⟨P.Q, P.fintype, P.toCoverData S hS herr⟩, ?_⟩
    simpa [CoverPackage.card, StudentPackage.card] using hcard
  · rintro ⟨P, hcard⟩
    refine ⟨⟨P.Q, P.fintype, P.data.toStudent⟩, ?_, ?_⟩
    · simpa [CoverPackage.card, StudentPackage.card] using hcard
    · letI : Fintype P.Q := P.fintype
      simpa [StudentPackage.err, CoverPackage.err] using P.err_le

/-- **R2 主定理（价格版）**：允许重叠的闭覆盖的最少块数恰等于在线价 `C_on`。 -/
theorem COn_eq_CCover (S : Source X A) (ε : ℚ)
    (hS : ∀ x : X, ∃ h : List A, S.run h = x) : COn S ε = CCover S ε := by
  unfold COn CCover
  have hset : onCostSet S ε = coverCostSet S ε := by
    ext k
    exact online_le_iff_cover_le S ε hS k
  rw [hset]

/-- **R2（候选名 `closed_cover_iff_online`）**：逐 `k` 地，"存在至多 `k` 态、`d∞ ≤ ε`
的学生机"与"存在至多 `k` 块的允许重叠闭覆盖"等价。两方向都构造对象：
正向用 `B_q = {x_h : q_h = q}`（`CoverData.ofStudent`），反向用块/中心/后继直接搭机器
（`CoverData.toStudent`）。 -/
theorem closed_cover_iff_online (S : Source X A) (ε : ℚ)
    (hS : ∀ x : X, ∃ h : List A, S.run h = x) (k : ℕ) :
    (∃ P : StudentPackage A, P.card ≤ k ∧ P.err S ≤ ε) ↔
      (∃ P : CoverPackage S ε, P.card ≤ k) :=
  online_le_iff_cover_le S ε hS k

/-- 恒等学生机（真机自己当学生）的最坏误差为 0。 -/
def selfStudent (S : Source X A) : Student X A :=
  { q0 := S.x0, step := S.step, read := S.read }

theorem selfStudent_runFrom (S : Source X A) (q : X) (h : List A) :
    (selfStudent S).runFrom q h = S.runFrom q h := rfl

theorem selfStudent_run (S : Source X A) (h : List A) : (selfStudent S).run h = S.run h := rfl

theorem dInf_selfStudent (S : Source X A) : dInf S (selfStudent S) = 0 := by
  apply le_antisymm
  · rw [dInf_le_iff]
    rintro x q ⟨h, hx, hq⟩
    have hxq : x = q := by
      rw [← hx, ← hq]
      exact (selfStudent_run S h).symm
    simp [pairErr, selfStudent, hxq]
  · exact dInf_nonneg S (selfStudent S)

theorem onCostSet_nonempty (S : Source X A) (ε : ℚ) (hε : 0 ≤ ε) :
    (onCostSet S ε).Nonempty := by
  refine ⟨Fintype.card X, ⟨X, inferInstance, selfStudent S⟩, ?_, ?_⟩
  · simp [StudentPackage.card]
  · have h0 : dInf S (selfStudent S) ≤ ε := by
      rw [dInf_selfStudent]
      exact hε
    simpa [StudentPackage.err] using h0

theorem coverCostSet_nonempty (S : Source X A) (ε : ℚ)
    (hS : ∀ x : X, ∃ h : List A, S.run h = x) (hε : 0 ≤ ε) :
    (coverCostSet S ε).Nonempty := by
  obtain ⟨k, hk⟩ := onCostSet_nonempty S ε hε
  exact ⟨k, (online_le_iff_cover_le S ε hS k).mp hk⟩

/-- 在线价可达：存在恰有 `C_on` 个状态的学生机达到 `d∞ ≤ ε`。 -/
theorem COn_attained (S : Source X A) (ε : ℚ) (hε : 0 ≤ ε) :
    ∃ P : StudentPackage A, P.card = COn S ε ∧ P.err S ≤ ε := by
  have hne := onCostSet_nonempty S ε hε
  have hmem : COn S ε ∈ onCostSet S ε := Nat.sInf_mem hne
  obtain ⟨P, hcard, herr⟩ := hmem
  have hmin : COn S ε ≤ P.card := Nat.sInf_le ⟨P, le_rfl, herr⟩
  exact ⟨P, le_antisymm hcard hmin, herr⟩

/-- 覆盖价可达：存在恰有 `C_cover` 个块的闭覆盖与实现的初态转移。 -/
theorem CCover_attained (S : Source X A) (ε : ℚ)
    (hS : ∀ x : X, ∃ h : List A, S.run h = x) (hε : 0 ≤ ε) :
    ∃ P : CoverPackage S ε, P.card = CCover S ε := by
  have hne := coverCostSet_nonempty S ε hS hε
  have hmem : CCover S ε ∈ coverCostSet S ε := Nat.sInf_mem hne
  obtain ⟨P, hcard⟩ := hmem
  have hmin : CCover S ε ≤ P.card := Nat.sInf_le ⟨P, le_rfl⟩
  exact ⟨P, le_antisymm hcard hmin⟩

end R2

/-! ## R2b　禁止重叠就退化成"固定分组"（`C_hom`） -/

section R2b

/-- 禁止重叠的覆盖数据：每个真状态至多落在一块里。 -/
structure DisjointCoverData (S : Source X A) (ε : ℚ) (Q : Type u) where
  root : Q
  block : Q → Set X
  center : Q → ℚ
  next : Q → A → Q
  root_mem : S.x0 ∈ block root
  covers : ∀ x : X, ∃ q : Q, x ∈ block q
  center_ok : ∀ (q : Q) (x : X), x ∈ block q → |S.read x - center q| ≤ ε
  stable : ∀ (q : Q) (a : A) (x : X), x ∈ block q → S.step x a ∈ block (next q a)
  disjoint : ∀ (q q' : Q) (x : X), x ∈ block q → x ∈ block q' → q = q'

/-- 固定分组（hom）机器：存在固定函数 `f` 使 `q_h = f(x_h)`，且
`f(F_a x) = G_a(f x)`；读数误差在 `f` 的像上 ≤ ε。 -/
structure HomData (S : Source X A) (ε : ℚ) (Q : Type u) where
  root : Q
  factor : X → Q
  center : Q → ℚ
  next : Q → A → Q
  root_eq : factor S.x0 = root
  commute : ∀ (x : X) (a : A), factor (S.step x a) = next (factor x) a
  read_ok : ∀ x : X, |S.read x - center (factor x)| ≤ ε

namespace DisjointCoverData

variable {S : Source X A} {ε : ℚ} {Q : Type u}

/-- 禁止重叠时，每个真状态落在唯一一块里，得到固定函数 `f`。 -/
noncomputable def factor (D : DisjointCoverData S ε Q) (x : X) : Q :=
  Classical.choose (D.covers x)

theorem factor_mem (D : DisjointCoverData S ε Q) (x : X) : x ∈ D.block (D.factor x) :=
  Classical.choose_spec (D.covers x)

theorem factor_eq_of_mem (D : DisjointCoverData S ε Q) {x : X} {q : Q}
    (h : x ∈ D.block q) : D.factor x = q :=
  D.disjoint (D.factor x) q x (D.factor_mem x) h

/-- 禁止重叠的覆盖 ⟹ 固定分组机器（纤维块与唯一性给出一致的 `f`、`G`）。 -/
noncomputable def toHomData (D : DisjointCoverData S ε Q) : HomData S ε Q where
  root := D.root
  factor := D.factor
  center := D.center
  next := D.next
  root_eq := D.factor_eq_of_mem D.root_mem
  commute := by
    intro x a
    exact D.factor_eq_of_mem (D.stable (D.factor x) a x (D.factor_mem x))
  read_ok := by
    intro x
    exact D.center_ok (D.factor x) x (D.factor_mem x)

end DisjointCoverData

namespace HomData

variable {S : Source X A} {ε : ℚ} {Q : Type u}

/-- 固定分组机器 ⟹ 禁止重叠的覆盖（块取 `f` 的纤维）。 -/
def toDisjointCoverData (H : HomData S ε Q) : DisjointCoverData S ε Q where
  root := H.root
  block := fun q => {x : X | H.factor x = q}
  center := H.center
  next := H.next
  root_mem := H.root_eq
  covers := fun x => ⟨H.factor x, rfl⟩
  center_ok := by
    intro q x hx
    have hx' : H.factor x = q := hx
    rw [← hx']
    exact H.read_ok x
  stable := by
    intro q a x hx
    have hx' : H.factor x = q := hx
    show H.factor (S.step x a) = H.next q a
    rw [H.commute x a, hx']
  disjoint := by
    intro q q' x hx hx'
    rw [← hx, ← hx']

/-- `f` 沿真机的运行与 `G` 沿词的运行一致。 -/
theorem factor_runFrom (H : HomData S ε Q) (x : X) (h : List A) :
    H.factor (S.runFrom x h) = h.foldl H.next (H.factor x) := by
  induction h generalizing x with
  | nil => rfl
  | cons a l ih =>
      rw [Source.runFrom_cons, ih, List.foldl_cons, H.commute x a]

end HomData

/-- 禁止重叠覆盖 + 有限块指标集打包。 -/
structure DisjointCoverPackage (S : Source X A) (ε : ℚ) where
  Q : Type u
  fintype : Fintype Q
  data : DisjointCoverData S ε Q

namespace DisjointCoverPackage

variable {S : Source X A} {ε : ℚ} (P : DisjointCoverPackage S ε)

/-- 块数。 -/
def card : ℕ :=
  letI : Fintype P.Q := P.fintype
  Fintype.card P.Q

end DisjointCoverPackage

/-- 固定分组机器 + 有限状态类型打包。 -/
structure HomPackage (S : Source X A) (ε : ℚ) where
  Q : Type u
  fintype : Fintype Q
  data : HomData S ε Q

namespace HomPackage

variable {S : Source X A} {ε : ℚ} (P : HomPackage S ε)

/-- 状态数。 -/
def card : ℕ :=
  letI : Fintype P.Q := P.fintype
  Fintype.card P.Q

/-- 固定分组机器实现的学生机（`q_h = f(x_h)`）。 -/
def toStudentPackage (P : HomPackage S ε) : StudentPackage A :=
  ⟨P.Q, P.fintype, { q0 := P.data.root, step := P.data.next, read := P.data.center }⟩

theorem toStudentPackage_card (P : HomPackage S ε) : P.toStudentPackage.card = P.card := rfl

/-- 固定分组机器实现的在线误差 ≤ ε。 -/
theorem toStudentPackage_err_le (P : HomPackage S ε) : P.toStudentPackage.err S ≤ ε := by
  letI : Fintype P.toStudentPackage.Q := P.toStudentPackage.fintype
  show dInf S P.toStudentPackage.student ≤ ε
  rw [dInf_le_iff]
  rintro x q ⟨h, hx, hq⟩
  have hfac : P.data.factor (S.run h) = P.toStudentPackage.student.run h := by
    rw [Source.run, P.data.factor_runFrom, P.data.root_eq]
    rfl
  have hxq : P.data.factor x = q := by
    rw [← hx, hfac, hq]
  show |S.read x - P.data.center q| ≤ ε
  rw [← hxq]
  exact P.data.read_ok x

end HomPackage

/-- `C_hom` 的候选集。 -/
def homCostSet (S : Source X A) (ε : ℚ) : Set ℕ :=
  {k | ∃ P : HomPackage S ε, P.card ≤ k}

/-- 禁止重叠覆盖价的候选集。 -/
def disjointCostSet (S : Source X A) (ε : ℚ) : Set ℕ :=
  {k | ∃ P : DisjointCoverPackage S ε, P.card ≤ k}

/-- 固定分组价 `C_hom(ε)`：最小状态数。 -/
noncomputable def CHom (S : Source X A) (ε : ℚ) : ℕ := sInf (homCostSet S ε)

/-- 禁止重叠覆盖价 `C_disjoint(ε)`。 -/
noncomputable def CDisjoint (S : Source X A) (ε : ℚ) : ℕ := sInf (disjointCostSet S ε)

/-- 逐 `k` 的等价：固定分组机器 ⟺ 禁止重叠的覆盖。 -/
theorem hom_le_iff_disjoint_le (S : Source X A) (ε : ℚ) (k : ℕ) :
    (∃ P : HomPackage S ε, P.card ≤ k) ↔
    (∃ P : DisjointCoverPackage S ε, P.card ≤ k) := by
  constructor
  · rintro ⟨P, hcard⟩
    refine ⟨⟨P.Q, P.fintype, P.data.toDisjointCoverData⟩, ?_⟩
    simpa [DisjointCoverPackage.card, HomPackage.card] using hcard
  · rintro ⟨P, hcard⟩
    refine ⟨⟨P.Q, P.fintype, P.data.toHomData⟩, ?_⟩
    simpa [HomPackage.card, DisjointCoverPackage.card] using hcard

/-- **禁止重叠退化**：固定分组价恰等于禁止重叠覆盖价。 -/
theorem CHom_eq_CDisjoint (S : Source X A) (ε : ℚ) : CHom S ε = CDisjoint S ε := by
  unfold CHom CDisjoint
  have hset : homCostSet S ε = disjointCostSet S ε := by
    ext k
    exact hom_le_iff_disjoint_le S ε k
  rw [hset]

/-- 恒等固定分组：真机自己当固定分组机器（`Q = X`、`f = id`）。 -/
def selfHomPackage (S : Source X A) (ε : ℚ) (hε : 0 ≤ ε) : HomPackage S ε where
  Q := X
  fintype := inferInstance
  data :=
    { root := S.x0
      factor := id
      center := S.read
      next := S.step
      root_eq := rfl
      commute := fun _ _ => rfl
      read_ok := fun x => by simpa using hε }

theorem homCostSet_nonempty (S : Source X A) (ε : ℚ) (hε : 0 ≤ ε) :
    (homCostSet S ε).Nonempty :=
  ⟨Fintype.card X, selfHomPackage S ε hε, le_rfl⟩

/-- **R0 约定 5 的在线上界**：`C_on ≤ C_hom`。 -/
theorem COn_le_CHom (S : Source X A) (ε : ℚ) (hε : 0 ≤ ε) : COn S ε ≤ CHom S ε := by
  have hne := homCostSet_nonempty S ε hε
  have hmem : CHom S ε ∈ homCostSet S ε := Nat.sInf_mem hne
  obtain ⟨P, hcard⟩ := hmem
  apply Nat.sInf_le
  exact ⟨P.toStudentPackage, le_trans (le_of_eq P.toStudentPackage_card) hcard,
    P.toStudentPackage_err_le⟩

end R2b

/-! ## R2c　快照价 `C_snap` 与三项价格链 -/

section R2c

/-- 快照价 `C_snap` 的候选集：只用一组有理读数中心就能在线编码每个真状态的读数。 -/
def snapCostSet (S : Source X A) (ε : ℚ) : Set ℕ :=
  {k | ∃ B : Finset ℚ, B.card ≤ k ∧ ∀ x : X, ∃ b ∈ B, |S.read x - b| ≤ ε}

/-- 快照价 `C_snap(ε)`：每次直接看真状态再编码所需的最少读数档数。 -/
noncomputable def CSnap (S : Source X A) (ε : ℚ) : ℕ := sInf (snapCostSet S ε)

/-- **R0 约定 5**：`C_snap ≤ C_on`。 -/
theorem CSnap_le_COn (S : Source X A) (ε : ℚ)
    (hS : ∀ x : X, ∃ h : List A, S.run h = x) (hε : 0 ≤ ε) : CSnap S ε ≤ COn S ε := by
  have hne := onCostSet_nonempty S ε hε
  obtain ⟨P, hcard, herr⟩ := Nat.sInf_mem hne
  refine le_trans (Nat.sInf_le ?_) hcard
  letI : Fintype P.Q := P.fintype
  have herr' : dInf S P.student ≤ ε := by
    simpa [StudentPackage.err] using herr
  refine ⟨Finset.univ.image (fun q : P.Q => P.student.read q), ?_, ?_⟩
  · calc (Finset.univ.image (fun q : P.Q => P.student.read q)).card
        ≤ (Finset.univ : Finset P.Q).card := Finset.card_image_le
      _ = Fintype.card P.Q := by simp
      _ = P.card := rfl
  · intro x
    obtain ⟨h, hh⟩ := hS x
    refine ⟨P.student.read (P.student.run h), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨P.student.run h, Finset.mem_univ _, rfl⟩
    · have hJ : JointReach S P.student x (P.student.run h) := ⟨h, hh, rfl⟩
      have hb := le_trans (pairErr_le_dInf hJ) herr'
      simpa [pairErr] using hb

/-- **R0 约定 5 的三项价格链**：`C_snap ≤ C_on ≤ C_hom`。 -/
theorem CSnap_le_COn_le_CHom (S : Source X A) (ε : ℚ)
    (hS : ∀ x : X, ∃ h : List A, S.run h = x) (hε : 0 ≤ ε) :
    CSnap S ε ≤ COn S ε ∧ COn S ε ≤ CHom S ε :=
  ⟨CSnap_le_COn S ε hS hε, COn_le_CHom S ε hε⟩

end R2c

/-! ## R8　从平均训练损失推回结构（有限词部分） -/

section R8

/-- 二元源机上读数的**预测前真实概率**（读数是发 `1` 的概率）。 -/
def Source.probFrom {X : Type} (S : Source X (Fin 2)) (x : X) : List (Fin 2) → ℚ
  | [] => 1
  | a :: l => (if a = 1 then S.read x else 1 - S.read x) * S.probFrom (S.step x a) l

theorem Source.probFrom_cons {X : Type} (S : Source X (Fin 2)) (x : X) (a : Fin 2)
    (l : List (Fin 2)) :
    S.probFrom x (a :: l) =
      (if a = 1 then S.read x else 1 - S.read x) * S.probFrom (S.step x a) l := rfl

/-- 计数器的前进一步：读到 `1` 就加一，顶到 `m` 停住。 -/
def capStep (m : ℕ) (x : Fin (m + 1)) : Fin (m + 1) :=
  ⟨min (x.val + 1) m, by
    have h : min (x.val + 1) m ≤ m := Nat.min_le_right _ _
    omega⟩

/-- `m` 位连续 `1` 计数器：状态 `0..m`，动作 `1` 前进、`0` 归零；
顶端读数 `3/4`、其余 `1/2`。 -/
def counterSource (m : ℕ) : Source (Fin (m + 1)) (Fin 2) where
  x0 := 0
  step := fun x a => if a = 1 then capStep m x else 0
  read := fun x => if x.val = m then 3 / 4 else 1 / 2

/-- 单态学生机：恒报公平概率 `1/2`。 -/
def counterStudent : Student (Fin 1) (Fin 2) where
  q0 := 0
  step := fun _ _ => 0
  read := fun _ => 1 / 2

/-- 连读 `k` 个 `1` 后计数器停在 `min (j+k) m`。 -/
theorem counter_run_ones (m : ℕ) (j k : ℕ) (hj : j ≤ m) :
    (counterSource m).runFrom (⟨j, by omega⟩ : Fin (m + 1)) (List.replicate k 1)
      = (⟨min (j + k) m, by omega⟩ : Fin (m + 1)) := by
  induction k generalizing j with
  | zero =>
      apply Fin.ext
      simp [Source.runFrom, Nat.min_eq_left hj]
  | succ k ih =>
      rw [List.replicate_succ, Source.runFrom_cons]
      have hstep : (counterSource m).step (⟨j, by omega⟩ : Fin (m + 1)) 1
          = (⟨min (j + 1) m, by omega⟩ : Fin (m + 1)) := by
        simp [counterSource, capStep]
      rw [hstep, ih (min (j + 1) m) (Nat.min_le_right _ _)]
      apply Fin.ext
      simp only [Fin.val_mk]
      by_cases h : j + 1 ≤ m
      · rw [Nat.min_eq_left h, show j + 1 + k = j + (k + 1) by omega]
      · have hjm : j = m := by omega
        rw [hjm, Nat.min_eq_right (by omega : m ≤ m + 1),
          Nat.min_eq_right (by omega : m ≤ m + k),
          Nat.min_eq_right (by omega : m ≤ m + (k + 1))]

/-- 顶格状态 `m` 从 `0` 走 `m` 个 `1` 可达。 -/
theorem counter_top_reachable (m : ℕ) :
    (counterSource m).run (List.replicate m 1) = (⟨m, by omega⟩ : Fin (m + 1)) := by
  have h := counter_run_ones m 0 m (Nat.zero_le m)
  simpa [Source.run, counterSource, Nat.zero_add] using h

/-- 单态学生机的运行恒在初态。 -/
theorem counterStudent_runFrom (q : Fin 1) (w : List (Fin 2)) :
    counterStudent.runFrom q w = 0 := by
  induction w generalizing q with
  | nil => exact Subsingleton.elim _ _
  | cons a l ih => rw [Student.runFrom_cons]; exact ih _

theorem counterStudent_run (w : List (Fin 2)) : counterStudent.run w = 0 := by
  rw [Student.run]
  exact counterStudent_runFrom _ _

/-- 连续 `k` 个 `1` 的真实概率为 `(1/2)^k`（前 `k` 步内部读数都是 `1/2`）。 -/
theorem counter_probOnes (m : ℕ) (j k : ℕ) (hj : j + k ≤ m) :
    (counterSource m).probFrom (⟨j, by omega⟩ : Fin (m + 1)) (List.replicate k 1)
      = (1 / 2 : ℚ) ^ k := by
  induction k generalizing j with
  | zero => simp [Source.probFrom]
  | succ k ih =>
      rw [List.replicate_succ, Source.probFrom_cons, if_pos rfl]
      have hread : (counterSource m).read (⟨j, by omega⟩ : Fin (m + 1)) = 1 / 2 := by
        have hjm : j ≠ m := by omega
        simp [counterSource, hjm]
      have hstep : (counterSource m).step (⟨j, by omega⟩ : Fin (m + 1)) 1
          = (⟨min (j + 1) m, by omega⟩ : Fin (m + 1)) := by
        simp [counterSource, capStep]
      have hminfin : (⟨min (j + 1) m, by omega⟩ : Fin (m + 1))
          = ⟨j + 1, by omega⟩ := by
        apply Fin.ext
        simp [Nat.min_eq_left (by omega : j + 1 ≤ m)]
      rw [hread, hstep, hminfin, ih (j + 1) (by omega), pow_succ]
      ring

/-- 有限词部分的"区分质量"：长度为 `m` 的全 `1` 前缀的真实概率是 `2^{-m}`。 -/
theorem counter_distinguishing_mass (m : ℕ) :
    (counterSource m).probFrom 0 (List.replicate m 1) = (1 / 2 : ℚ) ^ m := by
  simpa using counter_probOnes m 0 m (by omega)

/-- **反例**：`m` 位沿续 `1` 计数器的最坏误差恒为 `1/4`，与 `m` 无关
（顶端读数 `3/4` 与公平 `1/2` 之差）；但区分质量按 `2^{-m}` 指数衰减。 -/
theorem counter_dInf_eq (m : ℕ) :
    dInf (counterSource m) counterStudent = 1 / 4 := by
  apply le_antisymm
  · rw [dInf_le_iff]
    rintro x q _
    fin_cases q
    simp only [pairErr, counterSource, counterStudent, Fin.val_zero, sub_zero]
    split_ifs with hx <;> norm_num
  · have htop : JointReach (counterSource m) counterStudent (⟨m, by omega⟩ : Fin (m + 1)) 0 :=
      ⟨List.replicate m 1, counter_top_reachable m, counterStudent_run _⟩
    have h := pairErr_le_dInf (S := counterSource m) (T := counterStudent) htop
    norm_num [pairErr, counterSource, counterStudent] at h ⊢
    exact h

/-- 反例的可达状态读数都以 `1/2` 为基准：最小发射概率是常数 `1/2`，
不随 `m` 变小（"只把最小发射概率换成常数"救不了多项式界）。 -/
theorem counter_read_range (m : ℕ) (x : Fin (m + 1)) :
    (1 / 2 : ℚ) ≤ (counterSource m).read x ∧ (counterSource m).read x ≤ 3 / 4 := by
  simp only [counterSource]
  split_ifs <;> norm_num

/-- **R8（有限词部分，链式版）**：真机最小发射概率 `α > 0`、最小分离读数差 `γ > 0`；
`L` 是 `ln 2` 的正有理占位。给定题书 R8 的有限词下界
`E_T ≥ 2α^{nr−1}/(T ln 2) · d∞²`（由"最短到达词长度 ≤ nr−1"的计数与二元 Pinsker 给出，
这里作为**显式假设**隔离），则 `E_T` 足够小时 `2·d∞ < γ`，从而落入 R1 的结构满射范围。

注意：这不是实用样本保证——`E_T` 必须是**真实期望**（真实前缀分布 + 真实词喂学生）。 -/
theorem r8_kappa_bound
    (S : Source X A) (Tm : Student Q A) (α γ L ET : ℚ) (Tlen : ℕ)
    (hα : 0 < α) (hγ : 0 < γ) (hL : 0 < L) (hT : 0 < Tlen)
    (hPinsker :
      (2 * α ^ (Fintype.card X * Fintype.card Q - 1) / ((Tlen : ℚ) * L)) * (dInf S Tm) ^ 2
        ≤ ET)
    (hsmall :
      ET < α ^ (Fintype.card X * Fintype.card Q - 1) * γ ^ 2 / (2 * (Tlen : ℚ) * L)) :
    2 * dInf S Tm < γ := by
  have hk : 0 < α ^ (Fintype.card X * Fintype.card Q - 1) := pow_pos hα _
  have hTL : 0 < (Tlen : ℚ) * L := by positivity
  have hTL2 : 0 < 2 * (Tlen : ℚ) * L := by positivity
  -- 步骤 1：把下界乘成分母形式
  have h1 : 2 * α ^ (Fintype.card X * Fintype.card Q - 1) * (dInf S Tm) ^ 2
      ≤ ET * ((Tlen : ℚ) * L) := by
    have h := hPinsker
    rw [div_mul_eq_mul_div] at h
    exact (div_le_iff₀ hTL).mp h
  -- 步骤 2：把小量条件乘成分母形式
  have h2 : ET * (2 * (Tlen : ℚ) * L)
      < α ^ (Fintype.card X * Fintype.card Q - 1) * γ ^ 2 := by
    have h := mul_lt_mul_of_pos_right hsmall hTL2
    field_simp at h
    linarith
  -- 合并：4 α^k d² < α^k γ²，消去 α^k
  have h3 : 4 * α ^ (Fintype.card X * Fintype.card Q - 1) * (dInf S Tm) ^ 2
      < α ^ (Fintype.card X * Fintype.card Q - 1) * γ ^ 2 := by
    nlinarith [h1, h2]
  have h4 : α ^ (Fintype.card X * Fintype.card Q - 1) * (2 * (dInf S Tm) ^ 2)
      < α ^ (Fintype.card X * Fintype.card Q - 1) * (γ ^ 2 / 2) := by
    nlinarith [h3]
  have h5 : 2 * (dInf S Tm) ^ 2 < γ ^ 2 / 2 :=
    (mul_lt_mul_iff_of_pos_left hk).mp h4
  have h6 : (dInf S Tm) ^ 2 < (γ / 2) ^ 2 := by
    rw [div_pow]
    nlinarith [h5]
  have hd : 0 ≤ dInf S Tm := dInf_nonneg S Tm
  have hγ2 : 0 < γ / 2 := by linarith
  have habs : |dInf S Tm| < |γ / 2| := (sq_lt_sq).mp h6
  rw [abs_of_nonneg hd, abs_of_pos hγ2] at habs
  linarith

/-- **R8 的结构结论**：在有限词下界与 `E_T` 足够小的条件下，得到 R1 的唯一结构满射。 -/
theorem r8_kappa_bound_surjection
    (S : Source X A) (Tm : Student Q A) (α γ L ET : ℚ) (Tlen : ℕ)
    (hα : 0 < α) (hγ : 0 < γ) (hL : 0 < L) (hT : 0 < Tlen)
    (hS : ∀ x : X, ∃ h : List A, S.run h = x)
    (hTq : ∀ q : Q, ∃ h : List A, Tm.run h = q)
    (hPinsker :
      (2 * α ^ (Fintype.card X * Fintype.card Q - 1) / ((Tlen : ℚ) * L)) * (dInf S Tm) ^ 2
        ≤ ET)
    (hsmall :
      ET < α ^ (Fintype.card X * Fintype.card Q - 1) * γ ^ 2 / (2 * (Tlen : ℚ) * L))
    (hSep : ∀ x y : X, x ≠ y →
      ∃ w : List A, γ ≤ |S.read (S.runFrom x w) - S.read (S.runFrom y w)|) :
    ∃! π : Q → X, π Tm.q0 = S.x0 ∧
      (∀ (q : Q) (a : A), π (Tm.step q a) = S.step (π q) a) ∧
      Function.Surjective π ∧
      (∀ q : Q, |Tm.read q - S.read (π q)| ≤ dInf S Tm) :=
  factor_of_twice_dInf_lt_gap S Tm (dInf S Tm) γ hS hTq le_rfl hSep
    (r8_kappa_bound S Tm α γ L ET Tlen hα hγ hL hT hPinsker hsmall)

end R8

/-! ## R8b　完整推导（一）：最短到达词（鸽巢）与词概率下界 -/

open scoped BigOperators

section R8full

variable {A X Q : Type}

/-- 词 `w` 的第 `k` 个前缀之后的联合状态对（含空词，`k = 0`）。 -/
def prefixPair (S : Source X A) (Tm : Student Q A) (w : List A) (k : ℕ) : X × Q :=
  (S.runFrom S.x0 (w.take k), Tm.runFrom Tm.q0 (w.take k))

/-- **R8 步骤 1（鸽巢）**：每个联合可达状态对都有长度 ≤ `|X|·|Q| − 1` 的到达词。
证明：取最短到达词；若长度 ≥ `|X|·|Q|`，则 `|X|·|Q|+1` 个前缀对落在 `|X|·|Q|` 个可能对里，
必有两处相同；把中间一段删掉仍到达同一对且更短，矛盾。 -/
theorem exists_short_arrival [Fintype X] [Fintype Q] [Fintype A]
    {S : Source X A} {Tm : Student Q A} {x : X} {q : Q} (h : JointReach S Tm x q) :
    ∃ w : List A, w.length ≤ Fintype.card X * Fintype.card Q - 1 ∧
      S.runFrom S.x0 w = x ∧ Tm.runFrom Tm.q0 w = q := by
  classical
  set P : ℕ → Prop := fun n => ∃ w : List A, w.length = n ∧
    S.runFrom S.x0 w = x ∧ Tm.runFrom Tm.q0 w = q with hP
  have hex : ∃ n, P n := by
    obtain ⟨w, hw1, hw2⟩ := h
    exact ⟨w.length, w, rfl, hw1, hw2⟩
  obtain ⟨w, hlen, hwx, hwq⟩ := Nat.find_spec hex
  have hpos : 0 < Fintype.card X * Fintype.card Q :=
    Nat.mul_pos (Fintype.card_pos_iff.mpr ⟨S.x0⟩) (Fintype.card_pos_iff.mpr ⟨Tm.q0⟩)
  have hmain : Nat.find hex ≤ Fintype.card X * Fintype.card Q - 1 := by
    by_contra hcon
    push Not at hcon
    have hLge : Fintype.card X * Fintype.card Q ≤ Nat.find hex := by omega
    let g : Fin (Fintype.card X * Fintype.card Q + 1) → X × Q :=
      fun i => prefixPair S Tm w i.val
    have hg : ¬ Function.Injective g := by
      intro hinj
      have hle := Fintype.card_le_of_injective g hinj
      simp only [Fintype.card_fin, Fintype.card_prod] at hle
      omega
    have hg' : ∃ i j, g i = g j ∧ i ≠ j := by
      have hg2 := hg
      unfold Function.Injective at hg2
      push Not at hg2
      exact hg2
    obtain ⟨i, j, hfeq, hij⟩ := hg'
    have hne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
    have hiL : i.val ≤ Nat.find hex := by have := i.isLt; omega
    have hjL : j.val ≤ Nat.find hex := by have := j.isLt; omega
    have hxij : S.runFrom S.x0 (w.take i.val) = S.runFrom S.x0 (w.take j.val) :=
      congrArg Prod.fst hfeq
    have hqij : Tm.runFrom Tm.q0 (w.take i.val) = Tm.runFrom Tm.q0 (w.take j.val) :=
      congrArg Prod.snd hfeq
    have hcut : ∀ (a b : ℕ), a < b → b ≤ Nat.find hex →
        S.runFrom S.x0 (w.take a) = S.runFrom S.x0 (w.take b) →
        Tm.runFrom Tm.q0 (w.take a) = Tm.runFrom Tm.q0 (w.take b) → False := by
      intro a b hab hbL hxab hqab
      have haL : a ≤ Nat.find hex := by omega
      have htake_a : (w.take a).length = a := by rw [List.length_take]; omega
      have hdrop_b : (w.drop b).length = Nat.find hex - b := by
        rw [List.length_drop, hlen]
      have hw'_len : ((w.take a) ++ (w.drop b)).length = a + (Nat.find hex - b) := by
        rw [List.length_append, htake_a, hdrop_b]
      have hw'_short : ((w.take a) ++ (w.drop b)).length < Nat.find hex := by omega
      have hsrc : S.runFrom S.x0 ((w.take a) ++ (w.drop b)) = x := by
        calc S.runFrom S.x0 ((w.take a) ++ (w.drop b))
            = S.runFrom (S.runFrom S.x0 (w.take a)) (w.drop b) :=
                Source.runFrom_append S S.x0 (w.take a) (w.drop b)
          _ = S.runFrom (S.runFrom S.x0 (w.take b)) (w.drop b) := by rw [hxab]
          _ = S.runFrom S.x0 ((w.take b) ++ (w.drop b)) := (Source.runFrom_append S S.x0 (w.take b) (w.drop b)).symm
          _ = S.runFrom S.x0 w := by rw [List.take_append_drop]
          _ = x := hwx
      have hstu : Tm.runFrom Tm.q0 ((w.take a) ++ (w.drop b)) = q := by
        calc Tm.runFrom Tm.q0 ((w.take a) ++ (w.drop b))
            = Tm.runFrom (Tm.runFrom Tm.q0 (w.take a)) (w.drop b) :=
                Student.runFrom_append Tm Tm.q0 (w.take a) (w.drop b)
          _ = Tm.runFrom (Tm.runFrom Tm.q0 (w.take b)) (w.drop b) := by rw [hqab]
          _ = Tm.runFrom Tm.q0 ((w.take b) ++ (w.drop b)) := (Student.runFrom_append Tm Tm.q0 (w.take b) (w.drop b)).symm
          _ = Tm.runFrom Tm.q0 w := by rw [List.take_append_drop]
          _ = q := hwq
      exact Nat.find_min hex hw'_short ⟨_, rfl, hsrc, hstu⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcut i.val j.val hlt hjL hxij hqij
    · exact hcut j.val i.val hgt hiL hxij.symm hqij.symm
  exact ⟨w, by rw [hlen]; exact hmain, hwx, hwq⟩

/-- 真实概率非负（读数在 `[0,1]` 内时）。 -/
theorem probFrom_nonneg {S : Source X (Fin 2)} (hread : ∀ x : X, 0 ≤ S.read x ∧ S.read x ≤ 1) :
    ∀ (x : X) (w : List (Fin 2)), 0 ≤ S.probFrom x w
  | x, [] => by simp [Source.probFrom]
  | x, a :: l => by
      rw [Source.probFrom_cons]
      refine mul_nonneg ?_ (probFrom_nonneg hread (S.step x a) l)
      split_ifs with ha
      · exact (hread x).1
      · linarith [(hread x).2]

/-- **R8 步骤 2**：每个词的真实概率 ≥ `α^{词长}`（只要每一步的发射概率都 ≥ `α`）。 -/
theorem word_prob_ge {S : Source X (Fin 2)} (α : ℚ) (hα : 0 < α)
    (hemit : ∀ x : X, α ≤ S.read x ∧ S.read x ≤ 1 - α) :
    ∀ (x : X) (w : List (Fin 2)), α ^ w.length ≤ S.probFrom x w
  | x, [] => by simp [Source.probFrom]
  | x, a :: l => by
      rw [Source.probFrom_cons, List.length_cons, pow_succ']
      have hread1 : S.read x ≤ 1 := by linarith [(hemit x).2, hα]
      have hread0 : 0 ≤ S.read x := by linarith [(hemit x).1, hα]
      have hfac : α ≤ (if a = 1 then S.read x else 1 - S.read x) := by
        split_ifs with ha
        · exact (hemit x).1
        · linarith [(hemit x).2]
      have hfac0 : 0 ≤ (if a = 1 then S.read x else 1 - S.read x) := by
        split_ifs with ha
        · exact hread0
        · linarith [hread1]
      have hprev := word_prob_ge α hα hemit (S.step x a) l
      exact mul_le_mul hfac hprev (pow_nonneg (le_of_lt hα) _) hfac0

/-- `log x ≥ 1 − 1/x`（`x > 0`），由 `log (1/x) ≤ 1/x − 1` 与 `log_inv` 得到。 -/
theorem log_ge_one_sub_inv {x : ℝ} (hx : 0 < x) : 1 - 1 / x ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  simp only [one_div] at h ⊢
  linarith

/-- 二元 Bernoulli 的 KL 散度（自然对数）：`p` 是真实发 `1` 的概率、`q` 是学生的预测。 -/
noncomputable def bernKL (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-- KL 非负（`p, q ∈ (0,1)`），初等证明（不经 Pinsker）。 -/
theorem bernKL_nonneg {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ bernKL p q := by
  have hxp : 0 < p / q := by positivity
  have hxq : 0 < (1 - p) / (1 - q) := by positivity
  have h1 : 1 - 1 / (p / q) ≤ Real.log (p / q) := log_ge_one_sub_inv hxp
  have h2 : 1 - 1 / ((1 - p) / (1 - q)) ≤ Real.log ((1 - p) / (1 - q)) :=
    log_ge_one_sub_inv hxq
  have hA : p * (1 - 1 / (p / q)) ≤ p * Real.log (p / q) :=
    mul_le_mul_of_nonneg_left h1 (le_of_lt hp0)
  have hB : (1 - p) * (1 - 1 / ((1 - p) / (1 - q)))
      ≤ (1 - p) * Real.log ((1 - p) / (1 - q)) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have hAeq : p * (1 - 1 / (p / q)) = p - q := by
    have hq0' : q ≠ 0 := ne_of_gt hq0
    have hp0' : p ≠ 0 := ne_of_gt hp0
    field_simp
  have hBeq : (1 - p) * (1 - 1 / ((1 - p) / (1 - q))) = q - p := by
    have h1p : (1 - p) ≠ 0 := by linarith
    have h1q : (1 - q) ≠ 0 := by linarith
    field_simp
    ring
  unfold bernKL
  linarith

/-- 补变换：把 `p,q` 换成 `1-p,1-q` 不改变 KL。 -/
theorem bernKL_compl (p q : ℝ) : bernKL (1 - p) (1 - q) = bernKL p q := by
  unfold bernKL
  have h1 : 1 - (1 - p) = p := by ring
  have h2 : 1 - (1 - q) = q := by ring
  rw [h1, h2]
  ring

/-- 辅助导数公式：`t ↦ log (t / q)` 的导数。 -/
theorem aux_log_div (x q : ℝ) (hx : x ≠ 0) (hq : q ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log (t / q)) (1 / x) x := by
  have h1 : HasDerivAt (fun t : ℝ => t / q) (1 / q) x := (hasDerivAt_id x).div_const q
  have h2 : HasDerivAt (fun t : ℝ => Real.log (t / q)) ((1 / q) / (x / q)) x :=
    h1.log (div_ne_zero hx hq)
  convert h2 using 1
  field_simp

/-- 辅助导数公式：`t ↦ log ((1 - t) / (1 - q))` 的导数。 -/
theorem aux_log_one_sub (x q : ℝ) (h1x : 1 - x ≠ 0) (h1q : 1 - q ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log ((1 - t) / (1 - q))) (-(1 / (1 - x))) x := by
  have h1 : HasDerivAt (fun t : ℝ => (1 - t) / (1 - q)) ((-1) / (1 - q)) x := by
    have hlin : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    exact hlin.div_const (1 - q)
  have h2 : HasDerivAt (fun t : ℝ => Real.log ((1 - t) / (1 - q)))
      (((-1) / (1 - q)) / ((1 - x) / (1 - q))) x :=
    h1.log (div_ne_zero h1x h1q)
  convert h2 using 1
  field_simp

/-- 当 `q < p` 时的二元 Pinsker 不等式。

证明思路：令 `φ(t) = bernKL t q - 2 (t-q)^2`，则 `φ(q) = 0`，
`φ'(t) = log (t/q) - log ((1-t)/(1-q)) - 4 (t-q)`，
`φ''(t) = 1/(t(1-t)) - 4 = (2t-1)^2/(t(1-t)) ≥ 0` 于 `(0,1)`。
故 `φ'` 在 `[q,p]` 上单调不减，由 `φ'(q) = 0` 得 `φ' ≥ 0`，
再得 `φ` 在 `[q,p]` 上单调不减，于是 `φ(p) ≥ φ(q) = 0`。 -/
theorem bernKL_ge_of_lt (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (h : q < p) : 2 * (p - q) ^ 2 ≤ bernKL p q := by
  have hqne : q ≠ 0 := ne_of_gt hq0
  have h1qne : 1 - q ≠ 0 := by linarith
  let g1 : ℝ → ℝ := fun t => Real.log (t / q)
  let g2 : ℝ → ℝ := fun t => Real.log ((1 - t) / (1 - q))
  let F : ℝ → ℝ := (fun t : ℝ => t) * g1 + (fun t : ℝ => 1 - t) * g2
  let dF : ℝ → ℝ := fun x =>
    (1 * g1 x + id x * (1 / x)) + ((-1) * g2 x + (1 - x) * (-(1 / (1 - x))))
  let Sq : ℝ → ℝ := (fun t : ℝ => t - q) * fun y => 2 * (id y - q)
  let dSq : ℝ → ℝ := fun x => 1 * (2 * (id x - q)) + (x - q) * (2 * 1)
  let G : ℝ → ℝ := F - Sq
  let dG : ℝ → ℝ := fun x => dF x - dSq x
  let L : ℝ → ℝ := (fun t : ℝ => t - q) * fun _ => (4 : ℝ)
  let dL : ℝ → ℝ := fun x => 1 * 4 + (x - q) * 0
  let dGc : ℝ → ℝ := g1 - g2 - L
  let ddGc : ℝ → ℝ := fun x => (1 / x - (-(1 / (1 - x)))) - dL x
  have hg1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g1 (1 / x) x := by
    intro x hx
    exact aux_log_div x q (ne_of_gt hx.1) hqne
  have hg2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g2 (-(1 / (1 - x))) x := by
    intro x hx
    exact aux_log_one_sub x q (by linarith [hx.2]) h1qne
  have hderiv_F : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (dF x) x := by
    intro x hx
    have hl1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have hl2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    exact (hl1.mul (hg1 x hx)).add (hl2.mul (hg2 x hx))
  have hderiv_Sq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Sq (dSq x) x := by
    intro x hx
    have hl1 : HasDerivAt (fun t : ℝ => t - q) 1 x := (hasDerivAt_id x).sub_const q
    have hl2 : HasDerivAt (fun y : ℝ => 2 * (id y - q)) (2 * 1) x :=
      ((hasDerivAt_id x).sub_const q).const_mul 2
    exact hl1.mul hl2
  have hderiv_G : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G (dG x) x := by
    intro x hx
    exact (hderiv_F x hx).sub (hderiv_Sq x hx)
  have hderiv_L : ∀ x, HasDerivAt L (dL x) x := by
    intro x
    have hl1 : HasDerivAt (fun t : ℝ => t - q) 1 x := (hasDerivAt_id x).sub_const q
    have hl2 : HasDerivAt (fun _ : ℝ => (4 : ℝ)) 0 x := hasDerivAt_const (x := x) (c := (4 : ℝ))
    exact hl1.mul hl2
  have hderiv_dGc : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt dGc (ddGc x) x := by
    intro x hx
    exact ((hg1 x hx).sub (hg2 x hx)).sub (hderiv_L x)
  have hcont_G : ContinuousOn G (Set.Icc q p) := by
    intro x hx
    have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hx.1, hq0], by linarith [hx.2, hp1]⟩
    exact ((hderiv_G x hx01).continuousAt).continuousWithinAt
  have hcont_dGc : ContinuousOn dGc (Set.Icc q p) := by
    intro x hx
    have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hx.1, hq0], by linarith [hx.2, hp1]⟩
    exact ((hderiv_dGc x hx01).continuousAt).continuousWithinAt
  have hddGc_nonneg : ∀ x ∈ Set.Ioo q p, 0 ≤ ddGc x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1, hq0]
    have h1x0 : 0 < 1 - x := by linarith [hx.2, hp1]
    have hval : ddGc x = 1 / x + 1 / (1 - x) - 4 := by
      dsimp only [ddGc, dL]
      ring
    rw [hval]
    have hid : 1 / x + 1 / (1 - x) - 4 = (2 * x - 1) ^ 2 / (x * (1 - x)) := by
      field_simp
      ring
    rw [hid]
    positivity
  have hmono_dGc : MonotoneOn dGc (Set.Icc q p) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f := dGc) (f' := ddGc) (convex_Icc q p)
      hcont_dGc ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx ⊢
      have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hx.1, hq0], by linarith [hx.2, hp1]⟩
      exact (hderiv_dGc x hx01).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact hddGc_nonneg x hx
  have hqmem : q ∈ Set.Icc q p := ⟨le_rfl, le_of_lt h⟩
  have hdGcq : dGc q = 0 := by
    simp only [dGc, g1, g2, L, Pi.sub_apply, Pi.mul_apply]
    rw [div_self hqne, div_self h1qne, Real.log_one]
    ring
  have hdGc_ge : ∀ x ∈ Set.Icc q p, 0 ≤ dGc x := by
    intro x hx
    have hle := hmono_dGc hqmem hx hx.1
    rw [hdGcq] at hle
    exact hle
  have hdG_ge : ∀ x ∈ Set.Ioo q p, 0 ≤ dG x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1, hq0]
    have h1x0 : 1 - x ≠ 0 := by linarith [hx.2, hp1]
    have e1 : 1 * g1 x + id x * (1 / x) = g1 x + 1 := by
      dsimp only [g1]
      have hx : id x * (1 / x) = 1 := by
        rw [id_eq, one_div, mul_inv_cancel₀ hx0]
      rw [one_mul, hx]
    have e2 : (-1) * g2 x + (1 - x) * (-(1 / (1 - x))) = -g2 x - 1 := by
      dsimp only [g2]
      have h : (1 - x) * (-(1 / (1 - x))) = -1 := by
        rw [one_div, mul_neg, mul_inv_cancel₀ h1x0]
      rw [h]
      ring
    have e3 : dSq x = 4 * (x - q) := by
      dsimp only [dSq]
      simp only [id_eq]
      ring
    have hval : dG x = dGc x := by
      dsimp only [dG, dF, dGc, L]
      rw [e1, e2, e3]
      simp only [Pi.sub_apply, Pi.mul_apply]
      ring
    rw [hval]
    exact hdGc_ge x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  have hmono_G : MonotoneOn G (Set.Icc q p) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f := G) (f' := dG) (convex_Icc q p)
      hcont_G ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx ⊢
      have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hx.1, hq0], by linarith [hx.2, hp1]⟩
      exact (hderiv_G x hx01).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact hdG_ge x hx
  have hpmem : p ∈ Set.Icc q p := ⟨le_of_lt h, le_rfl⟩
  have hmono := hmono_G hqmem hpmem (le_of_lt h)
  have hGq : G q = 0 := by
    simp only [G, F, Sq, g1, g2, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, id_eq]
    rw [div_self hqne, div_self h1qne, Real.log_one]
    ring
  have hvalG : G p = bernKL p q - 2 * (p - q) ^ 2 := by
    simp only [G, F, Sq, g1, g2, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, id_eq]
    unfold bernKL
    ring
  rw [hGq] at hmono
  rw [hvalG] at hmono
  linarith

/-- 二元 Pinsker 不等式（常数 2，自然对数）：`KL(p‖q) ≥ 2(p−q)²`。 -/
theorem binary_pinsker (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤ bernKL p q := by
  rcases lt_trichotomy p q with hlt | heq | hgt
  · have h := bernKL_ge_of_lt (1 - p) (1 - q) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
    calc 2 * (p - q) ^ 2 = 2 * ((1 - p) - (1 - q)) ^ 2 := by ring
      _ ≤ bernKL (1 - p) (1 - q) := h
      _ = bernKL p q := bernKL_compl p q
  · rw [heq]
    have hkl : bernKL q q = 0 := by
      unfold bernKL
      rw [div_self (ne_of_gt hq0), div_self (by linarith : 1 - q ≠ 0), Real.log_one]
      ring
    rw [hkl]
    simp
  · exact bernKL_ge_of_lt p q hp0 hp1 hq0 hq1 hgt

/-- 第 `t` 步、词编号 `v : Fin t → Fin 2` 的条件 KL 项（按真实概率加权，自然对数）。 -/
noncomputable def klTerm [Fintype X] [Fintype Q]
    (S : Source X (Fin 2)) (Tm : Student Q (Fin 2)) (t : ℕ) (v : Fin t → Fin 2) : ℝ :=
  ((S.probFrom S.x0 (List.ofFn v) : ℚ) : ℝ) *
    bernKL ((S.read (S.runFrom S.x0 (List.ofFn v)) : ℚ) : ℝ)
           ((Tm.read (Tm.runFrom Tm.q0 (List.ofFn v)) : ℚ) : ℝ)

/-- 第 `t` 步的条件 KL 期望（长度 `t` 的全部词按真实概率求和）。 -/
noncomputable def innerKL [Fintype X] [Fintype Q]
    (S : Source X (Fin 2)) (Tm : Student Q (Fin 2)) (t : ℕ) : ℝ :=
  (Finset.univ : Finset (Fin t → Fin 2)).sum (fun v => klTerm S Tm t v)

/-- 长 `T` 串的**平均条件 KL**（真实期望，自然对数）：`(1/T) Σ_{t<T} E[KL_t]`。
这是真实期望（真实词概率加权），不是样本估计、也不是自然频率。 -/
noncomputable def meanCondKL [Fintype X] [Fintype Q]
    (S : Source X (Fin 2)) (Tm : Student Q (Fin 2)) (T : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * (Finset.range T).sum (fun t => innerKL S Tm t)

/-- **R8 步骤 5（条件 KL 下界）**：若二元 Pinsker 不等式（常数 2）成立，则平均条件 KL
满足 `E_T ≥ 2α^{|X||Q|−1} d∞² / T`。证明用"最短到达词长度 ≤ |X||Q|−1"（鸽巢）、
"该词真实概率 ≥ α^{长度}"与 Pinsker。先对一般的 `hKL` 证，便于与 Pinsker 的证明解耦。 -/
theorem meanCondKL_ge_of_pinsker [Fintype X] [Fintype Q]
    (hKL : ∀ p q : ℝ, 0 < p → p < 1 → 0 < q → q < 1 → 2 * (p - q) ^ 2 ≤ bernKL p q)
    (S : Source X (Fin 2)) (Tm : Student Q (Fin 2))
    (α : ℚ) (hα0 : 0 < α)
    (hemit : ∀ x : X, α ≤ S.read x ∧ S.read x ≤ 1 - α)
    (hqint : ∀ q : Q, 0 < Tm.read q ∧ Tm.read q < 1)
    (T : ℕ) (hT : Fintype.card X * Fintype.card Q ≤ T) :
    2 * ((α : ℝ)) ^ (Fintype.card X * Fintype.card Q - 1) *
        (((dInf S Tm : ℚ) : ℝ)) ^ 2 / (T : ℝ) ≤ meanCondKL S Tm T := by
  classical
  have hread01 : ∀ x : X, 0 ≤ S.read x ∧ S.read x ≤ 1 := by
    intro x
    exact ⟨by linarith [(hemit x).1, hα0], by linarith [(hemit x).2, hα0]⟩
  have hSRint : ∀ x : X, 0 < ((S.read x : ℚ) : ℝ) ∧ ((S.read x : ℚ) : ℝ) < 1 := by
    intro x
    constructor
    · exact_mod_cast lt_of_lt_of_le hα0 (hemit x).1
    · have hα0R : (0 : ℝ) < ((α : ℚ) : ℝ) := by exact_mod_cast hα0
      have h2 : ((S.read x : ℚ) : ℝ) ≤ ((1 - α : ℚ) : ℝ) := by exact_mod_cast (hemit x).2
      push_cast at h2
      linarith
  have hTmint : ∀ q : Q, 0 < ((Tm.read q : ℚ) : ℝ) ∧ ((Tm.read q : ℚ) : ℝ) < 1 := by
    intro q
    exact ⟨by exact_mod_cast (hqint q).1, by exact_mod_cast (hqint q).2⟩
  -- 达到 d∞ 的联合可达对
  obtain ⟨pstar, hpmem, hpsup⟩ :=
    Finset.exists_mem_eq_sup' (reachablePairs_nonempty S Tm) (pairErr S Tm)
  have hstar : JointReach S Tm pstar.1 pstar.2 := mem_reachablePairs.mp hpmem
  have hdEq : ((dInf S Tm : ℚ) : ℝ)
      = |((S.read pstar.1 : ℚ) : ℝ) - ((Tm.read pstar.2 : ℚ) : ℝ)| := by
    have h1 : ((pairErr S Tm pstar : ℚ) : ℝ)
        = |((S.read pstar.1 : ℚ) : ℝ) - ((Tm.read pstar.2 : ℚ) : ℝ)| := by
      unfold pairErr
      rw [Rat.cast_abs]
      push_cast
      rfl
    unfold dInf
    rw [hpsup]
    exact h1
  have hpins : 2 * (((S.read pstar.1 : ℚ) : ℝ) - ((Tm.read pstar.2 : ℚ) : ℝ)) ^ 2
      ≤ bernKL ((S.read pstar.1 : ℚ) : ℝ) ((Tm.read pstar.2 : ℚ) : ℝ) :=
    hKL _ _ (hSRint _).1 (hSRint _).2 (hTmint _).1 (hTmint _).2
  -- 短到达词及其概率下界
  obtain ⟨h, hlen_le, hx, hq⟩ := exists_short_arrival hstar
  have hnrpos : 0 < Fintype.card X * Fintype.card Q :=
    Nat.mul_pos (Fintype.card_pos_iff.mpr ⟨S.x0⟩) (Fintype.card_pos_iff.mpr ⟨Tm.q0⟩)
  have hkT : h.length < T := by
    have h1 : Fintype.card X * Fintype.card Q - 1 < Fintype.card X * Fintype.card Q :=
      Nat.sub_lt hnrpos (by norm_num)
    omega
  have hαle1 : α ≤ 1 := by linarith [(hemit S.x0).1, (hemit S.x0).2]
  have hprob : α ^ (Fintype.card X * Fintype.card Q - 1) ≤ S.probFrom S.x0 h :=
    le_trans (pow_le_pow_of_le_one (le_of_lt hα0) hαle1 hlen_le)
      (word_prob_ge α hα0 hemit S.x0 h)
  have hprobR : ((α : ℝ)) ^ (Fintype.card X * Fintype.card Q - 1)
      ≤ ((S.probFrom S.x0 h : ℚ) : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hprob
    push_cast at h
    exact h
  -- 单点项

  have hterm_nonneg : ∀ (t : ℕ) (v : Fin t → Fin 2), 0 ≤ klTerm S Tm t v := by
    intro t v
    apply mul_nonneg
    · exact_mod_cast probFrom_nonneg hread01 S.x0 (List.ofFn v)
    · have h1 := hKL ((S.read (S.runFrom S.x0 (List.ofFn v)) : ℚ) : ℝ)
          ((Tm.read (Tm.runFrom Tm.q0 (List.ofFn v)) : ℚ) : ℝ)
          (hSRint (S.runFrom S.x0 (List.ofFn v))).1
          (hSRint (S.runFrom S.x0 (List.ofFn v))).2
          (hTmint (Tm.runFrom Tm.q0 (List.ofFn v))).1
          (hTmint (Tm.runFrom Tm.q0 (List.ofFn v))).2
      nlinarith [sq_nonneg (((S.read (S.runFrom S.x0 (List.ofFn v)) : ℚ) : ℝ)
        - ((Tm.read (Tm.runFrom Tm.q0 (List.ofFn v)) : ℚ) : ℝ))]
  let v0 : Fin h.length → Fin 2 := fun i => h.get i
  have hv0 : List.ofFn v0 = h := List.ofFn_get h
  have hterm_v0 : klTerm S Tm h.length v0
      = ((S.probFrom S.x0 h : ℚ) : ℝ) *
          bernKL ((S.read pstar.1 : ℚ) : ℝ) ((Tm.read pstar.2 : ℚ) : ℝ) := by
    simp only [klTerm, hv0, hx, hq]
  have hterm_ge : ((α : ℝ)) ^ (Fintype.card X * Fintype.card Q - 1) * 2 *
        (((dInf S Tm : ℚ) : ℝ)) ^ 2 ≤ klTerm S Tm h.length v0 := by
    rw [hterm_v0]
    have hd2 : (((dInf S Tm : ℚ) : ℝ)) ^ 2
        = (((S.read pstar.1 : ℚ) : ℝ) - ((Tm.read pstar.2 : ℚ) : ℝ)) ^ 2 := by
      rw [hdEq, sq_abs]
    have hnn : 0 ≤ 2 * (((S.read pstar.1 : ℚ) : ℝ) - ((Tm.read pstar.2 : ℚ) : ℝ)) ^ 2 := by
      positivity
    have hprobRnn : 0 ≤ ((S.probFrom S.x0 h : ℚ) : ℝ) := by
      exact_mod_cast probFrom_nonneg hread01 S.x0 h
    have hmul := mul_le_mul hprobR hpins hnn hprobRnn
    rw [hd2]
    calc ((α : ℝ)) ^ (Fintype.card X * Fintype.card Q - 1) * 2 *
          (((S.read pstar.1 : ℚ) : ℝ) - ((Tm.read pstar.2 : ℚ) : ℝ)) ^ 2
        = ((α : ℝ)) ^ (Fintype.card X * Fintype.card Q - 1) *
          (2 * (((S.read pstar.1 : ℚ) : ℝ) - ((Tm.read pstar.2 : ℚ) : ℝ)) ^ 2) := by ring
      _ ≤ _ := hmul
  -- 第 |h| 步的内和 ≥ 该项
  have hinner : ((α : ℝ)) ^ (Fintype.card X * Fintype.card Q - 1) * 2 *
        (((dInf S Tm : ℚ) : ℝ)) ^ 2
      ≤ (Finset.univ : Finset (Fin h.length → Fin 2)).sum (fun v => klTerm S Tm h.length v) :=
    le_trans hterm_ge
      (Finset.single_le_sum (fun i _ => hterm_nonneg h.length i) (Finset.mem_univ v0))
  -- 总双和 ≥ 第 |h| 步
  have htotal : ((α : ℝ)) ^ (Fintype.card X * Fintype.card Q - 1) * 2 *
        (((dInf S Tm : ℚ) : ℝ)) ^ 2
      ≤ (Finset.range T).sum (fun t =>
          (Finset.univ : Finset (Fin t → Fin 2)).sum (fun v => klTerm S Tm t v)) := by
    have hnonneg : ∀ t ∈ Finset.range T,
        0 ≤ (Finset.univ : Finset (Fin t → Fin 2)).sum (fun v => klTerm S Tm t v) :=
      fun t _ => Finset.sum_nonneg (fun v _ => hterm_nonneg t v)
    exact le_trans hinner
      (Finset.single_le_sum hnonneg (Finset.mem_range.mpr hkT))
  have hTpos : (0 : ℝ) < (T : ℝ) := by
    have : 0 < T := lt_of_lt_of_le hnrpos hT
    exact_mod_cast this
  unfold meanCondKL
  have hmul := mul_le_mul_of_nonneg_left htotal (le_of_lt (inv_pos.mpr hTpos))
  calc 2 * ((α : ℝ)) ^ (Fintype.card X * Fintype.card Q - 1) *
        (((dInf S Tm : ℚ) : ℝ)) ^ 2 / (T : ℝ)
      = (T : ℝ)⁻¹ * (((α : ℝ)) ^ (Fintype.card X * Fintype.card Q - 1) * 2 *
          (((dInf S Tm : ℚ) : ℝ)) ^ 2) := by ring
    _ ≤ (T : ℝ)⁻¹ * (Finset.range T).sum (fun t =>
          (Finset.univ : Finset (Fin t → Fin 2)).sum (fun v => klTerm S Tm t v)) := hmul
    _ = _ := rfl

/-- **R8（完整版，条件于二元 Pinsker）**：真机 `n` 态、学生 `r` 态，真机发射概率在
`[α,1−α]`（`α>0`），学生预测概率在 `(0,1)` 内；`T ≥ nr`。若**真实期望**的平均条件 KL
满足 `E_T < α^{nr−1}γ²/(2T)`（自然对数单位），则 `2 d∞ < γ`，即落入 R1 的结构满射范围。
`hKL` 是二元 Pinsker 不等式（下面用 `binary_pinsker` 实例化，届时无需任何假设）。 -/
theorem r8_kappa_bound_full_of_pinsker [Fintype X] [Fintype Q]
    (hKL : ∀ p q : ℝ, 0 < p → p < 1 → 0 < q → q < 1 → 2 * (p - q) ^ 2 ≤ bernKL p q)
    (S : Source X (Fin 2)) (Tm : Student Q (Fin 2))
    (α γ : ℚ) (hα0 : 0 < α) (hγ : 0 < γ)
    (hemit : ∀ x : X, α ≤ S.read x ∧ S.read x ≤ 1 - α)
    (hQpos : ∀ q : Q, 0 < Tm.read q ∧ Tm.read q < 1)
    (T : ℕ) (hT : Fintype.card X * Fintype.card Q ≤ T)
    (hsmall : meanCondKL S Tm T
      < ((α : ℝ)) ^ (Fintype.card X * Fintype.card Q - 1) * (((γ : ℚ) : ℝ)) ^ 2
          / (2 * (T : ℝ))) :
    2 * dInf S Tm < γ := by
  have hkpos : (0 : ℝ) < ((α : ℝ)) ^ (Fintype.card X * Fintype.card Q - 1) := by
    apply pow_pos
    exact_mod_cast hα0
  have hnrpos : 0 < Fintype.card X * Fintype.card Q :=
    Nat.mul_pos (Fintype.card_pos_iff.mpr ⟨S.x0⟩) (Fintype.card_pos_iff.mpr ⟨Tm.q0⟩)
  have hTpos : (0 : ℝ) < (T : ℝ) := by
    have : 0 < T := lt_of_lt_of_le hnrpos hT
    exact_mod_cast this
  have hbound := meanCondKL_ge_of_pinsker hKL S Tm α hα0 hemit hQpos T hT
  have h1 : 2 * ((α : ℝ)) ^ (Fintype.card X * Fintype.card Q - 1) *
        (((dInf S Tm : ℚ) : ℝ)) ^ 2 / (T : ℝ)
      < ((α : ℝ)) ^ (Fintype.card X * Fintype.card Q - 1) * (((γ : ℚ) : ℝ)) ^ 2
          / (2 * (T : ℝ)) := lt_of_le_of_lt hbound hsmall
  have h2 := mul_lt_mul_of_pos_right h1 (show (0 : ℝ) < 2 * (T : ℝ) by positivity)
  have h4 : 4 * (((dInf S Tm : ℚ) : ℝ)) ^ 2 < (((γ : ℚ) : ℝ)) ^ 2 := by
    have h := h2
    field_simp at h
    nlinarith [h]
  have h5 : (((dInf S Tm : ℚ) : ℝ)) ^ 2 < (((γ : ℚ) : ℝ) / 2) ^ 2 := by
    have hγ2 : (((γ : ℚ) : ℝ)) ^ 2 = (4 : ℝ) * ((((γ : ℚ) : ℝ) / 2) ^ 2) := by ring
    nlinarith [h4, hγ2]
  have hdnn : 0 ≤ ((dInf S Tm : ℚ) : ℝ) := by exact_mod_cast dInf_nonneg S Tm
  have hγpos : (0 : ℝ) < ((γ : ℚ) : ℝ) := by exact_mod_cast hγ
  have habs : |((dInf S Tm : ℚ) : ℝ)| < |(((γ : ℚ) : ℝ) / 2)| := (sq_lt_sq).mp h5
  rw [abs_of_nonneg hdnn, abs_of_pos (by linarith : (0 : ℝ) < ((γ : ℚ) : ℝ) / 2)] at habs
  have hcast : ((2 * dInf S Tm : ℚ) : ℝ) < ((γ : ℚ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hcast

/-- **R8 步骤 5（无条件机检版）**：平均条件 KL 下界
`E_T ≥ 2α^{|X||Q|−1} d∞² / T`（自然对数）。 -/
theorem meanCondKL_ge [Fintype X] [Fintype Q]
    (S : Source X (Fin 2)) (Tm : Student Q (Fin 2))
    (α : ℚ) (hα0 : 0 < α)
    (hemit : ∀ x : X, α ≤ S.read x ∧ S.read x ≤ 1 - α)
    (hqint : ∀ q : Q, 0 < Tm.read q ∧ Tm.read q < 1)
    (T : ℕ) (hT : Fintype.card X * Fintype.card Q ≤ T) :
    2 * ((α : ℝ)) ^ (Fintype.card X * Fintype.card Q - 1) *
        (((dInf S Tm : ℚ) : ℝ)) ^ 2 / (T : ℝ) ≤ meanCondKL S Tm T :=
  meanCondKL_ge_of_pinsker (fun p q hp0 hp1 hq0 hq1 => binary_pinsker p q hp0 hp1 hq0 hq1)
    S Tm α hα0 hemit hqint T hT

/-- **R8（完整版，无条件）**：真机 
 态、学生  态；真机发射概率在 `[α,1−α]`（`α>0`），
学生预测概率在 `(0,1)` 内；`T ≥ nr`。若**真实期望**的平均条件 KL 满足
`E_T < α^{nr−1}γ²/(2T)`（自然对数单位；换成 bits 即题书里多除一个 `ln 2` 的形式），
则 `2·d∞ < γ`，进入 R1 的结构满射范围。 -/
theorem r8_kappa_bound_full [Fintype X] [Fintype Q]
    (S : Source X (Fin 2)) (Tm : Student Q (Fin 2))
    (α γ : ℚ) (hα0 : 0 < α) (hγ : 0 < γ)
    (hemit : ∀ x : X, α ≤ S.read x ∧ S.read x ≤ 1 - α)
    (hQpos : ∀ q : Q, 0 < Tm.read q ∧ Tm.read q < 1)
    (T : ℕ) (hT : Fintype.card X * Fintype.card Q ≤ T)
    (hsmall : meanCondKL S Tm T
      < ((α : ℝ)) ^ (Fintype.card X * Fintype.card Q - 1) * (((γ : ℚ) : ℝ)) ^ 2
          / (2 * (T : ℝ))) :
    2 * dInf S Tm < γ :=
  r8_kappa_bound_full_of_pinsker (fun p q hp0 hp1 hq0 hq1 => binary_pinsker p q hp0 hp1 hq0 hq1)
    S Tm α γ hα0 hγ hemit hQpos T hT hsmall

/-- **R8 结构结论（完整版，无条件）**：上述条件下得到 R1 的唯一保初态、保标号满射，
读数误差 ≤ d∞。 -/
theorem r8_kappa_bound_full_surjection [Fintype X] [Fintype Q]
    (S : Source X (Fin 2)) (Tm : Student Q (Fin 2))
    (α γ : ℚ) (hα0 : 0 < α) (hγ : 0 < γ)
    (hemit : ∀ x : X, α ≤ S.read x ∧ S.read x ≤ 1 - α)
    (hQpos : ∀ q : Q, 0 < Tm.read q ∧ Tm.read q < 1)
    (T : ℕ) (hT : Fintype.card X * Fintype.card Q ≤ T)
    (hS : ∀ x : X, ∃ w : List (Fin 2), S.run w = x)
    (hTq : ∀ q : Q, ∃ w : List (Fin 2), Tm.run w = q)
    (hsmall : meanCondKL S Tm T
      < ((α : ℝ)) ^ (Fintype.card X * Fintype.card Q - 1) * (((γ : ℚ) : ℝ)) ^ 2
          / (2 * (T : ℝ)))
    (hSep : ∀ x y : X, x ≠ y →
      ∃ w : List (Fin 2), γ ≤ |S.read (S.runFrom x w) - S.read (S.runFrom y w)|) :
    ∃! π : Q → X, π Tm.q0 = S.x0 ∧
      (∀ (q : Q) (a : Fin 2), π (Tm.step q a) = S.step (π q) a) ∧
      Function.Surjective π ∧
      (∀ q : Q, |Tm.read q - S.read (π q)| ≤ dInf S Tm) :=
  factor_of_twice_dInf_lt_gap S Tm (dInf S Tm) γ hS hTq le_rfl hSep
    (r8_kappa_bound_full S Tm α γ hα0 hγ hemit hQpos T hT hsmall)
/-! ## R8c　攻击例：`m` 位连续 1 计数器的精确 `E_T` -/

section R8attack

/-- 计数器的单步码值增长不超过 1。 -/
theorem counter_step_val_le (m : ℕ) (x : Fin (m + 1)) (a : Fin 2) :
    ((counterSource m).step x a).val ≤ x.val + 1 := by
  by_cases ha : a = 1
  · have hs : (counterSource m).step x a = capStep m x := by simp [counterSource, ha]
    rw [hs]
    change min (x.val + 1) m ≤ x.val + 1
    exact Nat.min_le_left _ _
  · have hs : (counterSource m).step x a = 0 := by simp [counterSource, ha]
    rw [hs]
    change 0 ≤ x.val + 1
    omega

/-- 计数器状态的码值不超过"起始码值 + 步数"。 -/
theorem counter_val_le (m : ℕ) (x : Fin (m + 1)) (w : List (Fin 2)) :
    ((counterSource m).runFrom x w).val ≤ x.val + w.length := by
  induction w generalizing x with
  | nil => simp
  | cons a l ih =>
      rw [Source.runFrom_cons]
      have hstep := counter_step_val_le m x a
      have := ih ((counterSource m).step x a)
      rw [List.length_cons]
      omega

/-- 每一步码值都恰好增加 1 的词必是全 `1` 词。 -/
theorem counter_eq_replicate_of_val (m : ℕ) (x : Fin (m + 1)) (w : List (Fin 2))
    (h : ((counterSource m).runFrom x w).val = x.val + w.length) :
    w = List.replicate w.length 1 := by
  induction w generalizing x with
  | nil => simp
  | cons a l ih =>
      rw [Source.runFrom_cons, List.length_cons] at h
      have hle := counter_val_le m ((counterSource m).step x a) l
      have hub := counter_step_val_le m x a
      have hstepeq : ((counterSource m).step x a).val = x.val + 1 := by
        refine le_antisymm hub ?_
        have h1 : x.val + (l.length + 1) ≤ ((counterSource m).step x a).val + l.length := by
          rw [← h]
          exact hle
        omega
      have hgoal : ((counterSource m).runFrom ((counterSource m).step x a) l).val
          = ((counterSource m).step x a).val + l.length := by
        rw [h, hstepeq]
        omega
      have htail := ih ((counterSource m).step x a) hgoal
      have ha1 : a = 1 := by
        by_contra ha
        have hz : ((counterSource m).step x a).val = 0 := by
          have hs : (counterSource m).step x a = 0 := by simp [counterSource, ha]
          rw [hs]
          rfl
        omega
      have hgoal' : a :: l = 1 :: List.replicate l.length 1 := by
        rw [ha1]
        exact congrArg (fun t => (1 : Fin 2) :: t) htail
      calc a :: l
          = 1 :: List.replicate l.length 1 := hgoal'
        _ = List.replicate (l.length + 1) 1 :=
            (List.replicate_succ (n := l.length) (a := (1 : Fin 2))).symm
        _ = List.replicate (a :: l).length 1 := by rw [List.length_cons]

/-- `bernKL p p = 0`（`p ∈ (0,1)`）。 -/
theorem bernKL_self_eq_zero {p : ℝ} (hp0 : p ≠ 0) (hp1 : 1 - p ≠ 0) : bernKL p p = 0 := by
  unfold bernKL
  rw [div_self hp0, div_self hp1, Real.log_one]
  ring

/-- 学生恒报 `1/2`：真读数为 `1/2` 的步 KL 项为 `0`。 -/
theorem bernKL_half_self : bernKL (1 / 2 : ℝ) (1 / 2) = 0 :=
  bernKL_self_eq_zero (by norm_num) (by norm_num)

/-- 前 `t < m` 步：计数器从未到顶，KL 项全为 `0`。 -/
theorem counter_innerKL_zero (m t : ℕ) (ht : t < m) :
    innerKL (counterSource m) counterStudent t = 0 := by
  unfold innerKL
  apply Finset.sum_eq_zero
  intro v _
  unfold klTerm
  have hval : ((counterSource m).runFrom (counterSource m).x0 (List.ofFn v)).val ≤ t := by
    have hcv := counter_val_le m (counterSource m).x0 (List.ofFn v)
    have hx0 : ((counterSource m).x0 : Fin (m + 1)).val = 0 := rfl
    rw [List.length_ofFn, hx0, Nat.zero_add] at hcv
    exact hcv
  have hne : ((counterSource m).runFrom (counterSource m).x0 (List.ofFn v)).val ≠ m := by omega
  have hreadR : ((counterSource m).read
        ((counterSource m).runFrom (counterSource m).x0 (List.ofFn v)) : ℝ) = 1 / 2 := by
    have hread : ((counterSource m).read
        ((counterSource m).runFrom (counterSource m).x0 (List.ofFn v)) : ℚ) = 1 / 2 := by
      simp only [counterSource]
      split_ifs with hm
      · exact absurd hm hne
      · rfl
    rw [hread]
    norm_num
  have hstudR : ((counterStudent.read
        (counterStudent.runFrom counterStudent.q0 (List.ofFn v)) : ℚ) : ℝ) = 1 / 2 := by
    norm_num [counterStudent]
  rw [hreadR, hstudR, bernKL_half_self]
  ring

/-- 第 `m` 步：唯一非零项是全 `1` 词，其真实概率为 `2^{-m}`。 -/
theorem counter_innerKL_top (m : ℕ) :
    innerKL (counterSource m) counterStudent m
      = ((1 / 2 : ℝ)) ^ m * bernKL (3 / 4) (1 / 2) := by
  let v0 : Fin m → Fin 2 := fun _ => 1
  have hof0 : List.ofFn v0 = List.replicate m 1 := by
    simp [v0, List.ofFn_const]
  unfold innerKL
  rw [Finset.sum_eq_single_of_mem v0 (Finset.mem_univ _)]
  · unfold klTerm
    rw [hof0]
    have hprobR : ((counterSource m).probFrom (counterSource m).x0 (List.replicate m 1) : ℝ)
        = (1 / 2 : ℝ) ^ m := by
      have hprob0 : ((counterSource m).probFrom 0 (List.replicate m 1) : ℚ) = (1 / 2) ^ m :=
        counter_probOnes m 0 m (by omega)
      have hx0 : ((counterSource m).probFrom (counterSource m).x0 (List.replicate m 1) : ℚ)
          = ((counterSource m).probFrom 0 (List.replicate m 1) : ℚ) := rfl
      rw [hx0, hprob0]
      push_cast
      norm_num
    have htopR : ((counterSource m).read
        ((counterSource m).runFrom (counterSource m).x0 (List.replicate m 1)) : ℝ) = 3 / 4 := by
      have htop := counter_top_reachable m
      rw [show (counterSource m).runFrom (counterSource m).x0 (List.replicate m 1)
          = (⟨m, by omega⟩ : Fin (m + 1)) from htop]
      simp [counterSource]
    have hstudR : ((counterStudent.read
        (counterStudent.runFrom counterStudent.q0 (List.replicate m 1)) : ℚ) : ℝ) = 1 / 2 := by
      norm_num [counterStudent]
    rw [hprobR, htopR, hstudR]
  · intro v _ hne
    unfold klTerm
    by_cases hval : ((counterSource m).runFrom (counterSource m).x0 (List.ofFn v)).val = m
    · exfalso
      have hword := counter_eq_replicate_of_val m (counterSource m).x0 (List.ofFn v) (by
        have hx0 : ((counterSource m).x0 : Fin (m + 1)).val = 0 := rfl
        rw [hval, List.length_ofFn, hx0, Nat.zero_add])
      have hv : v = v0 := by
        have hlen : (List.ofFn v).length = m := List.length_ofFn
        have h1 : List.ofFn v = List.ofFn v0 := by rw [hword, hlen, hof0]
        exact List.ofFn_inj.mp h1
      exact hne hv
    · have hreadR : ((counterSource m).read
          ((counterSource m).runFrom (counterSource m).x0 (List.ofFn v)) : ℝ) = 1 / 2 := by
        have hread : ((counterSource m).read
            ((counterSource m).runFrom (counterSource m).x0 (List.ofFn v)) : ℚ) = 1 / 2 := by
          simp only [counterSource]
          split_ifs with hm
          · exact absurd hm hval
          · rfl
        rw [hread]
        norm_num
      have hstudR : ((counterStudent.read
          (counterStudent.runFrom counterStudent.q0 (List.ofFn v)) : ℚ) : ℝ) = 1 / 2 := by
        norm_num [counterStudent]
      rw [hreadR, hstudR, bernKL_half_self]
      ring

/-- 攻击例的精确**真实期望**平均条件 KL：`T = m+1` 时只有第 `m` 步贡献。 -/
theorem counter_meanCondKL (m : ℕ) :
    meanCondKL (counterSource m) counterStudent (m + 1)
      = ((1 / 2 : ℝ)) ^ m * bernKL (3 / 4) (1 / 2) / ((m : ℝ) + 1) := by
  unfold meanCondKL
  have hsum : (Finset.range (m + 1)).sum
        (fun t => innerKL (counterSource m) counterStudent t)
      = ((1 / 2 : ℝ)) ^ m * bernKL (3 / 4) (1 / 2) := by
    rw [Finset.sum_eq_single m]
    · exact counter_innerKL_top m
    · intro t ht hne
      rw [Finset.mem_range] at ht
      exact counter_innerKL_zero m t (by omega)
    · intro hm
      rw [Finset.mem_range] at hm
      omega
  rw [hsum]
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast, div_eq_mul_inv]
  ring

/-- **R8 攻击例（完整）**：`m` 位连续 1 计数器（顶端报 `3/4`、其余 `1/2`），学生单态恒报
`1/2`。则：(1) `d∞ = 1/4` 与 `m` 无关；(2) 全 `1` 前缀的真实概率是 `2^{-m}`；
(3) 读数（发射概率）恒在 `[1/2,3/4]`，最小发射概率是常数 `1/2`，不随 `m` 变小；
(4) `T = m+1` 时真实期望的平均条件 KL 恰为 `2^{-m}·bernKL(3/4,1/2)/(m+1)`，按
`1−h₂(3/4) = bernKL(3/4,1/2)/ln 2` 即题书的 `2^{-m}(1−h₂(3/4))/(m+1)`。
所以"只把最小发射概率换成常数"不能推出普遍多项式界。 -/
theorem r8_attack_example (m : ℕ) :
    dInf (counterSource m) counterStudent = 1 / 4 ∧
    (counterSource m).probFrom 0 (List.replicate m 1) = (1 / 2 : ℚ) ^ m ∧
    (∀ x : Fin (m + 1), (1 / 2 : ℚ) ≤ (counterSource m).read x ∧
      (counterSource m).read x ≤ 3 / 4) ∧
    meanCondKL (counterSource m) counterStudent (m + 1)
      = ((1 / 2 : ℝ)) ^ m * bernKL (3 / 4) (1 / 2) / ((m : ℝ) + 1) :=
  ⟨counter_dInf_eq m, counter_distinguishing_mass m, counter_read_range m,
    counter_meanCondKL m⟩

end R8attack

/-- 候选名 `arrival_word_le`：最短到达词长度 ≤ `|X|·|Q| − 1`（同 `exists_short_arrival`）。 -/
theorem arrival_word_le [Fintype X] [Fintype Q] [Fintype A]
    {S : Source X A} {Tm : Student Q A} {x : X} {q : Q} (h : JointReach S Tm x q) :
    ∃ w : List A, w.length ≤ Fintype.card X * Fintype.card Q - 1 ∧
      S.runFrom S.x0 w = x ∧ Tm.runFrom Tm.q0 w = q :=
  exists_short_arrival h
end R8full

/-! ## 自检：主要声明的完整类型（编译期 `#check`） -/

#check @Source.runFrom
#check @JointReach
#check @reachablePairs
#check @dInf
#check @dInf_word_le_iff
#check @factor_of_twice_error_lt_gap
#check @eqCounter_sharp
#check @CoverData
#check @CoverData.ofStudent
#check @COn
#check @CCover
#check @COn_eq_CCover
#check @closed_cover_iff_online
#check @COn_attained
#check @CHom
#check @CDisjoint
#check @CHom_eq_CDisjoint
#check @COn_le_CHom
#check @CSnap
#check @CSnap_le_COn_le_CHom
#check @counter_dInf_eq
#check @counter_distinguishing_mass
#check @r8_kappa_bound
#check @exists_short_arrival
#check @arrival_word_le
#check @word_prob_ge
#check @bernKL
#check @binary_pinsker
#check @klTerm
#check @innerKL
#check @meanCondKL
#check @meanCondKL_ge
#check @r8_kappa_bound_full
#check @r8_kappa_bound_full_surjection
#check @counter_meanCondKL
#check @r8_attack_example

end MathlibEnv.V6R20.Cover
