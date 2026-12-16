/-
# MathlibEnv.V4.Dynamics

V4 计划 §7 E1 / E2：差异的显现时间、稳定化界、最粗稳定细化、最小附加字母表；
以及操作作为认识资源（行为等价、单调性、循环移位指数例、传感器—动作计数）。

本文件只依赖 `MathlibEnv.V4.Core`，命名空间 `MathlibEnv.V4`。
所有陈述为完整量词；禁用 `sorry / admit / axiom / native_decide / unsafe`。

## 约定

- `SameUpTo f q k x y`：`t = 0,…,k-1` 时读数相同（即长度 `k` 的观测前缀一致）。
- `SameForever f q x y`：任意时刻读数相同（`Option ℕ` 的“永不显现”）。
- `firstSplit`：首次分歧时刻，取值 `Option ℕ`，`none` 表示永不分歧，与 `some 0`
  严格区分。

注意：采用 `t < k` 的编号后，稳定化界的精确形式是
`SameUpTo (N - b + 1) = SameForever`（`N = |X|`, `b = |range q|`）；
链例达到 `n = N - b + 1`，故 `N - b` 会差一。若改用计划原文的 `t ≤ k` 编号
（即 `SameUpTo (k+1)`），该界读作 `N - b`。
-/

import MathlibEnv.V4.Core

open Function Finset

namespace MathlibEnv.V4

/-! ## 1. E1：基本定义 -/

variable {X B A : Type*}

/-- 前 `k` 步（`t = 0,…,k-1`）读数完全相同。 -/
def SameUpTo (f : X → X) (q : X → B) (k : ℕ) (x y : X) : Prop :=
  ∀ t < k, q (f^[t] x) = q (f^[t] y)

/-- 任意有限时刻读数都相同：在当前系统下永久不可辨。 -/
def SameForever (f : X → X) (q : X → B) (x y : X) : Prop :=
  ∀ t, q (f^[t] x) = q (f^[t] y)

@[simp]
theorem sameUpTo_zero (f : X → X) (q : X → B) (x y : X) : SameUpTo f q 0 x y := by
  intro t ht
  exact absurd ht (Nat.not_lt_zero t)

/-- 一步递归：`k+1` 前缀一致 ⟺ 当前读数一致且下一状态的 `k` 前缀一致。 -/
theorem sameUpTo_succ (f : X → X) (q : X → B) (k : ℕ) (x y : X) :
    SameUpTo f q (k + 1) x y ↔ q x = q y ∧ SameUpTo f q k (f x) (f y) := by
  constructor
  · intro h
    refine ⟨h 0 (Nat.succ_pos k), ?_⟩
    intro t ht
    have h' := h (t + 1) (by omega)
    simpa only [Function.iterate_succ_apply] using h'
  · rintro ⟨h0, hk⟩ t ht
    cases t with
    | zero => simpa using h0
    | succ t =>
      have h' := hk t (by omega)
      simpa only [Function.iterate_succ_apply] using h'

theorem sameUpTo_mono {f : X → X} {q : X → B} {k m : ℕ} (hkm : k ≤ m) {x y : X}
    (h : SameUpTo f q m x y) : SameUpTo f q k x y :=
  fun t ht => h t (lt_of_lt_of_le ht hkm)

theorem sameForever_iff_forall_sameUpTo (f : X → X) (q : X → B) (x y : X) :
    SameForever f q x y ↔ ∀ k, SameUpTo f q k x y := by
  constructor
  · intro h k t _
    exact h t
  · intro h t
    exact h (t + 1) t (Nat.lt_succ_self t)

/-- 第 `k` 层划分已经稳定：第 `k` 层与第 `k+1` 层是同一个划分。 -/
def StableAt (f : X → X) (q : X → B) (k : ℕ) : Prop :=
  ∀ x y, SameUpTo f q (k + 1) x y ↔ SameUpTo f q k x y

/-- 稳定一次即永远稳定。 -/
theorem stableAt_succ {f : X → X} {q : X → B} {k : ℕ} (h : StableAt f q k) :
    StableAt f q (k + 1) := by
  intro x y
  constructor
  · intro hL
    have hL' := (sameUpTo_succ f q (k + 1) x y).mp hL
    exact (sameUpTo_succ f q k x y).mpr ⟨hL'.1, (h (f x) (f y)).mp hL'.2⟩
  · intro hR
    have hR' := (sameUpTo_succ f q k x y).mp hR
    exact (sameUpTo_succ f q (k + 1) x y).mpr ⟨hR'.1, (h (f x) (f y)).mpr hR'.2⟩

/-- 一旦第 `k` 层稳定，则所有 `m ≥ k` 层都与第 `k` 层相同。 -/
theorem sameUpTo_eq_of_stableAt {f : X → X} {q : X → B} {k : ℕ}
    (h : StableAt f q k) :
    ∀ m, k ≤ m → ∀ x y, SameUpTo f q m x y ↔ SameUpTo f q k x y := by
  intro m hkm
  induction m, hkm using Nat.le_induction with
  | base => intro x y; rfl
  | succ m hkm ih =>
    intro x y
    constructor
    · intro hL
      have hL' := (sameUpTo_succ f q m x y).mp hL
      have hk' : SameUpTo f q k (f x) (f y) := (ih (f x) (f y)).mp hL'.2
      have hK : SameUpTo f q (k + 1) x y :=
        (sameUpTo_succ f q k x y).mpr ⟨hL'.1, hk'⟩
      exact (h x y).mp hK
    · intro hR
      have hK := (h x y).mpr hR
      have hK' := (sameUpTo_succ f q k x y).mp hK
      exact (sameUpTo_succ f q m x y).mpr ⟨hK'.1, (ih (f x) (f y)).mpr hK'.2⟩

theorem StableAt.of_le {f : X → X} {q : X → B} {k m : ℕ} (h : StableAt f q k)
    (hkm : k ≤ m) : StableAt f q m := by
  intro x y
  exact ((sameUpTo_eq_of_stableAt h (m + 1) (by omega) x y)).trans
    ((sameUpTo_eq_of_stableAt h m hkm x y)).symm

/-- 稳定的划分与永久不可辨划分一致。 -/
theorem sameForever_of_stableAt {f : X → X} {q : X → B} {k : ℕ} (h : StableAt f q k)
    (x y : X) : SameUpTo f q k x y ↔ SameForever f q x y := by
  constructor
  · intro hk t
    by_cases ht : t < k
    · exact hk t ht
    · have hle : k ≤ t + 1 := by omega
      have h1 : SameUpTo f q (t + 1) x y :=
        (sameUpTo_eq_of_stableAt h (t + 1) hle x y).mpr hk
      exact h1 t (Nat.lt_succ_self t)
  · intro hf t _
    exact hf t

/-! ## 2. E1：首次分歧时刻 -/

/-- 首次分歧时刻；`none` 表示永不分歧（与 `some 0` 严格区分）。 -/
noncomputable def firstSplit (f : X → X) (q : X → B) (x y : X) : Option ℕ := by
  classical
  exact if h : ∃ t, q (f^[t] x) ≠ q (f^[t] y) then some (Nat.find h) else none

/-- `firstSplit = some k` 的精确刻画：第 `k` 步分歧且之前全部一致。 -/
theorem firstSplit_eq_some_iff {f : X → X} {q : X → B} {x y : X} {k : ℕ} :
    firstSplit f q x y = some k ↔
      q (f^[k] x) ≠ q (f^[k] y) ∧ ∀ t < k, q (f^[t] x) = q (f^[t] y) := by
  classical
  unfold firstSplit
  split_ifs with h
  · constructor
    · intro he
      have hk : Nat.find h = k := Option.some.inj he
      refine ⟨?_, ?_⟩
      · rw [← hk]
        exact Nat.find_spec h
      · intro t ht
        rw [← hk] at ht
        exact not_not.mp (Nat.find_min h ht)
    · rintro ⟨hspec, hmin⟩
      have hk : Nat.find h = k := by
        rw [Nat.find_eq_iff]
        exact ⟨hspec, fun n hn => not_not.mpr (hmin n hn)⟩
      rw [hk]
  · constructor
    · intro he
      cases he
    · rintro ⟨hspec, _⟩
      exact absurd ⟨k, hspec⟩ h

/-- `firstSplit = none` 等价于永久不可辨。 -/
theorem firstSplit_eq_none_iff {f : X → X} {q : X → B} {x y : X} :
    firstSplit f q x y = none ↔ SameForever f q x y := by
  classical
  unfold firstSplit
  split_ifs with h
  · constructor
    · intro he
      cases he
    · intro hf
      obtain ⟨t, ht⟩ := h
      exact absurd (hf t) ht
  · constructor
    · intro _ t
      by_contra hne
      exact h ⟨t, hne⟩
    · intro _; rfl

/-- `firstSplit = some 0` 等价于「当前读数即可见」。 -/
theorem firstSplit_eq_zero_iff (f : X → X) (q : X → B) (x y : X) :
    firstSplit f q x y = some 0 ↔ q x ≠ q y := by
  rw [firstSplit_eq_some_iff]
  constructor
  · rintro ⟨h, -⟩
    simpa using h
  · intro h
    exact ⟨by simpa using h, fun t ht => absurd ht (Nat.not_lt_zero t)⟩

/-- 首次分歧时刻等于最短区分前缀：`k` 是整个观测序列的首次分裂点。 -/
theorem firstSplit_eq_some_iff_sameUpTo (f : X → X) (q : X → B) (x y : X) (k : ℕ) :
    firstSplit f q x y = some k ↔ SameUpTo f q k x y ∧ ¬ SameUpTo f q (k + 1) x y := by
  rw [firstSplit_eq_some_iff]
  constructor
  · rintro ⟨hspec, hmin⟩
    refine ⟨fun t ht => hmin t ht, ?_⟩
    intro hcontra
    exact hspec (hcontra k (Nat.lt_succ_self k))
  · rintro ⟨hmin, hnot⟩
    refine ⟨?_, fun t ht => hmin t ht⟩
    by_contra heq
    exact hnot fun t ht => by
      by_cases htk : t < k
      · exact hmin t htk
      · have htk' : t = k := by omega
        rw [htk']
        exact heq

/-- E1 首次分歧：可见 / 潜伏 / 永久不可辨，且等于最短区分前缀。 -/
theorem e1_first_split (f : X → X) (q : X → B) (x y : X) :
    (firstSplit f q x y = some 0 ↔ q x ≠ q y) ∧
    (firstSplit f q x y = none ↔ SameForever f q x y) ∧
    (∀ k, 0 < k → (firstSplit f q x y = some k ↔
      (q x = q y ∧ SameUpTo f q k x y ∧ ¬ SameUpTo f q (k + 1) x y))) ∧
    (∀ k, firstSplit f q x y = some k →
      (∀ t < k, q (f^[t] x) = q (f^[t] y)) ∧ q (f^[k] x) ≠ q (f^[k] y)) := by
  refine ⟨firstSplit_eq_zero_iff f q x y, firstSplit_eq_none_iff, ?_, ?_⟩
  · intro k hk
    constructor
    · intro hsome
      have hspec := (firstSplit_eq_some_iff_sameUpTo f q x y k).mp hsome
      exact ⟨by simpa using hspec.1 0 hk, hspec.1, hspec.2⟩
    · rintro ⟨hqx, hmin, hnot⟩
      exact (firstSplit_eq_some_iff_sameUpTo f q x y k).mpr ⟨hmin, hnot⟩
  · intro k hsome
    obtain ⟨hne, hmin⟩ := (firstSplit_eq_some_iff (f := f) (q := q) (x := x) (y := y) (k := k)).mp hsome
    exact ⟨hmin, hne⟩

/-- E1 重复稳定：一步递归 + 一次不变即永远不变。 -/
theorem e1_repeat_stable (f : X → X) (q : X → B) (k : ℕ) :
    (∀ x y, SameUpTo f q (k + 1) x y ↔
      (q x = q y ∧ SameUpTo f q k (f x) (f y))) ∧
    (StableAt f q k → ∀ m, k ≤ m → ∀ x y,
      SameUpTo f q m x y ↔ SameUpTo f q k x y) ∧
    (StableAt f q k → ∀ m, k ≤ m → StableAt f q m) :=
  ⟨fun x y => sameUpTo_succ f q k x y,
   fun h m hm x y => sameUpTo_eq_of_stableAt h m hm x y,
   fun h m hm => h.of_le hm⟩

/-! ## 3. E1：有限计数与稳定化界 -/

section E1Counting

variable [Fintype X] [Nonempty X] {B : Type*} [DecidableEq B]

/-- 第 `k` 层观测签名：`x ↦ (q x, q (f x), …, q (f^{k-1} x))`。 -/
def obs (f : X → X) (q : X → B) (k : ℕ) (x : X) : Fin k → B :=
  fun t => q (f^[t.val] x)

theorem sameUpTo_iff_obs {f : X → X} {q : X → B} (k : ℕ) (x y : X) :
    SameUpTo f q k x y ↔ obs f q k x = obs f q k y := by
  constructor
  · intro h
    funext t
    exact h t.val t.isLt
  · intro h t ht
    have := congr_fun h ⟨t, ht⟩
    simpa [obs] using this

/-- 第 `k` 层划分的类数（有限签名像的基数）。 -/
def clsCount (f : X → X) (q : X → B) (k : ℕ) : ℕ :=
  (Finset.univ.image (obs f q k)).card

/-- 把 `Fin (k+1) → B` 截断到 `Fin k → B`。 -/
def truncObs {B : Type*} (k : ℕ) : (Fin (k + 1) → B) → (Fin k → B) :=
  fun g i => g ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩

theorem obs_trunc {f : X → X} {q : X → B} (k : ℕ) (x : X) :
    obs f q k x = truncObs k (obs f q (k + 1) x) := by
  funext i
  rfl

theorem clsCount_le_card {f : X → X} {q : X → B} (k : ℕ) :
    clsCount f q k ≤ Fintype.card X := by
  have h := Finset.card_image_le (s := (Finset.univ : Finset X)) (f := obs f q k)
  simpa [clsCount, Finset.card_univ] using h

theorem clsCount_zero {f : X → X} {q : X → B} : clsCount f q 0 = 1 := by
  classical
  let x0 : X := Classical.choice (inferInstance : Nonempty X)
  have hsingle : (Finset.univ.image (obs f q 0)) = {obs f q 0 x0} := by
    ext g
    rw [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨x, -, rfl⟩
      funext t
      exact t.elim0
    · intro hg
      subst hg
      exact ⟨x0, Finset.mem_univ _, rfl⟩
  rw [clsCount, hsingle, Finset.card_singleton]

theorem clsCount_one {f : X → X} {q : X → B} :
    clsCount f q 1 = (Finset.univ.image q).card := by
  classical
  have hfun : obs f q 1 = (fun b : B => fun _ : Fin 1 => b) ∘ q := by
    funext x i
    fin_cases i
    simp [obs]
  have hinj : Function.Injective (fun b : B => fun _ : Fin 1 => b) := by
    intro b1 b2 hb
    have h := congr_fun hb (⟨0, Nat.zero_lt_one⟩ : Fin 1)
    simpa using h
  rw [clsCount, hfun, ← Finset.image_image, Finset.card_image_of_injective _ hinj]

theorem clsCount_mono {f : X → X} {q : X → B} (k : ℕ) :
    clsCount f q k ≤ clsCount f q (k + 1) := by
  have himg : Finset.univ.image (obs f q k) =
      (Finset.univ.image (obs f q (k + 1))).image (truncObs k) := by
    have hf : obs f q k = truncObs k ∘ obs f q (k + 1) := by
      funext x
      exact obs_trunc k x
    rw [hf, Finset.image_image]
  rw [clsCount, clsCount, himg]
  exact Finset.card_image_le

/-- 类数不再增加 ⟹ 第 `k` 层已经稳定。 -/
theorem sameUpTo_of_clsCount_eq {f : X → X} {q : X → B} {k : ℕ}
    (h : clsCount f q k = clsCount f q (k + 1)) :
    ∀ x y, SameUpTo f q (k + 1) x y ↔ SameUpTo f q k x y := by
  intro x y
  rw [sameUpTo_iff_obs, sameUpTo_iff_obs]
  constructor
  · intro heq
    rw [obs_trunc k x, obs_trunc k y, heq]
  · intro heq
    have himg : Finset.univ.image (obs f q k) =
        (Finset.univ.image (obs f q (k + 1))).image (truncObs k) := by
      have hf : obs f q k = truncObs k ∘ obs f q (k + 1) := by
        funext x
        exact obs_trunc k x
      rw [hf, Finset.image_image]
    have hcard :
        ((Finset.univ.image (obs f q (k + 1))).image (truncObs k)).card =
          (Finset.univ.image (obs f q (k + 1))).card := by
      rw [← himg]
      exact h
    have hinj := Finset.injOn_of_card_image_eq hcard
    have hx : obs f q (k + 1) x ∈ Finset.univ.image (obs f q (k + 1)) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ x)
    have hy : obs f q (k + 1) y ∈ Finset.univ.image (obs f q (k + 1)) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ y)
    have htr : truncObs k (obs f q (k + 1) x) = truncObs k (obs f q (k + 1) y) := by
      rw [← obs_trunc k x, ← obs_trunc k y]
      exact heq
    exact hinj hx hy htr

/-- 未稳定 ⟹ 类数严格增加。 -/
theorem clsCount_lt_of_not_stable {f : X → X} {q : X → B} {k : ℕ}
    (h : ¬ StableAt f q k) : clsCount f q k < clsCount f q (k + 1) := by
  rcases lt_or_eq_of_le (clsCount_mono (f := f) (q := q) k) with hlt | heq
  · exact hlt
  · exact absurd (sameUpTo_of_clsCount_eq heq) h

/-- E1 稳定化界（`t < k` 编号的精确形式）。

`N = |X|`, `b = |range q|`：从第 `1` 层（`b` 个类）出发至多 `N - b` 次严格细化，
故第 `N - b + 1` 层已是极限划分。按计划原文 `t ≤ k` 编号（即 `SameUpTo (k+1)`）
则读作第 `N - b` 层。 -/
theorem stableAt_stabilization_bound (f : X → X) (q : X → B) :
    StableAt f q (Fintype.card X - (Finset.univ.image q).card + 1) := by
  set N := Fintype.card X with hN
  set b := (Finset.univ.image q).card with hb
  have hbN : b ≤ N := by
    rw [hb, hN]
    simpa using Finset.card_image_le (s := (Finset.univ : Finset X)) (f := q)
  by_contra hnot
  have hnotj : ∀ j, j ≤ N - b + 1 → ¬ StableAt f q j := by
    intro j hj hst
    exact hnot (StableAt.of_le hst hj)
  have hstrict : ∀ j, j ≤ N - b → ¬ StableAt f q j := by
    intro j hj
    exact hnotj j (by omega)
  have key : ∀ d, d ≤ N - b → clsCount f q 1 + d ≤ clsCount f q (1 + d) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have ih' : clsCount f q 1 + d ≤ clsCount f q (1 + d) := ih (by omega)
      have hidx : 1 + d + 1 = 1 + (d + 1) := by omega
      have hs : clsCount f q (1 + d) < clsCount f q (1 + (d + 1)) := by
        rw [← hidx]
        exact clsCount_lt_of_not_stable (hstrict (1 + d) (by omega))
      omega
  have h1 : clsCount f q 1 = b := by
    rw [clsCount_one]
  have hK : clsCount f q (N - b + 1) = N := by
    have htel := key (N - b) le_rfl
    rw [h1] at htel
    have harith : 1 + (N - b) = N - b + 1 := by omega
    rw [harith] at htel
    have hle := clsCount_le_card (f := f) (q := q) (N - b + 1)
    omega
  have hnext : clsCount f q (N - b + 1) = clsCount f q (N - b + 1 + 1) := by
    have hmono := clsCount_mono (f := f) (q := q) (N - b + 1)
    have hle := clsCount_le_card (f := f) (q := q) (N - b + 1 + 1)
    omega
  exact hnot (sameUpTo_of_clsCount_eq hnext)

/-- E1 稳定化界（关系形式）：`SameUpTo (N - b + 1) = SameForever`。 -/
theorem e1_stabilization_bound (f : X → X) (q : X → B) :
    ∀ x y, SameUpTo f q (Fintype.card X - (Finset.univ.image q).card + 1) x y
      ↔ SameForever f q x y :=
  fun x y => sameForever_of_stableAt (stableAt_stabilization_bound f q) x y

/-- `N + 1` 层观测已经足够（供最小附加字母表使用）。 -/
theorem sameUpTo_card_succ_iff (f : X → X) (q : X → B) (x y : X) :
    SameUpTo f q (Fintype.card X + 1) x y ↔ SameForever f q x y := by
  have hstab := stableAt_stabilization_bound f q
  have hKle : Fintype.card X - (Finset.univ.image q).card + 1 ≤ Fintype.card X + 1 := by
    have hbl := Finset.card_image_le (s := (Finset.univ : Finset X)) (f := q)
    rw [Finset.card_univ] at hbl
    omega
  exact (sameUpTo_eq_of_stableAt hstab (Fintype.card X + 1) hKle x y).trans
    (sameForever_of_stableAt hstab x y)

end E1Counting

/-! ## 4. E1：最粗稳定细化 -/

/-- `P` 是细化观测划分的稳定划分：等价关系、精化 `q`、且对一步演化不变。 -/
def StableRefines (f : X → X) (q : X → B) (P : X → X → Prop) : Prop :=
  (∀ x, P x x) ∧ (∀ x y, P x y → P y x) ∧ (∀ x y z, P x y → P y z → P x z) ∧
  (∀ x y, P x y → q x = q y) ∧ (∀ x y, P x y → P (f x) (f y))

theorem sameForever_stableRefines (f : X → X) (q : X → B) :
    StableRefines f q (SameForever f q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x t
    rfl
  · intro x y h t
    exact (h t).symm
  · intro x y z hxy hyz t
    exact (hxy t).trans (hyz t)
  · intro x y h
    exact h 0
  · intro x y h t
    have h' := h (t + 1)
    simpa only [Function.iterate_succ_apply] using h'

/-- 任何稳定细化都被 `SameForever` 粗化：其块包含在极限划分的块中。 -/
theorem sameForever_of_stableRefines {f : X → X} {q : X → B} {P : X → X → Prop}
    (hP : StableRefines f q P) {x y : X} (hxy : P x y) : SameForever f q x y := by
  have hiter : ∀ t, P (f^[t] x) (f^[t] y) := by
    intro t
    induction t with
    | zero => simpa using hxy
    | succ t ih =>
      have h' := hP.2.2.2.2 _ _ ih
      simpa only [Function.iterate_succ_apply'] using h'
  intro t
  exact hP.2.2.2.1 _ _ (hiter t)

/-- E1 最粗稳定细化：`SameForever` 既是稳定细化，也是所有稳定细化的粗化。 -/
theorem e1_coarsest_stable_refinement (f : X → X) (q : X → B) :
    StableRefines f q (SameForever f q) ∧
      (∀ P : X → X → Prop, StableRefines f q P → ∀ x y, P x y → SameForever f q x y) :=
  ⟨sameForever_stableRefines f q,
   fun _ hP x y hxy => sameForever_of_stableRefines hP hxy⟩

/-! ## 5. E1：紧例（长链移向吸收端） -/

/-- 长链 `0 → 1 → … → n`，`n` 为吸收端。 -/
def chain (n : ℕ) : Fin (n + 1) → Fin (n + 1) :=
  fun i => ⟨min (i.val + 1) n, by omega⟩

/-- 只有吸收端 `n` 读出 `true`。 -/
def chainQ (n : ℕ) : Fin (n + 1) → Bool :=
  fun i => decide (i.val = n)

theorem chain_val_iterate (n t : ℕ) (i : Fin (n + 1)) :
    ((chain n)^[t] i).val = min (i.val + t) n := by
  induction t generalizing i with
  | zero =>
    show i.val = min (i.val + 0) n
    omega
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    rw [ih (chain n i)]
    simp only [chain]
    omega

theorem chainQ_iterate_decide (n t : ℕ) (i : Fin (n + 1)) :
    chainQ n ((chain n)^[t] i) = decide (n ≤ i.val + t) := by
  by_cases h : n ≤ i.val + t
  · rw [chainQ, chain_val_iterate, Nat.min_eq_right h]
    simp [h]
  · have hle : i.val + t ≤ n := by omega
    have hmin : min (i.val + t) n = i.val + t := Nat.min_eq_left hle
    have hne : i.val + t ≠ n := by omega
    rw [chainQ, chain_val_iterate, hmin]
    simp [h, hne]

theorem chainQ_iterate_true (n t : ℕ) (i : Fin (n + 1)) :
    chainQ n ((chain n)^[t] i) = true ↔ n ≤ i.val + t := by
  rw [chainQ_iterate_decide]
  simp

/-- 链上 `n` 层观测已经分辨所有状态。 -/
theorem chain_sameUpTo_imp_eq (n : ℕ) {x y : Fin (n + 1)}
    (h : SameUpTo (chain n) (chainQ n) n x y) : x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hxyv : x.val < y.val := hlt
    have hylt : y.val < n + 1 := y.isLt
    have hypos : 0 < y.val := by omega
    have ht : n - y.val < n := by omega
    have heq := h (n - y.val) ht
    have hx : ¬ (chainQ n ((chain n)^[n - y.val] x) = true) := by
      rw [chainQ_iterate_true]
      omega
    have hy : chainQ n ((chain n)^[n - y.val] y) = true := by
      rw [chainQ_iterate_true]
      omega
    rw [hy] at heq
    exact hx heq
  · have hyxv : y.val < x.val := hlt
    have hxlt : x.val < n + 1 := x.isLt
    have hxpos : 0 < x.val := by omega
    have ht : n - x.val < n := by omega
    have heq := h (n - x.val) ht
    have hy : ¬ (chainQ n ((chain n)^[n - x.val] y) = true) := by
      rw [chainQ_iterate_true]
      omega
    have hx : chainQ n ((chain n)^[n - x.val] x) = true := by
      rw [chainQ_iterate_true]
      omega
    rw [hx] at heq
    exact hy heq.symm

theorem chain_stabilizes (n : ℕ) :
    ∀ x y, SameUpTo (chain n) (chainQ n) n x y ↔ SameForever (chain n) (chainQ n) x y := by
  intro x y
  constructor
  · intro h
    have hxy : x = y := chain_sameUpTo_imp_eq n h
    subst hxy
    intro t
    rfl
  · intro hf t _
    exact hf t

/-- 链例在 `n - 1` 层尚未稳定：`(0, 1)` 恰在 `t = n - 1` 分歧。 -/
theorem chain_not_stable_pred (n : ℕ) (hn : 1 ≤ n) :
    ∃ x y, SameUpTo (chain n) (chainQ n) (n - 1) x y ∧
      ¬ SameForever (chain n) (chainQ n) x y := by
  let x : Fin (n + 1) := ⟨0, by omega⟩
  let y : Fin (n + 1) := ⟨1, by omega⟩
  have hx0 : x.val = 0 := rfl
  have hy1 : y.val = 1 := rfl
  refine ⟨x, y, ?_, ?_⟩
  · intro t ht
    have h0 : ¬ (n ≤ x.val + t) := by omega
    have h1 : ¬ (n ≤ y.val + t) := by omega
    rw [chainQ_iterate_decide, chainQ_iterate_decide]
    have hf0 : decide (n ≤ x.val + t) = false := by
      rw [decide_eq_false_iff_not]
      exact h0
    have hf1 : decide (n ≤ y.val + t) = false := by
      rw [decide_eq_false_iff_not]
      exact h1
    rw [hf0, hf1]
  · intro hf
    have heq := hf (n - 1)
    have h0 : chainQ n ((chain n)^[n - 1] x) = false := by
      rw [chainQ_iterate_decide, decide_eq_false_iff_not]
      omega
    have h1 : chainQ n ((chain n)^[n - 1] y) = true := by
      rw [chainQ_iterate_decide, decide_eq_true_iff]
      omega
    rw [h0, h1] at heq
    exact Bool.noConfusion heq

theorem chainQ_image_card (n : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.image (chainQ n)).card = 2 := by
  have h : (Finset.univ.image (chainQ n)) = {true, false} := by
    ext b
    rw [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, -, rfl⟩
      cases chainQ n x <;> simp
    · rintro (rfl | rfl)
      · exact ⟨⟨n, by omega⟩, Finset.mem_univ _, by
          rw [chainQ, decide_eq_true_iff]⟩
      · exact ⟨⟨0, by omega⟩, Finset.mem_univ _, by
          rw [chainQ, decide_eq_false_iff_not]
          show ¬((0 : ℕ) = n)
          omega⟩
  rw [h]
  decide

/-- E1 紧例：稳定化时间恰为 `n`，与 `N - b + 1` 的界相合。 -/
theorem e1_chain_tight (n : ℕ) (hn : 1 ≤ n) :
    (∀ x y, SameUpTo (chain n) (chainQ n) n x y
      ↔ SameForever (chain n) (chainQ n) x y) ∧
    (∃ x y, SameUpTo (chain n) (chainQ n) (n - 1) x y ∧
      ¬ SameForever (chain n) (chainQ n) x y) ∧
    (Fintype.card (Fin (n + 1)) - (Finset.univ.image (chainQ n)).card + 1 = n) := by
  refine ⟨chain_stabilizes n, chain_not_stable_pred n hn, ?_⟩
  rw [Fintype.card_fin, chainQ_image_card n hn]
  omega

/-! ## 6. E1：最小附加字母表 -/

section MinExtra

variable [Fintype X] [Nonempty X] {B : Type*} [DecidableEq B]

/-- 稳定划分的类签名（`|X| + 1` 层观测已经足够）。 -/
def classSig (f : X → X) (q : X → B) (x : X) : Fin (Fintype.card X + 1) → B :=
  obs f q (Fintype.card X + 1) x

theorem sameForever_iff_classSig {f : X → X} {q : X → B} (x y : X) :
    SameForever f q x y ↔ classSig f q x = classSig f q y := by
  show SameForever f q x y ↔
    obs f q (Fintype.card X + 1) x = obs f q (Fintype.card X + 1) y
  rw [← sameUpTo_iff_obs]
  exact (sameUpTo_card_succ_iff f q x y).symm

/-- 旧读数格子 `b` 内全部稳定子类的签名集合。 -/
def cellClasses (f : X → X) (q : X → B) (b : B) :
    Finset (Fin (Fintype.card X + 1) → B) :=
  (Finset.univ.filter (fun x => q x = b)).image (classSig f q)

/-- 旧读数格子 `b` 内的稳定子类数。 -/
def cellClassCount (f : X → X) (q : X → B) (b : B) : ℕ :=
  (cellClasses f q b).card

/-- 最小附加字母表大小：各旧格子内稳定子类数的最大值（同一附加编号可跨格复用）。 -/
def minExtraAlphabet (f : X → X) (q : X → B) : ℕ :=
  (Finset.univ.image q).sup (fun b => cellClassCount f q b)

/-- 若额外读数把每个旧格子内的稳定子类都区分开，则其字母表至少为 `minExtraAlphabet`。 -/
theorem cellClassCount_le_of_separates {f : X → X} {q : X → B} {C : Type*} [Fintype C]
    (e : X → C) (hsep : ∀ x y, q x = q y → e x = e y → SameForever f q x y) (b : B) :
    cellClassCount f q b ≤ Fintype.card C := by
  classical
  let s : Finset X := Finset.univ.filter (fun x => q x = b)
  let t : Finset (Fin (Fintype.card X + 1) → B) := s.image (classSig f q)
  let x0 : X := Classical.choice (inferInstance : Nonempty X)
  let rep : (Fin (Fintype.card X + 1) → B) → X := fun g =>
    if h : ∃ x, x ∈ s ∧ classSig f q x = g then Classical.choose h else x0
  have hrep : ∀ g ∈ t, rep g ∈ s ∧ classSig f q (rep g) = g := by
    intro g hg
    obtain ⟨x, hx, hxg⟩ := Finset.mem_image.mp hg
    have h : ∃ x, x ∈ s ∧ classSig f q x = g := ⟨x, hx, hxg⟩
    have hdef : rep g = Classical.choose h := by
      show (if h' : ∃ x, x ∈ s ∧ classSig f q x = g then
        Classical.choose h' else x0) = Classical.choose h
      rw [dif_pos h]
    rw [hdef]
    exact Classical.choose_spec h
  have hinj : Set.InjOn (fun g => e (rep g)) ↑t := by
    intro g1 hg1 g2 hg2 heq
    have hr1 := hrep g1 hg1
    have hr2 := hrep g2 hg2
    have hq1 : q (rep g1) = b := (Finset.mem_filter.mp hr1.1).2
    have hq2 : q (rep g2) = b := (Finset.mem_filter.mp hr2.1).2
    have hq : q (rep g1) = q (rep g2) := by rw [hq1, hq2]
    have hforever : SameForever f q (rep g1) (rep g2) := hsep _ _ hq heq
    calc g1 = classSig f q (rep g1) := hr1.2.symm
      _ = classSig f q (rep g2) := (sameForever_iff_classSig _ _).mp hforever
      _ = g2 := hr2.2
  have hcard := Finset.card_le_card_of_injOn (fun g => e (rep g))
    (fun g _ => Finset.mem_univ _) hinj
  simpa [t, s, cellClassCount, cellClasses] using hcard

theorem e1_min_extra_alphabet_lower {f : X → X} {q : X → B} {C : Type*} [Fintype C]
    (e : X → C) (hsep : ∀ x y, q x = q y → e x = e y → SameForever f q x y) :
    minExtraAlphabet f q ≤ Fintype.card C := by
  rw [minExtraAlphabet, Finset.sup_le_iff]
  intro b _
  exact cellClassCount_le_of_separates e hsep b

/-- 稳定的组合读数必然区分同一旧格子内的不同稳定子类。 -/
theorem sameForever_of_stable_reading {f : X → X} {q : X → B} {C : Type*}
    {e : X → C}
    (hstab : ∀ x y, q x = q y → e x = e y → q (f x) = q (f y) ∧ e (f x) = e (f y))
    {x y : X} (hq : q x = q y) (he : e x = e y) : SameForever f q x y := by
  have hiter : ∀ t, q (f^[t] x) = q (f^[t] y) ∧ e (f^[t] x) = e (f^[t] y) := by
    intro t
    induction t with
    | zero => simpa using ⟨hq, he⟩
    | succ t ih =>
      have h' := hstab _ _ ih.1 ih.2
      simpa only [Function.iterate_succ_apply'] using h'
  intro t
  exact (hiter t).1

/-- 稳定读数的下界版本。 -/
theorem e1_min_extra_alphabet_stable_lower {f : X → X} {q : X → B} {C : Type*}
    [Fintype C] (e : X → C)
    (hstab : ∀ x y, q x = q y → e x = e y → q (f x) = q (f y) ∧ e (f x) = e (f y)) :
    minExtraAlphabet f q ≤ Fintype.card C :=
  e1_min_extra_alphabet_lower e (fun _ _ hq he => sameForever_of_stable_reading hstab hq he)

/-- 在给定界下逐格标号：把格子内第 `i` 个稳定子类标为 `i`（`Fin M`）。 -/
noncomputable def cellLabel {f : X → X} {q : X → B} (M : ℕ)
    (hMbound : ∀ b ∈ Finset.univ.image q, cellClassCount f q b ≤ M) (hMpos : 0 < M) :
    B → (Fin (Fintype.card X + 1) → B) → Fin M := fun b g =>
  if h : g ∈ cellClasses f q b then
    ⟨(Finset.equivFin (cellClasses f q b) ⟨g, h⟩).val, by
      have hb : b ∈ Finset.univ.image q := by
        obtain ⟨x, hx, hxg⟩ := Finset.mem_image.mp h
        exact (Finset.mem_filter.mp hx).2 ▸
          Finset.mem_image_of_mem q (Finset.mem_filter.mp hx).1
      exact lt_of_lt_of_le (Finset.equivFin (cellClasses f q b) ⟨g, h⟩).isLt (hMbound b hb)⟩
  else ⟨0, hMpos⟩

theorem cellLabel_val {f : X → X} {q : X → B} {M : ℕ}
    (hMbound : ∀ b ∈ Finset.univ.image q, cellClassCount f q b ≤ M) (hMpos : 0 < M)
    {b : B} {g : Fin (Fintype.card X + 1) → B} (hg : g ∈ cellClasses f q b) :
    (cellLabel M hMbound hMpos b g).val =
      (Finset.equivFin (cellClasses f q b) ⟨g, hg⟩).val := by
  unfold cellLabel
  rw [dif_pos hg]

theorem cellLabel_inj {f : X → X} {q : X → B} {M : ℕ}
    (hMbound : ∀ b ∈ Finset.univ.image q, cellClassCount f q b ≤ M) (hMpos : 0 < M)
    {b : B} {g1 g2 : Fin (Fintype.card X + 1) → B}
    (h1 : g1 ∈ cellClasses f q b) (h2 : g2 ∈ cellClasses f q b)
    (heq : cellLabel M hMbound hMpos b g1 = cellLabel M hMbound hMpos b g2) : g1 = g2 := by
  have hv : (Finset.equivFin (cellClasses f q b) ⟨g1, h1⟩).val =
      (Finset.equivFin (cellClasses f q b) ⟨g2, h2⟩).val := by
    rw [← cellLabel_val hMbound hMpos h1, ← cellLabel_val hMbound hMpos h2]
    exact congrArg Fin.val heq
  have hfin : Finset.equivFin (cellClasses f q b) ⟨g1, h1⟩ =
      Finset.equivFin (cellClasses f q b) ⟨g2, h2⟩ := Fin.ext hv
  have hsub := (Finset.equivFin (cellClasses f q b)).injective hfin
  exact congrArg Subtype.val hsub

/-- 逐格构造达到下界：只需 `minExtraAlphabet` 个附加符号，且同一符号可跨格复用。 -/
theorem e1_min_extra_alphabet_construction {f : X → X} {q : X → B} :
    ∃ e : X → Fin (minExtraAlphabet f q),
      ∀ x y, (q x = q y ∧ e x = e y) ↔ SameForever f q x y := by
  classical
  have hMbound : ∀ b ∈ Finset.univ.image q,
      cellClassCount f q b ≤ minExtraAlphabet f q := by
    intro b hb
    exact Finset.le_sup (s := (Finset.univ : Finset X).image q)
      (f := fun b => cellClassCount f q b) hb
  have hMpos : 0 < minExtraAlphabet f q := by
    let x0 : X := Classical.choice (inferInstance : Nonempty X)
    have hmem : classSig f q x0 ∈ cellClasses f q (q x0) := by
      rw [cellClasses]
      exact Finset.mem_image.mpr
        ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ x0, rfl⟩, rfl⟩
    have hpos : 0 < cellClassCount f q (q x0) := Finset.card_pos.mpr ⟨_, hmem⟩
    exact lt_of_lt_of_le hpos
      (hMbound (q x0) (Finset.mem_image_of_mem q (Finset.mem_univ x0)))
  refine ⟨fun x => cellLabel (minExtraAlphabet f q) hMbound hMpos (q x) (classSig f q x), ?_⟩
  intro x y
  constructor
  · rintro ⟨hq, he⟩
    have hq' : q y = q x := hq.symm
    have hmemx : classSig f q x ∈ cellClasses f q (q x) := by
      rw [cellClasses]
      exact Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩, rfl⟩
    have hmemy : classSig f q y ∈ cellClasses f q (q x) := by
      have h0 : classSig f q y ∈ cellClasses f q (q y) := by
        rw [cellClasses]
        exact Finset.mem_image.mpr
          ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, rfl⟩, rfl⟩
      rwa [hq'] at h0
    have he' : cellLabel (minExtraAlphabet f q) hMbound hMpos (q x) (classSig f q x) =
        cellLabel (minExtraAlphabet f q) hMbound hMpos (q x) (classSig f q y) := by
      have he2 : cellLabel (minExtraAlphabet f q) hMbound hMpos (q x) (classSig f q x) =
          cellLabel (minExtraAlphabet f q) hMbound hMpos (q y) (classSig f q y) := he
      rw [hq'] at he2
      exact he2
    have hsig : classSig f q x = classSig f q y :=
      cellLabel_inj hMbound hMpos hmemx hmemy he'
    exact (sameForever_iff_classSig x y).mpr hsig
  · intro hf
    have hq : q x = q y := hf 0
    refine ⟨hq, ?_⟩
    have hsig : classSig f q x = classSig f q y := (sameForever_iff_classSig x y).mp hf
    show cellLabel (minExtraAlphabet f q) hMbound hMpos (q x) (classSig f q x) =
      cellLabel (minExtraAlphabet f q) hMbound hMpos (q y) (classSig f q y)
    rw [show q y = q x from hq.symm, hsig]

end MinExtra

/-! ## 7. E2：操作作为认识资源（定义与单调性） -/

section E2

variable {A A' : Type*}

/-- 依序执行动作词（`[]` 为空词，读当前值）。 -/
def wordEval (f : A → X → X) : List A → X → X
  | [], x => x
  | a :: w, x => wordEval f w (f a x)

/-- 行为等价：所有有限动作词的末端读数都相同。 -/
def BehEquiv (f : A → X → X) (q : X → B) (x y : X) : Prop :=
  ∀ w : List A, q (wordEval f w x) = q (wordEval f w y)

/-- 长度不超过 `k` 的动作词下的行为等价。 -/
def BehUpTo (f : A → X → X) (q : X → B) (k : ℕ) (x y : X) : Prop :=
  ∀ w : List A, w.length ≤ k → q (wordEval f w x) = q (wordEval f w y)

theorem behEquiv_iff_forall_behUpTo (f : A → X → X) (q : X → B) (x y : X) :
    BehEquiv f q x y ↔ ∀ k, BehUpTo f q k x y := by
  constructor
  · intro h k w _
    exact h w
  · intro h w
    exact h w.length w le_rfl

theorem behUpTo_mono {f : A → X → X} {q : X → B} {k m : ℕ} (hkm : k ≤ m)
    {x y : X} (h : BehUpTo f q m x y) : BehUpTo f q k x y :=
  fun w hw => h w (le_trans hw hkm)

/-- 一步递归：`k+1` 层等价 ⟺ 当前读数一致且对所有动作下一状态 `k` 层等价。 -/
theorem behUpTo_succ (f : A → X → X) (q : X → B) (k : ℕ) (x y : X) :
    BehUpTo f q (k + 1) x y ↔ q x = q y ∧ ∀ a, BehUpTo f q k (f a x) (f a y) := by
  constructor
  · intro h
    refine ⟨h [] (by simp), ?_⟩
    intro a w hw
    have h' := h (a :: w) (by simpa using hw)
    simpa [wordEval] using h'
  · rintro ⟨h0, ha⟩ w hw
    cases w with
    | nil => simpa [wordEval] using h0
    | cons a w =>
      have hw' : w.length ≤ k := by simpa using hw
      have h' := ha a w hw'
      simpa [wordEval] using h'

/-- 第 `k` 层行为划分已经稳定。 -/
def BehStableAt (f : A → X → X) (q : X → B) (k : ℕ) : Prop :=
  ∀ x y, BehUpTo f q (k + 1) x y ↔ BehUpTo f q k x y

theorem behStableAt_succ {f : A → X → X} {q : X → B} {k : ℕ}
    (h : BehStableAt f q k) : BehStableAt f q (k + 1) := by
  intro x y
  constructor
  · intro hL
    have hL' := (behUpTo_succ f q (k + 1) x y).mp hL
    exact (behUpTo_succ f q k x y).mpr
      ⟨hL'.1, fun a => (h (f a x) (f a y)).mp (hL'.2 a)⟩
  · intro hR
    have hR' := (behUpTo_succ f q k x y).mp hR
    exact (behUpTo_succ f q (k + 1) x y).mpr
      ⟨hR'.1, fun a => (h (f a x) (f a y)).mpr (hR'.2 a)⟩

/-- 一次稳定即永远稳定。 -/
theorem behUpTo_eq_of_stableAt {f : A → X → X} {q : X → B} {k : ℕ}
    (h : BehStableAt f q k) :
    ∀ m, k ≤ m → ∀ x y, BehUpTo f q m x y ↔ BehUpTo f q k x y := by
  intro m hkm
  induction m, hkm using Nat.le_induction with
  | base => intro x y; rfl
  | succ m hkm ih =>
    intro x y
    constructor
    · intro hL
      have hL' := (behUpTo_succ f q m x y).mp hL
      exact (h x y).mp ((behUpTo_succ f q k x y).mpr
        ⟨hL'.1, fun a => (ih (f a x) (f a y)).mp (hL'.2 a)⟩)
    · intro hR
      have hK := (behUpTo_succ f q k x y).mp ((h x y).mpr hR)
      exact (behUpTo_succ f q m x y).mpr
        ⟨hK.1, fun a => (ih (f a x) (f a y)).mpr (hK.2 a)⟩

theorem BehStableAt.of_le {f : A → X → X} {q : X → B} {k m : ℕ}
    (h : BehStableAt f q k) (hkm : k ≤ m) : BehStableAt f q m := by
  intro x y
  exact ((behUpTo_eq_of_stableAt h (m + 1) (by omega) x y)).trans
    ((behUpTo_eq_of_stableAt h m hkm x y)).symm

/-- 稳定的行为划分就是全部有限词的行为等价。 -/
theorem behEquiv_of_stableAt {f : A → X → X} {q : X → B} {k : ℕ}
    (h : BehStableAt f q k) (x y : X) : BehUpTo f q k x y ↔ BehEquiv f q x y := by
  constructor
  · intro hk w
    by_cases hlen : w.length ≤ k
    · exact hk w hlen
    · have hle : k ≤ w.length := by omega
      exact ((behUpTo_eq_of_stableAt h w.length hle x y).mpr hk) w le_rfl
  · intro h w _
    exact h w

/-- 动作词在动作映射下的替换。 -/
theorem wordEval_map (φ : A → A') (g : A → X → X) (h : A' → X → X)
    (hφ : ∀ a x, h (φ a) x = g a x) :
    ∀ (w : List A) (x : X), wordEval h (w.map φ) x = wordEval g w x := by
  intro w
  induction w with
  | nil => intro x; rfl
  | cons a w ih =>
    intro x
    show wordEval h (w.map φ) (h (φ a) x) = wordEval g w (g a x)
    rw [hφ, ih]

/-- E2 单调性：新动作集包含旧动作（模拟）时，行为等价只会变细。 -/
theorem e2_action_monotone (φ : A → A') (g : A → X → X) (h : A' → X → X)
    (hφ : ∀ a x, h (φ a) x = g a x) (q : X → B) :
    ∀ x y, BehEquiv h q x y → BehEquiv g q x y := by
  intro x y hb w
  have h1 : q (wordEval h (w.map φ) x) = q (wordEval h (w.map φ) y) := hb (w.map φ)
  rw [wordEval_map φ g h hφ w x, wordEval_map φ g h hφ w y] at h1
  exact h1

end E2

/-! ## 8. E2：有限计数与稳定化界 -/

section E2Counting

variable [Fintype X] [Nonempty X] {B : Type*} [DecidableEq B] [Fintype A]

/-- 在 `kernel` 包含关系下，像的基数单调。 -/
noncomputable def kernelSection {α β γ : Type*} (F : α → β) (G : α → γ)
    (x0 : α) : γ → β := by
  classical
  exact fun b => if h : ∃ x, G x = b then F (Classical.choose h) else F x0

theorem kernelSection_apply {α β γ : Type*} (F : α → β) (G : α → γ) (x0 : α)
    (h : ∀ x y, G x = G y → F x = F y) (x : α) :
    kernelSection F G x0 (G x) = F x := by
  classical
  unfold kernelSection
  rw [dif_pos (show ∃ z, G z = G x from ⟨x, rfl⟩)]
  exact h _ _ (Classical.choose_spec (show ∃ z, G z = G x from ⟨x, rfl⟩))

theorem card_image_le_of_kernel {α β γ : Type*} [Fintype α] [Nonempty α]
    [DecidableEq β] [DecidableEq γ] {F : α → β} {G : α → γ}
    (h : ∀ x y, G x = G y → F x = F y) :
    (Finset.univ.image F).card ≤ (Finset.univ.image G).card := by
  classical
  let x0 : α := Classical.choice (inferInstance : Nonempty α)
  have hsurj : Set.SurjOn (kernelSection F G x0)
      ↑(Finset.univ.image G) ↑(Finset.univ.image F) := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨G x, Finset.mem_image_of_mem G (Finset.mem_univ x),
      kernelSection_apply F G x0 h x⟩
  exact Finset.card_le_card_of_surjOn _ hsurj

/-- 像基数相等时，「核包含」升级为「核相等」。 -/
theorem card_image_injOn_of_kernel {α β γ : Type*} [Fintype α] [Nonempty α]
    [DecidableEq β] [DecidableEq γ] {F : α → β} {G : α → γ}
    (h : ∀ x y, G x = G y → F x = F y)
    (hcard : (Finset.univ.image F).card = (Finset.univ.image G).card) :
    ∀ x y, F x = F y → G x = G y := by
  classical
  let x0 : α := Classical.choice (inferInstance : Nonempty α)
  let φ := kernelSection F G x0
  have hφ : ∀ x, φ (G x) = F x := fun x => kernelSection_apply F G x0 h x
  have hsurj : Set.SurjOn φ ↑(Finset.univ.image G) ↑(Finset.univ.image F) := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨G x, Finset.mem_image_of_mem G (Finset.mem_univ x), hφ x⟩
  have hsub : Finset.univ.image F ⊆ (Finset.univ.image G).image φ := by
    intro y hy
    obtain ⟨a, ha, hfa⟩ := hsurj hy
    exact Finset.mem_image.mpr ⟨a, ha, hfa⟩
  have heq : ((Finset.univ.image G).image φ).card = (Finset.univ.image G).card := by
    have h1 : (Finset.univ.image F).card ≤ ((Finset.univ.image G).image φ).card :=
      Finset.card_le_card hsub
    have h2 : ((Finset.univ.image G).image φ).card ≤ (Finset.univ.image G).card :=
      Finset.card_image_le
    omega
  have hinj := Finset.injOn_of_card_image_eq heq
  intro x y hxy
  have hφeq : φ (G x) = φ (G y) := by rw [hφ x, hφ y, hxy]
  exact hinj (Finset.mem_image_of_mem G (Finset.mem_univ x))
    (Finset.mem_image_of_mem G (Finset.mem_univ y)) hφeq

/-- 把长 `≤ k` 的词补 `none` 编码到 `Fin (k+1) → Option A`。 -/
def padWord (k : ℕ) (w : List A) : Fin (k + 1) → Option A :=
  fun i => w[i.val]?

/-- 解码：取出 `some` 后截断到长度 `k`。 -/
def decWord (k : ℕ) (g : Fin (k + 1) → Option A) : List A :=
  ((List.ofFn g).filterMap id).take k

theorem filterMap_ofFn_getElemQ (w : List A) (m : ℕ) (h : w.length ≤ m) :
    (List.ofFn (fun i : Fin m => w[i.val]?)).filterMap id = w := by
  induction w generalizing m with
  | nil =>
    cases m with
    | zero => rfl
    | succ m =>
      have hz : (fun i : Fin (m + 1) => ([] : List A)[i.val]?) = fun _ => none := by
        funext i; simp
      rw [hz, List.ofFn_const]
      simp
  | cons a w ih =>
    cases m with
    | zero => simp at h
    | succ m =>
      have h' : w.length ≤ m := by simpa using h
      have hfun : (fun i : Fin (m + 1) => (a :: w)[i.val]?) =
          Fin.cons (some a) (fun i : Fin m => w[i.val]?) := by
        funext i
        refine Fin.cases ?_ ?_ i
        · rw [Fin.val_zero, List.getElem?_cons_zero, Fin.cons_zero]
        · intro j
          rw [Fin.val_succ, List.getElem?_cons_succ, Fin.cons_succ]
      rw [hfun, List.ofFn_cons, List.filterMap_cons]
      exact congrArg (List.cons a) (ih m h')

theorem decWord_padWord (k : ℕ) (w : List A) (hw : w.length ≤ k) :
    decWord k (padWord k w) = w := by
  change ((List.ofFn (fun i : Fin (k + 1) => w[i.val]?)).filterMap id).take k = w
  rw [filterMap_ofFn_getElemQ w (k + 1) (by omega)]
  exact List.take_of_length_le hw

theorem decWord_length_le (k : ℕ) (g : Fin (k + 1) → Option A) :
    (decWord k g).length ≤ k := by
  change (((List.ofFn g).filterMap id).take k).length ≤ k
  rw [List.length_take]
  omega

/-- 第 `k` 层行为签名。 -/
def behObs (f : A → X → X) (q : X → B) (k : ℕ) (x : X) :
    (Fin (k + 1) → Option A) → B :=
  fun g => q (wordEval f (decWord k g) x)

theorem behUpTo_iff_behObs (f : A → X → X) (q : X → B) (k : ℕ) (x y : X) :
    BehUpTo f q k x y ↔ behObs f q k x = behObs f q k y := by
  constructor
  · intro h
    funext g
    exact h (decWord k g) (decWord_length_le k g)
  · intro h w hw
    have hg := congr_fun h (padWord k w)
    have hdec : decWord k (padWord k w) = w := decWord_padWord k w hw
    simpa only [behObs, hdec] using hg

/-- 第 `k` 层行为划分的类数。 -/
def behCount (f : A → X → X) (q : X → B) (k : ℕ) : ℕ :=
  (Finset.univ.image (behObs f q k)).card

theorem behCount_le_card (f : A → X → X) (q : X → B) (k : ℕ) :
    behCount f q k ≤ Fintype.card X := by
  have h := Finset.card_image_le (s := (Finset.univ : Finset X)) (f := behObs f q k)
  simpa [behCount, Finset.card_univ] using h

theorem behCount_zero (f : A → X → X) (q : X → B) :
    behCount f q 0 = (Finset.univ.image q).card := by
  classical
  have hfun : behObs f q 0 =
      (fun b : B => fun _ : Fin (0 + 1) → Option A => b) ∘ q := by
    funext x g
    simp [behObs, decWord, wordEval]
  have hinj : Function.Injective
      (fun b : B => fun _ : Fin (0 + 1) → Option A => b) := by
    intro b1 b2 hb
    have h := congr_fun hb (fun _ => none)
    simpa using h
  rw [behCount, hfun, ← Finset.image_image, Finset.card_image_of_injective _ hinj]

theorem behCount_mono (f : A → X → X) (q : X → B) (k : ℕ) :
    behCount f q k ≤ behCount f q (k + 1) := by
  apply card_image_le_of_kernel
  intro x y hxy
  exact (behUpTo_iff_behObs f q k x y).mp
    (behUpTo_mono (Nat.le_succ k) ((behUpTo_iff_behObs f q (k + 1) x y).mpr hxy))

/-- 类数不再增加 ⟹ 行为划分已稳定。 -/
theorem behUpTo_of_behCount_eq (f : A → X → X) (q : X → B) (k : ℕ)
    (hcard : behCount f q k = behCount f q (k + 1)) : BehStableAt f q k := by
  intro x y
  constructor
  · intro hh
    exact behUpTo_mono (Nat.le_succ k) hh
  · intro hk
    have hobs : behObs f q k x = behObs f q k y := (behUpTo_iff_behObs f q k x y).mp hk
    have hker : ∀ u v, behObs f q (k + 1) u = behObs f q (k + 1) v →
        behObs f q k u = behObs f q k v := by
      intro u v huv
      exact (behUpTo_iff_behObs f q k u v).mp
        (behUpTo_mono (Nat.le_succ k) ((behUpTo_iff_behObs f q (k + 1) u v).mpr huv))
    have hinj := card_image_injOn_of_kernel hker hcard
    exact (behUpTo_iff_behObs f q (k + 1) x y).mpr (hinj x y hobs)

theorem behCount_lt_of_not_stable (f : A → X → X) (q : X → B) (k : ℕ)
    (h : ¬ BehStableAt f q k) : behCount f q k < behCount f q (k + 1) := by
  rcases lt_or_eq_of_le (behCount_mono f q k) with hlt | heq
  · exact hlt
  · exact absurd (behUpTo_of_behCount_eq f q k heq) h

/-- E2 有限稳定化界：加入动作后，至多 `N - b` 层即可稳定（`b = |range q|`）。 -/
theorem e2_stabilizes (f : A → X → X) (q : X → B) :
    ∀ x y, BehUpTo f q (Fintype.card X - (Finset.univ.image q).card) x y
      ↔ BehEquiv f q x y := by
  have hK : BehStableAt f q (Fintype.card X - (Finset.univ.image q).card) := by
    set N := Fintype.card X with hN
    set b := (Finset.univ.image q).card with hb
    have hbN : b ≤ N := by
      rw [hb, hN]
      simpa using Finset.card_image_le (s := (Finset.univ : Finset X)) (f := q)
    by_contra hnot
    have hnotj : ∀ j, j ≤ N - b → ¬ BehStableAt f q j := by
      intro j hj hst
      exact hnot (BehStableAt.of_le hst hj)
    have hstrict : ∀ j, j < N - b → ¬ BehStableAt f q j := by
      intro j hj
      exact hnotj j (by omega)
    have key : ∀ d, d ≤ N - b → behCount f q 0 + d ≤ behCount f q d := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have ih' : behCount f q 0 + d ≤ behCount f q d := ih (by omega)
        have hs : behCount f q d < behCount f q (d + 1) :=
          behCount_lt_of_not_stable f q d (hstrict d (by omega))
        omega
    have h0 : behCount f q 0 = b := by
      rw [behCount_zero]
    have htel := key (N - b) le_rfl
    rw [h0] at htel
    have hcN : behCount f q (N - b) = N := by
      have hle := behCount_le_card f q (N - b)
      omega
    have hnext : behCount f q (N - b) = behCount f q (N - b + 1) := by
      have hmono := behCount_mono f q (N - b)
      have hle := behCount_le_card f q (N - b + 1)
      omega
    exact hnot (behUpTo_of_behCount_eq f q (N - b) hnext)
  intro x y
  exact behEquiv_of_stableAt hK x y

/-- 最短区分词上界：若两个状态行为不等价，存在长度 ≤ `N - b` 的区分词。 -/
theorem e2_shortest_word_bound (f : A → X → X) (q : X → B) {x y : X}
    (h : ¬ BehEquiv f q x y) :
    ∃ w : List A, w.length ≤ Fintype.card X - (Finset.univ.image q).card ∧
      q (wordEval f w x) ≠ q (wordEval f w y) := by
  classical
  have hnot : ¬ BehUpTo f q (Fintype.card X - (Finset.univ.image q).card) x y :=
    fun hb => h ((e2_stabilizes f q x y).mp hb)
  rw [BehUpTo] at hnot
  push Not at hnot
  exact hnot

end E2Counting

/-! ## 9. E2：循环移位例（`2` 类 vs `2^n` 类） -/

section Rotation

/-- `n` 位环上的循环移位 `i ↦ i+1 (mod n)`。 -/
def cyc {n : ℕ} (hn : 0 < n) : Fin n → Fin n :=
  fun i => if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, hn⟩

theorem cyc_iterate_zero {n : ℕ} (hn : 0 < n) (t : ℕ) (ht : t < n) :
    (cyc hn)^[t] ⟨0, hn⟩ = ⟨t, ht⟩ := by
  induction t with
  | zero =>
    rw [Function.iterate_zero_apply]
  | succ t ih =>
    have ht' : t < n := by omega
    rw [Function.iterate_succ_apply', ih ht']
    unfold cyc
    rw [dif_pos (show (⟨t, ht'⟩ : Fin n).val + 1 < n by simpa using ht)]

/-- 只有恒等动作。 -/
def idAct {n : ℕ} : Unit → (Fin n → Bool) → (Fin n → Bool) := fun _ x => x

/-- 一个循环移位动作。 -/
def rotActDyn {n : ℕ} (hn : 0 < n) : Unit → (Fin n → Bool) → (Fin n → Bool) :=
  fun _ x => x ∘ cyc hn

/-- 传感器永远只看第 `0` 位。 -/
def rotQ {n : ℕ} (hn : 0 < n) : (Fin n → Bool) → Bool := fun x => x ⟨0, hn⟩

theorem wordEval_idAct {n : ℕ} (w : List Unit) (x : Fin n → Bool) :
    wordEval (idAct (n := n)) w x = x := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa [wordEval, idAct] using ih

theorem rotAct_iterate_apply {n : ℕ} (hn : 0 < n) (t : ℕ) (x : Fin n → Bool)
    (i : Fin n) :
    (((rotActDyn hn ())^[t]) x) i = x ((cyc hn)^[t] i) := by
  induction t generalizing x i with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    show (((rotActDyn hn ())^[t]) x) (cyc hn i) = x ((cyc hn)^[t.succ] i)
    rw [ih x (cyc hn i), Function.iterate_succ_apply]

theorem rotQ_iterate {n : ℕ} (hn : 0 < n) (t : ℕ) (ht : t < n) (x : Fin n → Bool) :
    rotQ hn (((rotActDyn hn ())^[t]) x) = x ⟨t, ht⟩ := by
  unfold rotQ
  rw [rotAct_iterate_apply hn t x ⟨0, hn⟩, cyc_iterate_zero hn t ht]

theorem wordEval_replicate_unit {n : ℕ} (hn : 0 < n) (t : ℕ) (x : Fin n → Bool) :
    wordEval (rotActDyn hn) (List.replicate t ()) x = (((rotActDyn hn ())^[t]) x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ]
    show wordEval (rotActDyn hn) (List.replicate t ()) (rotActDyn hn () x) =
      ((rotActDyn hn ())^[t.succ]) x
    rw [ih (rotActDyn hn () x), Function.iterate_succ_apply]

theorem id_behEquiv_iff {n : ℕ} (hn : 0 < n) (x y : Fin n → Bool) :
    BehEquiv (idAct (n := n)) (rotQ hn) x y ↔ rotQ hn x = rotQ hn y := by
  constructor
  · intro h
    exact h []
  · intro h w
    rw [wordEval_idAct, wordEval_idAct]
    exact h

theorem id_class_count {n : ℕ} (hn : 0 < n) :
    (Finset.univ.image (rotQ hn)).card = 2 := by
  have h : (Finset.univ.image (rotQ hn)) = {true, false} := by
    ext b
    rw [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, -, rfl⟩
      cases rotQ hn x <;> simp
    · rintro (rfl | rfl)
      · exact ⟨fun _ => true, Finset.mem_univ _, by simp [rotQ]⟩
      · exact ⟨fun _ => false, Finset.mem_univ _, by simp [rotQ]⟩
  rw [h]
  decide

theorem rot_behEquiv_iff {n : ℕ} (hn : 0 < n) (x y : Fin n → Bool) :
    BehEquiv (rotActDyn hn) (rotQ hn) x y ↔ x = y := by
  constructor
  · intro h
    funext i
    have hw := h (List.replicate i.val ())
    rw [wordEval_replicate_unit hn i.val x, wordEval_replicate_unit hn i.val y,
      rotQ_iterate hn i.val i.isLt x, rotQ_iterate hn i.val i.isLt y] at hw
    exact hw
  · intro hxy
    rw [hxy]
    intro w
    rfl

theorem rot_shortest_word_le {n : ℕ} (hn : 0 < n) {x y : Fin n → Bool} (hne : x ≠ y) :
    ∃ w : List Unit, w.length ≤ n - 1 ∧
      rotQ hn (wordEval (rotActDyn hn) w x) ≠ rotQ hn (wordEval (rotActDyn hn) w y) := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra h
    push_neg at h
    exact hne (funext h)
  refine ⟨List.replicate i.val (), ?_, ?_⟩
  · rw [List.length_replicate]
    omega
  · rw [wordEval_replicate_unit hn i.val x, wordEval_replicate_unit hn i.val y,
      rotQ_iterate hn i.val i.isLt x, rotQ_iterate hn i.val i.isLt y]
    exact hi

/-- E2 循环移位例：只有恒等动作恰有 `2` 个行为类；加入一次循环移位（可重复）
后最多 `n-1` 步看遍全部位，恰有 `2^n` 个行为类。 -/
theorem e2_rotation_exponential {n : ℕ} (hn : 0 < n) :
    (∀ x y, BehEquiv (idAct (n := n)) (rotQ hn) x y ↔ rotQ hn x = rotQ hn y) ∧
    ((Finset.univ.image (rotQ hn)).card = 2) ∧
    (∀ x y, BehEquiv (rotActDyn hn) (rotQ hn) x y ↔ x = y) ∧
    (Fintype.card (Fin n → Bool) = 2 ^ n) :=
  ⟨id_behEquiv_iff hn, id_class_count hn, rot_behEquiv_iff hn, card_cube n⟩

end Rotation

/-! ## 10. E2：传感器—动作计数 -/

section Sensors

/-- 只用坐标集 `S` 内的单坐标传感器时的联合读数。 -/
def sensorReadout {n : ℕ} (S : Finset (Fin n)) : (Fin n → Bool) → (S → Bool) :=
  fun x i => x i.val

theorem sensorReadout_injective_iff {n : ℕ} (S : Finset (Fin n)) :
    Function.Injective (sensorReadout S) ↔ S = Finset.univ := by
  constructor
  · intro hinj
    by_contra hne
    obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
      by_contra h
      push_neg at h
      exact hne (Finset.eq_univ_of_forall h)
    let x : Fin n → Bool := fun _ => false
    let y : Fin n → Bool := fun i => decide (i = j)
    have hxy : x ≠ y := by
      intro h
      have h1 := congr_fun h j
      simp [x, y] at h1
    apply hxy
    apply hinj
    funext i
    have hi : i.val ≠ j := fun h => hj (h ▸ i.2)
    simp [sensorReadout, x, y, hi]
  · rintro rfl x y h
    funext i
    exact congr_fun h ⟨i, Finset.mem_univ i⟩

/-- E2 传感器—动作计数：不移动、只用单坐标传感器时，要恢复全部差异需要
`n - 1` 个额外传感器（原有第 `0` 位传感器之外）。 -/
theorem e2_sensor_vs_action {n : ℕ} (hn : 0 < n) (S : Finset (Fin n))
    (h0 : (⟨0, hn⟩ : Fin n) ∈ S) :
    (Function.Injective (sensorReadout S) → S.card = n) ∧
    (Function.Injective (sensorReadout S) → n - 1 ≤ S.card - 1) ∧
    ((Finset.univ.erase (⟨0, hn⟩ : Fin n)).card = n - 1) ∧
    (Function.Injective (sensorReadout (Finset.univ : Finset (Fin n)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hinj
    have hS := (sensorReadout_injective_iff S).mp hinj
    rw [hS, Finset.card_univ, Fintype.card_fin]
  · intro hinj
    have hS := (sensorReadout_injective_iff S).mp hinj
    rw [hS, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  · exact (sensorReadout_injective_iff (Finset.univ : Finset (Fin n))).mpr rfl

end Sensors

end MathlibEnv.V4

