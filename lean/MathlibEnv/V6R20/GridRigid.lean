import Mathlib

/-! # R20 / R4 — 多维直积网格：乘积下界

真实仪表：`d` 个独立计数器，第 `i` 个长度 `n i`、跨度上限 `w i < n i`；
单步把某个坐标加一或减一并饱和，其余坐标不动；所有坐标从零开始。

学生可以用任意共享状态集 `Q`；R2 的语义是给每个学生状态 `q` 附一个
"仍与观测相容的真实配置集合" `B q`（允许重叠），并要求
(i) 初值 `0 ∈ B q0`，(ii) `B q` 落在箱子里，(iii) 每个 `B q` 逐坐标跨度不超过 `w i`
（即 `x i ≤ y i + w i`），(iv) 正向包含 `step a (B q) ⊆ B (G a q)`。
**不预设**学生按坐标分块或可分解。

主结论 `grid_min_states`：`∏ i, (n i - w i) ≤ Fintype.card Q`。

证明要点：对每个学生状态取窗口左端坐标
`loIdx B i = min (min_{x∈B} x i) (n i - w i - 1)`；
它满足单步约束（不动第 `i` 维则不增，加 `i` 时至多 +1），
因而从全零起用贪心加一可以把 `loIdx` 精确推到任一目标向量；
目标向量有 `∏ (n i - w i)` 个，故状态数下界成立。 -/

namespace MathlibEnv.V6R20.GridRigid

open Finset

variable {d : ℕ}

/-- 真实配置的坐标和。 -/
def coordSum (x : Fin d → ℕ) : ℕ := ∑ i, x i

/-- 真实仪表的饱和单步：只动第 `a.1` 个坐标。 -/
def step (n : Fin d → ℕ) (a : Fin d × Bool) (x : Fin d → ℕ) : Fin d → ℕ :=
  fun k => if k = a.1 then (if a.2 then min (x k + 1) (n k - 1) else x k - 1) else x k

/-- 窗口左端坐标 `min (min_{x∈B} x i) (K i - 1)`，其中 `K i = n i - w i`。 -/
noncomputable def loIdx (n w : Fin d → ℕ) (B : Set (Fin d → ℕ)) (i : Fin d) : ℕ :=
  min (sInf ((fun x => x i) '' B)) (n i - w i - 1)

/-! ### 单步的逐坐标作用 -/

lemma step_apply_add (n : Fin d → ℕ) (x : Fin d → ℕ) (i : Fin d) :
    step n (i, true) x i = min (x i + 1) (n i - 1) := by
  simp [step]

lemma step_apply_ne (n : Fin d → ℕ) {a : Fin d × Bool} {i : Fin d} (h : i ≠ a.1)
    (x : Fin d → ℕ) : step n a x i = x i := by
  simp only [step]
  exact if_neg h

/-- 饱和加一后坐标和增加一（在未饱和时）。 -/
lemma sum_ite_succ (x : Fin d → ℕ) (i : Fin d) :
    (∑ k, (if k = i then x i + 1 else x k)) = (∑ k, x k) + 1 := by
  have hpt : ∀ k : Fin d,
      (if k = i then x i + 1 else x k) = x k + (if k = i then 1 else 0) := by
    intro k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  calc (∑ k, (if k = i then x i + 1 else x k))
      = ∑ k, (x k + (if k = i then 1 else 0)) :=
        Finset.sum_congr rfl (fun k _ => hpt k)
    _ = (∑ k, x k) + ∑ k, (if k = i then (1 : ℕ) else 0) := Finset.sum_add_distrib
    _ = (∑ k, x k) + 1 := by
        have h1 : (∑ k, (if k = i then (1 : ℕ) else 0)) = 1 := by
          rw [Finset.sum_ite_eq' Finset.univ i (fun _ => (1 : ℕ))]
          simp
        rw [h1]

lemma coordSum_step_add (n : Fin d → ℕ) (x : Fin d → ℕ) (i : Fin d)
    (hx : x i < n i - 1) : coordSum (step n (i, true) x) = coordSum x + 1 := by
  have hmin : min (x i + 1) (n i - 1) = x i + 1 := by omega
  have hfun : step n (i, true) x = fun k => if k = i then x i + 1 else x k := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp [step, hmin]
    · simp [step, hk]
  rw [hfun]
  unfold coordSum
  exact sum_ite_succ x i

/-! ### 窗口左端坐标 `loIdx` 的单调性 -/

lemma min_succ_le (a c : ℕ) : min (a + 1) c ≤ min a c + 1 := by
  rcases le_total c a with h | h
  · rw [min_eq_right (le_trans h (Nat.le_succ a))]
    have h2 : min a c = c := min_eq_right h
    omega
  · rw [min_eq_left h]
    exact min_le_left _ _

lemma loIdx_le_of_subset (n w : Fin d → ℕ) {B B' : Set (Fin d → ℕ)} (hBB : B ⊆ B')
    (i : Fin d) (hne : B.Nonempty) : loIdx n w B' i ≤ loIdx n w B i := by
  have hmem : sInf ((fun x => x i) '' B) ∈ (fun x => x i) '' B :=
    Nat.sInf_mem (hne.image (fun x => x i))
  have hmem' : sInf ((fun x => x i) '' B) ∈ (fun x => x i) '' B' := by
    obtain ⟨x, hx, hxe⟩ := hmem
    exact ⟨x, hBB hx, hxe⟩
  have h1 : sInf ((fun x => x i) '' B') ≤ sInf ((fun x => x i) '' B) :=
    Nat.sInf_le hmem'
  exact min_le_min h1 le_rfl

/-- 不动第 `i` 维时，`loIdx` 不增。 -/
lemma loIdx_step_ne (n w : Fin d → ℕ) {B : Set (Fin d → ℕ)} {a : Fin d × Bool} {i : Fin d}
    (h : i ≠ a.1) : loIdx n w (step n a '' B) i = loIdx n w B i := by
  have himg : ((fun x => x i) '' (step n a '' B)) = ((fun x => x i) '' B) := by
    ext v
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (step_apply_ne n h x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨step n a x, ⟨x, hx, rfl⟩, step_apply_ne n h x⟩
  unfold loIdx
  rw [himg]

/-- 加第 `i` 维时，`loIdx` 至多上升一。 -/
lemma loIdx_step_add_le (n w : Fin d → ℕ) {B : Set (Fin d → ℕ)} (hne : B.Nonempty)
    (i : Fin d) : loIdx n w (step n (i, true) '' B) i ≤ loIdx n w B i + 1 := by
  obtain ⟨x₀, hx₀, hx₀i⟩ := Nat.sInf_mem (hne.image (fun x => x i))
  have hmem : step n (i, true) x₀ i ∈ (fun y => y i) '' (step n (i, true) '' B) :=
    ⟨step n (i, true) x₀, ⟨x₀, hx₀, rfl⟩, rfl⟩
  have h1 : sInf ((fun y => y i) '' (step n (i, true) '' B)) ≤
      step n (i, true) x₀ i := Nat.sInf_le hmem
  have h2 : step n (i, true) x₀ i ≤ sInf ((fun x => x i) '' B) + 1 := by
    rw [step_apply_add, show x₀ i = sInf ((fun x => x i) '' B) from hx₀i]
    exact min_le_left _ _
  unfold loIdx
  exact le_trans (min_le_min (le_trans h1 h2) le_rfl) (min_succ_le _ _)

/-- 初值相容且真值为零时，`loIdx` 为零。 -/
lemma loIdx_zero_mem (n w : Fin d → ℕ) {B : Set (Fin d → ℕ)}
    (h0 : (fun _ => 0) ∈ B) (i : Fin d) : loIdx n w B i = 0 := by
  have hmem : 0 ∈ (fun x => x i) '' B := ⟨(fun _ => 0), h0, rfl⟩
  have h1 : sInf ((fun x => x i) '' B) ≤ 0 := Nat.sInf_le hmem
  have h2 : sInf ((fun x => x i) '' B) = 0 := Nat.le_antisymm h1 (Nat.zero_le _)
  unfold loIdx
  rw [h2]
  exact min_eq_left (Nat.zero_le _)

/-- 若 `loIdx` 还没顶到 `K i - 1`，则 `B` 中真值在该维都没有饱和。 -/
lemma loIdx_lt_imp_coord_lt (n w : Fin d → ℕ) (hwn : ∀ i, w i < n i)
    {B : Set (Fin d → ℕ)} (hbox : ∀ x ∈ B, ∀ i, x i < n i)
    (hspan : ∀ x ∈ B, ∀ y ∈ B, ∀ i, x i ≤ y i + w i)
    (hne : B.Nonempty) {i : Fin d} (hlt : loIdx n w B i < n i - w i - 1) :
    ∀ x ∈ B, x i < n i - 1 := by
  intro x hx
  by_contra hcon
  push_neg at hcon
  have hxval : x i = n i - 1 := by
    have h1 := hbox x hx i
    omega
  have hlow : n i - w i - 1 ≤ sInf ((fun y => y i) '' B) := by
    obtain ⟨y, hy, hyi⟩ := Nat.sInf_mem (hne.image (fun y => y i))
    rw [← show y i = sInf ((fun y => y i) '' B) from hyi]
    have h2 := hspan x hx y hy i
    have h3 := hwn i
    omega
  have hval : loIdx n w B i = n i - w i - 1 := min_eq_right hlow
  omega

/-! ### 贪心推进：把 `loIdx` 精确推到任意目标向量 -/

/-- 贪心一步：若还有某维 `loIdx` 低于目标，就加这一维。 -/
noncomputable def greedyNext (n w : Fin d → ℕ) (Q : Type*) (G : (Fin d × Bool) → Q → Q)
    (B : Q → Set (Fin d → ℕ)) (z : Fin d → ℕ) (p : (Fin d → ℕ) × Q) :
    (Fin d → ℕ) × Q :=
  if h : ∃ i, loIdx n w (B p.2) i < z i then
    (step n (h.choose, true) p.1, G (h.choose, true) p.2)
  else p

lemma greedyNext_pos {n w : Fin d → ℕ} {Q : Type*} {G : (Fin d × Bool) → Q → Q}
    {B : Q → Set (Fin d → ℕ)} {z : Fin d → ℕ} {x : Fin d → ℕ} {q : Q}
    (h : ∃ i, loIdx n w (B q) i < z i) :
    greedyNext n w Q G B z (x, q) = (step n (h.choose, true) x, G (h.choose, true) q) := by
  unfold greedyNext
  rw [dif_pos h]

lemma greedyNext_neg {n w : Fin d → ℕ} {Q : Type*} {G : (Fin d × Bool) → Q → Q}
    {B : Q → Set (Fin d → ℕ)} {z : Fin d → ℕ} {x : Fin d → ℕ} {q : Q}
    (h : ¬ ∃ i, loIdx n w (B q) i < z i) :
    greedyNext n w Q G B z (x, q) = (x, q) := by
  unfold greedyNext
  rw [dif_neg h]

/-! ### 主定理 -/

theorem grid_target_reachable (n w : Fin d → ℕ) (hwn : ∀ i, w i < n i)
    (Q : Type*) (q0 : Q) (G : (Fin d × Bool) → Q → Q)
    (B : Q → Set (Fin d → ℕ))
    (hB0 : (fun _ => 0) ∈ B q0)
    (hne : ∀ q, (B q).Nonempty)
    (hbox : ∀ q, ∀ x ∈ B q, ∀ i, x i < n i)
    (hspan : ∀ q, ∀ x ∈ B q, ∀ y ∈ B q, ∀ i, x i ≤ y i + w i)
    (htrans : ∀ q (a : Fin d × Bool) (x : Fin d → ℕ), x ∈ B q → step n a x ∈ B (G a q))
    (z : Fin d → ℕ) (hz : ∀ i, z i < n i - w i) :
    ∃ q : Q, ∀ i, loIdx n w (B q) i = z i := by
  classical
  have hzle : ∀ i, z i ≤ n i - w i - 1 := by
    intro i
    have h1 := hz i
    have h2 := hwn i
    omega
  let p0 : (Fin d → ℕ) × Q := ((fun _ => 0), q0)
  let it : ℕ → ((Fin d → ℕ) × Q) := fun k =>
    Nat.rec p0 (fun _ pk => greedyNext n w Q G B z pk) k
  have it_succ : ∀ k, it (k + 1) = greedyNext n w Q G B z (it k) := fun k => rfl
  have main : ∀ k : ℕ, ((it k).1 ∈ B (it k).2) ∧
      (∀ i, loIdx n w (B (it k).2) i ≤ z i) ∧
      ((∀ j < k, ∃ i, loIdx n w (B (it j).2) i < z i) → coordSum (it k).1 = k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · change (fun _ : Fin d => (0 : ℕ)) ∈ B q0
        exact hB0
      · intro i
        change loIdx n w (B q0) i ≤ z i
        rw [loIdx_zero_mem n w hB0 i]
        exact Nat.zero_le _
      · intro _
        change coordSum (fun _ : Fin d => (0 : ℕ)) = 0
        simp [coordSum]
    | succ k ih =>
      obtain ⟨hA, hB, hD⟩ := ih
      by_cases hpos : ∃ i, loIdx n w (B (it k).2) i < z i
      · have hstep : it (k + 1) =
            (step n (hpos.choose, true) (it k).1, G (hpos.choose, true) (it k).2) := by
          rw [it_succ, greedyNext_pos hpos]
        refine ⟨?_, ?_, ?_⟩
        · rw [hstep]
          exact htrans (it k).2 (hpos.choose, true) (it k).1 hA
        · intro i
          rw [hstep]
          by_cases hi : i = hpos.choose
          · rw [hi]
            have hsub : (step n (hpos.choose, true) '' B (it k).2) ⊆
                B (G (hpos.choose, true) (it k).2) := by
              rintro y ⟨xx, hxx, hyx⟩
              rw [← hyx]
              exact htrans (it k).2 (hpos.choose, true) xx hxx
            have h1 := loIdx_le_of_subset n w hsub hpos.choose ((hne (it k).2).image _)
            have h2 := loIdx_step_add_le n w (hne (it k).2) hpos.choose
            have h3 : loIdx n w (B (it k).2) hpos.choose + 1 ≤ z hpos.choose :=
              hpos.choose_spec
            exact le_trans h1 (le_trans h2 h3)
          · have hsub : (step n (hpos.choose, true) '' B (it k).2) ⊆
                B (G (hpos.choose, true) (it k).2) := by
              rintro y ⟨xx, hxx, hyx⟩
              rw [← hyx]
              exact htrans (it k).2 (hpos.choose, true) xx hxx
            have h1 : loIdx n w (B (G (hpos.choose, true) (it k).2)) i ≤
                loIdx n w (step n (hpos.choose, true) '' B (it k).2) i :=
              loIdx_le_of_subset n w hsub i ((hne (it k).2).image _)
            have h2 : loIdx n w (step n (hpos.choose, true) '' B (it k).2) i =
                loIdx n w (B (it k).2) i :=
              loIdx_step_ne n w (a := (hpos.choose, true)) (i := i) (by simpa using hi)
            have h3 := hB i
            exact le_trans h1 (le_trans (le_of_eq h2) h3)
        · intro hall
          have hk : ∃ i, loIdx n w (B (it k).2) i < z i := hall k (Nat.lt_succ_self k)
          have hsum : coordSum (it k).1 = k :=
            hD (fun j hj => hall j (Nat.lt_trans hj (Nat.lt_succ_self k)))
          have hjlt : loIdx n w (B (it k).2) hk.choose < z hk.choose := hk.choose_spec
          have hlt : loIdx n w (B (it k).2) hk.choose < n hk.choose - w hk.choose - 1 := by
            have := hzle hk.choose
            omega
          have hnosat : ∀ x ∈ B (it k).2, x hk.choose < n hk.choose - 1 :=
            loIdx_lt_imp_coord_lt n w hwn (hbox (it k).2) (hspan (it k).2)
              (hne (it k).2) hlt
          have hxi : (it k).1 hk.choose + 1 ≤ n hk.choose - 1 := by
            have := hnosat (it k).1 hA
            omega
          have hstep2 : it (k + 1) =
              (step n (hk.choose, true) (it k).1, G (hk.choose, true) (it k).2) := by
            rw [it_succ]
            exact greedyNext_pos hk
          rw [hstep2, coordSum_step_add n (it k).1 hk.choose hxi, hsum]
      · have hstep : it (k + 1) = it k := by
          rw [it_succ]
          exact greedyNext_neg hpos
        refine ⟨?_, ?_, ?_⟩
        · rw [hstep]; exact hA
        · intro i; rw [hstep]; exact hB i
        · intro hall
          exact absurd (hall k (Nat.lt_succ_self k)) hpos
  have hN : ∀ k, (∀ j < k, ∃ i, loIdx n w (B (it j).2) i < z i) → coordSum (it k).1 = k :=
    fun k => (main k).2.2
  have hnotC : ¬ (∀ j < (∑ i : Fin d, (n i - 1)) + 1,
      ∃ i, loIdx n w (B (it j).2) i < z i) := by
    intro hall
    have hsum := hN ((∑ i : Fin d, (n i - 1)) + 1) hall
    have hbound : coordSum (it ((∑ i : Fin d, (n i - 1)) + 1)).1 ≤
        (∑ i : Fin d, (n i - 1)) := by
      have hmem := (main ((∑ i : Fin d, (n i - 1)) + 1)).1
      have hle : ∀ i, (it ((∑ i : Fin d, (n i - 1)) + 1)).1 i ≤ n i - 1 := by
        intro i
        have h1 := hbox (it ((∑ i : Fin d, (n i - 1)) + 1)).2
          (it ((∑ i : Fin d, (n i - 1)) + 1)).1 hmem i
        omega
      calc coordSum (it ((∑ i : Fin d, (n i - 1)) + 1)).1
          = ∑ i, (it ((∑ i : Fin d, (n i - 1)) + 1)).1 i := rfl
        _ ≤ ∑ i : Fin d, (n i - 1) := Finset.sum_le_sum (fun i _ => hle i)
    omega
  push_neg at hnotC
  obtain ⟨j, _, hjnot⟩ := hnotC
  refine ⟨(it j).2, fun i => ?_⟩
  have hle := (main j).2.1 i
  have hge : z i ≤ loIdx n w (B (it j).2) i := hjnot i
  omega

theorem grid_min_states (n w : Fin d → ℕ) (hwn : ∀ i, w i < n i)
    (Q : Type*) [Fintype Q] (q0 : Q) (G : (Fin d × Bool) → Q → Q)
    (B : Q → Set (Fin d → ℕ))
    (hB0 : (fun _ => 0) ∈ B q0)
    (hne : ∀ q, (B q).Nonempty)
    (hbox : ∀ q, ∀ x ∈ B q, ∀ i, x i < n i)
    (hspan : ∀ q, ∀ x ∈ B q, ∀ y ∈ B q, ∀ i, x i ≤ y i + w i)
    (htrans : ∀ q (a : Fin d × Bool) (x : Fin d → ℕ), x ∈ B q → step n a x ∈ B (G a q)) :
    (∏ i, (n i - w i)) ≤ Fintype.card Q := by
  classical
  have key : ∀ z : Fin d → ℕ, (∀ i, z i < n i - w i) → ∃ q : Q, ∀ i, loIdx n w (B q) i = z i :=
    fun z hz => grid_target_reachable n w hwn Q q0 G B hB0 hne hbox hspan htrans z hz
  let f : ((i : Fin d) → Fin (n i - w i)) → Q := fun z =>
    (key (fun i => ((z i : ℕ))) (fun i => (z i).isLt)).choose
  have hf : ∀ (z : (i : Fin d) → Fin (n i - w i)) (i : Fin d),
      loIdx n w (B (f z)) i = ((z i : ℕ)) := fun z i =>
    (key (fun i => ((z i : ℕ))) (fun i => (z i).isLt)).choose_spec i
  have hinj : Function.Injective f := by
    intro z z' hzz
    have hval : ∀ i, ((z i : ℕ)) = ((z' i : ℕ)) := by
      intro i
      rw [← hf z i, ← hf z' i, hzz]
    funext i
    exact Fin.ext (hval i)
  have hcard : Fintype.card ((i : Fin d) → Fin (n i - w i)) ≤ Fintype.card Q :=
    Fintype.card_le_of_injective f hinj
  calc (∏ i, (n i - w i)) = Fintype.card ((i : Fin d) → Fin (n i - w i)) := by
        rw [Fintype.card_pi]
        simp
    _ ≤ Fintype.card Q := hcard

/-- R4 取等刚性（第一步）：状态数恰为乘积时，窗口左端坐标映射是**单射**，
即不同学生状态不可能共享同一组窗口左端坐标。 -/
theorem grid_equality_injective (n w : Fin d → ℕ) (hwn : ∀ i, w i < n i)
    (Q : Type*) [Fintype Q] (q0 : Q) (G : (Fin d × Bool) → Q → Q)
    (B : Q → Set (Fin d → ℕ))
    (hB0 : (fun _ => 0) ∈ B q0)
    (hne : ∀ q, (B q).Nonempty)
    (hbox : ∀ q, ∀ x ∈ B q, ∀ i, x i < n i)
    (hspan : ∀ q, ∀ x ∈ B q, ∀ y ∈ B q, ∀ i, x i ≤ y i + w i)
    (htrans : ∀ q (a : Fin d × Bool) (x : Fin d → ℕ), x ∈ B q → step n a x ∈ B (G a q))
    (hcard : Fintype.card Q = ∏ i, (n i - w i)) :
    Function.Injective (fun q : Q => fun i => loIdx n w (B q) i) := by
  classical
  let f : ((i : Fin d) → Fin (n i - w i)) → Q := fun z =>
    (grid_target_reachable n w hwn Q q0 G B hB0 hne hbox hspan htrans
      (fun i => ((z i : ℕ))) (fun i => (z i).isLt)).choose
  have hf : ∀ (z : (i : Fin d) → Fin (n i - w i)) (i : Fin d),
      loIdx n w (B (f z)) i = ((z i : ℕ)) := fun z i =>
    (grid_target_reachable n w hwn Q q0 G B hB0 hne hbox hspan htrans
      (fun i => ((z i : ℕ))) (fun i => (z i).isLt)).choose_spec i
  have hinj : Function.Injective f := by
    intro z z' hzz
    have hval : ∀ i, ((z i : ℕ)) = ((z' i : ℕ)) := by
      intro i
      rw [← hf z i, ← hf z' i, hzz]
    funext i
    exact Fin.ext (hval i)
  have hcardbox : Fintype.card ((i : Fin d) → Fin (n i - w i)) = Fintype.card Q := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact hcard.symm
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcardbox⟩
  intro q1 q2 hq
  obtain ⟨z1, rfl⟩ := hbij.surjective q1
  obtain ⟨z2, hz2⟩ := hbij.surjective q2
  rw [← hz2] at hq
  have hval : ∀ i, ((z1 i : ℕ)) = ((z2 i : ℕ)) := by
    intro i
    calc ((z1 i : ℕ)) = loIdx n w (B (f z1)) i := (hf z1 i).symm
      _ = loIdx n w (B (f z2)) i := congrFun hq i
      _ = ((z2 i : ℕ)) := hf z2 i
  have hz : z1 = z2 := by
    funext i
    exact Fin.ext (hval i)
  rw [hz]
  exact hz2

/-! ### 上端坐标 `hiIdx`（书中的 `s`）：镜像对偶

对箱子取反序对合 `mirror x i = n i - 1 - x i`：它把"加一"与"减一"互换、
把窗口左端 `loIdx` 换成窗口右端 `hiIdx = max (0, b_i - w_i)`。于是 `s` 的全部
单步/单调性质都可由已有的 `loIdx` 引理直接转写。 -/

/-- 动作的镜像：加/减互换。 -/
def swapAct (a : Fin d × Bool) : Fin d × Bool := (a.1, !a.2)

/-- 箱子上的反序对合 `x i ↦ n i - 1 - x i`。 -/
def mirror (n : Fin d → ℕ) (x : Fin d → ℕ) : Fin d → ℕ := fun i => n i - 1 - x i

lemma mirror_apply (n : Fin d → ℕ) (x : Fin d → ℕ) (i : Fin d) :
    mirror n x i = n i - 1 - x i := rfl

lemma swapAct_fst (a : Fin d × Bool) : (swapAct a).1 = a.1 := rfl

lemma swapAct_invol (a : Fin d × Bool) : swapAct (swapAct a) = a := by
  obtain ⟨i, b⟩ := a
  cases b <;> rfl

lemma mirror_mirror (n : Fin d → ℕ) {x : Fin d → ℕ} (hx : ∀ i, x i < n i) :
    mirror n (mirror n x) = x := by
  funext i
  have hxi : x i < n i := hx i
  simp only [mirror]
  omega

/-- 镜像把"加/减一个坐标"对偶过去（`x` 必须在箱内）。 -/
lemma mirror_step (n : Fin d → ℕ) (hn : ∀ i, 0 < n i) (a : Fin d × Bool)
    {x : Fin d → ℕ} (hx : ∀ i, x i < n i) :
    step n a (mirror n x) = mirror n (step n (swapAct a) x) := by
  obtain ⟨i, b⟩ := a
  funext k
  by_cases hk : k = i
  · subst k
    cases b
    · have hlhs : step n (i, false) (mirror n x) i = (n i - 1 - x i) - 1 := by
        simp [step, mirror]
      have hrhs : mirror n (step n (swapAct (i, false)) x) i =
          n i - 1 - min (x i + 1) (n i - 1) := by
        simp [step, mirror, swapAct]
      rw [hlhs, hrhs]
      have hxi : x i < n i := hx i
      by_cases h : x i + 1 ≤ n i - 1
      · rw [min_eq_left h]
        omega
      · have hlt : n i - 1 < x i + 1 := Nat.lt_of_not_le h
        rw [min_eq_right (le_of_lt hlt)]
        omega
    · have hlhs : step n (i, true) (mirror n x) i = min (n i - 1 - x i + 1) (n i - 1) := by
        simp [step, mirror, swapAct]
      have hrhs : mirror n (step n (swapAct (i, true)) x) i = n i - 1 - (x i - 1) := by
        simp [step, mirror, swapAct]
      rw [hlhs, hrhs]
      have hxi : x i < n i := hx i
      by_cases hx0 : x i = 0
      · have h2 : n i - 1 - x i + 1 = n i := by omega
        have h3 : min (n i - 1 - x i + 1) (n i - 1) = n i - 1 := by
          rw [h2]
          exact min_eq_right (Nat.sub_le _ _)
        have h4 : n i - 1 - (x i - 1) = n i - 1 := by omega
        rw [h3, h4]
      · have h2 : n i - 1 - x i + 1 = n i - x i := by omega
        have h3 : min (n i - 1 - x i + 1) (n i - 1) = n i - x i := by
          rw [h2]
          exact min_eq_left (by omega)
        have h4 : n i - 1 - (x i - 1) = n i - x i := by omega
        rw [h3, h4]
  · simp [step, swapAct, mirror, hk]

/-- 对偶形式的镜像单步（`swapAct` 在左）。 -/
lemma mirror_step_swap (n : Fin d → ℕ) (hn : ∀ i, 0 < n i) (a : Fin d × Bool)
    {x : Fin d → ℕ} (hx : ∀ i, x i < n i) :
    step n (swapAct a) (mirror n x) = mirror n (step n a x) := by
  have h := mirror_step n hn (swapAct a) hx
  rwa [swapAct_invol] at h

lemma mirror_image_step (n : Fin d → ℕ) (hn : ∀ i, 0 < n i) (a : Fin d × Bool)
    {B : Set (Fin d → ℕ)} (hbox : ∀ x ∈ B, ∀ i, x i < n i) :
    mirror n '' (step n a '' B) = step n (swapAct a) '' (mirror n '' B) := by
  ext v
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨mirror n x, ⟨x, hx, rfl⟩, mirror_step_swap n hn a (hbox x hx)⟩
  · rintro ⟨u, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨step n a x, ⟨x, hx, rfl⟩, (mirror_step_swap n hn a (hbox x hx)).symm⟩

/-- 镜像集上的单步正向包含（把 `htrans` 转给镜像学生）。 -/
lemma mirror_image_step_subset (n : Fin d → ℕ) (hn : ∀ i, 0 < n i)
    {Q : Type*} {G : (Fin d × Bool) → Q → Q} {B : Q → Set (Fin d → ℕ)}
    (hbox : ∀ q, ∀ x ∈ B q, ∀ i, x i < n i)
    (htrans : ∀ q (a : Fin d × Bool) (x : Fin d → ℕ), x ∈ B q → step n a x ∈ B (G a q))
    (q : Q) (a : Fin d × Bool) :
    step n a '' (mirror n '' B q) ⊆ mirror n '' B (G (swapAct a) q) := by
  rintro v ⟨u, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨step n (swapAct a) x, htrans q (swapAct a) x hx,
    (mirror_step n hn a (hbox q x hx)).symm⟩

/-- 减第 `i` 维时，`loIdx` 不增。 -/
lemma loIdx_step_sub_le (n w : Fin d → ℕ) {B : Set (Fin d → ℕ)} (hne : B.Nonempty)
    (i : Fin d) : loIdx n w (step n (i, false) '' B) i ≤ loIdx n w B i := by
  obtain ⟨x₀, hx₀, hx₀i⟩ := Nat.sInf_mem (hne.image (fun x => x i))
  have hmem : step n (i, false) x₀ i ∈ (fun y => y i) '' (step n (i, false) '' B) :=
    ⟨step n (i, false) x₀, ⟨x₀, hx₀, rfl⟩, rfl⟩
  have h1 : sInf ((fun y => y i) '' (step n (i, false) '' B)) ≤ step n (i, false) x₀ i :=
    Nat.sInf_le hmem
  have h2 : step n (i, false) x₀ i ≤ sInf ((fun x => x i) '' B) := by
    have hsub : step n (i, false) x₀ i = x₀ i - 1 := by simp [step]
    rw [hsub, show x₀ i = sInf ((fun x => x i) '' B) from hx₀i]
    exact Nat.sub_le _ _
  unfold loIdx
  exact min_le_min (le_trans h1 h2) le_rfl

/-- 窗口右端坐标（书中的 `s_i`）：`K_i - 1 - r_i(镜像)`，闭式即 `max (0, b_i - w_i)`。 -/
noncomputable def hiIdx (n w : Fin d → ℕ) (B : Set (Fin d → ℕ)) (i : Fin d) : ℕ :=
  n i - w i - 1 - loIdx n w (mirror n '' B) i

lemma hiIdx_le_upper (n w : Fin d → ℕ) (B : Set (Fin d → ℕ)) (i : Fin d) :
    hiIdx n w B i ≤ n i - w i - 1 := Nat.sub_le _ _

/-- `hiIdx` 对集合包含单调（上确界型，与 `loIdx` 反向）。 -/
lemma hiIdx_le_of_subset (n w : Fin d → ℕ) {B B' : Set (Fin d → ℕ)} (hBB : B ⊆ B')
    (hne : B.Nonempty) (i : Fin d) : hiIdx n w B i ≤ hiIdx n w B' i := by
  have hsub : mirror n '' B ⊆ mirror n '' B' := Set.image_mono hBB
  have hne' : (mirror n '' B).Nonempty := hne.image _
  have h := loIdx_le_of_subset n w hsub i hne'
  unfold hiIdx
  exact Nat.sub_le_sub_left h _

/-- 不动第 `i` 维时 `hiIdx` 不变。 -/
lemma hiIdx_step_ne (n w : Fin d → ℕ) (hn : ∀ i, 0 < n i) {B : Set (Fin d → ℕ)}
    (hbox : ∀ x ∈ B, ∀ i, x i < n i) {a : Fin d × Bool} {i : Fin d} (h : i ≠ a.1) :
    hiIdx n w (step n a '' B) i = hiIdx n w B i := by
  have himg : mirror n '' (step n a '' B) = step n (swapAct a) '' (mirror n '' B) :=
    mirror_image_step n hn a hbox
  have h' : i ≠ (swapAct a).1 := by simpa [swapAct] using h
  unfold hiIdx
  rw [himg]
  rw [loIdx_step_ne n w (a := swapAct a) (i := i) h']

/-- 对第 `i` 维加一时，`hiIdx` 不降。 -/
lemma hiIdx_step_add_ge (n w : Fin d → ℕ) (hn : ∀ i, 0 < n i) {B : Set (Fin d → ℕ)}
    (hbox : ∀ x ∈ B, ∀ i, x i < n i) (hne : B.Nonempty) (i : Fin d) :
    hiIdx n w B i ≤ hiIdx n w (step n (i, true) '' B) i := by
  have himg : mirror n '' (step n (i, true) '' B) = step n (i, false) '' (mirror n '' B) := by
    simpa [swapAct] using mirror_image_step n hn (i, true) hbox
  have hne' : (mirror n '' B).Nonempty := hne.image _
  have h1 := loIdx_step_sub_le n w hne' i
  unfold hiIdx
  rw [himg]
  exact Nat.sub_le_sub_left h1 _

/-- 对第 `i` 维减一时，`hiIdx` 至多降一。 -/
lemma hiIdx_step_sub_ge (n w : Fin d → ℕ) (hn : ∀ i, 0 < n i) {B : Set (Fin d → ℕ)}
    (hbox : ∀ x ∈ B, ∀ i, x i < n i) (hne : B.Nonempty) (i : Fin d) :
    hiIdx n w B i ≤ hiIdx n w (step n (i, false) '' B) i + 1 := by
  have himg : mirror n '' (step n (i, false) '' B) = step n (i, true) '' (mirror n '' B) := by
    simpa [swapAct] using mirror_image_step n hn (i, false) hbox
  have hne' : (mirror n '' B).Nonempty := hne.image _
  have h1 := loIdx_step_add_le n w hne' i
  have harith : ∀ c m : ℕ, c - m ≤ (c - (m + 1)) + 1 := by
    intro c m
    omega
  unfold hiIdx
  rw [himg]
  have h4 : n i - w i - 1 - (loIdx n w (mirror n '' B) i + 1) ≤
      n i - w i - 1 - loIdx n w (step n (i, true) '' (mirror n '' B)) i :=
    Nat.sub_le_sub_left h1 _
  exact le_trans (harith _ _) (Nat.add_le_add_right h4 1)

/-- 真值顶到上端时，`hiIdx` 也顶到 `K-1`。 -/
lemma hiIdx_top (n w : Fin d → ℕ) {B : Set (Fin d → ℕ)}
    (h : (fun i => n i - 1) ∈ B) (i : Fin d) : hiIdx n w B i = n i - w i - 1 := by
  have hmem : (fun _ => (0 : ℕ)) ∈ mirror n '' B :=
    ⟨(fun i => n i - 1), h, by funext k; simp [mirror]⟩
  have hz : loIdx n w (mirror n '' B) i = 0 := loIdx_zero_mem n w hmem i
  unfold hiIdx
  rw [hz, Nat.sub_zero]

/-- `s ≤ r`：窗口右端坐标不超过左端坐标（两者都夹在同一窗口里）。 -/
lemma hiIdx_le_loIdx (n w : Fin d → ℕ) (hwn : ∀ i, w i < n i)
    {B : Set (Fin d → ℕ)} (hbox : ∀ x ∈ B, ∀ i, x i < n i)
    (hspan : ∀ x ∈ B, ∀ y ∈ B, ∀ i, x i ≤ y i + w i)
    (hne : B.Nonempty) (i : Fin d) : hiIdx n w B i ≤ loIdx n w B i := by
  have hb' : (mirror n '' B).Nonempty := hne.image _
  obtain ⟨z, hz, hzi⟩ := Nat.sInf_mem (hne.image (fun x => x i))
  obtain ⟨u, hu, hui⟩ := Nat.sInf_mem (hb'.image (fun x => x i))
  obtain ⟨x₀, hx₀, hx0u⟩ := hu
  have hx0m : x₀ i = n i - 1 - sInf ((fun x => x i) '' (mirror n '' B)) := by
    have h1 : (mirror n x₀) i = sInf ((fun x => x i) '' (mirror n '' B)) := by
      rw [hx0u]
      exact hui
    rw [mirror_apply] at h1
    have h2 : x₀ i < n i := hbox x₀ hx₀ i
    omega
  by_cases hcase : n i - w i - 1 ≤ sInf ((fun x => x i) '' (mirror n '' B))
  · have hlo : loIdx n w (mirror n '' B) i = n i - w i - 1 := min_eq_right hcase
    have hzero : hiIdx n w B i = 0 := by
      unfold hiIdx
      rw [hlo, Nat.sub_self]
    rw [hzero]
    exact Nat.zero_le _
  · push_neg at hcase
    have hlo : loIdx n w (mirror n '' B) i = sInf ((fun x => x i) '' (mirror n '' B)) :=
      min_eq_left (le_of_lt hcase)
    have hspan_x : x₀ i ≤ sInf ((fun x => x i) '' B) + w i := by
      rw [← hzi]
      exact hspan x₀ hx₀ z hz i
    have hwi : w i < n i := hwn i
    unfold hiIdx
    rw [hlo]
    unfold loIdx
    have hA : n i - w i - 1 - sInf ((fun x => x i) '' (mirror n '' B)) ≤
        sInf ((fun x => x i) '' B) := by omega
    have hB : n i - w i - 1 - sInf ((fun x => x i) '' (mirror n '' B)) ≤ n i - w i - 1 :=
      Nat.sub_le _ _
    exact le_min hA hB

/-- `hiIdx > 0` ⇒ 该维所有真值都 > 0（没有真值停在 0）。 -/
lemma hiIdx_pos_imp_coord_pos (n w : Fin d → ℕ) (hwn : ∀ i, w i < n i)
    {B : Set (Fin d → ℕ)} (hbox : ∀ x ∈ B, ∀ i, x i < n i)
    (hspan : ∀ x ∈ B, ∀ y ∈ B, ∀ i, x i ≤ y i + w i)
    (hne : B.Nonempty) {i : Fin d} (hpos : 0 < hiIdx n w B i) :
    ∀ x ∈ B, 0 < x i := by
  have hb' : (mirror n '' B).Nonempty := hne.image _
  have hbox' : ∀ u ∈ mirror n '' B, ∀ j, u j < n j := by
    rintro u ⟨x, hx, rfl⟩ j
    have h1 : x j < n j := hbox x hx j
    simp only [mirror]
    omega
  have hspan' : ∀ u ∈ mirror n '' B, ∀ v ∈ mirror n '' B, ∀ j, u j ≤ v j + w j := by
    rintro u ⟨x, hx, rfl⟩ v ⟨y, hy, rfl⟩ j
    have h1 : y j ≤ x j + w j := hspan y hy x hx j
    have h2 : x j < n j := hbox x hx j
    have h3 : y j < n j := hbox y hy j
    simp only [mirror]
    omega
  have hlt : loIdx n w (mirror n '' B) i < n i - w i - 1 := by
    unfold hiIdx at hpos
    omega
  have hres := loIdx_lt_imp_coord_lt n w hwn hbox' hspan' hb' hlt
  intro x hx
  have hu : mirror n x ∈ mirror n '' B := ⟨x, hx, rfl⟩
  have h1 := hres (mirror n x) hu
  simp only [mirror] at h1
  have h2 : x i < n i := hbox x hx i
  omega

/-! ### 推到上端与 `s` 的满射 -/

/-- 贪心一步：只要还有坐标没顶到 `n i - 1` 就加它。 -/
noncomputable def topNext (n : Fin d → ℕ) (Q : Type*) (G : (Fin d × Bool) → Q → Q)
    (B : Q → Set (Fin d → ℕ)) (p : (Fin d → ℕ) × Q) : (Fin d → ℕ) × Q :=
  if h : ∃ i, p.1 i < n i - 1 then (step n (h.choose, true) p.1, G (h.choose, true) p.2) else p

lemma topNext_pos {n : Fin d → ℕ} {Q : Type*} {G : (Fin d × Bool) → Q → Q}
    {B : Q → Set (Fin d → ℕ)} {x : Fin d → ℕ} {q : Q}
    (h : ∃ i, x i < n i - 1) :
    topNext n Q G B (x, q) = (step n (h.choose, true) x, G (h.choose, true) q) := by
  unfold topNext
  rw [dif_pos h]

lemma topNext_neg {n : Fin d → ℕ} {Q : Type*} {G : (Fin d × Bool) → Q → Q}
    {B : Q → Set (Fin d → ℕ)} {x : Fin d → ℕ} {q : Q}
    (h : ¬ ∃ i, x i < n i - 1) : topNext n Q G B (x, q) = (x, q) := by
  unfold topNext
  rw [dif_neg h]

/-- 从全零出发推到一个真值完全顶到上端（`x i = n i - 1`）的状态。 -/
theorem grid_push_to_top (n w : Fin d → ℕ) (Q : Type*) (q0 : Q)
    (G : (Fin d × Bool) → Q → Q) (B : Q → Set (Fin d → ℕ))
    (hB0 : (fun _ => 0) ∈ B q0)
    (hbox : ∀ q, ∀ x ∈ B q, ∀ i, x i < n i)
    (htrans : ∀ q (a : Fin d × Bool) (x : Fin d → ℕ), x ∈ B q → step n a x ∈ B (G a q)) :
    ∃ q : Q, (fun i => n i - 1) ∈ B q := by
  classical
  let p0 : (Fin d → ℕ) × Q := ((fun _ => 0), q0)
  let it : ℕ → ((Fin d → ℕ) × Q) := fun k => Nat.rec p0 (fun _ pk => topNext n Q G B pk) k
  have it_succ : ∀ k, it (k + 1) = topNext n Q G B (it k) := fun k => rfl
  have main : ∀ k, ((it k).1 ∈ B (it k).2) ∧
      ((∀ j < k, ∃ i, (it j).1 i < n i - 1) → coordSum (it k).1 = k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · change (fun _ : Fin d => (0 : ℕ)) ∈ B q0
        exact hB0
      · intro _
        change coordSum (fun _ : Fin d => (0 : ℕ)) = 0
        simp [coordSum]
    | succ k ih =>
      obtain ⟨hA, hD⟩ := ih
      by_cases hpos : ∃ i, (it k).1 i < n i - 1
      · have hstep : it (k + 1) =
            (step n (hpos.choose, true) (it k).1, G (hpos.choose, true) (it k).2) := by
          rw [it_succ, topNext_pos hpos]
        refine ⟨?_, ?_⟩
        · rw [hstep]
          exact htrans (it k).2 (hpos.choose, true) (it k).1 hA
        · intro hall
          have hk : ∃ i, (it k).1 i < n i - 1 := hall k (Nat.lt_succ_self k)
          have hsum : coordSum (it k).1 = k :=
            hD (fun j hj => hall j (Nat.lt_trans hj (Nat.lt_succ_self k)))
          have hxi : (it k).1 hk.choose < n hk.choose - 1 := hk.choose_spec
          have hstep2 : it (k + 1) =
              (step n (hk.choose, true) (it k).1, G (hk.choose, true) (it k).2) := by
            rw [it_succ]
            exact topNext_pos hk
          rw [hstep2, coordSum_step_add n (it k).1 hk.choose hxi, hsum]
      · have hstep : it (k + 1) = it k := by
          rw [it_succ]
          exact topNext_neg hpos
        refine ⟨?_, ?_⟩
        · rw [hstep]; exact hA
        · intro hall
          exact absurd (hall k (Nat.lt_succ_self k)) hpos
  have hN : ∀ k, (∀ j < k, ∃ i, (it j).1 i < n i - 1) → coordSum (it k).1 = k :=
    fun k => (main k).2
  have hnot : ¬ (∀ j < (∑ i : Fin d, (n i - 1)) + 1, ∃ i, (it j).1 i < n i - 1) := by
    intro hall
    have hsum := hN ((∑ i : Fin d, (n i - 1)) + 1) hall
    have hmem := (main ((∑ i : Fin d, (n i - 1)) + 1)).1
    have hbound : coordSum (it ((∑ i : Fin d, (n i - 1)) + 1)).1 ≤
        (∑ i : Fin d, (n i - 1)) := by
      have hle : ∀ i, (it ((∑ i : Fin d, (n i - 1)) + 1)).1 i ≤ n i - 1 := by
        intro i
        have h1 := hbox _ _ hmem i
        omega
      calc coordSum (it ((∑ i : Fin d, (n i - 1)) + 1)).1
          = ∑ i, (it ((∑ i : Fin d, (n i - 1)) + 1)).1 i := rfl
        _ ≤ ∑ i : Fin d, (n i - 1) := Finset.sum_le_sum (fun i _ => hle i)
    omega
  push_neg at hnot
  obtain ⟨j, _, hjnot⟩ := hnot
  refine ⟨(it j).2, ?_⟩
  have hmem := (main j).1
  have hfun : (it j).1 = fun i => n i - 1 := by
    funext i
    have h1 := hbox _ _ hmem i
    have h2 : n i - 1 ≤ (it j).1 i := hjnot i
    omega
  rw [hfun] at hmem
  exact hmem

/-- `s` 的满射：箱内任意目标向量都能被某个状态的 `hiIdx` 精确取到。 -/
theorem grid_target_reachable_upper (n w : Fin d → ℕ) (hwn : ∀ i, w i < n i)
    (Q : Type*) (q0 : Q) (G : (Fin d × Bool) → Q → Q) (B : Q → Set (Fin d → ℕ))
    (hB0 : (fun _ => 0) ∈ B q0) (hne : ∀ q, (B q).Nonempty)
    (hbox : ∀ q, ∀ x ∈ B q, ∀ i, x i < n i)
    (hspan : ∀ q, ∀ x ∈ B q, ∀ y ∈ B q, ∀ i, x i ≤ y i + w i)
    (htrans : ∀ q (a : Fin d × Bool) (x : Fin d → ℕ), x ∈ B q → step n a x ∈ B (G a q))
    (z : Fin d → ℕ) (hz : ∀ i, z i < n i - w i) :
    ∃ q : Q, ∀ i, hiIdx n w (B q) i = z i := by
  classical
  have hn : ∀ i, 0 < n i := fun i => by have := hwn i; omega
  obtain ⟨qT, htop⟩ := grid_push_to_top n w Q q0 G B hB0 hbox htrans
  have hB0' : (fun _ => (0 : ℕ)) ∈ (fun q => mirror n '' B q) qT := by
    refine ⟨(fun i => n i - 1), htop, ?_⟩
    funext k
    simp [mirror]
  have hne' : ∀ q, ((fun q => mirror n '' B q) q).Nonempty := fun q => (hne q).image _
  have hbox' : ∀ q, ∀ u ∈ (fun q => mirror n '' B q) q, ∀ i, u i < n i := by
    intro q u hu i
    obtain ⟨x, hx, rfl⟩ := hu
    have h1 : x i < n i := hbox q x hx i
    simp only [mirror]
    omega
  have hspan' : ∀ q, ∀ u ∈ (fun q => mirror n '' B q) q,
      ∀ v ∈ (fun q => mirror n '' B q) q, ∀ i, u i ≤ v i + w i := by
    intro q u hu v hv i
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    have h1 : y i ≤ x i + w i := hspan q y hy x hx i
    have h2 : x i < n i := hbox q x hx i
    have h3 : y i < n i := hbox q y hy i
    simp only [mirror]
    omega
  have htrans' : ∀ q (a : Fin d × Bool) (u : Fin d → ℕ),
      u ∈ (fun q => mirror n '' B q) q →
      step n a u ∈ (fun q => mirror n '' B q) ((fun a q => G (swapAct a) q) a q) := by
    intro q a u hu
    obtain ⟨x, hx, rfl⟩ := hu
    exact ⟨step n (swapAct a) x, htrans q (swapAct a) x hx,
      (mirror_step n hn a (hbox q x hx)).symm⟩
  have hz' : ∀ i, n i - w i - 1 - z i < n i - w i := by
    intro i
    have h := hz i
    omega
  obtain ⟨q, hq⟩ := grid_target_reachable n w hwn Q qT ((fun a q => G (swapAct a) q))
    (fun q => mirror n '' B q) hB0' hne' hbox' hspan' htrans'
    (fun i => n i - w i - 1 - z i) hz'
  refine ⟨q, fun i => ?_⟩
  have h1 : loIdx n w ((fun q => mirror n '' B q) q) i = n i - w i - 1 - z i := hq i
  unfold hiIdx
  rw [h1]
  have h := hz i
  omega

/-! ### 取等 ⇒ `s = r`（书第 5 步前半） -/

/-- 若 `B` 中有元素在第 `i` 维取 0，则 `loIdx` 在该维为 0。 -/
lemma loIdx_eq_zero_of_exists (n w : Fin d → ℕ) {B : Set (Fin d → ℕ)} {i : Fin d}
    (h : ∃ x ∈ B, x i = 0) : loIdx n w B i = 0 := by
  obtain ⟨x, hx, hxi⟩ := h
  have hmem : 0 ∈ (fun y => y i) '' B := ⟨x, hx, hxi⟩
  have h1 : sInf ((fun y => y i) '' B) ≤ 0 := Nat.sInf_le hmem
  have h2 : sInf ((fun y => y i) '' B) = 0 := Nat.le_antisymm h1 (Nat.zero_le _)
  unfold loIdx
  rw [h2]
  exact min_eq_left (Nat.zero_le _)

/-- 学生状态的窗口左端向量，看成直积计数器 `∏_i {0,…,K_i-1}` 的状态。 -/
noncomputable def rvec (n w : Fin d → ℕ) (hwn : ∀ i, w i < n i) {Q : Type*}
    (B : Q → Set (Fin d → ℕ)) (q : Q) : (i : Fin d) → Fin (n i - w i) :=
  fun i => ⟨loIdx n w (B q) i, by
    have h1 : loIdx n w (B q) i ≤ n i - w i - 1 := min_le_right _ _
    have h2 := hwn i
    omega⟩

/-- 学生状态的窗口右端向量。 -/
noncomputable def svec (n w : Fin d → ℕ) (hwn : ∀ i, w i < n i) {Q : Type*}
    (B : Q → Set (Fin d → ℕ)) (q : Q) : (i : Fin d) → Fin (n i - w i) :=
  fun i => ⟨hiIdx n w (B q) i, by
    have h1 : hiIdx n w (B q) i ≤ n i - w i - 1 := hiIdx_le_upper _ _ _ _
    have h2 := hwn i
    omega⟩

lemma rvec_apply (n w : Fin d → ℕ) (hwn : ∀ i, w i < n i) {Q : Type*}
    (B : Q → Set (Fin d → ℕ)) (q : Q) (i : Fin d) :
    (rvec n w hwn B q i : ℕ) = loIdx n w (B q) i := rfl

lemma svec_apply (n w : Fin d → ℕ) (hwn : ∀ i, w i < n i) {Q : Type*}
    (B : Q → Set (Fin d → ℕ)) (q : Q) (i : Fin d) :
    (svec n w hwn B q i : ℕ) = hiIdx n w (B q) i := rfl

/-- **取等刚性的核心一步**：`|Q| = ∏ K_i` 时 `s = r` 逐点成立。 -/
theorem grid_equality_s_eq_r (n w : Fin d → ℕ) (hwn : ∀ i, w i < n i)
    (Q : Type*) [Fintype Q] (q0 : Q) (G : (Fin d × Bool) → Q → Q)
    (B : Q → Set (Fin d → ℕ))
    (hB0 : (fun _ => 0) ∈ B q0)
    (hne : ∀ q, (B q).Nonempty)
    (hbox : ∀ q, ∀ x ∈ B q, ∀ i, x i < n i)
    (hspan : ∀ q, ∀ x ∈ B q, ∀ y ∈ B q, ∀ i, x i ≤ y i + w i)
    (htrans : ∀ q (a : Fin d × Bool) (x : Fin d → ℕ), x ∈ B q → step n a x ∈ B (G a q))
    (hcard : Fintype.card Q = ∏ i, (n i - w i)) :
    ∀ (q : Q) (i : Fin d), hiIdx n w (B q) i = loIdx n w (B q) i := by
  classical
  have hcardbox : Fintype.card Q = Fintype.card ((i : Fin d) → Fin (n i - w i)) := by
    rw [hcard, Fintype.card_pi]
    simp
  -- r 的单射性（书第 5 步：r 双射）
  have hinj_fun : Function.Injective (fun q : Q => fun i => loIdx n w (B q) i) :=
    grid_equality_injective n w hwn Q q0 G B hB0 hne hbox hspan htrans hcard
  have hinj : Function.Injective (rvec n w hwn B) := by
    intro q q' h
    apply hinj_fun
    funext i
    have h1 : (rvec n w hwn B q i : ℕ) = (rvec n w hwn B q' i : ℕ) := by
      rw [h]
    simpa [rvec] using h1
  have hbijr : Function.Bijective (rvec n w hwn B) :=
    (Fintype.bijective_iff_injective_and_card (rvec n w hwn B)).mpr ⟨hinj, hcardbox⟩
  -- s 的满射性（镜像贪心）
  have hsurj : Function.Surjective (svec n w hwn B) := by
    intro z
    have hz : ∀ i, (z i : ℕ) < n i - w i := fun i => (z i).isLt
    obtain ⟨q, hq⟩ := grid_target_reachable_upper n w hwn Q q0 G B hB0 hne hbox hspan
      htrans (fun i => ((z i : ℕ))) hz
    refine ⟨q, ?_⟩
    funext i
    exact Fin.ext (by simpa [svec] using hq i)
  have hbijs : Function.Bijective (svec n w hwn B) :=
    (Fintype.bijective_iff_surjective_and_card (svec n w hwn B)).mpr ⟨hsurj, hcardbox⟩
  -- 双重求和的坐标和相同
  have hsumr : ∀ i : Fin d, (∑ q : Q, (rvec n w hwn B q i : ℕ)) =
      ∑ z : ((i : Fin d) → Fin (n i - w i)), (z i : ℕ) := by
    intro i
    exact Fintype.sum_bijective (rvec n w hwn B) hbijr
      (fun q : Q => (rvec n w hwn B q i : ℕ)) (fun z => (z i : ℕ)) (fun q => rfl)
  have hsums : ∀ i : Fin d, (∑ q : Q, (svec n w hwn B q i : ℕ)) =
      ∑ z : ((i : Fin d) → Fin (n i - w i)), (z i : ℕ) := by
    intro i
    exact Fintype.sum_bijective (svec n w hwn B) hbijs
      (fun q : Q => (svec n w hwn B q i : ℕ)) (fun z => (z i : ℕ)) (fun q => rfl)
  -- 逐点 s ≤ r
  have hle : ∀ (q : Q) (i : Fin d),
      (svec n w hwn B q i : ℕ) ≤ (rvec n w hwn B q i : ℕ) := by
    intro q i
    exact hiIdx_le_loIdx n w hwn (hbox q) (hspan q) (hne q) i
  intro q i
  -- 逐坐标求和相等 ⇒ 逐点相等
  have hzero : (∑ q' : Q, ((rvec n w hwn B q' i : ℕ) - (svec n w hwn B q' i : ℕ))) = 0 := by
    have hsplit : (∑ q' : Q, (rvec n w hwn B q' i : ℕ)) =
        (∑ q' : Q, (svec n w hwn B q' i : ℕ)) +
        ∑ q' : Q, ((rvec n w hwn B q' i : ℕ) - (svec n w hwn B q' i : ℕ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q' _
      exact (Nat.add_sub_of_le (hle q' i)).symm
    have h1 := hsumr i
    have h2 := hsums i
    omega
  have hq0 : (rvec n w hwn B q i : ℕ) - (svec n w hwn B q i : ℕ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun q' _ => Nat.zero_le _)).mp hzero q (Finset.mem_univ q)
  have hfin : rvec n w hwn B q i = svec n w hwn B q i := by
    apply Fin.ext
    show (rvec n w hwn B q i : ℕ) = (svec n w hwn B q i : ℕ)
    exact Nat.le_antisymm (Nat.le_of_sub_eq_zero hq0) (hle q i)
  have := congrArg (fun x : Fin (n i - w i) => (x : ℕ)) hfin
  simpa [rvec, svec] using this.symm

/-! ### 取等 ⇒ 每步只动一维且精确 `±1`（书第 5 步后半） -/

lemma min_add_iter (a m k : ℕ) : min (min (a + k) m + 1) m = min (a + (k + 1)) m := by
  have hsum : a + (k + 1) = a + k + 1 := by omega
  by_cases h : a + k ≤ m
  · have hmin : min (a + k) m = a + k := min_eq_left h
    rw [hmin, hsum]
  · have hlt : m < a + k := Nat.lt_of_not_le h
    have hmin : min (a + k) m = m := min_eq_right (le_of_lt hlt)
    rw [hmin]
    have h2 : m ≤ m + 1 := by omega
    have h3 : m ≤ a + (k + 1) := by omega
    rw [min_eq_right h2, min_eq_right h3]

lemma sub_iter_coord (a k : ℕ) : max (max (a - k) 0 - 1) 0 = max (a - (k + 1)) 0 := by
  by_cases h : a - k = 0
  · have h2 : a - (k + 1) = 0 := by omega
    rw [h, h2]
    rfl
  · have hk : a - k - 1 = a - (k + 1) := by omega
    have h1 : max (a - k) 0 = a - k := max_eq_left (Nat.zero_le _)
    rw [h1, hk]

/-- 自环状态下反复"加 `i`"：见证真值第 `i` 维饱和到 `n i - 1`（其余维不动）。 -/
lemma iter_add_mem (n : Fin d → ℕ) {Q : Type*} {G : (Fin d × Bool) → Q → Q}
    {B : Q → Set (Fin d → ℕ)}
    (htrans : ∀ q (a : Fin d × Bool) (x : Fin d → ℕ), x ∈ B q → step n a x ∈ B (G a q))
    (hbox : ∀ q x, x ∈ B q → ∀ j, x j < n j)
    {q : Q} {i : Fin d} (hfix : G (i, true) q = q) {x : Fin d → ℕ} (hx : x ∈ B q) :
    ∀ k : ℕ, (fun j => if j = i then min (x i + k) (n i - 1) else x j) ∈ B q := by
  intro k
  induction k with
  | zero =>
    have h1 : x i < n i := hbox q x hx i
    have hfun : (fun j => if j = i then min (x i + 0) (n i - 1) else x j) = x := by
      funext j
      by_cases hj : j = i
      · cases hj
        simp only [if_true, Nat.add_zero]
        exact min_eq_left (by omega)
      · simp [hj]
    rw [hfun]
    exact hx
  | succ k ih =>
    have hmin : min (min (x i + k) (n i - 1) + 1) (n i - 1) = min (x i + (k + 1)) (n i - 1) :=
      min_add_iter (x i) (n i - 1) k
    have hfun : step n (i, true) (fun j => if j = i then min (x i + k) (n i - 1) else x j) =
        fun j => if j = i then min (x i + (k + 1)) (n i - 1) else x j := by
      funext j
      by_cases hj : j = i
      · cases hj
        simp only [step, if_true, hmin]
      · simp [step, hj]
    have hmem : step n (i, true) (fun j => if j = i then min (x i + k) (n i - 1) else x j) ∈
        B (G (i, true) q) := htrans q (i, true) _ ih
    rw [hfix, hfun] at hmem
    exact hmem

/-- 自环状态下反复"减 `i`"：见证真值第 `i` 维降到 `0`（其余维不动）。 -/
lemma iter_sub_mem (n : Fin d → ℕ) {Q : Type*} {G : (Fin d × Bool) → Q → Q}
    {B : Q → Set (Fin d → ℕ)}
    (htrans : ∀ q (a : Fin d × Bool) (x : Fin d → ℕ), x ∈ B q → step n a x ∈ B (G a q))
    {q : Q} {i : Fin d} (hfix : G (i, false) q = q) {x : Fin d → ℕ} (hx : x ∈ B q) :
    ∀ k : ℕ, (fun j => if j = i then max (x i - k) 0 else x j) ∈ B q := by
  intro k
  induction k with
  | zero =>
    have hfun : (fun j => if j = i then max (x i - 0) 0 else x j) = x := by
      funext j
      by_cases hj : j = i
      · cases hj
        simp only [if_true, Nat.sub_zero]
        exact max_eq_left (Nat.zero_le _)
      · simp [hj]
    rw [hfun]
    exact hx
  | succ k ih =>
    have hcoord : max (max (x i - k) 0 - 1) 0 = max (x i - (k + 1)) 0 :=
      sub_iter_coord (x i) k
    have hfun : step n (i, false) (fun j => if j = i then max (x i - k) 0 else x j) =
        fun j => if j = i then max (x i - (k + 1)) 0 else x j := by
      funext j
      by_cases hj : j = i
      · cases hj
        have h1 : step n (i, false) (fun j => if j = i then max (x i - k) 0 else x j) i =
            max (x i - k) 0 - 1 := by simp [step]
        have h2 : max (x i - k) 0 - 1 = max (max (x i - k) 0 - 1) 0 :=
          (max_eq_left (Nat.zero_le _)).symm
        calc step n (i, false) (fun j => if j = i then max (x i - k) 0 else x j) i
            = max (x i - k) 0 - 1 := h1
          _ = max (max (x i - k) 0 - 1) 0 := h2
          _ = max (x i - (k + 1)) 0 := hcoord
          _ = (if i = i then max (x i - (k + 1)) 0 else x i) := (if_pos rfl).symm
      · simp [step, hj]
    have hmem : step n (i, false) (fun j => if j = i then max (x i - k) 0 else x j) ∈
        B (G (i, false) q) := htrans q (i, false) _ ih
    rw [hfix, hfun] at hmem
    exact hmem

/-- 只要某个真值第 `i` 维已顶到 `n i - 1`，`hiIdx` 在该维就是 `K_i - 1`。 -/
lemma hiIdx_eq_upper_of_top_coord (n w : Fin d → ℕ) {B : Set (Fin d → ℕ)} {i : Fin d}
    (h : ∃ x ∈ B, x i = n i - 1) : hiIdx n w B i = n i - w i - 1 := by
  obtain ⟨x, hx, hxi⟩ := h
  have hmem : mirror n x ∈ mirror n '' B := ⟨x, hx, rfl⟩
  have hzero : mirror n x i = 0 := by
    simp only [mirror]
    omega
  have hz : loIdx n w (mirror n '' B) i = 0 :=
    loIdx_eq_zero_of_exists n w ⟨mirror n x, hmem, hzero⟩
  unfold hiIdx
  rw [hz, Nat.sub_zero]

/-- 取等时 `rvec` 单射（`grid_equality_injective` 的向量版）。 -/
lemma rvec_injective_of_card (n w : Fin d → ℕ) (hwn : ∀ i, w i < n i)
    (Q : Type*) [Fintype Q] (q0 : Q) (G : (Fin d × Bool) → Q → Q)
    (B : Q → Set (Fin d → ℕ))
    (hB0 : (fun _ => 0) ∈ B q0) (hne : ∀ q, (B q).Nonempty)
    (hbox : ∀ q, ∀ x ∈ B q, ∀ i, x i < n i)
    (hspan : ∀ q, ∀ x ∈ B q, ∀ y ∈ B q, ∀ i, x i ≤ y i + w i)
    (htrans : ∀ q (a : Fin d × Bool) (x : Fin d → ℕ), x ∈ B q → step n a x ∈ B (G a q))
    (hcard : Fintype.card Q = ∏ i, (n i - w i)) :
    Function.Injective (rvec n w hwn B) := by
  have hinj_fun : Function.Injective (fun q : Q => fun i => loIdx n w (B q) i) :=
    grid_equality_injective n w hwn Q q0 G B hB0 hne hbox hspan htrans hcard
  intro q q' h
  apply hinj_fun
  funext i
  have h1 : (rvec n w hwn B q i : ℕ) = (rvec n w hwn B q' i : ℕ) := by rw [h]
  simpa [rvec] using h1

/-- 取等刚性第 (3) 步 · 非目标维：任何动作都不改变非目标维的 `loIdx`。 -/
theorem grid_step_rigid_nontarget (n w : Fin d → ℕ) (hwn : ∀ i, w i < n i)
    (Q : Type*) [Fintype Q] (q0 : Q) (G : (Fin d × Bool) → Q → Q)
    (B : Q → Set (Fin d → ℕ))
    (hB0 : (fun _ => 0) ∈ B q0) (hne : ∀ q, (B q).Nonempty)
    (hbox : ∀ q, ∀ x ∈ B q, ∀ i, x i < n i)
    (hspan : ∀ q, ∀ x ∈ B q, ∀ y ∈ B q, ∀ i, x i ≤ y i + w i)
    (htrans : ∀ q (a : Fin d × Bool) (x : Fin d → ℕ), x ∈ B q → step n a x ∈ B (G a q))
    (hcard : Fintype.card Q = ∏ i, (n i - w i))
    (q : Q) (a : Fin d × Bool) (j : Fin d) (h : j ≠ a.1) :
    loIdx n w (B (G a q)) j = loIdx n w (B q) j := by
  classical
  have hn : ∀ i, 0 < n i := fun i => by have := hwn i; omega
  have hsr := grid_equality_s_eq_r n w hwn Q q0 G B hB0 hne hbox hspan htrans hcard
  have hsub : step n a '' B q ⊆ B (G a q) := by
    rintro v ⟨x, hx, rfl⟩
    exact htrans q a x hx
  have hne' : (B q).Nonempty := hne q
  have h1 : loIdx n w (B (G a q)) j ≤ loIdx n w (B q) j := by
    have h0 := loIdx_le_of_subset n w hsub j (hne'.image _)
    rw [loIdx_step_ne n w h] at h0
    exact h0
  have h2 : loIdx n w (B q) j ≤ loIdx n w (B (G a q)) j := by
    have h0 : hiIdx n w (step n a '' B q) j = hiIdx n w (B q) j :=
      hiIdx_step_ne n w hn (hbox q) h
    have h3 : hiIdx n w (step n a '' B q) j ≤ hiIdx n w (B (G a q)) j :=
      hiIdx_le_of_subset n w hsub (hne'.image _) j
    have h4 : hiIdx n w (B q) j ≤ hiIdx n w (B (G a q)) j := by
      rw [← h0]
      exact h3
    rw [← hsr q j, ← hsr (G a q) j]
    exact h4
  exact le_antisymm h1 h2

/-- 取等刚性第 (3) 步 · 加一维：目标维精确 `+1`（到顶则停住），非目标维不动。 -/
theorem grid_step_rigid_add (n w : Fin d → ℕ) (hwn : ∀ i, w i < n i)
    (Q : Type*) [Fintype Q] (q0 : Q) (G : (Fin d × Bool) → Q → Q)
    (B : Q → Set (Fin d → ℕ))
    (hB0 : (fun _ => 0) ∈ B q0) (hne : ∀ q, (B q).Nonempty)
    (hbox : ∀ q, ∀ x ∈ B q, ∀ i, x i < n i)
    (hspan : ∀ q, ∀ x ∈ B q, ∀ y ∈ B q, ∀ i, x i ≤ y i + w i)
    (htrans : ∀ q (a : Fin d × Bool) (x : Fin d → ℕ), x ∈ B q → step n a x ∈ B (G a q))
    (hcard : Fintype.card Q = ∏ i, (n i - w i))
    (q : Q) (i : Fin d) :
    (∀ j : Fin d, j ≠ i → loIdx n w (B (G (i, true) q)) j = loIdx n w (B q) j) ∧
    loIdx n w (B (G (i, true) q)) i = min (loIdx n w (B q) i + 1) (n i - w i - 1) := by
  classical
  have hn : ∀ i, 0 < n i := fun i => by have := hwn i; omega
  have hsr := grid_equality_s_eq_r n w hwn Q q0 G B hB0 hne hbox hspan htrans hcard
  have hinj : Function.Injective (rvec n w hwn B) :=
    rvec_injective_of_card n w hwn Q q0 G B hB0 hne hbox hspan htrans hcard
  have hsub : step n (i, true) '' B q ⊆ B (G (i, true) q) := by
    rintro v ⟨x, hx, rfl⟩
    exact htrans q (i, true) x hx
  have hne' : (B q).Nonempty := hne q
  refine ⟨?_, ?_⟩
  · intro j hj
    exact grid_step_rigid_nontarget n w hwn Q q0 G B hB0 hne hbox hspan htrans hcard q
      (i, true) j (by simpa using hj)
  · set c := n i - w i - 1 with hc
    have hlow : loIdx n w (B q) i ≤ loIdx n w (B (G (i, true) q)) i := by
      have h1 : hiIdx n w (B q) i ≤ hiIdx n w (step n (i, true) '' B q) i :=
        hiIdx_step_add_ge n w hn (hbox q) hne' i
      have h2 : hiIdx n w (step n (i, true) '' B q) i ≤ hiIdx n w (B (G (i, true) q)) i :=
        hiIdx_le_of_subset n w hsub (hne'.image _) i
      have h3 : hiIdx n w (B q) i ≤ hiIdx n w (B (G (i, true) q)) i := le_trans h1 h2
      rw [← hsr q i, ← hsr (G (i, true) q) i]
      exact h3
    have hup1 : loIdx n w (B (G (i, true) q)) i ≤ loIdx n w (B q) i + 1 := by
      have h1 : loIdx n w (B (G (i, true) q)) i ≤ loIdx n w (step n (i, true) '' B q) i :=
        loIdx_le_of_subset n w hsub i (hne'.image _)
      have h2 : loIdx n w (step n (i, true) '' B q) i ≤ loIdx n w (B q) i + 1 :=
        loIdx_step_add_le n w hne' i
      exact le_trans h1 h2
    have hup2 : loIdx n w (B (G (i, true) q)) i ≤ c := min_le_right _ _
    have hupper : loIdx n w (B (G (i, true) q)) i ≤ min (loIdx n w (B q) i + 1) c :=
      le_min hup1 hup2
    have hcle : loIdx n w (B q) i ≤ c := min_le_right _ _
    by_cases htop : loIdx n w (B q) i = c
    · have hmin : min (loIdx n w (B q) i + 1) c = c := by
        rw [htop]
        exact min_eq_right (by omega)
      rw [hmin]
      have hu : loIdx n w (B (G (i, true) q)) i ≤ c := le_trans hupper (min_le_right _ _)
      have hl : c ≤ loIdx n w (B (G (i, true) q)) i := by
        rw [← htop]
        exact hlow
      exact le_antisymm hu hl
    · have hlt : loIdx n w (B q) i < c := by omega
      have hmin : min (loIdx n w (B q) i + 1) c = loIdx n w (B q) i + 1 := min_eq_left (by omega)
      rw [hmin]
      by_contra hbad
      have heq : loIdx n w (B (G (i, true) q)) i = loIdx n w (B q) i := by
        rcases Nat.eq_or_lt_of_le hlow with h | h
        · exact h.symm
        · exact absurd (by omega : loIdx n w (B (G (i, true) q)) i = loIdx n w (B q) i + 1) hbad
      have hvec : rvec n w hwn B (G (i, true) q) = rvec n w hwn B q := by
        funext j
        by_cases hj : j = i
        · cases hj
          exact Fin.ext (by simpa [rvec] using heq)
        · have h1 := grid_step_rigid_nontarget n w hwn Q q0 G B hB0 hne hbox hspan htrans
            hcard q (i, true) j (by simpa using hj)
          exact Fin.ext (by simpa [rvec] using h1)
      have hfix : G (i, true) q = q := hinj hvec
      obtain ⟨x, hx⟩ := hne q
      have hiter := iter_add_mem n htrans (fun q' x' hx' j => hbox q' x' hx' j) hfix hx
        (n i - 1 - x i)
      have hxi : min (x i + (n i - 1 - x i)) (n i - 1) = n i - 1 := by
        have hxlt : x i < n i := hbox q x hx i
        omega
      have hcoord : ∃ y ∈ B q, y i = n i - 1 := by
        refine ⟨fun j => if j = i then min (x i + (n i - 1 - x i)) (n i - 1) else x j, hiter, ?_⟩
        simp only [if_true, hxi]
      have hup : hiIdx n w (B q) i = c := hiIdx_eq_upper_of_top_coord n w hcoord
      have hcontr : loIdx n w (B q) i = c := by
        rw [← hsr q i]
        exact hup
      omega

/-- 取等刚性第 (3) 步 · 减一维：目标维精确 `-1`（到 0 则停住），非目标维不动。 -/
theorem grid_step_rigid_sub (n w : Fin d → ℕ) (hwn : ∀ i, w i < n i)
    (Q : Type*) [Fintype Q] (q0 : Q) (G : (Fin d × Bool) → Q → Q)
    (B : Q → Set (Fin d → ℕ))
    (hB0 : (fun _ => 0) ∈ B q0) (hne : ∀ q, (B q).Nonempty)
    (hbox : ∀ q, ∀ x ∈ B q, ∀ i, x i < n i)
    (hspan : ∀ q, ∀ x ∈ B q, ∀ y ∈ B q, ∀ i, x i ≤ y i + w i)
    (htrans : ∀ q (a : Fin d × Bool) (x : Fin d → ℕ), x ∈ B q → step n a x ∈ B (G a q))
    (hcard : Fintype.card Q = ∏ i, (n i - w i))
    (q : Q) (i : Fin d) :
    (∀ j : Fin d, j ≠ i → loIdx n w (B (G (i, false) q)) j = loIdx n w (B q) j) ∧
    loIdx n w (B (G (i, false) q)) i = loIdx n w (B q) i - 1 := by
  classical
  have hn : ∀ i, 0 < n i := fun i => by have := hwn i; omega
  have hsr := grid_equality_s_eq_r n w hwn Q q0 G B hB0 hne hbox hspan htrans hcard
  have hinj : Function.Injective (rvec n w hwn B) :=
    rvec_injective_of_card n w hwn Q q0 G B hB0 hne hbox hspan htrans hcard
  have hsub : step n (i, false) '' B q ⊆ B (G (i, false) q) := by
    rintro v ⟨x, hx, rfl⟩
    exact htrans q (i, false) x hx
  have hne' : (B q).Nonempty := hne q
  refine ⟨?_, ?_⟩
  · intro j hj
    exact grid_step_rigid_nontarget n w hwn Q q0 G B hB0 hne hbox hspan htrans hcard q
      (i, false) j (by simpa using hj)
  · have hup : loIdx n w (B (G (i, false) q)) i ≤ loIdx n w (B q) i := by
      have h1 : loIdx n w (B (G (i, false) q)) i ≤ loIdx n w (step n (i, false) '' B q) i :=
        loIdx_le_of_subset n w hsub i (hne'.image _)
      have h2 : loIdx n w (step n (i, false) '' B q) i ≤ loIdx n w (B q) i :=
        loIdx_step_sub_le n w hne' i
      exact le_trans h1 h2
    have hlow : loIdx n w (B q) i - 1 ≤ loIdx n w (B (G (i, false) q)) i := by
      have h1 : hiIdx n w (B q) i ≤ hiIdx n w (step n (i, false) '' B q) i + 1 :=
        hiIdx_step_sub_ge n w hn (hbox q) hne' i
      have h2 : hiIdx n w (step n (i, false) '' B q) i ≤ hiIdx n w (B (G (i, false) q)) i :=
        hiIdx_le_of_subset n w hsub (hne'.image _) i
      have h3 : hiIdx n w (B q) i ≤ hiIdx n w (B (G (i, false) q)) i + 1 := by omega
      have e1 : hiIdx n w (B q) i = loIdx n w (B q) i := hsr q i
      have e2 : hiIdx n w (B (G (i, false) q)) i = loIdx n w (B (G (i, false) q)) i :=
        hsr (G (i, false) q) i
      omega
    by_cases hzero : loIdx n w (B q) i = 0
    · have : loIdx n w (B q) i - 1 = 0 := by omega
      omega
    · have hpos : 0 < loIdx n w (B q) i := by omega
      have heq : loIdx n w (B (G (i, false) q)) i ≠ loIdx n w (B q) i := by
        intro hsame
        have hvec : rvec n w hwn B (G (i, false) q) = rvec n w hwn B q := by
          funext j
          by_cases hj : j = i
          · cases hj
            exact Fin.ext (by simpa [rvec] using hsame)
          · have h1 := grid_step_rigid_nontarget n w hwn Q q0 G B hB0 hne hbox hspan htrans
              hcard q (i, false) j (by simpa using hj)
            exact Fin.ext (by simpa [rvec] using h1)
        have hfix : G (i, false) q = q := hinj hvec
        obtain ⟨x, hx⟩ := hne q
        have hiter := iter_sub_mem n htrans hfix hx (x i)
        have hcoord : ∃ y ∈ B q, y i = 0 := by
          refine ⟨fun j => if j = i then max (x i - x i) 0 else x j, hiter, ?_⟩
          simp only [if_true, Nat.sub_self, max_self]
        have hcontr : loIdx n w (B q) i = 0 := loIdx_eq_zero_of_exists n w hcoord
        omega
      rcases Nat.eq_or_lt_of_le hup with hsame | hlt
      · exact absurd hsame heq
      · omega

/-! ### 直积计数器的转移与图同构（书第 5 步收尾） -/

/-- 缩小计数器的直积机：动作 `(i,b)` 只把第 `i` 维加/减一并饱和到 `[0, K_i-1]`。 -/
noncomputable def prodStep (n w : Fin d → ℕ) (hwn : ∀ i, w i < n i) (a : Fin d × Bool)
    (z : (i : Fin d) → Fin (n i - w i)) : (i : Fin d) → Fin (n i - w i) :=
  fun j =>
    if h : j = a.1 then
      if a.2 then
        ⟨min ((z j).val + 1) (n j - w j - 1), by
          have h1 : min ((z j).val + 1) (n j - w j - 1) ≤ n j - w j - 1 := min_le_right _ _
          have h2 := hwn j
          omega⟩
      else
        ⟨(z j).val - 1, by
          have h2 := hwn j
          omega⟩
    else z j

/-- **R4 取等刚性（主结论）**：状态数恰为 `∏ (n i - w i)` 时，学生的保初态、保动作标号
转移图同构于各缩小计数器 `{0,…,K_i-1}` 的直积，动作即 `prodStep`。 -/
theorem grid_equality_rigid (n w : Fin d → ℕ) (hwn : ∀ i, w i < n i)
    (Q : Type*) [Fintype Q] (q0 : Q) (G : (Fin d × Bool) → Q → Q)
    (B : Q → Set (Fin d → ℕ))
    (hB0 : (fun _ => 0) ∈ B q0) (hne : ∀ q, (B q).Nonempty)
    (hbox : ∀ q, ∀ x ∈ B q, ∀ i, x i < n i)
    (hspan : ∀ q, ∀ x ∈ B q, ∀ y ∈ B q, ∀ i, x i ≤ y i + w i)
    (htrans : ∀ q (a : Fin d × Bool) (x : Fin d → ℕ), x ∈ B q → step n a x ∈ B (G a q))
    (hcard : Fintype.card Q = ∏ i, (n i - w i)) :
    ∃ e : Q → ((i : Fin d) → Fin (n i - w i)),
      Function.Bijective e ∧
      e q0 = (fun i => (⟨0, by have := hwn i; omega⟩ : Fin (n i - w i))) ∧
      (∀ (q : Q) (a : Fin d × Bool), e (G a q) = prodStep n w hwn a (e q)) := by
  classical
  have hinj : Function.Injective (rvec n w hwn B) :=
    rvec_injective_of_card n w hwn Q q0 G B hB0 hne hbox hspan htrans hcard
  have hcardbox : Fintype.card Q = Fintype.card ((i : Fin d) → Fin (n i - w i)) := by
    rw [hcard, Fintype.card_pi]
    simp
  have hbij : Function.Bijective (rvec n w hwn B) :=
    (Fintype.bijective_iff_injective_and_card (rvec n w hwn B)).mpr ⟨hinj, hcardbox⟩
  have hstep : ∀ (q : Q) (a : Fin d × Bool) (i : Fin d),
      loIdx n w (B (G a q)) i = (prodStep n w hwn a (rvec n w hwn B q) i : ℕ) := by
    intro q a i
    obtain ⟨j, b⟩ := a
    cases b
    · by_cases hij : i = j
      · rw [hij]
        have h := (grid_step_rigid_sub n w hwn Q q0 G B hB0 hne hbox hspan htrans hcard q j).2
        rw [h]
        simp [prodStep, rvec_apply]
      · have h := grid_step_rigid_nontarget n w hwn Q q0 G B hB0 hne hbox hspan htrans hcard q
          (j, false) i (by simpa using hij)
        rw [h]
        simp [prodStep, rvec_apply, hij]
    · by_cases hij : i = j
      · rw [hij]
        have h := (grid_step_rigid_add n w hwn Q q0 G B hB0 hne hbox hspan htrans hcard q j).2
        rw [h]
        simp [prodStep, rvec_apply]
      · have h := grid_step_rigid_nontarget n w hwn Q q0 G B hB0 hne hbox hspan htrans hcard q
          (j, true) i (by simpa using hij)
        rw [h]
        simp [prodStep, rvec_apply, hij]
  refine ⟨rvec n w hwn B, hbij, ?_, ?_⟩
  · funext i
    exact Fin.ext (by rw [rvec_apply, loIdx_zero_mem n w hB0 i])
  · intro q a
    funext i
    exact Fin.ext (by
      show (rvec n w hwn B (G a q) i : ℕ) = (prodStep n w hwn a (rvec n w hwn B q) i : ℕ)
      rw [rvec_apply]
      exact hstep q a i)

end MathlibEnv.V6R20.GridRigid
