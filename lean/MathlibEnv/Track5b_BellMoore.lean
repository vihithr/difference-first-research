/-
# MathlibEnv.Track5b_BellMoore

Track 5 补全（T5.3 / T5.4）：

## T5.3：传递性压缩自由度 —— Bell 数 `B₄ = 15`

`Fin 4` 上的合法等价关系（即 `Setoid (Fin 4)`，也即 `Fin 4` 的集合划分）精确有 15 个。
证明路线（「最小代表元编码」）：

* 每个等价关系 `s` 都有唯一的最小代表元映射 `minRep s : Fin 4 → Fin 4`，
  `minRep s i = min {j | s j i}`；
* 反之每个满足「幂等 + 不增」的好代表元映射 `f`（`GoodRep`）都给出核等价关系
  `Setoid.ker f`，且 `minRep (Setoid.ker f) = f`；
* 由此得到双射 `Setoid (Fin 4) ≃ {f // GoodRep f}`，再用 `decide` 对 256 个候选映射
  做有限校验，恰有 15 个 `GoodRep`。

## T5.4：一般观察族重构的 Moore 闭包算子

对任意 `n`、`W : Set (Fin n → Bool)`、观察族 `J : Set (Finset (Fin n))`，
重构算子 `W ↦ ReconSet W J` 满足扩张性、对 `W` 单调、对 `J` 反单调、幂等性，
即一个（反变一阶的）Moore 闭包算子。另给出「缺口」版本：
`ReconSetR W r = W` 当且仅当没有 `W` 外的点能冒充 `W` 中某点在所有大小 ≤ `r` 的观察集上一致。
-/
import MathlibEnv.Common

open Finset Classical

namespace MathlibEnv.Track5b

/-! ## T5.3：Bell 数 `B₄ = 15` -/

/-- 「好代表元映射」：幂等（`f ∘ f = f`）且每个点映到不大于自身的点。 -/
def GoodRep (f : Fin 4 → Fin 4) : Prop :=
  (∀ i, f (f i) = f i) ∧ ∀ i, f i ≤ i

/-- `GoodRep` 的可计算布尔版本，用于 `decide` 做 256 个候选的有限枚举。 -/
def goodRepB (f : Fin 4 → Fin 4) : Bool :=
  (List.finRange 4).all (fun i => decide (f (f i) = f i)) &&
    (List.finRange 4).all (fun i => Nat.ble (f i).val i.val)

theorem goodRepB_eq_true (f : Fin 4 → Fin 4) : goodRepB f = true ↔ GoodRep f := by
  rw [goodRepB, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  unfold GoodRep
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · exact of_decide_eq_true (h1 i (List.mem_finRange i))
    · have hi := h2 i (List.mem_finRange i)
      rw [Nat.ble_eq] at hi
      exact Fin.le_iff_val_le_val.mpr hi
  · rintro ⟨h1, h2⟩
    refine ⟨fun i _ => ?_, fun i _ => ?_⟩
    · exact decide_eq_true_eq.mpr (h1 i)
    · rw [Nat.ble_eq]
      exact Fin.le_iff_val_le_val.mp (h2 i)

/-- 全体好代表元映射构成的有限集。 -/
def goodRepFinset : Finset (Fin 4 → Fin 4) :=
  Finset.univ.filter (fun f => goodRepB f = true)

theorem mem_goodRepFinset (f : Fin 4 → Fin 4) : f ∈ goodRepFinset ↔ GoodRep f := by
  simp [goodRepFinset, goodRepB_eq_true]

/-- 256 个候选映射中恰有 15 个好代表元映射（`decide` 只做 4×256 次小判定）。 -/
theorem goodRep_card : Fintype.card {f : Fin 4 → Fin 4 // GoodRep f} = 15 := by
  rw [Fintype.card_of_subtype goodRepFinset mem_goodRepFinset]
  simp only [goodRepFinset]
  decide

/-- 等价关系 `s` 的「最小代表元」：`i` 所在等价类中的最小元。 -/
noncomputable def minRep (s : Setoid (Fin 4)) (i : Fin 4) : Fin 4 :=
  (Finset.univ.filter (fun j => s j i)).min'
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, s.refl' i⟩⟩

theorem minRep_mem (s : Setoid (Fin 4)) (i : Fin 4) : s (minRep s i) i :=
  (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun j => s j i)) _)).2

theorem minRep_le_of (s : Setoid (Fin 4)) {i j : Fin 4} (h : s j i) : minRep s i ≤ j :=
  Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)

theorem minRep_le (s : Setoid (Fin 4)) (i : Fin 4) : minRep s i ≤ i :=
  minRep_le_of s (s.refl' i)

theorem minRep_idem (s : Setoid (Fin 4)) (i : Fin 4) :
    minRep s (minRep s i) = minRep s i := by
  apply le_antisymm
  · exact minRep_le s (minRep s i)
  · exact minRep_le_of s (s.trans' (minRep_mem s (minRep s i)) (minRep_mem s i))

theorem minRep_eq_iff (s : Setoid (Fin 4)) (i j : Fin 4) :
    minRep s i = minRep s j ↔ s i j := by
  constructor
  · intro h
    have h1 : s (minRep s i) i := minRep_mem s i
    have h2 : s (minRep s j) j := minRep_mem s j
    rw [h] at h1
    exact s.trans' (s.symm' h1) h2
  · intro h
    apply le_antisymm
    · exact minRep_le_of s (s.trans' (minRep_mem s j) (s.symm' h))
    · exact minRep_le_of s (s.trans' (minRep_mem s i) h)

theorem goodRep_minRep (s : Setoid (Fin 4)) : GoodRep (minRep s) :=
  ⟨minRep_idem s, minRep_le s⟩

/-- 好代表元映射 `f` 的核（`i ~ j ↔ f i = f j`）的最小代表元恰为 `f` 本身。 -/
theorem minRep_ker (f : Fin 4 → Fin 4) (hidem : ∀ i, f (f i) = f i)
    (hle : ∀ i, f i ≤ i) (i : Fin 4) : minRep (Setoid.ker f) i = f i := by
  have hmem : f i ∈ Finset.univ.filter (fun j => Setoid.ker f j i) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    show f (f i) = f i
    exact hidem i
  have hmin : minRep (Setoid.ker f) i ≤ f i := Finset.min'_le _ _ hmem
  have hbound : f i ≤ minRep (Setoid.ker f) i := by
    have hmem' : minRep (Setoid.ker f) i ∈
        Finset.univ.filter (fun j => Setoid.ker f j i) := Finset.min'_mem _ _
    have hrel : Setoid.ker f (minRep (Setoid.ker f) i) i := (Finset.mem_filter.mp hmem').2
    have hle' := hle (minRep (Setoid.ker f) i)
    rw [hrel] at hle'
    exact hle'
  exact le_antisymm hmin hbound

/-- `Fin 4` 上的等价关系与好代表元映射之间的双射。 -/
noncomputable def setoidEquivGoodRep :
    Setoid (Fin 4) ≃ {f : Fin 4 → Fin 4 // GoodRep f} where
  toFun s := ⟨minRep s, goodRep_minRep s⟩
  invFun g := Setoid.ker g.1
  left_inv s := by
    apply Setoid.ext
    intro i j
    exact minRep_eq_iff s i j
  right_inv g := by
    apply Subtype.ext
    funext i
    exact minRep_ker g.1 g.2.1 g.2.2 i

/-- 由双射搬过来的 `Fintype` 实例。 -/
noncomputable instance instFintypeSetoidFin4 : Fintype (Setoid (Fin 4)) :=
  Fintype.ofEquiv {f : Fin 4 → Fin 4 // GoodRep f} setoidEquivGoodRep.symm

/-- **T5.3**：`Fin 4` 上合法的等价关系（集合划分）精确有 15 个（Bell 数 `B₄ = 15`）。 -/
theorem bell_four_fintype_card : Fintype.card (Setoid (Fin 4)) = 15 := by
  rw [Fintype.card_congr setoidEquivGoodRep, goodRep_card]

/-- **T5.3**（`Nat.card` 形式）：`Nat.card (Setoid (Fin 4)) = 15`。 -/
theorem bell_four_nat_card : Nat.card (Setoid (Fin 4)) = 15 := by
  rw [Nat.card_eq_fintype_card, bell_four_fintype_card]

/-! ## T5.4：一般观察族重构的 Moore 闭包算子定理 -/

/-- **T5.4**（组合版）：重构算子 `W ↦ Ŵ_J` 满足
(i) 扩张性，(ii) 对 `W` 单调，(iii) 对观察族 `J` 反单调，(iv) 幂等性。
依次对应 `Common` 中的 `subset_ReconSet`、`ReconSet_mono`、`ReconSet_anti`、`ReconSet_idem`。 -/
theorem MooreClosureProperties (n : ℕ) (W : Set (Fin n → Bool))
    (J : Set (Finset (Fin n))) :
    W ⊆ ReconSet W J ∧
      (∀ W₁ W₂ : Set (Fin n → Bool), W₁ ⊆ W₂ → ReconSet W₁ J ⊆ ReconSet W₂ J) ∧
      (∀ J₁ J₂ : Set (Finset (Fin n)), J₂ ⊆ J₁ → ReconSet W J₁ ⊆ ReconSet W J₂) ∧
      ReconSet (ReconSet W J) J = ReconSet W J :=
  ⟨subset_ReconSet W J,
   fun _ _ h => ReconSet_mono h J,
   fun _ _ h => ReconSet_anti W h,
   ReconSet_idem W J⟩

/-- T5.4(i) 扩张性（= `subset_ReconSet`）。 -/
theorem moore_extensive (n : ℕ) (W : Set (Fin n → Bool)) (J : Set (Finset (Fin n))) :
    W ⊆ ReconSet W J :=
  subset_ReconSet W J

/-- T5.4(ii) 对 `W` 单调（= `ReconSet_mono`）。 -/
theorem moore_mono_W {n : ℕ} {W₁ W₂ : Set (Fin n → Bool)} (h : W₁ ⊆ W₂)
    (J : Set (Finset (Fin n))) : ReconSet W₁ J ⊆ ReconSet W₂ J :=
  ReconSet_mono h J

/-- T5.4(iii) 对观察族 `J` 反单调（= `ReconSet_anti`）。 -/
theorem moore_anti_J (n : ℕ) (W : Set (Fin n → Bool)) {J₁ J₂ : Set (Finset (Fin n))}
    (h : J₂ ⊆ J₁) : ReconSet W J₁ ⊆ ReconSet W J₂ :=
  ReconSet_anti W h

/-- T5.4(iv) 幂等性（= `ReconSet_idem`）。 -/
theorem moore_idem (n : ℕ) (W : Set (Fin n → Bool)) (J : Set (Finset (Fin n))) :
    ReconSet (ReconSet W J) J = ReconSet W J :=
  ReconSet_idem W J

/-- **T5.4（缺口版本）**：`Ŵ_r = W` 当且仅当「没有任何 `W` 外的点能被 `W` 中某点在某条
大小 ≤ `r` 的观察集上冒充」。左侧用 `mem_ReconSetR_iff` 展开为存在性形式。 -/
theorem ReconSetR_eq_self_iff (n r : ℕ) (W : Set (Fin n → Bool)) :
    ReconSetR W r = W ↔
      ∀ x : Fin n → Bool,
        (∃ w ∈ W, ∀ S : Finset (Fin n), S.card ≤ r → ∀ i ∈ S, x i = w i) → x ∈ W := by
  constructor
  · intro h x hx
    have hmem : x ∈ ReconSetR W r := (mem_ReconSetR_iff W r x).mpr hx
    rwa [h] at hmem
  · intro h
    apply le_antisymm
    · intro x hx
      exact h x ((mem_ReconSetR_iff W r x).mp hx)
    · exact subset_ReconSet W {S : Finset (Fin n) | S.card ≤ r}

/-- **T5.4（缺口的显式形式）**：`Ŵ_r ≠ W` 当且仅当存在 `W` 外的一点 `x`，
它与某个 `w ∈ W` 在每条大小 ≤ `r` 的观察集上一致。 -/
theorem ReconSetR_gap_iff (n r : ℕ) (W : Set (Fin n → Bool)) :
    ReconSetR W r ≠ W ↔
      ∃ x : Fin n → Bool, x ∉ W ∧
        ∃ w ∈ W, ∀ S : Finset (Fin n), S.card ≤ r → ∀ i ∈ S, x i = w i := by
  constructor
  · intro hne
    have h : ¬ ∀ x : Fin n → Bool,
        (∃ w ∈ W, ∀ S : Finset (Fin n), S.card ≤ r → ∀ i ∈ S, x i = w i) → x ∈ W :=
      fun hall => hne ((ReconSetR_eq_self_iff n r W).mpr hall)
    rcases Classical.not_forall.mp h with ⟨x, hx⟩
    rcases Classical.not_imp.mp hx with ⟨hP, hxW⟩
    rcases hP with ⟨w, hw, hag⟩
    exact ⟨x, hxW, w, hw, hag⟩
  · rintro ⟨x, hxW, w, hw, hag⟩ hEq
    have hx : x ∈ ReconSetR W r := (mem_ReconSetR_iff W r x).mpr ⟨w, hw, hag⟩
    rw [hEq] at hx
    exact hxW hx


/-! ## Hotfix: True per-window local reconstruction `LocReconSet` Moore Closure (T5.4) -/

/-- True per-window local-projection reconstruction
`Ŵ_J = {x | ∀ S ∈ J, ∃ w ∈ W, ∀ i ∈ S, x i = w i}`. -/
def LocReconSet {n : ℕ} (W : Set (Fin n → Bool)) (J : Set (Finset (Fin n))) :
    Set (Fin n → Bool) :=
  {x | ∀ S ∈ J, ∃ w ∈ W, ∀ i ∈ S, x i = w i}

theorem loc_moore_extensive (n : ℕ) (W : Set (Fin n → Bool)) (J : Set (Finset (Fin n))) :
    W ⊆ LocReconSet W J :=
  fun x hx _ _ => ⟨x, hx, fun _ _ => rfl⟩

theorem loc_moore_mono_W {n : ℕ} {W₁ W₂ : Set (Fin n → Bool)} (h : W₁ ⊆ W₂)
    (J : Set (Finset (Fin n))) : LocReconSet W₁ J ⊆ LocReconSet W₂ J := by
  intro x hx S hS
  obtain ⟨w, hw, hag⟩ := hx S hS
  exact ⟨w, h hw, hag⟩

theorem loc_moore_anti_J (n : ℕ) (W : Set (Fin n → Bool)) {J₁ J₂ : Set (Finset (Fin n))}
    (h : J₂ ⊆ J₁) : LocReconSet W J₁ ⊆ LocReconSet W J₂ :=
  fun _ hx S hS => hx S (h hS)

theorem loc_moore_idem (n : ℕ) (W : Set (Fin n → Bool)) (J : Set (Finset (Fin n))) :
    LocReconSet (LocReconSet W J) J = LocReconSet W J := by
  apply Set.Subset.antisymm
  · intro x hx S hS
    obtain ⟨y, hy, hxy⟩ := hx S hS
    obtain ⟨w, hw, hyw⟩ := hy S hS
    exact ⟨w, hw, fun i hi => (hxy i hi).trans (hyw i hi)⟩
  · exact loc_moore_extensive n (LocReconSet W J) J

/-- **T5.4（真逐窗口径）**：`LocReconSet` 构成严格的 Moore 闭包算子（扩张、对 W 单调、对 J 反单调、幂等）。 -/
theorem LocMooreClosureProperties (n : ℕ) (W : Set (Fin n → Bool))
    (J : Set (Finset (Fin n))) :
    W ⊆ LocReconSet W J ∧
      (∀ W₁ W₂ : Set (Fin n → Bool), W₁ ⊆ W₂ → LocReconSet W₁ J ⊆ LocReconSet W₂ J) ∧
      (∀ J₁ J₂ : Set (Finset (Fin n)), J₂ ⊆ J₁ → LocReconSet W J₁ ⊆ LocReconSet W J₂) ∧
      LocReconSet (LocReconSet W J) J = LocReconSet W J :=
  ⟨loc_moore_extensive n W J,
   fun _ _ h => loc_moore_mono_W h J,
   fun _ _ h => loc_moore_anti_J n W h,
   loc_moore_idem n W J⟩

/-- True per-window local reconstruction bundled as a Mathlib `ClosureOperator`. -/
def locReconClosure (n : ℕ) (J : Set (Finset (Fin n))) :
    ClosureOperator (Set (Fin n → Bool)) :=
  ClosureOperator.mk' (fun W => LocReconSet W J)
    (fun _ _ h => loc_moore_mono_W h J)
    (fun W => loc_moore_extensive n W J)
    (fun W => (loc_moore_idem n W J).le)

end MathlibEnv.Track5b
