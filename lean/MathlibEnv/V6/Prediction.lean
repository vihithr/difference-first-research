/-
# MathlibEnv.V6.Prediction

P1：补 V4-D2 的**预测半边**（不是 V6-D2 多子方秩）。在 V4 冻结对象

* `L ⊆ F2 n × F2 k`（`(S,Y)` 均匀取值于 `L`），`W = Wsub L`，`Ŵ_r = Wr L r`，
  `d = dDef L`，`d_r = drDef L r`

上，研究扩大子空间 `L' = L + (Ŵ_r × {0})` 与"逐窗局部可加打分"族的预测下确界 `Lstar`：

* `p1_fibre_candidate_set`：`L` 上均匀分布的标签候选集恰为 `L'` 的标签纤维（集合等式）；
* `p1_rank_gap_log`：`log₂(|Ŵ_r|/|W|) = d - d_r`（直接取 V4 `d2_rank_gap` 的第三/四项）；
* `p1_local_tables_agree`：`P` 与 `P'` 的每个 `(S_J,Y)` 联表相同（`|J| ≤ r`）；
* 主等式 `p1_Lstar_gap`（PARTIAL，见文件末尾的显式命题）：
  `Lstar P r - H(Y|S) = d - d_r`。

记号约定：本文件全部在 `namespace MathlibEnv.V6`；V4 对象一律以 `V4.` 前缀引用。
本文件不使用占位证明，也不使用非安全特性。
-/
import MathlibEnv.V6.Core

open Finset
open scoped BigOperators

namespace MathlibEnv.V6

noncomputable section

/-! ## 1. 扩大子空间 `L' = L + (Ŵ_r × {0})` -/

/-- `Ŵ_r × {0}` 嵌入 `F2 n × F2 k` 得到的子空间。 -/
def WrProd {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ) :
    Submodule (ZMod 2) (V4.F2 n × V4.F2 k) :=
  Submodule.map (LinearMap.inl (ZMod 2) (V4.F2 n) (V4.F2 k)) (V4.Wr L r)

theorem mem_WrProd {n k : ℕ} {L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)} {r : ℕ}
    {p : V4.F2 n × V4.F2 k} :
    p ∈ WrProd L r ↔ ∃ w ∈ V4.Wr L r, ((w, (0 : V4.F2 k)) : V4.F2 n × V4.F2 k) = p := by
  unfold WrProd
  rw [Submodule.mem_map]
  simp only [LinearMap.inl_apply]

/-- 扩大子空间 `L' = L + (Ŵ_r × {0})`（题书里的 `P'` 的支撑）。 -/
def Lexp {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ) :
    Submodule (ZMod 2) (V4.F2 n × V4.F2 k) :=
  L ⊔ WrProd L r

/-- `L'` 的逐点刻画（特征 2：加法自逆，故写成 `(s + w, y) ∈ L`）。 -/
theorem mem_Lexp_iff {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ)
    (s : V4.F2 n) (y : V4.F2 k) :
    (s, y) ∈ Lexp L r ↔ ∃ w ∈ V4.Wr L r, (s + w, y) ∈ L := by
  have hww : ∀ w : V4.F2 n, w + w = 0 := by
    intro w
    funext i
    exact CharTwo.add_self_eq_zero (w i)
  constructor
  · intro h
    rw [Lexp, Submodule.mem_sup] at h
    obtain ⟨p, hp, q, hq, hpq⟩ := h
    obtain ⟨w, hw, hwp⟩ := (mem_WrProd (L := L) (r := r)).mp hq
    rw [← hwp] at hpq
    obtain ⟨s₀, y₀⟩ := p
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at hpq
    obtain ⟨h1, h2⟩ := hpq
    refine ⟨w, hw, ?_⟩
    have hs0 : s + w = s₀ := by
      rw [← h1, add_assoc, hww, add_zero]
    have hy0 : y₀ = y := by simpa using h2
    simpa [hs0, hy0] using hp
  · rintro ⟨w, hw, hsw⟩
    refine Submodule.mem_sup.mpr
      ⟨(s + w, y), hsw, ((w, (0 : V4.F2 k)) : V4.F2 n × V4.F2 k),
        (mem_WrProd (L := L) (r := r)).mpr ⟨w, hw, rfl⟩, ?_⟩
    refine Prod.ext ?_ ?_
    · show (s + w) + w = s
      rw [add_assoc, hww, add_zero]
    · show y + (0 : V4.F2 k) = y
      exact add_zero y

/-! ## 2. 标签候选集 = 扩大后的纤维 -/

/-- **P1 的候选集半边（纯 `𝔽₂` 形式）**：对 `L` 上的均匀分布，
标签候选集 `C_r(s)` 恰等于 `L'` 在 `s` 处的标签纤维。 -/
theorem p1_fibre_candidate_set {n k : ℕ}
    (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ) (s : V4.F2 n) :
    {y : V4.F2 k | (s, y) ∈ Lexp L r}
      = {y : V4.F2 k | ∀ J : Finset (Fin n), J.card ≤ r →
          ∃ s' : V4.F2 n, (s', y) ∈ L ∧ ∀ i ∈ J, s' i = s i} := by
  have hww : ∀ w : V4.F2 n, w + w = 0 := by
    intro w
    funext i
    exact CharTwo.add_self_eq_zero (w i)
  ext y
  constructor
  · intro hy
    obtain ⟨w, hw, hsw⟩ := (mem_Lexp_iff L r s y).mp hy
    intro J hJ
    obtain ⟨w', hw', hagree⟩ := (V4.mem_Wr_iff L r w).mp hw J hJ
    have hw'L : ((w', (0 : V4.F2 k)) : V4.F2 n × V4.F2 k) ∈ L :=
      (V4.mem_Wsub).mp hw'
    have hmem : ((s + w) + w', y) ∈ L := by
      have := L.add_mem hsw hw'L
      simpa using this
    refine ⟨(s + w) + w', hmem, fun i hi => ?_⟩
    have hzero : w i + w' i = 0 := by
      rw [hagree i hi]
      exact CharTwo.add_self_eq_zero (w i)
    show (s + w) i + w' i = s i
    rw [Pi.add_apply, add_assoc, hzero, add_zero]
  · intro hy
    obtain ⟨s', hs'L, -⟩ := hy ∅ (by simp)
    refine (mem_Lexp_iff L r s y).mpr ⟨s + s', ?_, ?_⟩
    · rw [V4.mem_Wr_iff]
      intro J hJ
      obtain ⟨sJ, hsJL, hsJagree⟩ := hy J hJ
      have hw'V : (sJ + s', (0 : V4.F2 k)) ∈ L := by
        have hyy : y + y = 0 := by
          funext i
          exact CharTwo.add_self_eq_zero (y i)
        have hsum := L.add_mem hsJL hs'L
        simpa [hyy] using hsum
      refine ⟨sJ + s', (V4.mem_Wsub).mpr hw'V, fun i hi => ?_⟩
      show sJ i + s' i = (s + s') i
      rw [Pi.add_apply, hsJagree i hi]
    · rw [V4.add_self_add]
      exact hs'L

/-- `p1_fibre_candidate_set` 的逐点形式（供后续改写用）。 -/
theorem mem_Lexp_iff_candidate {n k : ℕ}
    (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ) (s : V4.F2 n) (y : V4.F2 k) :
    (s, y) ∈ Lexp L r ↔ ∀ J : Finset (Fin n), J.card ≤ r →
      ∃ s' : V4.F2 n, (s', y) ∈ L ∧ ∀ i ∈ J, s' i = s i := by
  have h := p1_fibre_candidate_set L r s
  have hy : y ∈ {y : V4.F2 k | (s, y) ∈ Lexp L r}
      ↔ y ∈ {y : V4.F2 k | ∀ J : Finset (Fin n), J.card ≤ r →
          ∃ s' : V4.F2 n, (s', y) ∈ L ∧ ∀ i ∈ J, s' i = s i} := by rw [h]
  simpa using hy

/-! ## 3. 秩缺口：`log₂(|Ŵ_r|/|W|) = d - d_r` -/

/-- **P1 的秩缺口半边**：直接取 V4 `d2_rank_gap` 的第三/四项。 -/
theorem p1_rank_gap_log {n k : ℕ}
    (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ) :
    Real.logb 2 ((Nat.card ↥(V4.Wr L r) : ℝ) / (Nat.card ↥(V4.Wsub L) : ℝ))
      = (V4.dDef L : ℝ) - (V4.drDef L r : ℝ) :=
  (V4.d2_rank_gap L r).2.2.2

/-- 同一事实的指数形式：`|Ŵ_r|/|W| = 2^(d - d_r)`。 -/
theorem p1_rank_gap_ratio {n k : ℕ}
    (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ) :
    (Nat.card ↥(V4.Wr L r) : ℝ) / (Nat.card ↥(V4.Wsub L) : ℝ)
      = (2 : ℝ) ^ (V4.dDef L - V4.drDef L r) :=
  (V4.d2_rank_gap L r).2.2.1

/-! ## 4. 计数引理（`𝔽₂`-模上的"核 × 像"） -/

/-- 有限环境中的子空间有限（本文件只用于 `Nat.card` 形式的计数）。 -/
noncomputable instance instFintypeSubmodule {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M]
    [Fintype M] (S : Submodule (ZMod 2) M) : Fintype ↥S :=
  Fintype.ofInjective Subtype.val Subtype.val_injective

/-- 特征 2：`x + x = 0`（`ZMod 2`-模）。 -/
theorem zmod2_add_self_eq_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  have h2 : x + x = (2 : ZMod 2) • x := by
    rw [show (2 : ZMod 2) = (1 : ZMod 2) + 1 from by norm_num, add_smul, one_smul]
  rw [h2, h, zero_smul]

/-- 特征 2 的消去律：`a + (x + a) = x`。 -/
theorem zmod2_add_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (a x : M) :
    a + (x + a) = x := by
  rw [add_comm x a, ← add_assoc, zmod2_add_self_eq_zero a, zero_add]

/-- **核–像计数引理**：`|M| = |ker f| · |range f|`。 -/
theorem natCard_eq_card_ker_mul_card_range
    {M N : Type*} [AddCommGroup M] [Module (ZMod 2) M] [Fintype M]
    [AddCommGroup N] [Module (ZMod 2) N] [Fintype N] (f : M →ₗ[ZMod 2] N) :
    Nat.card M = Nat.card ↥(LinearMap.ker f) * Nat.card ↥(LinearMap.range f) := by
  classical
  -- 像的基数与像上的过滤 `Finset` 一致
  have hR : Nat.card ↥(LinearMap.range f)
      = (Finset.univ.filter (fun b : N => b ∈ LinearMap.range f)).card := by
    rw [← Nat.card_eq_finsetCard
      (s := Finset.univ.filter (fun b : N => b ∈ LinearMap.range f))]
    exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl N) (fun b => by simp))
  -- (1) 按纤维分解
  have hdecomp : Nat.card M = ∑ b : N, Nat.card {x : M // f x = b} := by
    rw [← Nat.card_sigma (α := N) (β := fun b => {x : M // f x = b})]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv f).symm
  -- (2) 非空纤维的基数等于核的基数
  have hfib : ∀ b : N, b ∈ LinearMap.range f →
      Nat.card {x : M // f x = b} = Nat.card ↥(LinearMap.ker f) := by
    intro b hb
    obtain ⟨xb, hxb⟩ := LinearMap.mem_range.mp hb
    let φ : ↥(LinearMap.ker f) → {x : M // f x = b} := fun kr =>
      ⟨kr.1 + xb, by rw [map_add, hxb, LinearMap.mem_ker.mp kr.2, zero_add]⟩
    let ψ : {x : M // f x = b} → ↥(LinearMap.ker f) := fun x =>
      ⟨x.1 + xb, by
        rw [LinearMap.mem_ker, map_add, x.2, hxb]
        exact zmod2_add_self_eq_zero b⟩
    have hleft : Function.LeftInverse ψ φ := by
      intro kr
      refine Subtype.ext ?_
      show (kr.1 + xb) + xb = kr.1
      rw [add_assoc, zmod2_add_self_eq_zero xb, add_zero]
    have hright : Function.RightInverse ψ φ := by
      intro x
      refine Subtype.ext ?_
      show (x.1 + xb) + xb = x.1
      rw [add_assoc, zmod2_add_self_eq_zero xb, add_zero]
    have hinj : Function.Injective φ := fun a b' hab => by rw [← hleft a, ← hleft b', hab]
    have hsurj : Function.Surjective φ := fun x => ⟨ψ x, hright x⟩
    exact (Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)).symm
  -- (3) 求和
  have hterm : ∀ b : N, Nat.card {x : M // f x = b} =
      if b ∈ LinearMap.range f then Nat.card ↥(LinearMap.ker f) else 0 := by
    intro b
    by_cases hb : b ∈ LinearMap.range f
    · rw [if_pos hb]; exact hfib b hb
    · rw [if_neg hb]
      haveI : IsEmpty {x : M // f x = b} :=
        ⟨fun x => hb (LinearMap.mem_range.mpr ⟨x.1, x.2⟩)⟩
      exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
  rw [hdecomp]
  simp only [hterm]
  rw [hR, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]

/-- 第二坐标投影 `↥L → F2 k`。 -/
def proj2L {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) : ↥L →ₗ[ZMod 2] V4.F2 k :=
  (LinearMap.snd (ZMod 2) (V4.F2 n) (V4.F2 k)).comp L.subtype

/-- `proj2L` 的核与 `W = Wsub L` 等势。 -/
theorem card_ker_proj2L {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) :
    Nat.card ↥(LinearMap.ker (proj2L L)) = Nat.card ↥(V4.Wsub L) := by
  have hf : ∀ p : ↥(LinearMap.ker (proj2L L)), p.1.1.2 = 0 := by
    intro p
    exact LinearMap.mem_ker.mp p.2
  let φ : ↥(LinearMap.ker (proj2L L)) → ↥(V4.Wsub L) := fun p =>
    ⟨p.1.1.1, by
      rw [V4.mem_Wsub]
      have hp0 : p.1.1.2 = 0 := hf p
      rw [← hp0]
      exact p.1.2⟩
  let ψ : ↥(V4.Wsub L) → ↥(LinearMap.ker (proj2L L)) := fun w =>
    ⟨⟨(w.1, (0 : V4.F2 k)), (V4.mem_Wsub).mp w.2⟩, by
      show (proj2L L) ⟨(w.1, (0 : V4.F2 k)), (V4.mem_Wsub).mp w.2⟩ = 0
      rfl⟩
  have hleft : Function.LeftInverse ψ φ := by
    intro p
    refine Subtype.ext (Subtype.ext ?_)
    show (((φ p).1, (0 : V4.F2 k)) : V4.F2 n × V4.F2 k) = p.1.1
    rw [← hf p]
  have hright : Function.RightInverse ψ φ := by
    intro w
    exact Subtype.ext rfl
  have hinj : Function.Injective φ := fun a b' hab => by rw [← hleft a, ← hleft b', hab]
  have hsurj : Function.Surjective φ := fun w => ⟨ψ w, hright w⟩
  exact Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)

/-- `L' = Lexp L r` 的第二投影像与 `L` 相同。 -/
theorem range_proj2L_Lexp {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ) :
    LinearMap.range (proj2L (Lexp L r)) = LinearMap.range (proj2L L) := by
  refine le_antisymm ?_ ?_
  · rintro y ⟨p, hp⟩
    have hp2 : p.1.2 = y := hp
    obtain ⟨w, hw, hsw⟩ := (mem_Lexp_iff L r p.1.1 p.1.2).mp p.2
    refine LinearMap.mem_range.mpr ⟨⟨(p.1.1 + w, p.1.2), hsw⟩, ?_⟩
    show p.1.2 = y
    exact hp2
  · rintro y ⟨p, hp⟩
    have hp2 : p.1.2 = y := hp
    refine LinearMap.mem_range.mpr ⟨⟨p.1, Submodule.mem_sup_left p.2⟩, ?_⟩
    show p.1.2 = y
    exact hp2

/-- **扩大后零标签纤维就是 `Ŵ_r`**：`Wsub (Lexp L r) = Wr L r`。 -/
theorem Wsub_Lexp_eq {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ) :
    V4.Wsub (Lexp L r) = V4.Wr L r := by
  have hww : ∀ w : V4.F2 n, w + w = 0 := fun w => zmod2_add_self_eq_zero w
  refine le_antisymm ?_ ?_
  · intro s hs
    have hsL : (s, (0 : V4.F2 k)) ∈ Lexp L r := (V4.mem_Wsub).mp hs
    obtain ⟨w, hw, hsw⟩ := (mem_Lexp_iff L r s 0).mp hsL
    have hws : s + w ∈ V4.Wsub L := (V4.mem_Wsub).mpr hsw
    have hseq : s = (s + w) + w := by
      rw [add_assoc, hww, add_zero]
    rw [hseq]
    exact (V4.Wr L r).add_mem (V4.Wsub_le_Wr L r hws) hw
  · intro w hw
    rw [V4.mem_Wsub]
    refine (mem_Lexp_iff L r w 0).mpr ⟨w, hw, ?_⟩
    have hww' : w + w = 0 := hww w
    rw [hww']
    exact L.zero_mem

/-- `|L| = |W| · |proj2 L|`。 -/
theorem card_L_eq {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) :
    Nat.card ↥L = Nat.card ↥(V4.Wsub L) * Nat.card ↥(LinearMap.range (proj2L L)) := by
  rw [natCard_eq_card_ker_mul_card_range (proj2L L), card_ker_proj2L]

/-- `|L'| = |Ŵ_r| · |proj2 L|`。 -/
theorem card_Lexp_eq {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ) :
    Nat.card ↥(Lexp L r) = Nat.card ↥(V4.Wr L r) * Nat.card ↥(LinearMap.range (proj2L L)) := by
  rw [natCard_eq_card_ker_mul_card_range (proj2L (Lexp L r)), range_proj2L_Lexp,
    card_ker_proj2L, Wsub_Lexp_eq]

/-! ## 5. 窗口限制映射、窗口纤维与窗口计数 -/

/-- 子空间在窗口 `J` 上的限制 `↥W → (J → ZMod 2)`。 -/
def restrictMap {n : ℕ} (W : Submodule (ZMod 2) (V4.F2 n)) (J : Finset (Fin n)) :
    ↥W →ₗ[ZMod 2] (J → ZMod 2) where
  toFun x i := x.1 i.1
  map_add' x y := by funext i; rfl
  map_smul' c x := by funext i; rfl

/-- 窗口值纤维的基数：非空时等于限制映射的核，否则为 0。 -/
theorem card_patternFibre {n : ℕ} (W : Submodule (ZMod 2) (V4.F2 n)) (J : Finset (Fin n))
    (b : V4.F2 n) :
    Nat.card {x : ↥W // ∀ i ∈ J, x.1 i = b i}
      = if (∃ x : ↥W, ∀ i ∈ J, x.1 i = b i)
          then Nat.card ↥(LinearMap.ker (restrictMap W J)) else 0 := by
  classical
  by_cases h : ∃ x : ↥W, ∀ i ∈ J, x.1 i = b i
  · rw [if_pos h]
    obtain ⟨xb, hxb⟩ := h
    have hk : ∀ kr : ↥(LinearMap.ker (restrictMap W J)), ∀ i ∈ J, (xb.1 + kr.1.1) i = b i := by
      intro kr i hi
      have h0 : kr.1.1 i = 0 := by
        have hval := congrFun (LinearMap.mem_ker.mp kr.2) ⟨i, hi⟩
        show kr.1.1 i = 0
        exact hval
      rw [Pi.add_apply, h0, hxb i hi, add_zero]
    let φ : ↥(LinearMap.ker (restrictMap W J)) → {x : ↥W // ∀ i ∈ J, x.1 i = b i} := fun kr =>
      ⟨⟨xb.1 + kr.1.1, W.add_mem xb.2 kr.1.2⟩, hk kr⟩
    let ψ : {x : ↥W // ∀ i ∈ J, x.1 i = b i} → ↥(LinearMap.ker (restrictMap W J)) := fun x =>
      ⟨⟨x.1.1 + xb.1, W.add_mem x.1.2 xb.2⟩, by
        rw [LinearMap.mem_ker]
        funext i
        show (x.1.1 + xb.1) i.1 = 0
        rw [Pi.add_apply, x.2 i.1 i.2, hxb i.1 i.2]
        exact CharTwo.add_self_eq_zero (b i.1)⟩
    have hleft : Function.LeftInverse ψ φ := by
      intro kr
      refine Subtype.ext (Subtype.ext ?_)
      show (xb.1 + kr.1.1) + xb.1 = kr.1.1
      rw [add_assoc]
      exact zmod2_add_add_self xb.1 kr.1.1
    have hright : Function.RightInverse ψ φ := by
      intro x
      refine Subtype.ext (Subtype.ext ?_)
      show xb.1 + (x.1.1 + xb.1) = x.1.1
      exact zmod2_add_add_self xb.1 x.1.1
    have hinj : Function.Injective φ := fun a1 a2 ha => by rw [← hleft a1, ← hleft a2, ha]
    have hsurj : Function.Surjective φ := fun x => ⟨ψ x, hright x⟩
    exact (Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)).symm
  · rw [if_neg h]
    haveI : IsEmpty {x : ↥W // ∀ i ∈ J, x.1 i = b i} := ⟨fun x => h ⟨x.1, x.2⟩⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- 窗口 `J`、窗口值 `a`、标签 `y` 在 `L` 上的联合计数（联表的分子）。 -/
def winCount {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (J : Finset (Fin n))
    (a : V4.F2 n) (y : V4.F2 k) : ℕ :=
  Nat.card {s : V4.F2 n // (s, y) ∈ L ∧ ∀ i ∈ J, s i = a i}

/-- `L` 侧的窗口计数 = `W` 的窗口纤维基数。 -/
theorem winCount_L {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (J : Finset (Fin n))
    (a : V4.F2 n) (y : V4.F2 k) (sy : V4.F2 n) (hsy : (sy, y) ∈ L) :
    winCount L J a y
      = if (∃ w : ↥(V4.Wsub L), ∀ i ∈ J, w.1 i = (a + sy) i)
          then Nat.card ↥(LinearMap.ker (restrictMap (V4.Wsub L) J)) else 0 := by
  classical
  have hbij : winCount L J a y
      = Nat.card {w : ↥(V4.Wsub L) // ∀ i ∈ J, w.1 i = (a + sy) i} := by
    unfold winCount
    let φ : {s : V4.F2 n // (s, y) ∈ L ∧ ∀ i ∈ J, s i = a i} →
        {w : ↥(V4.Wsub L) // ∀ i ∈ J, w.1 i = (a + sy) i} := fun s =>
      ⟨⟨s.1 + sy, by
          rw [V4.mem_Wsub]
          have hsum := L.add_mem s.2.1 hsy
          have hyy : y + y = 0 := zmod2_add_self_eq_zero y
          simpa [hyy] using hsum⟩, by
        intro i hi
        show (s.1 + sy) i = (a + sy) i
        rw [Pi.add_apply, Pi.add_apply, s.2.2 i hi]⟩
    let ψ : {w : ↥(V4.Wsub L) // ∀ i ∈ J, w.1 i = (a + sy) i} →
        {s : V4.F2 n // (s, y) ∈ L ∧ ∀ i ∈ J, s i = a i} := fun w =>
      ⟨w.1.1 + sy, ⟨by
          have hsum := L.add_mem ((V4.mem_Wsub).mp w.1.2) hsy
          simpa using hsum, by
          intro i hi
          show (w.1.1 + sy) i = a i
          rw [Pi.add_apply, w.2 i hi, Pi.add_apply, add_assoc,
            zmod2_add_self_eq_zero (sy i), add_zero]⟩⟩
    have hleft : Function.LeftInverse ψ φ := by
      intro s
      refine Subtype.ext ?_
      show (s.1 + sy) + sy = s.1
      rw [add_assoc, zmod2_add_self_eq_zero sy, add_zero]
    have hright : Function.RightInverse ψ φ := by
      intro w
      refine Subtype.ext (Subtype.ext ?_)
      show (w.1.1 + sy) + sy = w.1.1
      rw [add_assoc, zmod2_add_self_eq_zero sy, add_zero]
    have hinj : Function.Injective φ := fun a1 a2 ha => by rw [← hleft a1, ← hleft a2, ha]
    have hsurj : Function.Surjective φ := fun w => ⟨ψ w, hright w⟩
    exact Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)
  rw [hbij, card_patternFibre]

/-- `L'` 在标签 `y` 处的纤维是 `Ŵ_r` 的平移。 -/
theorem fibre_Lexp_coset {n k : ℕ} {L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)} {r : ℕ}
    {y : V4.F2 k} {sy : V4.F2 n} (hsy : (sy, y) ∈ L) :
    {s : V4.F2 n | (s, y) ∈ Lexp L r} = V4.coset sy (V4.Wr L r : Set (V4.F2 n)) := by
  have hww : ∀ w : V4.F2 n, w + w = 0 := fun w => zmod2_add_self_eq_zero w
  ext s
  constructor
  · intro hs
    obtain ⟨w, hw, hsw⟩ := (mem_Lexp_iff L r s y).mp hs
    have hV : (s + w + sy, (0 : V4.F2 k)) ∈ L := by
      have hsum := L.add_mem hsw hsy
      have hyy : y + y = 0 := zmod2_add_self_eq_zero y
      simpa [hyy] using hsum
    have hW : s + w + sy ∈ V4.Wsub L := (V4.mem_Wsub).mpr hV
    have hvs : s + sy ∈ V4.Wr L r := by
      have heq : s + sy = (s + w + sy) + w := by
        calc s + sy = (s + sy) + (w + w) := by rw [zmod2_add_self_eq_zero w, add_zero]
          _ = (s + w + sy) + w := by abel
      rw [heq]
      exact (V4.Wr L r).add_mem (V4.Wsub_le_Wr L r hW) hw
    refine (V4.mem_coset).mpr ⟨s + sy, hvs, ?_⟩
    exact zmod2_add_add_self sy s
  · rintro ⟨v, hv, hvs⟩
    have hvL : ((v, (0 : V4.F2 k)) : V4.F2 n × V4.F2 k) ∈ Lexp L r := by
      refine (mem_Lexp_iff L r v 0).mpr ⟨v, hv, ?_⟩
      rw [hww v]
      exact L.zero_mem
    have hsum := (Lexp L r).add_mem (Submodule.mem_sup_left hsy) hvL
    have hpair : ((sy, y) + (v, (0 : V4.F2 k))) = (sy + v, y) := by
      rw [Prod.mk_add_mk, add_zero]
    rw [hpair] at hsum
    rw [← hvs]
    exact hsum

/-- `L'` 侧的窗口计数 = `Ŵ_r` 的窗口纤维基数。 -/
theorem winCount_Lexp {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ)
    (J : Finset (Fin n)) (a : V4.F2 n) (y : V4.F2 k) (sy : V4.F2 n) (hsy : (sy, y) ∈ L) :
    winCount (Lexp L r) J a y
      = if (∃ x : ↥(V4.Wr L r), ∀ i ∈ J, x.1 i = (a + sy) i)
          then Nat.card ↥(LinearMap.ker (restrictMap (V4.Wr L r) J)) else 0 := by
  classical
  have hcos := fibre_Lexp_coset (r := r) hsy
  have hmemL : ((sy, y) ∈ Lexp L r) := Submodule.mem_sup_left hsy
  have hbij : winCount (Lexp L r) J a y
      = Nat.card {w : ↥(V4.Wr L r) // ∀ i ∈ J, w.1 i = (a + sy) i} := by
    unfold winCount
    let φ : {s : V4.F2 n // (s, y) ∈ Lexp L r ∧ ∀ i ∈ J, s i = a i} →
        {w : ↥(V4.Wr L r) // ∀ i ∈ J, w.1 i = (a + sy) i} :=
      fun s => ⟨⟨s.1 + sy, by
          have hs : s.1 ∈ V4.coset sy (V4.Wr L r : Set (V4.F2 n)) := by
            rw [← hcos]; exact s.2.1
          obtain ⟨v, hv, hsv⟩ := (V4.mem_coset).mp hs
          have heq : s.1 + sy = v := by
            rw [← hsv, add_assoc]
            exact zmod2_add_add_self sy v
          rw [heq]; exact hv⟩, by
        intro i hi
        show (s.1 + sy) i = (a + sy) i
        rw [Pi.add_apply, Pi.add_apply, s.2.2 i hi]⟩
    let ψ : {w : ↥(V4.Wr L r) // ∀ i ∈ J, w.1 i = (a + sy) i} →
        {s : V4.F2 n // (s, y) ∈ Lexp L r ∧ ∀ i ∈ J, s i = a i} :=
      fun w => ⟨w.1.1 + sy, ⟨by
          have hmem : w.1.1 + sy ∈ V4.coset sy (V4.Wr L r : Set (V4.F2 n)) :=
            (V4.mem_coset).mpr ⟨w.1.1, w.1.2, add_comm sy w.1.1⟩
          rw [← hcos] at hmem
          exact hmem,
        by
          intro i hi
          show (w.1.1 + sy) i = a i
          rw [Pi.add_apply, w.2 i hi, Pi.add_apply, add_assoc,
            zmod2_add_self_eq_zero (sy i), add_zero]⟩⟩
    have hleft : Function.LeftInverse ψ φ := by
      intro s
      refine Subtype.ext ?_
      show (s.1 + sy) + sy = s.1
      rw [add_assoc, zmod2_add_self_eq_zero sy, add_zero]
    have hright : Function.RightInverse ψ φ := by
      intro w
      refine Subtype.ext (Subtype.ext ?_)
      show (w.1.1 + sy) + sy = w.1.1
      rw [add_assoc, zmod2_add_self_eq_zero sy, add_zero]
    have hinj : Function.Injective φ := fun a1 a2 ha => by rw [← hleft a1, ← hleft a2, ha]
    have hsurj : Function.Surjective φ := fun w => ⟨ψ w, hright w⟩
    exact Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)
  rw [hbij, card_patternFibre]

/-! ## 6. `W` 与 `Ŵ_r` 的窗口像相同、核–像关系、以及联表相等 -/

/-- `W` 与 `Ŵ_r` 在窗口 `J` 上可实现的值集合相同（`d2_local_counts_window` 的子类型版）。 -/
theorem pattern_achiev_iff {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ)
    (J : Finset (Fin n)) (hJ : J.card ≤ r) (b : V4.F2 n) :
    (∃ w : ↥(V4.Wsub L), ∀ i ∈ J, w.1 i = b i)
      ↔ (∃ x : ↥(V4.Wr L r), ∀ i ∈ J, x.1 i = b i) := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨⟨w.1, V4.Wsub_le_Wr L r w.2⟩, hw⟩
  · rintro ⟨x, hx⟩
    have h1 : ∃ x' ∈ V4.Wr L r, ∀ i ∈ J, x' i = b i := ⟨x.1, x.2, hx⟩
    obtain ⟨w, hw, hwJ⟩ := (V4.d2_local_counts_window L r J hJ b).mp h1
    exact ⟨⟨w, hw⟩, hwJ⟩

/-- 在 `W` 与 `Ŵ_r` 上，窗口限制映射的像（作为子模）相同。 -/
theorem range_restrictMap_eq {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ)
    (J : Finset (Fin n)) (hJ : J.card ≤ r) :
    LinearMap.range (restrictMap (V4.Wr L r) J) = LinearMap.range (restrictMap (V4.Wsub L) J) := by
  ext v
  constructor
  · rintro ⟨x, hx⟩
    let ae : V4.F2 n := fun i => if h : i ∈ J then v ⟨i, h⟩ else 0
    have hae : ∀ i : J, ae i.1 = v i := by
      intro i
      show (if h : i.1 ∈ J then v ⟨i.1, h⟩ else 0) = v i
      rw [dif_pos i.2]
    have h1 : ∃ x' ∈ V4.Wr L r, ∀ i ∈ J, x' i = ae i := by
      refine ⟨x.1, x.2, fun i hi => ?_⟩
      rw [show x.1 i = v ⟨i, hi⟩ from by
        have hval := congrFun hx ⟨i, hi⟩
        show x.1 i = v ⟨i, hi⟩
        exact hval, hae ⟨i, hi⟩]
    obtain ⟨w, hw, hwJ⟩ := (V4.d2_local_counts_window L r J hJ ae).mp h1
    refine ⟨⟨w, hw⟩, ?_⟩
    funext i
    show w i.1 = v i
    rw [show w i.1 = ae i.1 from hwJ i.1 i.2, hae i]
  · rintro ⟨w, hw⟩
    refine ⟨⟨w.1, V4.Wsub_le_Wr L r w.2⟩, ?_⟩
    exact hw

/-- `W` 的窗口纤维基数（核）与 `|Ŵ_r|` 的比：`|Ŵ_r| = |ker_R| · |像|`。 -/
theorem card_ker_range_Wsub {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k))
    (J : Finset (Fin n)) :
    Nat.card ↥(V4.Wsub L)
      = Nat.card ↥(LinearMap.ker (restrictMap (V4.Wsub L) J))
        * Nat.card ↥(LinearMap.range (restrictMap (V4.Wsub L) J)) :=
  natCard_eq_card_ker_mul_card_range (restrictMap (V4.Wsub L) J)

theorem card_ker_range_Wr {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ)
    (J : Finset (Fin n)) :
    Nat.card ↥(V4.Wr L r)
      = Nat.card ↥(LinearMap.ker (restrictMap (V4.Wr L r) J))
        * Nat.card ↥(LinearMap.range (restrictMap (V4.Wr L r) J)) :=
  natCard_eq_card_ker_mul_card_range (restrictMap (V4.Wr L r) J)

/-- **P1 的联表半边**：`P`（`L` 上均匀）与 `P'`（`L'` 上均匀）的每个 `(S_J,Y)`
联表相同（`|J| ≤ r`），交叉相乘形式。 -/
theorem p1_local_tables_agree {n k : ℕ}
    (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ) (J : Finset (Fin n))
    (hJ : J.card ≤ r) (a : V4.F2 n) (y : V4.F2 k) :
    winCount L J a y * Nat.card ↥(Lexp L r)
      = winCount (Lexp L r) J a y * Nat.card ↥L := by
  classical
  by_cases hgood : ∃ s : V4.F2 n, (s, y) ∈ L
  · obtain ⟨sy, hsy⟩ := hgood
    have hgoodE : ∃ s : V4.F2 n, (s, y) ∈ Lexp L r := ⟨sy, Submodule.mem_sup_left hsy⟩
    rw [winCount_L L J a y sy hsy, winCount_Lexp L r J a y sy hsy]
    by_cases hach : ∃ w : ↥(V4.Wsub L), ∀ i ∈ J, w.1 i = (a + sy) i
    · have hach' : ∃ x : ↥(V4.Wr L r), ∀ i ∈ J, x.1 i = (a + sy) i :=
        (pattern_achiev_iff L r J hJ (a + sy)).mp hach
      rw [if_pos hach, if_pos hach', card_Lexp_eq, card_L_eq, card_ker_range_Wsub,
        card_ker_range_Wr, range_restrictMap_eq L r J hJ]
      ring
    · have hach' : ¬ ∃ x : ↥(V4.Wr L r), ∀ i ∈ J, x.1 i = (a + sy) i := by
        intro hx
        exact hach ((pattern_achiev_iff L r J hJ (a + sy)).mpr hx)
      rw [if_neg hach, if_neg hach']
      ring
  · have h1 : winCount L J a y = 0 := by
      unfold winCount
      haveI : IsEmpty {s : V4.F2 n // (s, y) ∈ L ∧ ∀ i ∈ J, s i = a i} :=
        ⟨fun s => hgood ⟨s.1, s.2.1⟩⟩
      exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
    have h2 : winCount (Lexp L r) J a y = 0 := by
      unfold winCount
      haveI : IsEmpty {s : V4.F2 n // (s, y) ∈ Lexp L r ∧ ∀ i ∈ J, s i = a i} := by
        refine ⟨fun s => ?_⟩
        obtain ⟨w, hw, hsw⟩ := (mem_Lexp_iff L r s.1 y).mp s.2.1
        exact hgood ⟨s.1 + w, hsw⟩
      exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
    rw [h1, h2]
    ring

/-- **P1 的联表半边（归一化形式）**：把交叉相乘形式除成正的联表等式。 -/
theorem p1_local_tables_agree_real {n k : ℕ}
    (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ) (J : Finset (Fin n))
    (hJ : J.card ≤ r) (a : V4.F2 n) (y : V4.F2 k) :
    (winCount L J a y : ℝ) / (Nat.card ↥L : ℝ)
      = (winCount (Lexp L r) J a y : ℝ) / (Nat.card ↥(Lexp L r) : ℝ) := by
  have hNL : (Nat.card ↥L : ℝ) ≠ 0 := by
    have h : 0 < Nat.card ↥L := Nat.card_pos
    exact_mod_cast h.ne'
  have hNR : (Nat.card ↥(Lexp L r) : ℝ) ≠ 0 := by
    have h : 0 < Nat.card ↥(Lexp L r) := Nat.card_pos
    exact_mod_cast h.ne'
  have h := p1_local_tables_agree L r J hJ a y
  have h' : (winCount L J a y : ℝ) * (Nat.card ↥(Lexp L r) : ℝ)
      = (winCount (Lexp L r) J a y : ℝ) * (Nat.card ↥L : ℝ) := by
    exact_mod_cast h
  field_simp
  linarith [h']

/-! ## 7. 立方体坐标下的均匀分布 `P`：候选集、`IsJointPMF` 与 mask 界 -/

/-- `L` 上均匀分布在布尔立方体坐标下的联合表（`P`）。 -/
noncomputable def unifOn {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) :
    V4.Cube n → V4.F2 k → ℝ := by
  classical
  exact fun x y => if (V4.cubeEquiv n x, y) ∈ L then (Nat.card ↥L : ℝ)⁻¹ else 0

/-- `P` 在 `L` 的支撑点上的单点质量。 -/
theorem unifOn_apply_mem {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k))
    (x : V4.Cube n) (y : V4.F2 k) (h : (V4.cubeEquiv n x, y) ∈ L) :
    unifOn L x y = (Nat.card ↥L : ℝ)⁻¹ := by
  classical
  simp [unifOn, h]

/-- `P` 在支撑外的单点质量。 -/
theorem unifOn_apply_notMem {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k))
    (x : V4.Cube n) (y : V4.F2 k) (h : (V4.cubeEquiv n x, y) ∉ L) :
    unifOn L x y = 0 := by
  classical
  simp [unifOn, h]

theorem unifOn_nonneg {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k))
    (x : V4.Cube n) (y : V4.F2 k) : 0 ≤ unifOn L x y := by
  classical
  by_cases h : (V4.cubeEquiv n x, y) ∈ L
  · rw [unifOn_apply_mem L x y h]
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · rw [unifOn_apply_notMem L x y h]

/-- `P` 的总质量为 1。 -/
theorem unifOn_sum {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) :
    ∑ x : V4.Cube n, ∑ y : V4.F2 k, unifOn L x y = 1 := by
  classical
  have hN : (Nat.card ↥L : ℝ) ≠ 0 := by
    have h : 0 < Nat.card ↥L := Nat.card_pos
    exact_mod_cast h.ne'
  -- 计数：满足条件的数对恰为 `L` 的元素
  have hcard : (Finset.univ.filter
      (fun p : V4.Cube n × V4.F2 k => (V4.cubeEquiv n p.1, p.2) ∈ L)).card = Nat.card ↥L := by
    have h1 : Nat.card ↥(Finset.univ.filter
        (fun p : V4.Cube n × V4.F2 k => (V4.cubeEquiv n p.1, p.2) ∈ L))
        = Nat.card ↥L := by
      refine (Nat.card_congr (Equiv.ofBijective
        (fun p : ↥L =>
          (⟨((V4.cubeEquiv n).symm p.1.1, p.1.2), ?_⟩ :
            ↥(Finset.univ.filter
              (fun p : V4.Cube n × V4.F2 k => (V4.cubeEquiv n p.1, p.2) ∈ L))))
        ⟨?_, ?_⟩)).symm
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        show (V4.cubeEquiv n ((V4.cubeEquiv n).symm p.1.1), p.1.2) ∈ L
        rw [Equiv.apply_symm_apply]
        exact p.2
      · intro p q hpq
        refine Subtype.ext ?_
        have hval := congrArg Subtype.val hpq
        have h1 : (V4.cubeEquiv n).symm p.1.1 = (V4.cubeEquiv n).symm q.1.1 := by
          simpa using congrArg Prod.fst hval
        have h2 : p.1.2 = q.1.2 := by
          simpa using congrArg Prod.snd hval
        exact Prod.ext ((V4.cubeEquiv n).symm.injective h1) h2
      · intro q
        obtain ⟨⟨xq, yq⟩, hq⟩ := q
        refine ⟨⟨(V4.cubeEquiv n xq, yq), ?_⟩, ?_⟩
        · exact (Finset.mem_filter.mp hq).2
        · refine Subtype.ext ?_
          show ((V4.cubeEquiv n).symm (V4.cubeEquiv n xq), yq) = (xq, yq)
          rw [Equiv.symm_apply_apply]
    rw [← h1, Nat.card_eq_finsetCard]
  rw [← Fintype.sum_prod_type (f := fun p : V4.Cube n × V4.F2 k => unifOn L p.1 p.2)]
  have hstep : ∀ p : V4.Cube n × V4.F2 k,
      unifOn L p.1 p.2 = if (V4.cubeEquiv n p.1, p.2) ∈ L then (Nat.card ↥L : ℝ)⁻¹ else 0 := by
    intro p
    by_cases h : (V4.cubeEquiv n p.1, p.2) ∈ L
    · rw [unifOn_apply_mem L p.1 p.2 h, if_pos h]
    · rw [unifOn_apply_notMem L p.1 p.2 h, if_neg h]
  simp only [hstep]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [show ((Finset.univ.filter
      (fun p : V4.Cube n × V4.F2 k => (V4.cubeEquiv n p.1, p.2) ∈ L)).card : ℝ)
      = (Nat.card ↥L : ℝ) from by exact_mod_cast hcard]
  exact mul_inv_cancel₀ hN

/-- `P`（`L` 上均匀）是合法联合分布。 -/
theorem unifOn_isJointPMF {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) :
    IsJointPMF (unifOn L) where
  nonneg := unifOn_nonneg L
  sum_eq_one := unifOn_sum L

/-- **P1 的 mask 上下界（V4 `d1_mask_bound_sharp` 在 `P` 上的实例）**。 -/
theorem p1_mask_bound {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ) :
    condEntropy (unifOn L) ≤ V4.Lstar (unifOn L) r ∧
      V4.Lstar (unifOn L) r ≤ V4.localB (unifOn L) r :=
  V4.d1_mask_bound_sharp (unifOn_isJointPMF L) r

/-- 标签候选集（`Finset` 版本，避免在陈述中出现 `DecidablePred`）。 -/
noncomputable def labelFinset {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ)
    (s : V4.F2 n) : Finset (V4.F2 k) := by
  classical
  exact Finset.univ.filter (fun y : V4.F2 k => (s, y) ∈ Lexp L r)

theorem mem_labelFinset {n k : ℕ} {L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)} {r : ℕ}
    {s : V4.F2 n} {y : V4.F2 k} :
    y ∈ labelFinset L r s ↔ (s, y) ∈ Lexp L r := by
  classical
  unfold labelFinset
  simp

/-- `winOK` 在立方体坐标下的翻译。 -/
theorem winOK_unifOn_iff {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k))
    (J : Finset (Fin n)) (y : V4.F2 k) (x : V4.Cube n) :
    V4.winOK (unifOn L) J y x ↔
      ∃ s' : V4.F2 n, (s', y) ∈ L ∧ ∀ i ∈ J, s' i = V4.cubeEquiv n x i := by
  classical
  have hN : 0 < (Nat.card ↥L : ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast Nat.card_pos)
  constructor
  · rintro ⟨x', hx', hag⟩
    refine ⟨V4.cubeEquiv n x', ?_, ?_⟩
    · by_cases hmem : (V4.cubeEquiv n x', y) ∈ L
      · exact hmem
      · rw [unifOn_apply_notMem L x' y hmem] at hx'
        exact absurd hx' (lt_irrefl 0)
    · intro i hi
      rw [V4.cubeEquiv_apply, V4.cubeEquiv_apply, hag i hi]
  · rintro ⟨s', hs'L, hag⟩
    refine ⟨(V4.cubeEquiv n).symm s', ?_, ?_⟩
    · have hmem : (V4.cubeEquiv n ((V4.cubeEquiv n).symm s'), y) ∈ L := by
        rw [Equiv.apply_symm_apply]
        exact hs'L
      rw [unifOn_apply_mem L ((V4.cubeEquiv n).symm s') y hmem]
      exact hN
    · intro i hi
      show x i = (V4.cubeEquiv n).symm s' i
      apply V4.toZMod_injective
      have h2 : V4.toZMod ((V4.cubeEquiv n).symm s' i) = V4.cubeEquiv n x i := by
        rw [← V4.cubeEquiv_apply]
        rw [Equiv.apply_symm_apply]
        exact hag i hi
      rw [← V4.cubeEquiv_apply]
      exact h2.symm

/-- **P1 的候选集半边（V4 语言）**：`P` 的候选标签集恰为 `L'` 的标签纤维。 -/
theorem p1_candFinset_unifOn {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k))
    (r : ℕ) (x : V4.Cube n) :
    V4.candFinset (unifOn L) r x = labelFinset L r (V4.cubeEquiv n x) := by
  classical
  ext y
  rw [V4.mem_candFinset, mem_labelFinset, mem_Lexp_iff_candidate]
  constructor
  · intro h J hJ
    exact (winOK_unifOn_iff L J y x).mp (h J hJ)
  · intro h J hJ
    exact (winOK_unifOn_iff L J y x).mpr (h J hJ)

/-- **P1 的候选集基数**：候选标签集的大小等于 `L'` 的标签核 `V' = Vsub L'` 的大小。 -/
theorem p1_candidate_card {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ)
    {s : V4.F2 n} {y₀ : V4.F2 k} (hy₀ : (s, y₀) ∈ Lexp L r) :
    Nat.card {y : V4.F2 k // (s, y) ∈ Lexp L r} = Nat.card ↥(V4.Vsub (Lexp L r)) := by
  classical
  let φ : {y : V4.F2 k // (s, y) ∈ Lexp L r} → ↥(V4.Vsub (Lexp L r)) := fun y' =>
    ⟨y'.1 + y₀, by
      rw [V4.mem_Vsub]
      have hsum := (Lexp L r).add_mem y'.2 hy₀
      have hss : s + s = 0 := zmod2_add_self_eq_zero s
      simpa [hss] using hsum⟩
  let ψ : ↥(V4.Vsub (Lexp L r)) → {y : V4.F2 k // (s, y) ∈ Lexp L r} := fun v =>
    ⟨y₀ + v.1, by
      have hv : ((0 : V4.F2 n), v.1) ∈ Lexp L r := (V4.mem_Vsub).mp v.2
      have hsum := (Lexp L r).add_mem hy₀ hv
      simpa using hsum⟩
  have hleft : Function.LeftInverse ψ φ := by
    intro y'
    refine Subtype.ext ?_
    show y₀ + (y'.1 + y₀) = y'.1
    exact zmod2_add_add_self y₀ y'.1
  have hright : Function.RightInverse ψ φ := by
    intro v
    refine Subtype.ext ?_
    show (y₀ + v.1) + y₀ = v.1
    rw [add_assoc]
    exact zmod2_add_add_self y₀ v.1
  have hinj : Function.Injective φ := fun a1 a2 ha => by rw [← hleft a1, ← hleft a2, ha]
  have hsurj : Function.Surjective φ := fun v => ⟨ψ v, hright v⟩
  exact Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)

/-! ## 8. 主等式的显式命题（PARTIAL） -/

/-- **P1 主等式的显式陈述（未证明；PARTIAL）**：若 `(S,Y)` 在 `L` 上均匀、`L` 的两个投影都满，
则逐窗局部加性 Softmax 的最优期望交叉熵满足
`Lstar P r - H_P(Y|S) = d - d_r`。

已证部分：候选集 = 扩大后的纤维（`p1_fibre_candidate_set` / `p1_candFinset_unifOn`）、
候选集基数 = `|V'|`（`p1_candidate_card`）、联表相同（`p1_local_tables_agree`）、
秩缺口（`p1_rank_gap_log`）、mask 上下界（`p1_mask_bound`）。
缺口见 `plan_v6/runs/predict/RESULT.md` 的 PARTIAL 说明。 -/
def P1GapClaim {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ) : Prop :=
  (∀ s : V4.F2 n, ∃ y : V4.F2 k, (s, y) ∈ L) → (∀ y : V4.F2 k, ∃ s : V4.F2 n, (s, y) ∈ L) →
    V4.Lstar (unifOn L) r - condEntropy (unifOn L)
      = (V4.dDef L : ℝ) - (V4.drDef L r : ℝ)

/-! ## 9. 主等式：投影条件、行质量、条件熵与候选数（NEW）

设 `hproj : ∀ s, ∃ y, (s, y) ∈ L`（`S`-投影满）。本节证明：

* `card_L_eq_pow_mul_card_Vsub`：`|L| = 2^n · |V|`（`V = Vsub L`）；
* `card_labelFibre`：`|{y | (s,y) ∈ L}| = |V|`；
* `rowMass_unifOn`：`P_S(s) = |V|/|L|`（与 `s` 无关）；
* `p1_condEntropy_unifOn`：`H_P(Y|S) = log₂|V|`；
* `p1_gibbs_lower`：任意 Softmax 分数 `a` 有 `expCE P' a ≥ log₂|V'|`（Gibbs + 上式）；
* `p1_upper`：`Lstar P r ≤ log₂|V'|`（mask 上界 + 候选数 = `|V'|`）。
-/

/-- 第一坐标投影 `↥L → F2 n`。 -/
def proj1L {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) : ↥L →ₗ[ZMod 2] V4.F2 n :=
  (LinearMap.fst (ZMod 2) (V4.F2 n) (V4.F2 k)).comp L.subtype

/-- `proj1L` 的核与 `V = Vsub L` 等势。 -/
theorem card_ker_proj1L {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) :
    Nat.card ↥(LinearMap.ker (proj1L L)) = Nat.card ↥(V4.Vsub L) := by
  have hf : ∀ p : ↥(LinearMap.ker (proj1L L)), p.1.1.1 = 0 := by
    intro p
    exact LinearMap.mem_ker.mp p.2
  let φ : ↥(LinearMap.ker (proj1L L)) → ↥(V4.Vsub L) := fun p =>
    ⟨p.1.1.2, by
      rw [V4.mem_Vsub]
      have hp0 : p.1.1.1 = 0 := hf p
      rw [← hp0]
      exact p.1.2⟩
  let ψ : ↥(V4.Vsub L) → ↥(LinearMap.ker (proj1L L)) := fun v =>
    ⟨⟨((0 : V4.F2 n), v.1), (V4.mem_Vsub).mp v.2⟩, by
      show (proj1L L) ⟨((0 : V4.F2 n), v.1), (V4.mem_Vsub).mp v.2⟩ = 0
      rfl⟩
  have hleft : Function.LeftInverse ψ φ := by
    intro p
    refine Subtype.ext (Subtype.ext ?_)
    show ((0 : V4.F2 n), p.1.1.2) = p.1.1
    rw [← hf p]
  have hright : Function.RightInverse ψ φ := by
    intro v
    exact Subtype.ext rfl
  have hinj : Function.Injective φ := fun a b' hab => by rw [← hleft a, ← hleft b', hab]
  have hsurj : Function.Surjective φ := fun v => ⟨ψ v, hright v⟩
  exact Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)

/-- `|F2 n| = 2^n`。 -/
theorem card_f2 (n : ℕ) : Nat.card (V4.F2 n) = 2 ^ n := by
  rw [Nat.card_pi]
  simp [V4.natCard_zmod2]

/-- **投影满 ⇒ `|L| = 2^n · |V|`**（`V = Vsub L`）。 -/
theorem card_L_eq_pow_mul_card_Vsub {n k : ℕ}
    (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k))
    (hproj : ∀ s : V4.F2 n, ∃ y : V4.F2 k, (s, y) ∈ L) :
    Nat.card ↥L = 2 ^ n * Nat.card ↥(V4.Vsub L) := by
  have htop : LinearMap.range (proj1L L) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr (fun s => ?_)
    obtain ⟨y, hy⟩ := hproj s
    exact (LinearMap.mem_range).mpr ⟨⟨(s, y), hy⟩, rfl⟩
  have h1 : Nat.card ↥(⊤ : Submodule (ZMod 2) (V4.F2 n)) = Nat.card (V4.F2 n) :=
    Nat.card_congr (Submodule.topEquiv (R := ZMod 2) (M := V4.F2 n)).toEquiv
  rw [natCard_eq_card_ker_mul_card_range (proj1L L), card_ker_proj1L, htop, h1, card_f2,
    mul_comm]

/-- 标签纤维的基数：`|{y | (s,y) ∈ L}| = |V|`（给定纤维非空）。 -/
theorem card_labelFibre {n k : ℕ} {L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)} {s : V4.F2 n}
    {y₀ : V4.F2 k} (hy₀ : (s, y₀) ∈ L) :
    Nat.card {y : V4.F2 k // (s, y) ∈ L} = Nat.card ↥(V4.Vsub L) := by
  classical
  let φ : {y : V4.F2 k // (s, y) ∈ L} → ↥(V4.Vsub L) := fun y' =>
    ⟨y'.1 + y₀, by
      rw [V4.mem_Vsub]
      have hsum := L.add_mem y'.2 hy₀
      have hss : s + s = 0 := zmod2_add_self_eq_zero s
      simpa [hss] using hsum⟩
  let ψ : ↥(V4.Vsub L) → {y : V4.F2 k // (s, y) ∈ L} := fun v =>
    ⟨y₀ + v.1, by
      have hv : ((0 : V4.F2 n), v.1) ∈ L := (V4.mem_Vsub).mp v.2
      have hsum := L.add_mem hy₀ hv
      simpa using hsum⟩
  have hleft : Function.LeftInverse ψ φ := by
    intro y'
    refine Subtype.ext ?_
    show y₀ + (y'.1 + y₀) = y'.1
    exact zmod2_add_add_self y₀ y'.1
  have hright : Function.RightInverse ψ φ := by
    intro v
    refine Subtype.ext ?_
    show (y₀ + v.1) + y₀ = v.1
    rw [add_assoc]
    exact zmod2_add_add_self y₀ v.1
  have hinj : Function.Injective φ := fun a1 a2 ha => by rw [← hleft a1, ← hleft a2, ha]
  have hsurj : Function.Surjective φ := fun v => ⟨ψ v, hright v⟩
  exact Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)

/-- 投影满时行质量是常数 `|V|/|L|`。 -/
theorem rowMass_unifOn {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k))
    (hproj : ∀ s : V4.F2 n, ∃ y : V4.F2 k, (s, y) ∈ L) (x : V4.Cube n) :
    V4.rowMass (unifOn L) x = (Nat.card ↥(V4.Vsub L) : ℝ) / (Nat.card ↥L : ℝ) := by
  classical
  obtain ⟨y₀, hy₀⟩ := hproj (V4.cubeEquiv n x)
  have hcard := card_labelFibre (L := L) (s := V4.cubeEquiv n x) (y₀ := y₀) hy₀
  have hN : ((Nat.card ↥L : ℕ) : ℝ) ≠ 0 := by
    have h : 0 < Nat.card ↥L := Nat.card_pos
    exact_mod_cast h.ne'
  have hstep : ∀ y : V4.F2 k, unifOn L x y
      = if (V4.cubeEquiv n x, y) ∈ L then ((Nat.card ↥L : ℕ) : ℝ)⁻¹ else 0 := by
    intro y
    by_cases h : (V4.cubeEquiv n x, y) ∈ L
    · rw [unifOn_apply_mem L x y h, if_pos h]
    · rw [unifOn_apply_notMem L x y h, if_neg h]
  unfold V4.rowMass
  simp only [hstep]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfil : ((Finset.univ.filter
      (fun y : V4.F2 k => (V4.cubeEquiv n x, y) ∈ L)).card : ℝ)
      = (Nat.card {y : V4.F2 k // (V4.cubeEquiv n x, y) ∈ L} : ℝ) := by
    have h1 : Nat.card {y : V4.F2 k // (V4.cubeEquiv n x, y) ∈ L}
        = (Finset.univ.filter (fun y : V4.F2 k => (V4.cubeEquiv n x, y) ∈ L)).card := by
      rw [← Nat.card_eq_finsetCard
        (s := Finset.univ.filter (fun y : V4.F2 k => (V4.cubeEquiv n x, y) ∈ L))]
      exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl (V4.F2 k)) (fun y => by simp))
    rw [h1]
  rw [hfil, hcard]
  rw [div_eq_mul_inv]

/-- 候选集基数（支撑行）= `|V'|`。 -/
theorem candFinset_card_unifOn {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k))
    (r : ℕ) (x : V4.Cube n) (hx : ∃ y : V4.F2 k, (V4.cubeEquiv n x, y) ∈ L) :
    (V4.candFinset (unifOn L) r x).card = Nat.card ↥(V4.Vsub (Lexp L r)) := by
  classical
  obtain ⟨y₀, hy₀⟩ := hx
  have hy₀' : (V4.cubeEquiv n x, y₀) ∈ Lexp L r := Submodule.mem_sup_left hy₀
  rw [p1_candFinset_unifOn L r x]
  have h2 : (labelFinset L r (V4.cubeEquiv n x)).card
      = Nat.card {y : V4.F2 k // (V4.cubeEquiv n x, y) ∈ Lexp L r} := by
    rw [← Nat.card_eq_finsetCard (s := labelFinset L r (V4.cubeEquiv n x))]
    exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl (V4.F2 k))
      (fun y => by simp [mem_labelFinset]))
  rw [h2, p1_candidate_card L r hy₀']

/-- **`localB = log₂|V'|`**（候选数恒定，行质量和为 1；无需投影假设）。 -/
theorem localB_unifOn {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ) :
    V4.localB (unifOn L) r = Real.logb 2 (Nat.card ↥(V4.Vsub (Lexp L r))) := by
  classical
  have hpt : ∀ x : V4.Cube n, V4.rowMass (unifOn L) x
      * Real.logb 2 ((V4.candFinset (unifOn L) r x).card : ℝ)
      = V4.rowMass (unifOn L) x * Real.logb 2 (Nat.card ↥(V4.Vsub (Lexp L r))) := by
    intro x
    by_cases hx : V4.rowMass (unifOn L) x = 0
    · rw [hx, zero_mul, zero_mul]
    · have hxpos : 0 < V4.rowMass (unifOn L) x :=
        lt_of_le_of_ne (V4.rowMass_nonneg (unifOn_isJointPMF L) x) (Ne.symm hx)
      obtain ⟨y, hy⟩ := V4.exists_pos_of_rowMass_pos (unifOn_isJointPMF L) hxpos
      have hmem : (V4.cubeEquiv n x, y) ∈ L := by
        by_contra hcon
        rw [unifOn_apply_notMem L x y hcon] at hy
        exact lt_irrefl 0 hy
      rw [candFinset_card_unifOn L r x ⟨y, hmem⟩]
  unfold V4.localB
  rw [Finset.sum_congr rfl (fun x _ => hpt x)]
  rw [← Finset.sum_mul, V4.rowMass_sum (unifOn_isJointPMF L), one_mul]

/-- **P1 上界半边的无条件下界版本**：`Lstar P r ≤ log₂|V'|`。 -/
theorem p1_upper {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ) :
    V4.Lstar (unifOn L) r ≤ Real.logb 2 (Nat.card ↥(V4.Vsub (Lexp L r))) := by
  have h := (p1_mask_bound L r).2
  rwa [localB_unifOn] at h

/-- **条件熵 = `log₂|V|`**（投影满时；`P` 在 `L` 上均匀）。 -/
theorem p1_condEntropy_unifOn {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k))
    (hproj : ∀ s : V4.F2 n, ∃ y : V4.F2 k, (s, y) ∈ L) :
    condEntropy (unifOn L) = Real.logb 2 (Nat.card ↥(V4.Vsub L)) := by
  classical
  have hN : ((Nat.card ↥L : ℕ) : ℝ) ≠ 0 := by
    have h : 0 < Nat.card ↥L := Nat.card_pos
    exact_mod_cast h.ne'
  have hV0 : ((Nat.card ↥(V4.Vsub L) : ℕ) : ℝ) ⁻¹ ≠ 0 := by
    have h : (0 : ℝ) < (Nat.card ↥(V4.Vsub L) : ℝ) := by exact_mod_cast Nat.card_pos
    exact inv_ne_zero h.ne'
  have hterm : ∀ (x : V4.Cube n) (y : V4.F2 k),
      unifOn L x y * Real.logb 2 (unifOn L x y / ∑ y', unifOn L x y')
        = if (V4.cubeEquiv n x, y) ∈ L then
            (((Nat.card ↥L : ℕ) : ℝ)⁻¹ * Real.logb 2 (((Nat.card ↥(V4.Vsub L) : ℕ) : ℝ)⁻¹))
          else 0 := by
    intro x y
    by_cases hmem : (V4.cubeEquiv n x, y) ∈ L
    · rw [if_pos hmem]
      have hrow := rowMass_unifOn L hproj x
      have hratio : unifOn L x y / (∑ y', unifOn L x y')
          = (((Nat.card ↥(V4.Vsub L) : ℕ) : ℝ))⁻¹ := by
        change unifOn L x y / V4.rowMass (unifOn L) x
          = (((Nat.card ↥(V4.Vsub L) : ℕ) : ℝ))⁻¹
        rw [hrow, unifOn_apply_mem L x y hmem]
        have hVp : (0 : ℝ) < (Nat.card ↥(V4.Vsub L) : ℝ) := by exact_mod_cast Nat.card_pos
        field_simp
      rw [hratio, unifOn_apply_mem L x y hmem]
    · rw [if_neg hmem, unifOn_apply_notMem L x y hmem, zero_mul]
  have hinner : ∀ x : V4.Cube n,
      (∑ y : V4.F2 k, if (V4.cubeEquiv n x, y) ∈ L then
          (((Nat.card ↥L : ℕ) : ℝ)⁻¹ * Real.logb 2 (((Nat.card ↥(V4.Vsub L) : ℕ) : ℝ)⁻¹))
        else 0)
        = (Nat.card ↥(V4.Vsub L) : ℝ) *
          (((Nat.card ↥L : ℕ) : ℝ)⁻¹
            * Real.logb 2 (((Nat.card ↥(V4.Vsub L) : ℕ) : ℝ)⁻¹)) := by
    intro x
    obtain ⟨y₀, hy₀⟩ := hproj (V4.cubeEquiv n x)
    have hcard := card_labelFibre (L := L) (s := V4.cubeEquiv n x) (y₀ := y₀) hy₀
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfil : ((Finset.univ.filter
        (fun y : V4.F2 k => (V4.cubeEquiv n x, y) ∈ L)).card : ℝ)
        = (Nat.card ↥(V4.Vsub L) : ℝ) := by
      have h1 : Nat.card {y : V4.F2 k // (V4.cubeEquiv n x, y) ∈ L}
          = (Finset.univ.filter (fun y : V4.F2 k => (V4.cubeEquiv n x, y) ∈ L)).card := by
        rw [← Nat.card_eq_finsetCard
          (s := Finset.univ.filter (fun y : V4.F2 k => (V4.cubeEquiv n x, y) ∈ L))]
        exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl (V4.F2 k)) (fun y => by simp))
      rw [← h1, hcard]
    rw [hfil]
  -- 外层：`∑_x |V| · c = 2^n · |V| · c = |L| · c = log₂|V|⁻¹`
  have hsum : (∑ x : V4.Cube n, (Nat.card ↥(V4.Vsub L) : ℝ) *
        (((Nat.card ↥L : ℕ) : ℝ)⁻¹
          * Real.logb 2 (((Nat.card ↥(V4.Vsub L) : ℕ) : ℝ)⁻¹)))
      = -Real.logb 2 (Nat.card ↥(V4.Vsub L)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcube : (Fintype.card (V4.Cube n) : ℝ) = (2 : ℝ) ^ n := by
      rw [V4.card_cube]; push_cast; ring
    rw [hcube]
    have hL : ((Nat.card ↥L : ℕ) : ℝ)
        = (2 : ℝ) ^ n * (Nat.card ↥(V4.Vsub L) : ℝ) := by
      rw [card_L_eq_pow_mul_card_Vsub L hproj]; push_cast; ring
    rw [hL, Real.logb_inv]
    have hVp : (0 : ℝ) < (Nat.card ↥(V4.Vsub L) : ℝ) := by exact_mod_cast Nat.card_pos
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    field_simp
  unfold condEntropy
  simp only [hterm, hinner]
  rw [hsum, neg_neg]

/-- **(b) Gibbs 下界（`P'` 版）**：任意 Softmax 分数在 `P'` 下的期望交叉熵 `≥ log₂|V'|`。 -/
theorem p1_gibbs_lower {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ)
    (hproj : ∀ s : V4.F2 n, ∃ y : V4.F2 k, (s, y) ∈ L) (a : V4.F2 k → V4.Cube n → ℝ) :
    Real.logb 2 (Nat.card ↥(V4.Vsub (Lexp L r))) ≤ V4.expCE (unifOn (Lexp L r)) a := by
  have hproj' : ∀ s : V4.F2 n, ∃ y : V4.F2 k, (s, y) ∈ Lexp L r :=
    fun s => let ⟨y, hy⟩ := hproj s; ⟨y, Submodule.mem_sup_left hy⟩
  have h := V4.condEntropy_le_expCE (unifOn_isJointPMF (Lexp L r)) a
  rwa [p1_condEntropy_unifOn (Lexp L r) hproj'] at h

/-- **(a) 的显式陈述（未证的中间引理）**：联表相同 ⇒ 所有局部加分的期望损失相同。 -/
def P1LossInvariance {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ) : Prop :=
  (∀ s : V4.F2 n, ∃ y : V4.F2 k, (s, y) ∈ L) →
    ∀ a : V4.F2 k → V4.Cube n → ℝ, V4.IsLocalScore n r a →
      V4.expCE (unifOn L) a = V4.expCE (unifOn (Lexp L r)) a

/-- (a) ⇒ 两个下确界相等（`Lstar P r = Lstar P' r`）。 -/
theorem p1_lstar_eq_of_loss_invariance {n k : ℕ}
    (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ) (h : P1LossInvariance L r)
    (hproj : ∀ s : V4.F2 n, ∃ y : V4.F2 k, (s, y) ∈ L) :
    V4.Lstar (unifOn L) r = V4.Lstar (unifOn (Lexp L r)) r := by
  unfold V4.Lstar
  congr 1
  ext c
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, h hproj a ha⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, (h hproj a ha).symm⟩

/-- **主等式（在 (a) `P1LossInvariance` 的显式假设下，NEW）**：

`Lstar P r = H_P(Y|S) + (d - d_r)`，其中 `P` 是 `L` 上均匀分布、`hproj` 是 `S`-投影满。

证明链条：`p1_upper`（`Lstar P ≤ log₂|V'|`，mask 界 + 候选数）
与 `p1_gibbs_lower`（`log₂|V'| ≤ condEntropy P' ≤ Lstar P'`，V4 Gibbs + 熵计算）
夹出 `Lstar P = log₂|V'|`（这里用到 (a)：`Lstar P' = Lstar P`），再由
`p1_condEntropy_unifOn` 与 `|V'|/|V| = |L'|/|L| = 2^(d-d_r)` 得到结论。 -/
theorem p1_Lstar_gap_of_loss_invariance {n k : ℕ}
    (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ)
    (hproj : ∀ s : V4.F2 n, ∃ y : V4.F2 k, (s, y) ∈ L)
    (hLI : P1LossInvariance L r) :
    V4.Lstar (unifOn L) r
      = condEntropy (unifOn L) + ((V4.dDef L : ℝ) - (V4.drDef L r : ℝ)) := by
  classical
  have hproj' : ∀ s : V4.F2 n, ∃ y : V4.F2 k, (s, y) ∈ Lexp L r :=
    fun s => let ⟨y, hy⟩ := hproj s; ⟨y, Submodule.mem_sup_left hy⟩
  -- 基数：`|L| = 2^n|V|`，`|L'| = 2^n|V'|`，`|V'|/|V| = |L'|/|L| = |Ŵ_r|/|W| = 2^(d-d_r)`
  have hLc : ((Nat.card ↥L : ℕ) : ℝ)
      = (2 : ℝ) ^ n * (Nat.card ↥(V4.Vsub L) : ℝ) := by
    rw [card_L_eq_pow_mul_card_Vsub L hproj]; push_cast; ring
  have hLc' : ((Nat.card ↥(Lexp L r) : ℕ) : ℝ)
      = (2 : ℝ) ^ n * (Nat.card ↥(V4.Vsub (Lexp L r)) : ℝ) := by
    rw [card_L_eq_pow_mul_card_Vsub (Lexp L r) hproj']; push_cast; ring
  have hV0 : ((Nat.card ↥(V4.Vsub L) : ℕ) : ℝ) ≠ 0 := by
    have h : 0 < Nat.card ↥(V4.Vsub L) := Nat.card_pos
    exact_mod_cast h.ne'
  have hV0' : ((Nat.card ↥(V4.Vsub (Lexp L r)) : ℕ) : ℝ) ≠ 0 := by
    have h : 0 < Nat.card ↥(V4.Vsub (Lexp L r)) := Nat.card_pos
    exact_mod_cast h.ne'
  have hN0 : ((Nat.card ↥L : ℕ) : ℝ) ≠ 0 := by
    have h : 0 < Nat.card ↥L := Nat.card_pos
    exact_mod_cast h.ne'
  have hN0' : ((Nat.card ↥(Lexp L r) : ℕ) : ℝ) ≠ 0 := by
    have h : 0 < Nat.card ↥(Lexp L r) := Nat.card_pos
    exact_mod_cast h.ne'
  -- `|L'|/|L| = |Ŵ_r|/|W|`
  have hratioL : ((Nat.card ↥(Lexp L r) : ℕ) : ℝ) / ((Nat.card ↥L : ℕ) : ℝ)
      = (Nat.card ↥(V4.Wr L r) : ℝ) / (Nat.card ↥(V4.Wsub L) : ℝ) := by
    have hR0 : ((Nat.card ↥(LinearMap.range (proj2L L)) : ℕ) : ℝ) ≠ 0 := by
      have h : 0 < Nat.card ↥(LinearMap.range (proj2L L)) := Nat.card_pos
      exact_mod_cast h.ne'
    rw [card_Lexp_eq, card_L_eq]
    push_cast
    field_simp
  -- `|V'|/|V| = 2^(d-d_r)`
  have hratioV : ((Nat.card ↥(V4.Vsub (Lexp L r)) : ℕ) : ℝ)
      / ((Nat.card ↥(V4.Vsub L) : ℕ) : ℝ) = (2 : ℝ) ^ (V4.dDef L - V4.drDef L r) := by
    have h2n : ((2 : ℝ) ^ n) ≠ 0 := by positivity
    have h : ((Nat.card ↥(V4.Vsub (Lexp L r)) : ℕ) : ℝ)
        / ((Nat.card ↥(V4.Vsub L) : ℕ) : ℝ)
        = ((Nat.card ↥(Lexp L r) : ℕ) : ℝ) / ((Nat.card ↥L : ℕ) : ℝ) := by
      rw [hLc, hLc']
      field_simp
    rw [h, hratioL, p1_rank_gap_ratio]
  -- 对数差
  have hlog : Real.logb 2 (Nat.card ↥(V4.Vsub (Lexp L r)) : ℝ)
      - Real.logb 2 (Nat.card ↥(V4.Vsub L) : ℝ)
      = (V4.dDef L : ℝ) - (V4.drDef L r : ℝ) := by
    rw [← Real.logb_div hV0' hV0]  -- 
    rw [show (Nat.card ↥(V4.Vsub (Lexp L r)) : ℝ) / (Nat.card ↥(V4.Vsub L) : ℝ)
        = (2 : ℝ) ^ (V4.dDef L - V4.drDef L r) from hratioV]
    rw [V4.logb_two_pow, Nat.cast_sub (V4.drDef_le_dDef L r)]
  -- 夹逼：`Lstar P = log₂|V'|`
  have hupper : V4.Lstar (unifOn L) r
      ≤ Real.logb 2 (Nat.card ↥(V4.Vsub (Lexp L r))) := p1_upper L r
  have hlower : Real.logb 2 (Nat.card ↥(V4.Vsub (Lexp L r)))
      ≤ V4.Lstar (unifOn L) r := by
    rw [p1_lstar_eq_of_loss_invariance L r hLI hproj]
    have h := V4.condEntropy_le_Lstar (unifOn_isJointPMF (Lexp L r)) r
    rwa [p1_condEntropy_unifOn (Lexp L r) hproj'] at h
  have hLstar : V4.Lstar (unifOn L) r
      = Real.logb 2 (Nat.card ↥(V4.Vsub (Lexp L r))) := le_antisymm hupper hlower
  rw [hLstar, p1_condEntropy_unifOn L hproj]
  linarith [hlog]

/-! ## 10. `r = 0` 边界：无条件主等式（NEW）

`r = 0` 时允许窗口只有 `∅`，`IsLocalScore` 的分数与 `s` 无关，于是
`expCE P a = −∑_y P_Y(y) log₂ q_a(y)` 只依赖 `Y` 的边缘；而 `P` 与 `P'` 的 `Y` 边缘相同。
因此 (a) `P1LossInvariance` 在 `r = 0` 时**可证**，主等式在 `r = 0` 无条件成立。
-/

/-- 第二投影纤维的基数：`|{s | (s,y) ∈ L}| = |W|`（给定纤维非空）。 -/
theorem card_Wfibre {n k : ℕ} {L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)} {y : V4.F2 k}
    {s₀ : V4.F2 n} (hs₀ : (s₀, y) ∈ L) :
    Nat.card {s : V4.F2 n // (s, y) ∈ L} = Nat.card ↥(V4.Wsub L) := by
  classical
  let φ : {s : V4.F2 n // (s, y) ∈ L} → ↥(V4.Wsub L) := fun s =>
    ⟨s.1 + s₀, by
      rw [V4.mem_Wsub]
      have hsum := L.add_mem s.2 hs₀
      have hyy : y + y = 0 := zmod2_add_self_eq_zero y
      simpa [hyy] using hsum⟩
  let ψ : ↥(V4.Wsub L) → {s : V4.F2 n // (s, y) ∈ L} := fun w =>
    ⟨s₀ + w.1, by
      have hw : ((w.1, (0 : V4.F2 k))) ∈ L := (V4.mem_Wsub).mp w.2
      have hsum := L.add_mem hs₀ hw
      simpa using hsum⟩
  have hleft : Function.LeftInverse ψ φ := by
    intro s
    refine Subtype.ext ?_
    show s₀ + (s.1 + s₀) = s.1
    exact zmod2_add_add_self s₀ s.1
  have hright : Function.RightInverse ψ φ := by
    intro w
    refine Subtype.ext ?_
    show (s₀ + w.1) + s₀ = w.1
    rw [add_assoc]
    exact zmod2_add_add_self s₀ w.1
  have hinj : Function.Injective φ := fun a1 a2 ha => by rw [← hleft a1, ← hleft a2, ha]
  have hsurj : Function.Surjective φ := fun w => ⟨ψ w, hright w⟩
  exact Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)

/-- `Y` 的边缘质量：有标签时是 `|W|/|L|`。 -/
theorem unifOn_Ysum_of_exists {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k))
    (y : V4.F2 k) (hgood : ∃ s : V4.F2 n, (s, y) ∈ L) :
    (∑ x : V4.Cube n, unifOn L x y)
      = (Nat.card ↥(V4.Wsub L) : ℝ) / (Nat.card ↥L : ℝ) := by
  classical
  have hstep : ∀ x : V4.Cube n, unifOn L x y
      = if (V4.cubeEquiv n x, y) ∈ L then (((Nat.card ↥L : ℕ) : ℝ))⁻¹ else 0 := by
    intro x
    by_cases h : (V4.cubeEquiv n x, y) ∈ L
    · rw [unifOn_apply_mem L x y h, if_pos h]
    · rw [unifOn_apply_notMem L x y h, if_neg h]
  simp only [hstep]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : Nat.card {s : V4.F2 n // (s, y) ∈ L} = Nat.card ↥(V4.Wsub L) :=
    card_Wfibre (s₀ := Classical.choose hgood) (Classical.choose_spec hgood)
  have hsheq : Nat.card {x : V4.Cube n // (V4.cubeEquiv n x, y) ∈ L}
      = Nat.card {s : V4.F2 n // (s, y) ∈ L} := by
    refine Nat.card_congr ?_
    refine Equiv.ofBijective
      (fun x : {x : V4.Cube n // (V4.cubeEquiv n x, y) ∈ L} =>
        (⟨V4.cubeEquiv n x.1, x.2⟩ : {s : V4.F2 n // (s, y) ∈ L}))
      ⟨fun p q hpq => by
        refine Subtype.ext ?_
        have hval := congrArg Subtype.val hpq
        exact (V4.cubeEquiv n).injective hval,
       fun q => by
        refine ⟨⟨(V4.cubeEquiv n).symm q.1, ?_⟩, ?_⟩
        · rw [Equiv.apply_symm_apply]; exact q.2
        · exact Subtype.ext (Equiv.apply_symm_apply (V4.cubeEquiv n) q.1)⟩
  have hfil : ((Finset.univ.filter
      (fun x : V4.Cube n => (V4.cubeEquiv n x, y) ∈ L)).card : ℝ)
      = (Nat.card ↥(V4.Wsub L) : ℝ) := by
    have h1 : Nat.card {x : V4.Cube n // (V4.cubeEquiv n x, y) ∈ L}
        = (Finset.univ.filter
            (fun x : V4.Cube n => (V4.cubeEquiv n x, y) ∈ L)).card := by
      rw [← Nat.card_eq_finsetCard
        (s := Finset.univ.filter (fun x : V4.Cube n => (V4.cubeEquiv n x, y) ∈ L))]
      exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl (V4.Cube n)) (fun x => by simp))
    rw [← h1, hsheq, hcard]
  rw [hfil, div_eq_mul_inv]

/-- `Y` 的边缘质量：无标签时为 `0`。 -/
theorem unifOn_Ysum_of_not {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k))
    (y : V4.F2 k) (hgood : ¬ ∃ s : V4.F2 n, (s, y) ∈ L) :
    (∑ x : V4.Cube n, unifOn L x y) = 0 := by
  classical
  have hstep : ∀ x : V4.Cube n, unifOn L x y
      = if (V4.cubeEquiv n x, y) ∈ L then (((Nat.card ↥L : ℕ) : ℝ))⁻¹ else 0 := by
    intro x
    by_cases h : (V4.cubeEquiv n x, y) ∈ L
    · rw [unifOn_apply_mem L x y h, if_pos h]
    · rw [unifOn_apply_notMem L x y h, if_neg h]
  simp only [hstep]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  by_cases h : (V4.cubeEquiv n x, y) ∈ L
  · exact absurd ⟨V4.cubeEquiv n x, h⟩ hgood
  · rw [if_neg h]

/-- **`Y` 边缘相同**：`P` 与 `P'` 的 `Y`-边缘质量一致。 -/
theorem p1_Ymarginal_eq {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ)
    (y : V4.F2 k) :
    (∑ x : V4.Cube n, unifOn L x y) = (∑ x : V4.Cube n, unifOn (Lexp L r) x y) := by
  classical
  have hiff : (∃ s : V4.F2 n, (s, y) ∈ L) ↔ (∃ s : V4.F2 n, (s, y) ∈ Lexp L r) := by
    constructor
    · rintro ⟨s, hs⟩; exact ⟨s, Submodule.mem_sup_left hs⟩
    · rintro ⟨s, hs⟩
      obtain ⟨w, -, hsw⟩ := (mem_Lexp_iff L r s y).mp hs
      exact ⟨s + w, hsw⟩
  have hWsub' : (Nat.card ↥(V4.Wsub (Lexp L r)) : ℝ) = (Nat.card ↥(V4.Wr L r) : ℝ) := by
    rw [Wsub_Lexp_eq]
  have hdelta : (Nat.card ↥(V4.Wsub L) : ℝ) / (Nat.card ↥L : ℝ)
      = (Nat.card ↥(V4.Wr L r) : ℝ) / (Nat.card ↥(Lexp L r) : ℝ) := by
    rw [card_L_eq, card_Lexp_eq]
    have hR0 : ((Nat.card ↥(LinearMap.range (proj2L L)) : ℕ) : ℝ) ≠ 0 := by
      have h : 0 < Nat.card ↥(LinearMap.range (proj2L L)) := Nat.card_pos
      exact_mod_cast h.ne'
    have hW0 : (Nat.card ↥(V4.Wsub L) : ℝ) ≠ 0 := by
      have h : 0 < Nat.card ↥(V4.Wsub L) := Nat.card_pos
      exact_mod_cast h.ne'
    have hWr0 : (Nat.card ↥(V4.Wr L r) : ℝ) ≠ 0 := by
      have h : 0 < Nat.card ↥(V4.Wr L r) := Nat.card_pos
      exact_mod_cast h.ne'
    push_cast
    field_simp
  by_cases hg : ∃ s : V4.F2 n, (s, y) ∈ L
  · rw [unifOn_Ysum_of_exists L y hg, unifOn_Ysum_of_exists (Lexp L r) y (hiff.mp hg),
      hWsub']
    exact hdelta
  · rw [unifOn_Ysum_of_not L y hg,
      unifOn_Ysum_of_not (Lexp L r) y (fun h => hg (hiff.mpr h))]

/-- `r = 0` 时局部可加分数与 `s` 无关（只有空窗口）。 -/
theorem isLocalScore_zero_eq_const {n : ℕ} {Y : Type*}
    (a : Y → V4.Cube n → ℝ) (ha : V4.IsLocalScore n 0 a) :
    ∃ z : Y → ℝ, ∀ y s, a y s = z y := by
  classical
  obtain ⟨b, u, hconst, hdecomp⟩ := ha
  refine ⟨fun y => b y + ∑ J ∈ V4.winFam n 0, u J y (fun _ => false), fun y s => ?_⟩
  rw [hdecomp y s]
  congr 1
  refine Finset.sum_congr rfl (fun J hJ => ?_)
  have hJ0 : J.card ≤ 0 := (V4.mem_winFam).mp hJ
  have hJempty : J = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hJ0)
  subst hJempty
  exact hconst ∅ (by simp) y s (fun _ => false) (by simp)

/-- `r = 0` 时 Softmax 的标签概率与 `s` 无关。 -/
theorem sm_const_of_zero {n : ℕ} {Y : Type*} [Fintype Y]
    (a : Y → V4.Cube n → ℝ) (ha : V4.IsLocalScore n 0 a) :
    ∃ z : Y → ℝ, ∀ y s, V4.sm a y s = z y := by
  classical
  obtain ⟨z, hz⟩ := isLocalScore_zero_eq_const a ha
  refine ⟨fun y => Real.exp (z y) / (∑ y', Real.exp (z y')), fun y s => ?_⟩
  unfold V4.sm V4.zfun
  rw [hz y s]
  congr 1
  exact Finset.sum_congr rfl (fun y' _ => by rw [hz y' s])

/-- `r = 0` 时的交叉熵只依赖 `Y` 边缘。 -/
theorem expCE_zero_eq {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k))
    (a : V4.F2 k → V4.Cube n → ℝ) (ha : V4.IsLocalScore n 0 a) :
    V4.expCE (unifOn L) a
      = -∑ y : V4.F2 k, (∑ x : V4.Cube n, unifOn L x y)
          * Real.logb 2 (V4.sm a y (fun _ => false)) := by
  classical
  obtain ⟨z, hz⟩ := sm_const_of_zero a ha
  rw [V4.expCE_eq_dualCE (P := unifOn L) (a := a) (unifOn_isJointPMF L)]
  unfold V4.dualCE
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hconst : ∀ x : V4.Cube n,
      Real.logb 2 (V4.sm a y x) = Real.logb 2 (V4.sm a y (fun _ => false)) :=
    fun x => by rw [hz y x, hz y (fun _ => false)]
  calc (∑ x : V4.Cube n, unifOn L x y * Real.logb 2 (V4.sm a y x))
      = ∑ x : V4.Cube n, unifOn L x y
          * Real.logb 2 (V4.sm a y (fun _ => false)) :=
        Finset.sum_congr rfl (fun x _ => by rw [hconst x])
    _ = (∑ x : V4.Cube n, unifOn L x y) * Real.logb 2 (V4.sm a y (fun _ => false)) := by
        rw [← Finset.sum_mul]

/-- **(a) 在 `r = 0` 时成立**（无条件）：`P` 与 `P'` 的任意零阶局部分数期望损失相同。 -/
theorem p1_loss_invariance_zero {n k : ℕ}
    (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) : P1LossInvariance L 0 := by
  intro hproj a ha
  rw [expCE_zero_eq L a ha, expCE_zero_eq (Lexp L 0) a ha]
  refine congrArg Neg.neg ?_
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [p1_Ymarginal_eq L 0 y]

/-- **`r = 0` 的无条件主等式（NEW）**：`Lstar P 0 = H_P(Y|S) + (d - d_0)`。
（`d_0 = dim span{h ∈ W^⊥ : wt h ≤ 0} = 0` 是纸面事实，见 RESULT.md。） -/
theorem p1_Lstar_gap_r0 {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k))
    (hproj : ∀ s : V4.F2 n, ∃ y : V4.F2 k, (s, y) ∈ L) :
    V4.Lstar (unifOn L) 0
      = condEntropy (unifOn L) + ((V4.dDef L : ℝ) - (V4.drDef L 0 : ℝ)) :=
  p1_Lstar_gap_of_loss_invariance L 0 hproj (p1_loss_invariance_zero L)

/-! ## 11. 一般 `r` 的损失不变性（NEW，P1 最后一块）

证明 `P1LossInvariance L r`（含 `S`-投影满假设），从而主等式无条件成立。

路线：`expCE = (1/ln2)(B − A)`（`neg_logb_sm`），其中
`B = ∑_{s,y} P(s,y)·log Z_a(s)`（只依赖行质量，投影满时两侧都是 `(1/2^n)∑_s log Z`），
`A = ∑_{s,y} P(s,y)·a_y(s)`（按 `a_y(s)=b_y+∑_J u_J` 拆；`b_y` 项用 `Y` 边缘相同，
每个 `u_J` 项用 `(S_J,Y)` 联表相同 + 按窗口模式的有限和重排）。
-/

/-- 把 `J` 外的值嵌入回 `F2 n`（`J` 内取 `0`）。 -/
def extendZero {n : ℕ} (J : Finset (Fin n)) (v : ↥(Jᶜ : Finset (Fin n)) → ZMod 2) :
    V4.F2 n :=
  fun i => if h : i ∈ J then 0 else v ⟨i, by simpa [Finset.mem_compl] using h⟩

/-- 窗口模式核的基数：`|{a | a 在 J 上与 c 一致}| = 2^(n - |J|)`。 -/
theorem card_patternKernel {n : ℕ} (J : Finset (Fin n)) (c : V4.F2 n) :
    Nat.card {a : V4.F2 n // ∀ i ∈ J, a i = c i} = 2 ^ (n - J.card) := by
  classical
  have hww : ∀ x : V4.F2 n, x + x = 0 := fun x => zmod2_add_self_eq_zero x
  -- 1. 与 `{a | a 在 J 上为 0}` 等势（平移 `c`）
  have h1 : Nat.card {a : V4.F2 n // ∀ i ∈ J, a i = c i}
      = Nat.card {a : V4.F2 n // ∀ i ∈ J, a i = 0} := by
    refine Nat.card_congr ?_
    refine Equiv.ofBijective
      (fun a : {a : V4.F2 n // ∀ i ∈ J, a i = c i} =>
        (⟨a.1 + c, ?_⟩ : {a : V4.F2 n // ∀ i ∈ J, a i = 0}))
      ⟨?_, ?_⟩
    · intro i hi
      show (a.1 + c) i = 0
      rw [Pi.add_apply, a.2 i hi]
      exact zmod2_add_self_eq_zero (c i)
    · intro a b hab
      refine Subtype.ext ?_
      have hval : a.1 + c = b.1 + c := congrArg Subtype.val hab
      have h2 := congrArg (fun z => z + c) hval
      simpa [add_assoc, hww] using h2
    · intro b
      refine ⟨⟨b.1 + c, ?_⟩, ?_⟩
      · intro i hi
        show (b.1 + c) i = c i
        rw [Pi.add_apply, b.2 i hi, zero_add]
      · refine Subtype.ext ?_
        show (b.1 + c) + c = b.1
        rw [add_assoc, hww, add_zero]
  rw [h1]
  -- 2. 与 `Jᶜ → ZMod 2` 等势（限制到补集）
  have h2 : Nat.card {a : V4.F2 n // ∀ i ∈ J, a i = 0}
      = Nat.card (↥(Jᶜ : Finset (Fin n)) → ZMod 2) := by
    refine Nat.card_congr ?_
    refine Equiv.ofBijective
      (fun a : {a : V4.F2 n // ∀ i ∈ J, a i = 0} =>
        (fun i : ↥(Jᶜ : Finset (Fin n)) => a.1 i.1))
      ⟨?_, ?_⟩
    · intro a b hab
      refine Subtype.ext ?_
      funext i
      by_cases hi : i ∈ J
      · rw [a.2 i hi, b.2 i hi]
      · have hmem : i ∈ (Jᶜ : Finset (Fin n)) := by
          simp only [Finset.mem_compl]; exact hi
        have hval := congrFun hab ⟨i, hmem⟩
        simpa using hval
    · intro v
      refine ⟨⟨extendZero J v, ?_⟩, ?_⟩
      · intro i hi
        show extendZero J v i = 0
        simp only [extendZero, dif_pos hi]
      · funext i
        show extendZero J v i.1 = v i
        have hi : ¬ (i.1 ∈ J) := by
          simpa only [Finset.mem_compl] using i.2
        simp only [extendZero, dif_neg hi]
  rw [h2, Nat.card_pi]
  simp only [V4.natCard_zmod2, Finset.prod_const, Finset.card_univ]
  rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]

/-- 按窗口模式求和：`∑_{a} [a|_J = c|_J]·g a = 2^(n-|J|)·g c`（`g` 只依赖 `J` 上的值）。 -/
theorem sum_local_pattern {n : ℕ} (J : Finset (Fin n)) (c : V4.F2 n) (g : V4.F2 n → ℝ)
    (hg : ∀ a a', (∀ i ∈ J, a i = a' i) → g a = g a') :
    (∑ a : V4.F2 n, if (∀ i ∈ J, a i = c i) then g a else 0)
      = (2 : ℝ) ^ (n - J.card) * g c := by
  classical
  rw [← Finset.sum_filter]
  have hconst : ∀ a ∈ Finset.univ.filter (fun a : V4.F2 n => ∀ i ∈ J, a i = c i), g a = g c :=
    fun a ha => hg a c (Finset.mem_filter.mp ha).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.filter
      (fun a : V4.F2 n => ∀ i ∈ J, a i = c i)).card : ℝ) = (2 : ℝ) ^ (n - J.card) := by
    have h1 : Nat.card {a : V4.F2 n // ∀ i ∈ J, a i = c i}
        = (Finset.univ.filter (fun a : V4.F2 n => ∀ i ∈ J, a i = c i)).card := by
      rw [← Nat.card_eq_finsetCard
        (s := Finset.univ.filter (fun a : V4.F2 n => ∀ i ∈ J, a i = c i))]
      exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl (V4.F2 n)) (fun a => by simp))
    rw [← h1, card_patternKernel]
    push_cast
    ring
  rw [hcard]

/-- **按窗口模式的有限和重排**：对只依赖 `J` 上值的 `f`，
`∑_{p∈L} f(p₂,p₁) = (2^(n-|J|))⁻¹ · ∑_{a,y} winCount_L(J,a,y)·f(y,a)`。 -/
theorem sum_L_eq_winCount {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k))
    (J : Finset (Fin n)) (f : V4.F2 k → V4.F2 n → ℝ)
    (hf : ∀ y a a', (∀ i ∈ J, a i = a' i) → f y a = f y a') :
    (∑ p : ↥L, f p.1.2 p.1.1)
      = ((2 : ℝ) ^ (n - J.card))⁻¹
        * (∑ a : V4.F2 n, ∑ y : V4.F2 k, (winCount L J a y : ℝ) * f y a) := by
  classical
  have hwin : ∀ (a : V4.F2 n) (y : V4.F2 k), (winCount L J a y : ℝ)
      = ∑ s : V4.F2 n, if ((s, y) ∈ L ∧ ∀ i ∈ J, s i = a i) then 1 else 0 := by
    intro a y
    unfold winCount
    have h1 : Nat.card {s : V4.F2 n // (s, y) ∈ L ∧ ∀ i ∈ J, s i = a i}
        = (Finset.univ.filter
            (fun s : V4.F2 n => (s, y) ∈ L ∧ ∀ i ∈ J, s i = a i)).card := by
      rw [← Nat.card_eq_finsetCard
        (s := Finset.univ.filter
          (fun s : V4.F2 n => (s, y) ∈ L ∧ ∀ i ∈ J, s i = a i))]
      exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl (V4.F2 n)) (fun s => by simp))
    rw [h1, Finset.card_filter]
    push_cast
    ring
  have hinner : ∀ (s : V4.F2 n) (y : V4.F2 k),
      (∑ a : V4.F2 n, if ((s, y) ∈ L ∧ ∀ i ∈ J, s i = a i) then f y a else 0)
        = if (s, y) ∈ L then (2 : ℝ) ^ (n - J.card) * f y s else 0 := by
    intro s y
    by_cases hc : (s, y) ∈ L
    · rw [if_pos hc]
      have hstep : ∀ a : V4.F2 n,
          (if ((s, y) ∈ L ∧ ∀ i ∈ J, s i = a i) then f y a else 0)
            = if (∀ i ∈ J, s i = a i) then f y a else 0 := by
        intro a
        by_cases hp : (∀ i ∈ J, s i = a i)
        · rw [if_pos ⟨hc, hp⟩, if_pos hp]
        · rw [if_neg (fun h => hp h.2), if_neg hp]
      rw [Finset.sum_congr rfl (fun a _ => hstep a)]
      have hcongr : (∑ a : V4.F2 n, if (∀ i ∈ J, s i = a i) then f y a else 0)
          = ∑ a : V4.F2 n, if (∀ i ∈ J, a i = s i) then f y a else 0 := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        by_cases hp : (∀ i ∈ J, s i = a i)
        · rw [if_pos hp, if_pos (fun i hi => (hp i hi).symm)]
        · rw [if_neg hp, if_neg (fun h => hp (fun i hi => (h i hi).symm))]
      rw [hcongr]
      exact sum_local_pattern J s (fun a => f y a) (fun a a' haa => hf y a a' haa)
    · rw [if_neg hc]
      refine Finset.sum_eq_zero (fun a _ => ?_)
      by_cases hp : (∀ i ∈ J, s i = a i)
      · rw [if_neg (fun h => hc h.1)]
      · rw [if_neg (fun h => hp h.2)]
  have hmain : (∑ a : V4.F2 n, ∑ y : V4.F2 k, (winCount L J a y : ℝ) * f y a)
      = ∑ s : V4.F2 n, ∑ y : V4.F2 k,
          if (s, y) ∈ L then (2 : ℝ) ^ (n - J.card) * f y s else 0 := by
    calc (∑ a : V4.F2 n, ∑ y : V4.F2 k, (winCount L J a y : ℝ) * f y a)
        = ∑ a : V4.F2 n, ∑ y : V4.F2 k, (∑ s : V4.F2 n,
              if ((s, y) ∈ L ∧ ∀ i ∈ J, s i = a i) then (1 : ℝ) else 0) * f y a := by
            simp only [hwin]
      _ = ∑ a : V4.F2 n, ∑ y : V4.F2 k, ∑ s : V4.F2 n,
              (if ((s, y) ∈ L ∧ ∀ i ∈ J, s i = a i) then (1 : ℝ) else 0) * f y a := by
            simp only [Finset.sum_mul]
      _ = ∑ a : V4.F2 n, ∑ y : V4.F2 k, ∑ s : V4.F2 n,
              if ((s, y) ∈ L ∧ ∀ i ∈ J, s i = a i) then f y a else 0 := by
            refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun y _ =>
              Finset.sum_congr rfl (fun s _ => ?_)))
            by_cases hC : ((s, y) ∈ L ∧ ∀ i ∈ J, s i = a i)
            · rw [if_pos hC, if_pos hC, one_mul]
            · rw [if_neg hC, if_neg hC, zero_mul]
      _ = ∑ a : V4.F2 n, ∑ s : V4.F2 n, ∑ y : V4.F2 k,
              if ((s, y) ∈ L ∧ ∀ i ∈ J, s i = a i) then f y a else 0 := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.sum_comm]
      _ = ∑ s : V4.F2 n, ∑ a : V4.F2 n, ∑ y : V4.F2 k,
              if ((s, y) ∈ L ∧ ∀ i ∈ J, s i = a i) then f y a else 0 := by
            rw [Finset.sum_comm]
      _ = ∑ s : V4.F2 n, ∑ y : V4.F2 k,
              if (s, y) ∈ L then (2 : ℝ) ^ (n - J.card) * f y s else 0 := by
            refine Finset.sum_congr rfl (fun s _ => ?_)
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun y _ => hinner s y)
  have hlast : (∑ s : V4.F2 n, ∑ y : V4.F2 k,
        if (s, y) ∈ L then (2 : ℝ) ^ (n - J.card) * f y s else 0)
      = (2 : ℝ) ^ (n - J.card) * (∑ p : ↥L, f p.1.2 p.1.1) := by
    have hstep : ∀ (s : V4.F2 n) (y : V4.F2 k),
        (if (s, y) ∈ L then (2 : ℝ) ^ (n - J.card) * f y s else 0)
          = (2 : ℝ) ^ (n - J.card) * (if (s, y) ∈ L then f y s else 0) := by
      intro s y
      by_cases hc : (s, y) ∈ L
      · rw [if_pos hc, if_pos hc]
      · rw [if_neg hc, if_neg hc, mul_zero]
    calc (∑ s : V4.F2 n, ∑ y : V4.F2 k,
          if (s, y) ∈ L then (2 : ℝ) ^ (n - J.card) * f y s else 0)
        = ∑ s : V4.F2 n, ∑ y : V4.F2 k,
            (2 : ℝ) ^ (n - J.card) * (if (s, y) ∈ L then f y s else 0) := by
            exact Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun y _ => hstep s y))
      _ = (2 : ℝ) ^ (n - J.card) * ∑ s : V4.F2 n, ∑ y : V4.F2 k,
            (if (s, y) ∈ L then f y s else 0) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun s _ => by rw [Finset.mul_sum])
      _ = (2 : ℝ) ^ (n - J.card) * (∑ p : ↥L, f p.1.2 p.1.1) := by
            congr 1
            rw [← Fintype.sum_prod_type (f := fun p : V4.F2 n × V4.F2 k =>
              if p ∈ L then f p.2 p.1 else 0)]
            rw [← Finset.sum_filter]
            rw [Finset.sum_subtype
              (p := fun x : V4.F2 n × V4.F2 k => x ∈ L)
              (Finset.univ.filter (fun p : V4.F2 n × V4.F2 k => p ∈ L))
              (fun x => by simp) (fun p => f p.2 p.1)]
  rw [hmain, hlast, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact pow_ne_zero _ (by norm_num)

/-- **交叉熵的对偶分解**：`expCE P a = (ln2)⁻¹·(B − A)`，
`B = ∑_{x,y} P·log Z_a(x)`（只依赖行质量），`A = ∑_{x,y} P·a_y(x)`。 -/
theorem expCE_split {n k : ℕ}
    {P : V4.Cube n → V4.F2 k → ℝ} (hp : IsJointPMF P)
    (a : V4.F2 k → V4.Cube n → ℝ) :
    V4.expCE P a = (Real.log 2)⁻¹ *
      ((∑ x : V4.Cube n, ∑ y : V4.F2 k, P x y * Real.log (V4.zfun a x))
        - (∑ x : V4.Cube n, ∑ y : V4.F2 k, P x y * a y x)) := by
  classical
  rw [V4.expCE_eq_dualCE hp]
  unfold V4.dualCE
  have hterm : ∀ (x : V4.Cube n) (y : V4.F2 k),
      -(P x y * Real.logb 2 (V4.sm a y x))
        = (Real.log 2)⁻¹ * (P x y * Real.log (V4.zfun a x) - P x y * a y x) := by
    intro x y
    rw [show -(P x y * Real.logb 2 (V4.sm a y x))
        = P x y * (-Real.logb 2 (V4.sm a y x)) from by ring,
      V4.neg_logb_sm (a := a) y x]
    field_simp
  have hneg : -(∑ x : V4.Cube n, ∑ y : V4.F2 k, P x y * Real.logb 2 (V4.sm a y x))
      = ∑ x : V4.Cube n, ∑ y : V4.F2 k, -(P x y * Real.logb 2 (V4.sm a y x)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun x _ => by rw [← Finset.sum_neg_distrib])
  have h3 : (Real.log 2)⁻¹
        * ((∑ x : V4.Cube n, ∑ y : V4.F2 k, P x y * Real.log (V4.zfun a x))
          - (∑ x : V4.Cube n, ∑ y : V4.F2 k, P x y * a y x))
      = ∑ x : V4.Cube n, ∑ y : V4.F2 k,
          (Real.log 2)⁻¹ * (P x y * Real.log (V4.zfun a x) - P x y * a y x) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hneg]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hterm x y))]
  exact h3.symm

/-- 立方体加权和 ↔ `L` 上子类型和的桥：
`∑_{x,y} P(x,y)·g(y, cubeEquiv x) = |L|⁻¹·∑_{p∈L} g(p₂,p₁)`。 -/
theorem weighted_sum_unifOn {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k))
    (g : V4.F2 k → V4.F2 n → ℝ) :
    (∑ x : V4.Cube n, ∑ y : V4.F2 k, unifOn L x y * g y (V4.cubeEquiv n x))
      = ((Nat.card ↥L : ℕ) : ℝ)⁻¹ * (∑ p : ↥L, g p.1.2 p.1.1) := by
  classical
  have hstep : ∀ (x : V4.Cube n) (y : V4.F2 k),
      unifOn L x y * g y (V4.cubeEquiv n x)
        = if (V4.cubeEquiv n x, y) ∈ L
            then (((Nat.card ↥L : ℕ) : ℝ)⁻¹ * g y (V4.cubeEquiv n x)) else 0 := by
    intro x y
    by_cases h : (V4.cubeEquiv n x, y) ∈ L
    · rw [unifOn_apply_mem L x y h, if_pos h]
    · rw [unifOn_apply_notMem L x y h, if_neg h, zero_mul]
  have h1 : (∑ x : V4.Cube n, ∑ y : V4.F2 k, unifOn L x y * g y (V4.cubeEquiv n x))
      = ((Nat.card ↥L : ℕ) : ℝ)⁻¹ * ∑ x : V4.Cube n, ∑ y : V4.F2 k,
          (if (V4.cubeEquiv n x, y) ∈ L then g y (V4.cubeEquiv n x) else 0) := by
    simp only [hstep]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases h : (V4.cubeEquiv n x, y) ∈ L
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, mul_zero]
  rw [h1]
  congr 1
  have h2 : (∑ x : V4.Cube n, ∑ y : V4.F2 k,
        if (V4.cubeEquiv n x, y) ∈ L then g y (V4.cubeEquiv n x) else 0)
      = ∑ s : V4.F2 n, ∑ y : V4.F2 k, if (s, y) ∈ L then g y s else 0 := by
    rw [Fintype.sum_equiv (V4.cubeEquiv n)
      (fun x : V4.Cube n => ∑ y : V4.F2 k,
        if (V4.cubeEquiv n x, y) ∈ L then g y (V4.cubeEquiv n x) else 0)
      (fun s : V4.F2 n => ∑ y : V4.F2 k, if (s, y) ∈ L then g y s else 0)
      (fun x => rfl)]
  rw [h2]
  rw [← Fintype.sum_prod_type (f := fun p : V4.F2 n × V4.F2 k =>
    if p ∈ L then g p.2 p.1 else 0)]
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p := fun x : V4.F2 n × V4.F2 k => x ∈ L)
    (Finset.univ.filter (fun p : V4.F2 n × V4.F2 k => p ∈ L))
    (fun x => by simp) (fun p => g p.2 p.1)]

/-- **一般 `r` 的损失不变性（NEW，已证）**：`S`-投影满时，任意允许分数的期望损失在
`P`（`L` 上均匀）与 `P'`（`L'` 上均匀）下相同。

证明：`expCE = (ln2)⁻¹(B − A)`；`B` 只依赖行质量（两侧都是 `(1/2^n)∑log Z`），
`A` 按 `a_y(s)=b_y+∑_J u_J` 拆：`b_y` 项用 `Y` 边缘相同，`u_J` 项经
`weighted_sum_unifOn`（立方体 ↔ 子类型和）+ `sum_L_eq_winCount`（按窗口模式重排，
因子 `2^{n-|J|}` 两侧相同）+ `p1_local_tables_agree`（窗口联表相同）得相等。 -/
theorem p1_loss_invariance {n k : ℕ}
    (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ) : P1LossInvariance L r := by
  classical
  intro hproj a ha
  obtain ⟨b, u, hconst, hdecomp⟩ := ha
  have hsplit : ∀ (M : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)),
      V4.expCE (unifOn M) a = (Real.log 2)⁻¹ *
        ((∑ x : V4.Cube n, ∑ y : V4.F2 k, unifOn M x y * Real.log (V4.zfun a x))
          - (∑ x : V4.Cube n, ∑ y : V4.F2 k, unifOn M x y * a y x)) :=
    fun M => expCE_split (unifOn_isJointPMF M) a
  -- ## B：行质量相同 ⇒ `B` 相等
  have hproj' : ∀ s : V4.F2 n, ∃ y : V4.F2 k, (s, y) ∈ Lexp L r :=
    fun s => let ⟨y, hy⟩ := hproj s; ⟨y, Submodule.mem_sup_left hy⟩
  have hrow : ∀ (M : Submodule (ZMod 2) (V4.F2 n × V4.F2 k))
      (_ : ∀ s : V4.F2 n, ∃ y : V4.F2 k, (s, y) ∈ M) (x : V4.Cube n),
      V4.rowMass (unifOn M) x = ((2 : ℝ) ^ n)⁻¹ := by
    intro M hM x
    rw [rowMass_unifOn M hM x]
    have hMc : ((Nat.card ↥M : ℕ) : ℝ)
        = (2 : ℝ) ^ n * (Nat.card ↥(V4.Vsub M) : ℝ) := by
      rw [card_L_eq_pow_mul_card_Vsub M hM]; push_cast; ring
    rw [hMc]
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hV : (0 : ℝ) < (Nat.card ↥(V4.Vsub M) : ℝ) := by exact_mod_cast Nat.card_pos
    field_simp
  have hB_eq : (∑ x : V4.Cube n, ∑ y : V4.F2 k, unifOn L x y * Real.log (V4.zfun a x))
      = ∑ x : V4.Cube n, ∑ y : V4.F2 k,
          unifOn (Lexp L r) x y * Real.log (V4.zfun a x) := by
    have hM : ∀ (M : Submodule (ZMod 2) (V4.F2 n × V4.F2 k))
        (_ : ∀ s : V4.F2 n, ∃ y : V4.F2 k, (s, y) ∈ M),
        (∑ x : V4.Cube n, ∑ y : V4.F2 k, unifOn M x y * Real.log (V4.zfun a x))
          = ((2 : ℝ) ^ n)⁻¹ * ∑ x : V4.Cube n, Real.log (V4.zfun a x) := by
      intro M hM
      calc (∑ x : V4.Cube n, ∑ y : V4.F2 k, unifOn M x y * Real.log (V4.zfun a x))
          = ∑ x : V4.Cube n,
              (∑ y : V4.F2 k, unifOn M x y) * Real.log (V4.zfun a x) := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              rw [Finset.sum_mul]
        _ = ∑ x : V4.Cube n, ((2 : ℝ) ^ n)⁻¹ * Real.log (V4.zfun a x) := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              change V4.rowMass (unifOn M) x * Real.log (V4.zfun a x)
                = ((2 : ℝ) ^ n)⁻¹ * Real.log (V4.zfun a x)
              rw [hrow M hM x]
        _ = ((2 : ℝ) ^ n)⁻¹ * ∑ x : V4.Cube n, Real.log (V4.zfun a x) := by
              rw [Finset.mul_sum]
    rw [hM L hproj, hM (Lexp L r) hproj']
  -- ## A：分解后逐项相同
  have hA_form : ∀ (M : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)),
      (∑ x : V4.Cube n, ∑ y : V4.F2 k, unifOn M x y * a y x)
        = (∑ y : V4.F2 k, b y * (∑ x : V4.Cube n, unifOn M x y))
          + ∑ J ∈ V4.winFam n r,
              (∑ x : V4.Cube n, ∑ y : V4.F2 k, unifOn M x y * u J y x) := by
    intro M
    have hpt : ∀ (x : V4.Cube n) (y : V4.F2 k),
        unifOn M x y * a y x
          = unifOn M x y * b y + unifOn M x y * (∑ J ∈ V4.winFam n r, u J y x) := by
      intro x y
      rw [hdecomp y x, mul_add]
    calc (∑ x : V4.Cube n, ∑ y : V4.F2 k, unifOn M x y * a y x)
        = ∑ x : V4.Cube n, ∑ y : V4.F2 k,
            (unifOn M x y * b y + unifOn M x y * (∑ J ∈ V4.winFam n r, u J y x)) := by
            refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hpt x y))
      _ = (∑ x : V4.Cube n, ∑ y : V4.F2 k, unifOn M x y * b y)
            + (∑ x : V4.Cube n, ∑ y : V4.F2 k,
                unifOn M x y * (∑ J ∈ V4.winFam n r, u J y x)) := by
            rw [show (∑ x : V4.Cube n, ∑ y : V4.F2 k,
                (unifOn M x y * b y
                  + unifOn M x y * (∑ J ∈ V4.winFam n r, u J y x)))
              = ∑ x : V4.Cube n,
                ((∑ y : V4.F2 k, unifOn M x y * b y)
                  + ∑ y : V4.F2 k,
                      unifOn M x y * (∑ J ∈ V4.winFam n r, u J y x)) from
                Finset.sum_congr rfl (fun x _ => Finset.sum_add_distrib)]
            rw [Finset.sum_add_distrib]
      _ = (∑ y : V4.F2 k, b y * (∑ x : V4.Cube n, unifOn M x y))
            + ∑ J ∈ V4.winFam n r,
                (∑ x : V4.Cube n, ∑ y : V4.F2 k, unifOn M x y * u J y x) := by
            congr 1
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun y _ => ?_)
              rw [← Finset.sum_mul, mul_comm]
            · calc (∑ x : V4.Cube n, ∑ y : V4.F2 k,
                    unifOn M x y * (∑ J ∈ V4.winFam n r, u J y x))
                  = ∑ x : V4.Cube n, ∑ y : V4.F2 k, ∑ J ∈ V4.winFam n r,
                      unifOn M x y * u J y x := by
                    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
                    rw [Finset.mul_sum]
                _ = ∑ x : V4.Cube n, ∑ J ∈ V4.winFam n r, ∑ y : V4.F2 k,
                      unifOn M x y * u J y x := by
                    refine Finset.sum_congr rfl (fun x _ => ?_)
                    rw [Finset.sum_comm]
                _ = ∑ J ∈ V4.winFam n r, ∑ x : V4.Cube n, ∑ y : V4.F2 k,
                      unifOn M x y * u J y x := by
                    rw [Finset.sum_comm]
  have hA_eq : (∑ x : V4.Cube n, ∑ y : V4.F2 k, unifOn L x y * a y x)
      = ∑ x : V4.Cube n, ∑ y : V4.F2 k, unifOn (Lexp L r) x y * a y x := by
    rw [hA_form L, hA_form (Lexp L r)]
    congr 1
    · refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [p1_Ymarginal_eq L r y]
    · refine Finset.sum_congr rfl (fun J hJ => ?_)
      have hJc : J.card ≤ r := (V4.mem_winFam).mp hJ
      set uF : V4.F2 k → V4.F2 n → ℝ := fun y s => u J y ((V4.cubeEquiv n).symm s) with huF
      have hloc : ∀ (y : V4.F2 k) (s s' : V4.F2 n),
          (∀ i ∈ J, s i = s' i) → uF y s = uF y s' := by
        intro y s s' hss
        have hcube : ∀ i ∈ J, (V4.cubeEquiv n).symm s i = (V4.cubeEquiv n).symm s' i := by
          intro i hi
          apply V4.toZMod_injective
          have e1 : V4.toZMod ((V4.cubeEquiv n).symm s i) = s i := by
            have h := congrFun (Equiv.apply_symm_apply (V4.cubeEquiv n) s) i
            rwa [V4.cubeEquiv_apply] at h
          have e2 : V4.toZMod ((V4.cubeEquiv n).symm s' i) = s' i := by
            have h := congrFun (Equiv.apply_symm_apply (V4.cubeEquiv n) s') i
            rwa [V4.cubeEquiv_apply] at h
          rw [e1, e2, hss i hi]
        show u J y ((V4.cubeEquiv n).symm s) = u J y ((V4.cubeEquiv n).symm s')
        exact hconst J hJc y _ _ hcube
      have hL1 : (∑ x : V4.Cube n, ∑ y : V4.F2 k, unifOn L x y * u J y x)
          = ((Nat.card ↥L : ℕ) : ℝ)⁻¹ * (∑ p : ↥L, uF p.1.2 p.1.1) := by
        rw [show (∑ x : V4.Cube n, ∑ y : V4.F2 k, unifOn L x y * u J y x)
            = ∑ x : V4.Cube n, ∑ y : V4.F2 k,
                unifOn L x y * uF y (V4.cubeEquiv n x) from ?_]
        · exact weighted_sum_unifOn L uF
        · refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
          show unifOn L x y * u J y x
            = unifOn L x y * uF y (V4.cubeEquiv n x)
          rw [show uF y (V4.cubeEquiv n x) = u J y x from by
            show u J y ((V4.cubeEquiv n).symm (V4.cubeEquiv n x)) = u J y x
            rw [Equiv.symm_apply_apply]]
      have hL2 : (∑ x : V4.Cube n, ∑ y : V4.F2 k, unifOn (Lexp L r) x y * u J y x)
          = ((Nat.card ↥(Lexp L r) : ℕ) : ℝ)⁻¹
              * (∑ p : ↥(Lexp L r), uF p.1.2 p.1.1) := by
        rw [show (∑ x : V4.Cube n, ∑ y : V4.F2 k, unifOn (Lexp L r) x y * u J y x)
            = ∑ x : V4.Cube n, ∑ y : V4.F2 k,
                unifOn (Lexp L r) x y * uF y (V4.cubeEquiv n x) from ?_]
        · exact weighted_sum_unifOn (Lexp L r) uF
        · refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
          show unifOn (Lexp L r) x y * u J y x
            = unifOn (Lexp L r) x y * uF y (V4.cubeEquiv n x)
          rw [show uF y (V4.cubeEquiv n x) = u J y x from by
            show u J y ((V4.cubeEquiv n).symm (V4.cubeEquiv n x)) = u J y x
            rw [Equiv.symm_apply_apply]]
      -- 交叉相乘形式的联表相等
      have hcross : (Nat.card ↥(Lexp L r) : ℝ)
            * (∑ a' : V4.F2 n, ∑ y' : V4.F2 k, (winCount L J a' y' : ℝ) * uF y' a')
          = (Nat.card ↥L : ℝ)
            * (∑ a' : V4.F2 n, ∑ y' : V4.F2 k,
                (winCount (Lexp L r) J a' y' : ℝ) * uF y' a') := by
        calc (Nat.card ↥(Lexp L r) : ℝ)
              * (∑ a' : V4.F2 n, ∑ y' : V4.F2 k, (winCount L J a' y' : ℝ) * uF y' a')
            = ∑ a' : V4.F2 n, ∑ y' : V4.F2 k,
                (Nat.card ↥(Lexp L r) : ℝ) * ((winCount L J a' y' : ℝ) * uF y' a') := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun a' _ => ?_)
                rw [Finset.mul_sum]
          _ = ∑ a' : V4.F2 n, ∑ y' : V4.F2 k,
                (Nat.card ↥L : ℝ)
                  * ((winCount (Lexp L r) J a' y' : ℝ) * uF y' a') := by
                refine Finset.sum_congr rfl (fun a' _ => Finset.sum_congr rfl (fun y' _ => ?_))
                have h := p1_local_tables_agree L r J hJc a' y'
                have h' : (winCount L J a' y' : ℝ) * (Nat.card ↥(Lexp L r) : ℝ)
                    = (winCount (Lexp L r) J a' y' : ℝ) * (Nat.card ↥L : ℝ) := by
                  exact_mod_cast h
                calc (Nat.card ↥(Lexp L r) : ℝ) * ((winCount L J a' y' : ℝ) * uF y' a')
                    = ((winCount L J a' y' : ℝ) * (Nat.card ↥(Lexp L r) : ℝ)) * uF y' a' := by
                        ring
                  _ = ((winCount (Lexp L r) J a' y' : ℝ) * (Nat.card ↥L : ℝ)) * uF y' a' := by
                        rw [h']
                  _ = (Nat.card ↥L : ℝ)
                        * ((winCount (Lexp L r) J a' y' : ℝ) * uF y' a') := by ring
          _ = (Nat.card ↥L : ℝ)
              * (∑ a' : V4.F2 n, ∑ y' : V4.F2 k,
                  (winCount (Lexp L r) J a' y' : ℝ) * uF y' a') := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun a' _ => ?_)
                rw [Finset.mul_sum]
      -- 归一化后两边相等
      have hT1 := sum_L_eq_winCount L J uF hloc
      have hT2 := sum_L_eq_winCount (Lexp L r) J uF hloc
      have hNL0 : ((Nat.card ↥L : ℕ) : ℝ) ≠ 0 := by
        have h : 0 < Nat.card ↥L := Nat.card_pos
        exact_mod_cast h.ne'
      have hNR0 : ((Nat.card ↥(Lexp L r) : ℕ) : ℝ) ≠ 0 := by
        have h : 0 < Nat.card ↥(Lexp L r) := Nat.card_pos
        exact_mod_cast h.ne'
      have hK0 : ((2 : ℝ) ^ (n - J.card)) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [hL1, hL2, hT1, hT2]
      field_simp
      nlinarith [hcross]
  rw [hsplit L, hsplit (Lexp L r), hB_eq, hA_eq]

/-- **P1 主等式（无条件，NEW）**：`L` 上均匀、`S`-投影满时
`Lstar P r = H_P(Y|S) + (d − d_r)`。 -/
theorem p1_Lstar_gap {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ)
    (hproj : ∀ s : V4.F2 n, ∃ y : V4.F2 k, (s, y) ∈ L) :
    V4.Lstar (unifOn L) r
      = condEntropy (unifOn L) + ((V4.dDef L : ℝ) - (V4.drDef L r : ℝ)) :=
  p1_Lstar_gap_of_loss_invariance L r hproj (p1_loss_invariance L r)

/-- `P1GapClaim` 现在**成立**（第二轮曾是 PARTIAL；第三轮由 `p1_Lstar_gap` 证掉）。 -/
theorem p1_GapClaim_holds {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ) :
    P1GapClaim L r := by
  intro hproj1 _hproj2
  have h := p1_Lstar_gap L r hproj1
  linarith

end

end MathlibEnv.V6
