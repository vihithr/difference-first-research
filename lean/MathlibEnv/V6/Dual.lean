import MathlibEnv.V6.Core

/-!
# P2：保秩 / 基扩张单射 / 泛函分解（一般线性代数 + P1 有限空间实例）

## 1. 一般三命题等价

`K ⊆ F` 是域扩张，`V` 是 `K` 空间，`E` 是 `F` 空间，`Δ : V →ₗ[K] E`。三条件：

(a) `RankPreserving`：每个有限 `K` 线性无关组 `v` 经 `Δ` 后 `F` 线性无关
    （即有限秩不降：`K` 秩 = `F` 秩）；
(b) `BaseChangeInjective`：基扩张映射 `baseChangeMap Δ : F ⊗[K] V →ₗ[F] E` 单射；
(c) `FunctionalFactorization`：每个 `K` 线性 `f : V → F` 都能写成 `F` 线性泛函与 `Δ` 的复合。

主定理 `p2_three_way`：(a) ⇔ (b) ∧ (c)。证明路线：(a) ⇒ (b) 用有限子模约化
（`TensorProduct.exists_finite_submodule_right_of_setFinite`）+ 基扩张
（`Module.Basis.baseChange`）；(b) ⇒ (c) 用 `F` 线性泛函 `L_f` 在像上定义再延拓
（`LinearMap.exists_extend`）；(c) ⇒ (a) 用分离泛函 `f_j(v_i) = δ_{ij}`
（把 `v` 延拓为 `V` 的基）。

**反例**（`Counterexample`）：`V = ℂ` 视为 `ℚ` 空间、`E` 是一维复空间、`Δ` 是恒等射。
`Δ` 是 `ℚ` 线性单射，但 (a)(b)(c) 全不成立；并给出具体核向量
`I ⊗ 1 - 1 ⊗ I ≠ 0` 但被 `ℂ ⊗[ℚ] ℂ → ℂ` 送到 `0`。
这说明**单纯的 `K` 单射不够**：条件 (a) 必须按"像的 `F` 秩"读。

## 2. P1 有限空间上的自然配对

`p2_natural_pairing`：在 `L ⊆ 𝔽₂ⁿ × 𝔽₂ᵏ` 的 `Wsub/Wdual/Wlow/Wr`（`V4` 冻结接口）上，
配对 `([x],[h]) ↦ ⟨h,x⟩` 显式给出线性同构
`Ŵ_r/W ≃ (W^⊥/H_r)^*`（两侧非退化；不是"等维任选"的同构）。

`Kähler` 微分与神经网络自动微分无关；指数图微分独立性只是外部实例，不是本文件的依赖。
-/

open scoped TensorProduct BigOperators
open Finset

namespace MathlibEnv.V6.P2

/-- 双线性核：`b ↦ (v ↦ b • Δ v)`，对 `b` 是 `F` 线性、对 `v` 是 `K` 线性。 -/
noncomputable def bilin {K F V E : Type*}
    [Field K] [Field F] [Algebra K F]
    [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module F E] [Module K E] [IsScalarTower K F E] [SMulCommClass K F E]
    (Δ : V →ₗ[K] E) : F →ₗ[F] (V →ₗ[K] E) where
  toFun b := (LinearMap.lsmul F E b).restrictScalars K ∘ₗ Δ
  map_add' b₁ b₂ := by
    ext v
    simp
  map_smul' c b := by
    ext v
    simp [mul_smul]

/-- 由 `Δ` 诱导的 `F` 线性映射 `F ⊗[K] V →ₗ[F] E`，`b ⊗ v ↦ b • Δ v`。 -/
noncomputable def baseChangeMap {K F V E : Type*}
    [Field K] [Field F] [Algebra K F]
    [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module F E] [Module K E] [IsScalarTower K F E] [SMulCommClass K F E]
    (Δ : V →ₗ[K] E) : F ⊗[K] V →ₗ[F] E :=
  TensorProduct.AlgebraTensorModule.lift (bilin Δ)

@[simp]
theorem bilin_apply {K F V E : Type*}
    [Field K] [Field F] [Algebra K F]
    [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module F E] [Module K E] [IsScalarTower K F E] [SMulCommClass K F E]
    (Δ : V →ₗ[K] E) (b : F) (v : V) : bilin Δ b v = b • Δ v := rfl

@[simp]
theorem baseChangeMap_tmul {K F V E : Type*}
    [Field K] [Field F] [Algebra K F]
    [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module F E] [Module K E] [IsScalarTower K F E] [SMulCommClass K F E]
    (Δ : V →ₗ[K] E) (b : F) (v : V) :
    baseChangeMap Δ (b ⊗ₜ[K] v) = b • Δ v := by
  simp [baseChangeMap]

/-- (a) 保秩（混合秩形式）：每个有限 K 线性无关组经 Δ 后 F 线性无关。 -/
def RankPreserving (K F V E : Type*) [Field K] [Field F] [Algebra K F]
    [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module F E] [Module K E] [IsScalarTower K F E] [SMulCommClass K F E]
    (Δ : V →ₗ[K] E) : Prop :=
  ∀ (ι : Type) [Fintype ι] (v : ι → V), LinearIndependent K v →
    LinearIndependent F fun i => Δ (v i)

/-- (b) 基扩张单射。 -/
def BaseChangeInjective (K F V E : Type*) [Field K] [Field F] [Algebra K F]
    [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module F E] [Module K E] [IsScalarTower K F E] [SMulCommClass K F E]
    (Δ : V →ₗ[K] E) : Prop :=
  ∀ x y : F ⊗[K] V, baseChangeMap Δ x = baseChangeMap Δ y → x = y

/-- (c) 泛函分解：每个 K 线性 `f : V → F` 都是 F 线性泛函与 Δ 的复合。 -/
def FunctionalFactorization (K F V E : Type*) [Field K] [Field F] [Algebra K F]
    [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module F E] [Module K E] [IsScalarTower K F E] [SMulCommClass K F E]
    (Δ : V →ₗ[K] E) : Prop :=
  ∀ f : V →ₗ[K] F, ∃ φ : E →ₗ[F] F, (φ.restrictScalars K).comp Δ = f

section Main

variable {K F V E : Type*}
  [Field K] [Field F] [Algebra K F]
  [AddCommGroup V] [Module K V]
  [AddCommGroup E] [Module F E] [Module K E] [IsScalarTower K F E] [SMulCommClass K F E]

/-- 基扩张映射与「沿子空间限制」相容。 -/
theorem baseChangeMap_comp_subtype (Δ : V →ₗ[K] E) (W : Submodule K V) (z : F ⊗[K] W) :
    baseChangeMap Δ ((LinearMap.lTensor F W.subtype) z)
      = baseChangeMap (Δ.comp W.subtype) z := by
  induction z using TensorProduct.inductionOn with
  | tmul a w => simp
  | add x y hx hy => simp [map_add, hx, hy]

/-- (a) ⇒ (b)：先用有限子模把任意张量元素拉到 `F ⊗ W`（`W` 有限维），再基扩张。 -/
theorem rankPreserving_imp_baseChangeInjective (Δ : V →ₗ[K] E)
    (h : RankPreserving K F V E Δ) : BaseChangeInjective K F V E Δ := by
  classical
  intro x y hxy
  have hker : ∀ z : F ⊗[K] V, baseChangeMap Δ z = 0 → z = 0 := by
    intro z hz
    obtain ⟨W, hWfin, hWmem⟩ :=
      TensorProduct.exists_finite_submodule_right_of_setFinite ({z} : Set (F ⊗[K] V))
        (Set.finite_singleton z)
    obtain ⟨z', hz'⟩ := hWmem (Set.mem_singleton z)
    have hz'0 : baseChangeMap (Δ.comp W.subtype) z' = 0 := by
      rw [← baseChangeMap_comp_subtype, hz', hz]
    have : Module.Free K W := Module.Free.of_divisionRing K W
    have hKW : LinearIndependent K (fun i => (((Module.finBasis K W) i : W) : V)) :=
      (Module.finBasis K W).linearIndependent.map' W.subtype (Submodule.ker_subtype W)
    have hli : LinearIndependent F (fun i => Δ (((Module.finBasis K W) i : W) : V)) :=
      h (Fin (Module.finrank K W)) (fun i => (((Module.finBasis K W) i : W) : V)) hKW
    have hsum : ∑ i, ((Module.finBasis K W).baseChange F).repr z' i •
        Δ (((Module.finBasis K W) i : W) : V) = 0 := by
      have h1 : ∑ i, ((Module.finBasis K W).baseChange F).repr z' i •
          Δ (((Module.finBasis K W) i : W) : V)
          = ∑ i, baseChangeMap (Δ.comp W.subtype)
              (((Module.finBasis K W).baseChange F).repr z' i •
                ((Module.finBasis K W).baseChange F) i) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        simp
      rw [h1, ← map_sum]
      have h2 : ∑ i, ((Module.finBasis K W).baseChange F).repr z' i •
          ((Module.finBasis K W).baseChange F) i = z' :=
        ((Module.finBasis K W).baseChange F).sum_repr z'
      rw [h2, hz'0]
    have hcoef : ∀ i, ((Module.finBasis K W).baseChange F).repr z' i = 0 :=
      (Fintype.linearIndependent_iff.mp hli) _ hsum
    have hz'0' : z' = 0 := by
      conv_lhs => rw [← ((Module.finBasis K W).baseChange F).sum_repr z']
      simp [hcoef]
    rw [← hz', hz'0', map_zero]
  have : x - y = 0 := hker (x - y) (by rw [map_sub, hxy, sub_self])
  exact sub_eq_zero.mp this

/-- (b) ⇒ (c)：用 `L_f` 在 `Φ` 的像上定义泛函再沿 `Submodule` 延拓。 -/
theorem baseChangeInjective_imp_factorization (Δ : V →ₗ[K] E)
    (h : BaseChangeInjective K F V E Δ) : FunctionalFactorization K F V E Δ := by
  classical
  intro f
  let Φ : F ⊗[K] V →ₗ[F] E := baseChangeMap Δ
  have hΦ : Function.Injective Φ := fun x y hxy => h x y hxy
  let L : F ⊗[K] V →ₗ[F] F := baseChangeMap (E := F) f
  let e : F ⊗[K] V ≃ₗ[F] LinearMap.range Φ := LinearEquiv.ofInjective Φ hΦ
  let φ₀ : LinearMap.range Φ →ₗ[F] F := L.comp e.symm.toLinearMap
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend φ₀
  refine ⟨φ, ?_⟩
  ext v
  have h1 : Φ (1 ⊗ₜ[K] v) = Δ v := by
    simp [Φ]
  have h2 : φ (Δ v) = φ₀ ⟨Φ (1 ⊗ₜ[K] v), LinearMap.mem_range_self Φ _⟩ := by
    have h' := LinearMap.congr_fun hφ
      (⟨Φ (1 ⊗ₜ[K] v), LinearMap.mem_range_self Φ _⟩ : LinearMap.range Φ)
    rw [← h1]
    simpa [LinearMap.comp_apply] using h'
  have h3 : e.symm ⟨Φ (1 ⊗ₜ[K] v), LinearMap.mem_range_self Φ _⟩ = 1 ⊗ₜ[K] v := by
    have hmk : (⟨Φ (1 ⊗ₜ[K] v), LinearMap.mem_range_self Φ _⟩ : LinearMap.range Φ)
        = e (1 ⊗ₜ[K] v) := rfl
    rw [hmk, LinearEquiv.symm_apply_apply]
  calc ((φ.restrictScalars K).comp Δ) v = φ (Δ v) := rfl
    _ = φ₀ ⟨Φ (1 ⊗ₜ[K] v), LinearMap.mem_range_self Φ _⟩ := h2
    _ = L (e.symm ⟨Φ (1 ⊗ₜ[K] v), LinearMap.mem_range_self Φ _⟩) := rfl
    _ = L (1 ⊗ₜ[K] v) := by rw [h3]
    _ = f v := by simp [L]

/-- (c) ⇒ (a)：用分离泛函 `f_j(v_i) = δ_{ij}`（把 `v` 延拓为 `V` 的基）。 -/
theorem factorization_imp_rankPreserving (Δ : V →ₗ[K] E)
    (h : FunctionalFactorization K F V E Δ) : RankPreserving K F V E Δ := by
  classical
  intro ι _ v hv
  let hs : LinearIndepOn K id (Set.range v) := hv.linearIndepOn_id
  let b : Module.Basis (hs.extend (Set.subset_univ (Set.range v))) K V := Module.Basis.extend hs
  let idx : ι → (hs.extend (Set.subset_univ (Set.range v))) :=
    fun i => ⟨v i, hs.subset_extend (Set.subset_univ (Set.range v)) (Set.mem_range_self i)⟩
  have hb : ∀ i, (b (idx i) : V) = v i := fun i => by
    simp [b, idx, Module.Basis.coe_extend]
  have hidx : Function.Injective idx := by
    intro i j hij
    have h1 : (idx i : V) = (idx j : V) := congrArg Subtype.val hij
    exact hv.injective (by simpa [idx] using h1)
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  let f : V →ₗ[K] F :=
    (Algebra.linearMap K F).comp
      (b.constr K (fun k => if k = idx j then (1 : K) else 0))
  have hfj : ∀ i, f (v i) = if i = j then (1 : F) else 0 := by
    intro i
    have hbv : b (idx i) = v i := hb i
    have hcoord : b.constr K (fun k => if k = idx j then (1 : K) else 0) (v i)
        = if idx i = idx j then (1 : K) else 0 := by
      rw [← hbv]
      simp
    have hmap : f (v i)
        = (Algebra.linearMap K F) (if idx i = idx j then (1 : K) else 0) := by
      simp only [f, LinearMap.coe_comp, Function.comp_apply]
      rw [hcoord]
    rw [hmap]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : idx i ≠ idx j := fun h' => hij (hidx h')
      simp [hij, hne]
  obtain ⟨φ, hφ⟩ := h f
  have h0 : φ (∑ i, g i • Δ (v i)) = 0 := by
    rw [hg, map_zero]
  have hcalc : φ (∑ i, g i • Δ (v i)) = g j := by
    rw [map_sum]
    simp only [map_smul]
    have hval : ∀ i, φ (Δ (v i)) = f (v i) := fun i => LinearMap.congr_fun hφ (v i)
    simp only [hval, hfj]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot
  rw [hcalc] at h0
  exact h0

/-- (a) ⇔ (b)。 -/
theorem p2_rankPreserving_iff_baseChangeInjective (Δ : V →ₗ[K] E) :
    RankPreserving K F V E Δ ↔ BaseChangeInjective K F V E Δ := by
  constructor
  · exact rankPreserving_imp_baseChangeInjective Δ
  · intro hb
    exact factorization_imp_rankPreserving Δ (baseChangeInjective_imp_factorization Δ hb)

/-- (b) ⇔ (c)。 -/
theorem p2_baseChangeInjective_iff_factorization (Δ : V →ₗ[K] E) :
    BaseChangeInjective K F V E Δ ↔ FunctionalFactorization K F V E Δ := by
  constructor
  · exact baseChangeInjective_imp_factorization Δ
  · intro hc
    exact rankPreserving_imp_baseChangeInjective Δ
      (factorization_imp_rankPreserving Δ hc)

/-- **P2 主定理**：三命题等价（(a) 保秩、(b) 基扩张单射、(c) 泛函分解）。 -/
theorem p2_three_way (Δ : V →ₗ[K] E) :
    RankPreserving K F V E Δ ↔
      BaseChangeInjective K F V E Δ ∧ FunctionalFactorization K F V E Δ := by
  constructor
  · intro ha
    exact ⟨rankPreserving_imp_baseChangeInjective Δ ha,
      baseChangeInjective_imp_factorization Δ (rankPreserving_imp_baseChangeInjective Δ ha)⟩
  · rintro ⟨hb, -⟩
    exact p2_rankPreserving_iff_baseChangeInjective Δ |>.mpr hb

end Main

/-! ## 反例：`V = ℂ`（`ℚ` 空间）、`Δ` 为恒等射入一维复空间

`Δ` 作为 `ℚ` 线性映射是单射，但基扩张 `ℂ ⊗[ℚ] ℂ → ℂ` 不单射，(a) 与 (c) 也不成立。 -/

namespace Counterexample

/-- 反例的 `Δ : ℂ →ₗ[ℚ] ℂ`：一维复空间的恒等嵌入。 -/
noncomputable def delta : ℂ →ₗ[ℚ] ℂ := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).restrictScalars ℚ

@[simp]
theorem delta_apply (z : ℂ) : delta z = z := rfl

/-- `Δ` 是 `ℚ` 线性单射（"单纯的 `K` 单射"成立）。 -/
theorem delta_injective : Function.Injective delta := fun a b h => h

/-- `(1, I)` 在 `ℚ` 上线性无关。 -/
theorem q_linearIndependent :
    LinearIndependent ℚ (fun i : Fin 2 => (![1, Complex.I] : Fin 2 → ℂ) i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hre : (g 0 : ℝ) = 0 := by
    have := congrArg Complex.re hg
    simpa [Fin.sum_univ_two] using this
  have him : (g 1 : ℝ) = 0 := by
    have := congrArg Complex.im hg
    simpa [Fin.sum_univ_two] using this
  intro i
  fin_cases i
  · exact Rat.cast_injective hre
  · exact Rat.cast_injective him

/-- 但 `(1, I)` 在 `ℂ` 上线性相关（因为 `ℂ` 作为自身上的空间是一维的）。 -/
theorem c_linearDependent :
    ¬ LinearIndependent ℂ (fun i : Fin 2 => (![1, Complex.I] : Fin 2 → ℂ) i) := by
  rw [Fintype.linearIndependent_iff]
  intro hcon
  have hsum : ∑ i : Fin 2, (![(-Complex.I), (1 : ℂ)] : Fin 2 → ℂ) i •
      (![1, Complex.I] : Fin 2 → ℂ) i = 0 := by
    simp [Fin.sum_univ_two, Complex.I_mul_I]
  have h1 := hcon _ hsum 1
  simpa using h1

/-- (a) 对反例不成立。 -/
theorem not_rankPreserving : ¬ RankPreserving ℚ ℂ ℂ ℂ delta := by
  intro h
  have hli := h (Fin 2) (fun i => (![1, Complex.I] : Fin 2 → ℂ) i) q_linearIndependent
  exact c_linearDependent (by simpa [delta_apply] using hli)

/-- 具体核向量：`I ⊗ 1 - 1 ⊗ I ≠ 0` 但被基扩张映射送到 `0`。 -/
theorem kernel_witness_ne_zero :
    (Complex.I ⊗ₜ[ℚ] (1 : ℂ)) - ((1 : ℂ) ⊗ₜ[ℚ] Complex.I) ≠ 0 := by
  intro h
  have hL := congrArg
    (baseChangeMap (V := ℂ) (E := ℂ)
      ((Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ).toLinearMap.restrictScalars ℚ)) h
  simp [baseChangeMap_tmul, Complex.conj_I] at hL

theorem kernel_witness_maps_zero :
    baseChangeMap delta
      ((Complex.I ⊗ₜ[ℚ] (1 : ℂ)) - ((1 : ℂ) ⊗ₜ[ℚ] Complex.I)) = 0 := by
  simp [map_sub, baseChangeMap_tmul, Complex.I_mul_I]

/-- (b) 对反例不成立：基扩张映射不单射。 -/
theorem not_baseChangeInjective : ¬ BaseChangeInjective ℚ ℂ ℂ ℂ delta := by
  intro h
  exact kernel_witness_ne_zero (h _ _ (by
    rw [kernel_witness_maps_zero]
    simp))

/-- (c) 对反例不成立：存在 `ℚ` 线性泛函（如共轭）不能分解。 -/
theorem not_functionalFactorization : ¬ FunctionalFactorization ℚ ℂ ℂ ℂ delta :=
  fun hc => not_baseChangeInjective
    ((p2_baseChangeInjective_iff_factorization delta).mpr hc)

end Counterexample

/-! ## P2 自然配对：`Ŵ_r/W ≃ (W^⊥/H_r)^*`

在 P1 的有限空间上（`L ⊆ 𝔽₂ⁿ × 𝔽₂ᵏ`），用 `V4.Wsub/Wdual/Wlow/Wr` 构造
`[x] ↦ ([h] ↦ ⟨h, x⟩)`，证明它与代表元无关、两侧非退化，并得到显式的线性同构
（不是"等维任选"的同构）。 -/

namespace NaturalPairing

open MathlibEnv.V4

variable {n k : ℕ} (L : Submodule (ZMod 2) (F2 n × F2 k)) (r : ℕ)

/-- `W = Wsub L` 沿包含 `W ⊆ W_r` 视作 `↥(W_r)` 的子模。 -/
noncomputable def WsubInWr : Submodule (ZMod 2) ↥(Wr L r) :=
  (Wsub L).comap (Wr L r).subtype

/-- `H_r = Wlow L r` 沿包含 `H_r ⊆ W^⊥` 视作 `↥(W^⊥)` 的子模。 -/
noncomputable def WlowInWdual : Submodule (ZMod 2) ↥(Wdual L) :=
  (Wlow L r).comap (Wdual L).subtype

theorem mem_WsubInWr {x : ↥(Wr L r)} :
    x ∈ WsubInWr L r ↔ (x : F2 n) ∈ Wsub L := Iff.rfl

theorem mem_WlowInWdual {h : ↥(Wdual L)} :
    h ∈ WlowInWdual L r ↔ (h : F2 n) ∈ Wlow L r := Iff.rfl

/-- 固定 `x`，`h ↦ ⟨h, x⟩` 是 `W^⊥` 上的线性泛函。 -/
noncomputable def evalOnDual (x : F2 n) : ↥(Wdual L) →ₗ[ZMod 2] ZMod 2 :=
  (Track2.evalAt x).comp (Wdual L).subtype

theorem evalOnDual_apply (x : F2 n) (h : ↥(Wdual L)) :
    evalOnDual L x h = Track2.fdot (h : F2 n) x := rfl

theorem evalOnDual_add (a b : F2 n) :
    evalOnDual L (a + b) = evalOnDual L a + evalOnDual L b := by
  ext h
  simp [evalOnDual_apply, Track2.fdot_add_right]

theorem evalOnDual_smul (c : ZMod 2) (a : F2 n) :
    evalOnDual L (c • a) = c • evalOnDual L a := by
  ext h
  simp only [evalOnDual_apply, Track2.fdot, Pi.smul_apply, smul_eq_mul, LinearMap.smul_apply]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- `x ↦ (h ↦ ⟨h,x⟩)` 作为 `F2 n → (W^⊥)^*` 的线性映射。 -/
noncomputable def pairingOnDual : F2 n →ₗ[ZMod 2] (↥(Wdual L) →ₗ[ZMod 2] ZMod 2) where
  toFun := evalOnDual L
  map_add' := evalOnDual_add L
  map_smul' := evalOnDual_smul L

@[simp]
theorem pairingOnDual_apply (x : F2 n) (h : ↥(Wdual L)) :
    pairingOnDual L x h = Track2.fdot (h : F2 n) x := rfl

/-- `x ∈ W_r` 时 `h ↦ ⟨h,x⟩` 在 `H_r` 上为零，故下降到商 `W^⊥/H_r`。 -/
noncomputable def pairingFun (x : ↥(Wr L r)) :
    (↥(Wdual L) ⧸ WlowInWdual L r) →ₗ[ZMod 2] ZMod 2 :=
  (WlowInWdual L r).liftQ (pairingOnDual L (x : F2 n)) (by
    intro h hh
    rw [LinearMap.mem_ker]
    have hh' : (h : F2 n) ∈ Wlow L r := hh
    have hspan : Wlow L r ≤ LinearMap.ker (Track2.evalAt (x : F2 n)) := by
      rw [Wlow, Track2.lowWeight, Submodule.span_le]
      rintro c ⟨hcD, hcw⟩
      exact (Track2.mem_approx_iff (Wsub L) r (x : F2 n)).mp x.2 c hcD hcw
    exact hspan hh')

theorem pairingFun_add (x y : ↥(Wr L r)) :
    pairingFun L r (x + y) = pairingFun L r x + pairingFun L r y := by
  refine LinearMap.ext fun q => ?_
  obtain ⟨h, rfl⟩ := (WlowInWdual L r).mkQ_surjective q
  simp [pairingFun, evalOnDual_add]

theorem pairingFun_smul (c : ZMod 2) (x : ↥(Wr L r)) :
    pairingFun L r (c • x) = c • pairingFun L r x := by
  refine LinearMap.ext fun q => ?_
  obtain ⟨h, rfl⟩ := (WlowInWdual L r).mkQ_surjective q
  simp [pairingFun, evalOnDual_smul]

/-- `x ↦ ([h] ↦ ⟨h,x⟩)`：`↥(W_r) → (W^⊥/H_r)^*` 的线性映射。 -/
noncomputable def pairingOnWr : ↥(Wr L r) →ₗ[ZMod 2]
    Module.Dual (ZMod 2) (↥(Wdual L) ⧸ WlowInWdual L r) where
  toFun := pairingFun L r
  map_add' := pairingFun_add L r
  map_smul' := pairingFun_smul L r

/-- 在 `W ⊆ W_r` 上配对为零（`W` 与 `W^⊥` 正交）。 -/
theorem pairingOnWr_apply (x : ↥(Wr L r)) (h : ↥(Wdual L)) :
    pairingOnWr L r x (Submodule.Quotient.mk (p := WlowInWdual L r) h)
      = Track2.fdot (h : F2 n) (x : F2 n) := by
  rw [show pairingOnWr L r x = pairingFun L r x from rfl]
  unfold pairingFun
  rw [Submodule.liftQ_apply]
  rfl

/-- 在 `W ⊆ W_r` 上配对为零（`W` 与 `W^⊥` 正交）。 -/
theorem pairingOnWr_comp_subtype (x : ↥(WsubInWr L r)) :
    pairingOnWr L r (x : ↥(Wr L r)) = 0 := by
  refine LinearMap.ext fun q => ?_
  obtain ⟨h, rfl⟩ := (WlowInWdual L r).mkQ_surjective q
  have hx : ((x : ↥(Wr L r)) : F2 n) ∈ Wsub L := x.2
  have h0 : Track2.fdot (h : F2 n) ((x : ↥(Wr L r)) : F2 n) = 0 :=
    (Track2.mem_dual.mp h.2) _ hx
  simpa [Submodule.mkQ_apply, pairingOnWr_apply] using h0

/-- 自然配对 `Ŵ_r/W → (W^⊥/H_r)^*`。 -/
noncomputable def naturalPairing :
    (↥(Wr L r) ⧸ WsubInWr L r) →ₗ[ZMod 2]
      Module.Dual (ZMod 2) (↥(Wdual L) ⧸ WlowInWdual L r) :=
  (WsubInWr L r).liftQ (pairingOnWr L r) (by
    intro x hx
    rw [LinearMap.mem_ker]
    exact pairingOnWr_comp_subtype L r ⟨x, hx⟩)

/-- 配对在代表元上的取值：`e [x] [h] = ⟨h, x⟩`。 -/
theorem naturalPairing_mk (x : ↥(Wr L r)) (h : ↥(Wdual L)) :
    naturalPairing L r (Submodule.Quotient.mk x) (Submodule.Quotient.mk h)
      = Track2.fdot (h : F2 n) (x : F2 n) := by
  simp [naturalPairing, pairingOnWr, pairingFun, evalOnDual_apply]

/-- 左侧非退化：配对单射 ⇒ 若 `x ∉ W` 则存在 `h ∈ W^⊥` 使 `⟨h,x⟩ ≠ 0`。 -/
theorem naturalPairing_injective : Function.Injective (naturalPairing L r) := by
  intro q₁ q₂ hq
  have h0 : naturalPairing L r (q₁ - q₂) = 0 := by rw [map_sub, hq, sub_self]
  have hsub : q₁ - q₂ = 0 := by
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective (WsubInWr L r) (q₁ - q₂)
    rw [← hx] at h0 ⊢
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_WsubInWr]
    have hxW : (x : F2 n) ∈ Wsub L := by
      rw [← Track2.t23_dual_dual (Wsub L)]
      rw [Track2.mem_dual]
      intro y hy
      have hyD : (y : F2 n) ∈ Wdual L := hy
      have hval := congrArg (fun f =>
        f (Submodule.Quotient.mk (p := WlowInWdual L r) ⟨y, hyD⟩)) h0
      have hflip : Track2.fdot (x : F2 n) (y : F2 n) = 0 := by
        rw [Track2.fdot_comm]
        simpa [naturalPairing_mk] using hval
      exact hflip
    exact hxW
  exact sub_eq_zero.mp hsub

/-- `↥(W)` 与 `↥(W ∩ W_r)` 的维数相同（`W ⊆ W_r`）。 -/
noncomputable def WsubInWrEquiv : ↥(WsubInWr L r) ≃ₗ[ZMod 2] ↥(Wsub L) where
  toFun x := ⟨((x : ↥(Wr L r)) : F2 n), x.2⟩
  invFun y := ⟨⟨(y : F2 n), Wsub_le_Wr L r y.2⟩, y.2⟩
  map_add' x y := by ext; rfl
  map_smul' c x := by ext; rfl
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl

/-- `↥(H_r)` 与 `↥(H_r ∩ W^⊥)` 的维数相同（`H_r ⊆ W^⊥`）。 -/
noncomputable def WlowInWdualEquiv : ↥(WlowInWdual L r) ≃ₗ[ZMod 2] ↥(Wlow L r) where
  toFun x := ⟨((x : ↥(Wdual L)) : F2 n), x.2⟩
  invFun y := ⟨⟨(y : F2 n), Wlow_le_Wdual L r y.2⟩, y.2⟩
  map_add' x y := by ext; rfl
  map_smul' c x := by ext; rfl
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl

theorem finrank_domain :
    Module.finrank (ZMod 2) (↥(Wr L r) ⧸ WsubInWr L r) = dDef L - drDef L r := by
  have hq : Module.finrank (ZMod 2) (↥(Wr L r) ⧸ WsubInWr L r)
      = Module.finrank (ZMod 2) ↥(Wr L r)
        - Module.finrank (ZMod 2) ↥(WsubInWr L r) := by
    have := Submodule.finrank_quotient_add_finrank (R := ZMod 2) (WsubInWr L r)
    omega
  rw [hq, finrank_Wr_eq L r, (WsubInWrEquiv L r).finrank_eq, finrank_Wsub_eq L]
  have hdr := drDef_le_dDef L r
  have hd := dDef_le_n L
  omega

theorem finrank_codomain :
    Module.finrank (ZMod 2)
        (Module.Dual (ZMod 2) (↥(Wdual L) ⧸ WlowInWdual L r))
      = dDef L - drDef L r := by
  rw [Subspace.dual_finrank_eq]
  have hq : Module.finrank (ZMod 2) (↥(Wdual L) ⧸ WlowInWdual L r)
      = Module.finrank (ZMod 2) ↥(Wdual L)
        - Module.finrank (ZMod 2) ↥(WlowInWdual L r) := by
    have := Submodule.finrank_quotient_add_finrank (R := ZMod 2) (WlowInWdual L r)
    omega
  rw [hq, finrank_Wdual_eq L, finrank_Wsub_eq L,
    (WlowInWdualEquiv L r).finrank_eq, drDef]
  have hdr := drDef_le_dDef L r
  have hd := dDef_le_n L
  omega

/-- 右侧非退化（等价于配对满射）。 -/
theorem naturalPairing_surjective : Function.Surjective (naturalPairing L r) := by
  have hfin : Module.finrank (ZMod 2) (↥(Wr L r) ⧸ WsubInWr L r)
      = Module.finrank (ZMod 2)
        (Module.Dual (ZMod 2) (↥(Wdual L) ⧸ WlowInWdual L r)) := by
    rw [finrank_domain L r, finrank_codomain L r]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp
    (naturalPairing_injective L r)

/-- **P2 自然配对**：`Ŵ_r/W ≃ (W^⊥/H_r)^*`，由 `([x],[h]) ↦ ⟨h,x⟩` 显式实现。 -/
theorem p2_natural_pairing :
    ∃ e : (↥(Wr L r) ⧸ WsubInWr L r) ≃ₗ[ZMod 2]
        Module.Dual (ZMod 2) (↥(Wdual L) ⧸ WlowInWdual L r),
      ∀ (x : ↥(Wr L r)) (h : ↥(Wdual L)),
        e (Submodule.Quotient.mk x) (Submodule.Quotient.mk h)
          = Track2.fdot (h : F2 n) (x : F2 n) := by
  have hb : Function.Bijective (naturalPairing L r) :=
    ⟨naturalPairing_injective L r, naturalPairing_surjective L r⟩
  exact ⟨LinearEquiv.ofBijective (naturalPairing L r) hb, fun x h => by
    rw [LinearEquiv.ofBijective_apply]
    exact naturalPairing_mk L r x h⟩

end NaturalPairing

end MathlibEnv.V6.P2
