/-
Copyright: Track 2 of the MathlibEnv continuation project.

Linear-algebra master bridge A: kernels, rank separation, and F_2 dual codes.

All declarations live in `namespace MathlibEnv.Track2` to avoid clashes with the
other Track modules.
-/
import Mathlib

set_option maxHeartbeats 1600000

namespace MathlibEnv.Track2

open Matrix

/-! # T2.1  Linear read-out and the kernel quotient structure -/

section Track21

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {V₁ : Type*} [AddCommGroup V₁] [Module K V₁]
variable {V₂ : Type*} [AddCommGroup V₂] [Module K V₂]

/-- T2.1(1): two points have the same linear read-out iff their difference lies in the kernel. -/
theorem t21_eq_iff_sub_mem_ker (T : V →ₗ[K] V₁) (x y : V) :
    T x = T y ↔ x - y ∈ LinearMap.ker T := by
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]

/-- T2.1(2): the kernel of the product map is the infimum of the two kernels. -/
theorem t21_ker_prod (T₁ : V →ₗ[K] V₁) (T₂ : V →ₗ[K] V₂) :
    LinearMap.ker (T₁.prod T₂) = LinearMap.ker T₁ ⊓ LinearMap.ker T₂ :=
  LinearMap.ker_prod T₁ T₂

/-- T2.1(3): shrinking the kernel cannot shrink the rank (rank–nullity form). -/
theorem t21_finrank_range_le_of_ker_le [FiniteDimensional K V]
    (T₁ : V →ₗ[K] V₁) (T₂ : V →ₗ[K] V₂)
    (h : LinearMap.ker T₁ ≤ LinearMap.ker T₂) :
    Module.finrank K ↥(LinearMap.range T₂) ≤ Module.finrank K ↥(LinearMap.range T₁) := by
  have h₁ := LinearMap.finrank_range_add_finrank_ker T₁
  have h₂ := LinearMap.finrank_range_add_finrank_ker T₂
  have hk : Module.finrank K ↥(LinearMap.ker T₁) ≤ Module.finrank K ↥(LinearMap.ker T₂) :=
    Submodule.finrank_mono h
  have step : Module.finrank K ↥(LinearMap.range T₂) + Module.finrank K ↥(LinearMap.ker T₂)
      ≤ Module.finrank K ↥(LinearMap.range T₁) + Module.finrank K ↥(LinearMap.ker T₂) := by
    omega
  exact Nat.le_of_add_le_add_right step

end Track21

/-! # T2.2(1)  0-1 real matrices: real rank ≤ 1 iff the support is one rectangle -/

section Track221

/-- A `0-1` real matrix has rank at most `1` exactly when its support is a full rectangle
`P × Q`.  (The `⟸` direction is the rank-one factorisation `M i j = u i * c j`.) -/
theorem t22_rank_le_one_iff_box (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ)
    (h01 : ∀ i j, M i j = 0 ∨ M i j = 1) :
    M.rank ≤ 1 ↔ ∃ P : Finset (Fin m), ∃ Q : Finset (Fin n),
      ∀ i j, M i j = 1 ↔ (i ∈ P ∧ j ∈ Q) := by
  constructor
  · intro hle
    classical
    have hfin : Module.finrank ℝ ↥(Submodule.span ℝ (Set.range M.col)) ≤ 1 := by
      rw [← Matrix.rank_eq_finrank_span_cols M]; exact hle
    obtain ⟨v₀, hv₀⟩ := finrank_le_one_iff.mp hfin
    have hcol : ∀ j, ∃ c : ℝ, ∀ i, M i j = c * (v₀ : Fin m → ℝ) i := by
      intro j
      obtain ⟨r, hr⟩ := hv₀ ⟨M.col j, Submodule.subset_span (Set.mem_range_self j)⟩
      have h2 : (r • (v₀ : Fin m → ℝ)) = M.col j := by
        simpa using congrArg Subtype.val hr
      exact ⟨r, fun i => by
        have h3 := congrFun h2 i
        simpa [Pi.smul_apply, Matrix.col] using h3.symm⟩
    choose c hc using hcol
    refine ⟨Finset.univ.filter (fun i => (v₀ : Fin m → ℝ) i ≠ 0),
      Finset.univ.filter (fun j => c j ≠ 0), fun i j => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h1
      have hmul : (v₀ : Fin m → ℝ) i * c j = 1 := by
        rw [mul_comm, ← hc j i]; exact h1
      exact ⟨fun hu => by rw [hu, zero_mul] at hmul; exact zero_ne_one hmul,
        fun hj => by rw [hj, mul_zero] at hmul; exact zero_ne_one hmul⟩
    · rintro ⟨hu, hcj⟩
      have hmul : (v₀ : Fin m → ℝ) i * c j ≠ 0 := mul_ne_zero hu hcj
      have hM : M i j = (v₀ : Fin m → ℝ) i * c j := by rw [hc j i, mul_comm]
      have hmul' : M i j ≠ 0 := by rw [hM]; exact hmul
      rcases h01 i j with h0 | h1
      · exact absurd h0 hmul'
      · exact h1
  · rintro ⟨P, Q, hPQ⟩
    classical
    set u : Fin m → ℝ := fun i => if i ∈ P then 1 else 0
    set c : Fin n → ℝ := fun j => if j ∈ Q then 1 else 0
    have hfac : ∀ i j, M i j = u i * c j := by
      intro i j
      have h := hPQ i j
      by_cases hi : i ∈ P
      · by_cases hj : j ∈ Q
        · rw [show u i = 1 by simp [u, hi], show c j = 1 by simp [c, hj], mul_one]
          exact h.mpr ⟨hi, hj⟩
        · rw [show u i = 1 by simp [u, hi], show c j = 0 by simp [c, hj], mul_zero]
          rcases h01 i j with h0 | h1
          · exact h0
          · exact absurd (h.mp h1) (by simp [hi, hj])
      · rw [show u i = 0 by simp [u, hi], zero_mul]
        rcases h01 i j with h0 | h1
        · exact h0
        · exact absurd (h.mp h1) (by simp [hi])
    have hEq : M = Matrix.replicateCol Unit u * Matrix.replicateRow Unit c := by
      rw [← Matrix.vecMulVec_eq]
      ext i j
      rw [Matrix.vecMulVec_apply]
      exact hfac i j
    rw [hEq]
    calc (Matrix.replicateCol Unit u * Matrix.replicateRow Unit c :
          Matrix (Fin m) (Fin n) ℝ).rank
        ≤ (Matrix.replicateCol Unit u : Matrix (Fin m) Unit ℝ).rank :=
          Matrix.rank_mul_le_left _ _
      _ ≤ 1 := by
          simpa using Matrix.rank_le_card_width
            (A := (Matrix.replicateCol Unit u : Matrix (Fin m) Unit ℝ))

/-- T2.2(1), the true half of the stated rectangle-closure criterion: real rank `≤ 1`
forces the `0-1` pattern to be closed under completing a rectangle. -/
theorem t22_closure_of_rank_le_one (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ)
    (h01 : ∀ i j, M i j = 0 ∨ M i j = 1) (h : M.rank ≤ 1) :
    ∀ a b c d, M a b = 1 → M c b = 1 → M a d = 1 → M c d = 1 := by
  obtain ⟨P, Q, hPQ⟩ := (t22_rank_le_one_iff_box m n M h01).mp h
  intro a b c d hab hcb had
  have h1 : a ∈ P ∧ b ∈ Q := (hPQ a b).mp hab
  have h2 : c ∈ P ∧ b ∈ Q := (hPQ c b).mp hcb
  have h3 : a ∈ P ∧ d ∈ Q := (hPQ a d).mp had
  exact (hPQ c d).mpr ⟨h2.1, h3.2⟩

end Track221

/-! # T2.2(3)  The real rank / Boolean rank separation for `J₅ - I₅` -/

section Track223

/-- The all-ones `5 × 5` real matrix. -/
def J5 : Matrix (Fin 5) (Fin 5) ℝ := fun _ _ => 1

theorem t22_J5_sub_one_det : (J5 - 1 : Matrix (Fin 5) (Fin 5) ℝ).det = 4 := by
  have hneg : (J5 - 1 : Matrix (Fin 5) (Fin 5) ℝ)
      = -((1 : Matrix (Fin 5) (Fin 5) ℝ) + (-J5)) := by
    ext i j
    by_cases h : i = j
    · simp [J5, h]
    · simp [J5, h]
  rw [hneg, Matrix.det_neg]
  have hdet : ((1 : Matrix (Fin 5) (Fin 5) ℝ) + (-J5)).det = -4 := by
    have hfac : (-J5 : Matrix (Fin 5) (Fin 5) ℝ)
        = Matrix.replicateCol Unit (fun _ => (-1 : ℝ))
            * Matrix.replicateRow Unit (fun _ => (1 : ℝ)) := by
      rw [← Matrix.vecMulVec_eq]
      ext i j
      simp [J5, Matrix.vecMulVec_apply]
    rw [hfac, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp only [dotProduct]
    norm_num [Finset.sum_const, Fintype.card_fin]
  rw [hdet]
  norm_num [Fintype.card_fin]

theorem t22_J5_sub_one_rank : (J5 - 1 : Matrix (Fin 5) (Fin 5) ℝ).rank = 5 := by
  have h := Matrix.rank_of_det_ne_zero (m := Fin 5)
    (A := (J5 - 1 : Matrix (Fin 5) (Fin 5) ℝ)) (by rw [t22_J5_sub_one_det]; norm_num)
  simpa using h

/-- The all-ones rectangle on `A × B`, as a `0-1` natural matrix. -/
def rectMatrix {m n : ℕ} (A : Finset (Fin m)) (B : Finset (Fin n)) : Matrix (Fin m) (Fin n) ℕ :=
  fun i j => if i ∈ A ∧ j ∈ B then 1 else 0

/-- `BoolRankLe k M`: `M` is the Boolean sum (= pointwise OR, i.e. an overlapping cover)
of `k` all-ones rectangles.  This is the standard notion of Boolean rank. -/
def BoolRankLe {m n : ℕ} (k : ℕ) (M : Matrix (Fin m) (Fin n) ℕ) : Prop :=
  ∃ As : Fin k → Finset (Fin m), ∃ Bs : Fin k → Finset (Fin n),
    ∀ i j, M i j = 1 ↔ ∃ l, i ∈ As l ∧ j ∈ Bs l

/-- The Boolean rank: the least `k` such that `M` is a Boolean sum of `k` all-ones
rectangles (falls back to `0` when no such `k` exists). -/
noncomputable def BoolRank {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℕ) : ℕ := by
  classical
  exact if h : ∃ k, BoolRankLe k M then Nat.find h else 0

theorem BoolRank_le {m n : ℕ} {k : ℕ} {M : Matrix (Fin m) (Fin n) ℕ} (h : BoolRankLe k M) :
    BoolRank M ≤ k := by
  classical
  unfold BoolRank
  split
  · next hh => exact Nat.find_min' hh h
  · next hh => exact absurd ⟨k, h⟩ hh

/-- The `0-1` pattern of `J₅ - I₅`. -/
def J5subI5 : Matrix (Fin 5) (Fin 5) ℕ := fun i j => if i = j then 0 else 1

theorem t22_J5_boolRank_le_four : BoolRank J5subI5 ≤ 4 := by
  refine BoolRank_le ⟨
    fun l => match l.1 with
      | 0 => ({0, 1} : Finset (Fin 5))
      | 1 => {2, 3}
      | 2 => {0, 2, 4}
      | _ => {1, 3, 4},
    fun l => match l.1 with
      | 0 => ({2, 3, 4} : Finset (Fin 5))
      | 1 => {0, 1, 4}
      | 2 => {1, 3}
      | _ => {0, 2}, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- T2.2(3) main statement: on the same `0-1` pattern, the Boolean rank is at most `4`
while the real rank of `J₅ - I₅` is `5`, so the two ranks are separated. -/
theorem t22_J5_boolRank_lt_realRank :
    BoolRank J5subI5 < (J5 - 1 : Matrix (Fin 5) (Fin 5) ℝ).rank := by
  rw [t22_J5_sub_one_rank]
  exact lt_of_le_of_lt t22_J5_boolRank_le_four (by norm_num)

end Track223

/-! # T2.3  `F₂` linear constraint spaces: orthogonal duality and the reconstruction gap -/

section Track23

variable {n : ℕ}

/-- The `F₂`-dot product `∑ i, c i * x i`. -/
def fdot (c x : Fin n → ZMod 2) : ZMod 2 := ∑ i, c i * x i

theorem fdot_comm (c x : Fin n → ZMod 2) : fdot c x = fdot x c :=
  Finset.sum_congr rfl (fun i _ => mul_comm (c i) (x i))

theorem fdot_add_right (c a b : Fin n → ZMod 2) : fdot c (a + b) = fdot c a + fdot c b := by
  simp only [fdot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem fdot_zero_right (c : Fin n → ZMod 2) : fdot c 0 = 0 := by
  simp [fdot]

/-- The dot-product bilinear form on `F₂ⁿ` (the identity matrix read as a bilinear form). -/
def dotB (n : ℕ) : LinearMap.BilinForm (ZMod 2) (Fin n → ZMod 2) :=
  Matrix.toBilin' (1 : Matrix (Fin n) (Fin n) (ZMod 2))

theorem dotB_apply (x y : Fin n → ZMod 2) : dotB n x y = fdot x y := by
  rw [dotB, Matrix.toBilin'_apply']
  simp [fdot, dotProduct, Matrix.one_mulVec]

theorem dotB_nondegenerate (n : ℕ) : (dotB n).Nondegenerate := by
  constructor
  · intro x hx
    funext i
    have h : fdot x (Pi.single i 1) = 0 := by
      rw [← dotB_apply]; exact hx _
    rw [fdot] at h
    simpa [Pi.single_apply, Finset.sum_ite_eq] using h
  · intro y hy
    funext i
    have h : fdot (Pi.single i 1) y = 0 := by
      rw [← dotB_apply]; exact hy _
    rw [fdot] at h
    simpa [Pi.single_apply, Finset.sum_ite_eq] using h

theorem dotB_isRefl (n : ℕ) : (dotB n).IsRefl := by
  intro x y h
  rw [dotB_apply] at h ⊢
  rwa [fdot_comm]

/-- The dual (orthogonal complement) of a subset of `F₂ⁿ` under the dot product. -/
def dual (W : Submodule (ZMod 2) (Fin n → ZMod 2)) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  (dotB n).orthogonal W

theorem mem_dual {W : Submodule (ZMod 2) (Fin n → ZMod 2)} {c : Fin n → ZMod 2} :
    c ∈ dual W ↔ ∀ x ∈ W, fdot c x = 0 := by
  rw [dual, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h x hx
    have h1 : fdot x c = 0 := by rw [← dotB_apply]; exact h x hx
    rwa [fdot_comm] at h1
  · intro h x hx
    have h1 : fdot x c = 0 := by
      have h2 : fdot c x = 0 := h x hx
      rwa [fdot_comm] at h2
    rwa [dotB_apply]

/-- T2.3(1): the double dual of a linear constraint space is the space itself. -/
theorem t23_dual_dual (W : Submodule (ZMod 2) (Fin n → ZMod 2)) : dual (dual W) = W := by
  exact LinearMap.BilinForm.orthogonal_orthogonal (dotB_nondegenerate n) (dotB_isRefl n) W

/-- Vectors vanishing on a coordinate set `S`. -/
def vanishOn (S : Finset (Fin n)) : Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {v | ∀ i ∈ S, v i = 0}
  add_mem' := by
    intro a b ha hb i hi
    rw [Pi.add_apply, ha i hi, hb i hi, add_zero]
  zero_mem' := by intro i _hi; rfl
  smul_mem' := by
    intro a b hb i hi
    rw [Pi.smul_apply, hb i hi, smul_zero]

theorem mem_vanishOn {S : Finset (Fin n)} {v : Fin n → ZMod 2} :
    v ∈ vanishOn S ↔ ∀ i ∈ S, v i = 0 := Iff.rfl

/-- The support (Hamming weight support) of a binary vector. -/
def hsupp (c : Fin n → ZMod 2) : Finset (Fin n) := Finset.univ.filter (fun i => c i ≠ 0)

theorem mem_hsupp {c : Fin n → ZMod 2} {i : Fin n} : i ∈ hsupp c ↔ c i ≠ 0 := by
  simp [hsupp]

theorem hsupp_zero : hsupp (0 : Fin n → ZMod 2) = ∅ := by
  simp [hsupp]

/-- The functionals of `W^⊥` whose support is contained in `S`. -/
theorem mem_dual_vanishOn (S : Finset (Fin n)) (c : Fin n → ZMod 2) :
    c ∈ dual (vanishOn S) ↔ ∀ i, i ∉ S → c i = 0 := by
  rw [mem_dual]
  constructor
  · intro h i hi
    have hv : (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) ∈ vanishOn S := by
      rw [mem_vanishOn]
      intro j hj
      have hji : j ≠ i := fun h' => hi (h' ▸ hj)
      have hij : ¬ (i = j) := fun h' => hji h'.symm
      simp [hij]
    have h0 : fdot c (Pi.single i 1) = 0 := h _ hv
    rw [fdot] at h0
    simpa [Pi.single_apply, Finset.sum_ite_eq] using h0
  · intro h x hx
    rw [fdot, Finset.sum_eq_zero]
    intro k _
    by_cases hk : k ∈ S
    · rw [mem_vanishOn] at hx
      rw [hx k hk, mul_zero]
    · rw [h k hk, zero_mul]

theorem dual_sup (W Q : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    dual (W ⊔ Q) = dual W ⊓ dual Q := by
  ext c
  rw [mem_dual, Submodule.mem_inf, mem_dual, mem_dual]
  constructor
  · intro h
    exact ⟨fun x hx => h x (Submodule.mem_sup_left hx),
      fun x hx => h x (Submodule.mem_sup_right hx)⟩
  · rintro ⟨hW, hQ⟩ x hx
    obtain ⟨w, hw, q, hq, rfl⟩ := Submodule.mem_sup.mp hx
    rw [fdot_add_right, hW w hw, hQ q hq, add_zero]

/-- T2.3(2): a partial vector extends off `S` inside `W` iff it satisfies every dual
constraint whose support is contained in `S` (linear-algebra consistency criterion). -/
theorem t23_local_extension (W : Submodule (ZMod 2) (Fin n → ZMod 2)) (S : Finset (Fin n))
    (x : Fin n → ZMod 2) :
    (∃ y ∈ W, ∀ i ∈ S, y i = x i) ↔
      ∀ c, c ∈ dual W → (∀ i, i ∉ S → c i = 0) → fdot c x = 0 := by
  constructor
  · rintro ⟨y, hyW, hyx⟩ c hc hcS
    have hcy : fdot c y = 0 := (mem_dual.mp hc) y hyW
    rw [fdot] at hcy ⊢
    rw [← hcy]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : i ∈ S
    · rw [hyx i hi]
    · rw [hcS i hi, zero_mul, zero_mul]
  · intro h
    have hx : x ∈ dual (dual (W ⊔ vanishOn S)) := by
      rw [dual_sup, mem_dual]
      intro c hc
      rw [Submodule.mem_inf, mem_dual_vanishOn] at hc
      have h1 : fdot c x = 0 := h c hc.1 hc.2
      rwa [fdot_comm] at h1
    rw [t23_dual_dual] at hx
    obtain ⟨w, hw, q, hq, hwq⟩ := Submodule.mem_sup.mp hx
    refine ⟨w, hw, fun i hi => ?_⟩
    have hq' : q i = 0 := (mem_vanishOn.mp hq) i hi
    rw [← hwq]
    simp [Pi.add_apply, hq']

/-- The evaluation functional `c ↦ ⟨c, x⟩`. -/
def evalAt (x : Fin n → ZMod 2) : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun := fun c => fdot c x
  map_add' := by
    intro a b
    simp only [fdot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro a b
    simp only [fdot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl (fun i _ => by ring)

/-- The span of dual constraints of Hamming weight at most `r`. -/
def lowWeight (W : Submodule (ZMod 2) (Fin n → ZMod 2)) (r : ℕ) :
    Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) {c | c ∈ dual W ∧ (hsupp c).card ≤ r}

/-- T2.3(3), definition: the `r`-local projection `W_r = (span of low-weight dual words)^⊥`. -/
def approx (W : Submodule (ZMod 2) (Fin n → ZMod 2)) (r : ℕ) :
    Submodule (ZMod 2) (Fin n → ZMod 2) :=
  dual (lowWeight W r)

theorem mem_approx_iff (W : Submodule (ZMod 2) (Fin n → ZMod 2)) (r : ℕ)
    (x : Fin n → ZMod 2) :
    x ∈ approx W r ↔ ∀ c, c ∈ dual W → (hsupp c).card ≤ r → fdot c x = 0 := by
  rw [approx, mem_dual]
  constructor
  · intro h c hcD hcw
    have h1 : fdot x c = 0 := h c (Submodule.subset_span ⟨hcD, hcw⟩)
    rwa [fdot_comm] at h1
  · intro h c hc
    rw [fdot_comm]
    have hle : lowWeight W r ≤ LinearMap.ker (evalAt x) := by
      rw [lowWeight, Submodule.span_le]
      rintro c ⟨hcd, hcw⟩
      exact h c hcd hcw
    exact LinearMap.mem_ker.mp (hle hc)

/-- T2.3(3): the semantic characterisation of `W_r`: all `r`-local windows of `x` are
realised by a codeword of `W` (the quantifier over codewords is inside the window,
which is the correct reading — a single global codeword would force `W_r = W`). -/
theorem t23_approx_local (W : Submodule (ZMod 2) (Fin n → ZMod 2)) (r : ℕ)
    (x : Fin n → ZMod 2) :
    x ∈ approx W r ↔ ∀ S : Finset (Fin n), S.card ≤ r → ∃ y ∈ W, ∀ i ∈ S, y i = x i := by
  rw [mem_approx_iff]
  constructor
  · intro h S hS
    rw [t23_local_extension]
    intro c hc hcS
    have hsub : hsupp c ⊆ S := by
      intro i hi
      by_contra hiS
      have hci : c i ≠ 0 := by simpa [mem_hsupp] using hi
      exact hci (hcS i hiS)
    exact h c hc (le_trans (Finset.card_le_card hsub) hS)
  · intro h c hc hcw
    obtain ⟨y, hyW, hyx⟩ := h (hsupp c) hcw
    have hy0 : fdot c y = 0 := (mem_dual.mp hc) y hyW
    rw [fdot] at hy0
    have h1 : (∑ i ∈ hsupp c, c i * x i) = ∑ i, c i * x i := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro i _ hi
      have hci : c i = 0 := by
        by_contra hne
        exact hi (by simpa [mem_hsupp] using hne)
      rw [hci, zero_mul]
    have h2 : (∑ i ∈ hsupp c, c i * x i) = ∑ i ∈ hsupp c, c i * y i :=
      Finset.sum_congr rfl (fun i hi => by rw [hyx i hi])
    have h3 : (∑ i ∈ hsupp c, c i * y i) = ∑ i, c i * y i := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro i _ hi
      have hci : c i = 0 := by
        by_contra hne
        exact hi (by simpa [mem_hsupp] using hne)
      rw [hci, zero_mul]
    rw [fdot]
    calc ∑ i, c i * x i = ∑ i ∈ hsupp c, c i * x i := h1.symm
      _ = ∑ i ∈ hsupp c, c i * y i := h2
      _ = ∑ i, c i * y i := h3
      _ = 0 := hy0

/-- T2.3(4): `W_r = W` iff the dual space is spanned by its words of weight `≤ r`. -/
theorem t23_approx_eq_self_iff (W : Submodule (ZMod 2) (Fin n → ZMod 2)) (r : ℕ) :
    approx W r = W ↔ dual W = lowWeight W r := by
  constructor
  · intro h
    have h' : dual (approx W r) = dual W := congrArg dual h
    rw [approx, t23_dual_dual] at h'
    exact h'.symm
  · intro h
    rw [approx, ← h, t23_dual_dual]

/-- T2.3(5): `W_r` is the whole space iff every nonzero dual word has weight `> r`. -/
theorem t23_approx_eq_top_iff (W : Submodule (ZMod 2) (Fin n → ZMod 2)) (r : ℕ) :
    approx W r = ⊤ ↔ ∀ c, c ∈ dual W → c ≠ 0 → r < (hsupp c).card := by
  have htop : ∀ X : Submodule (ZMod 2) (Fin n → ZMod 2), dual X = ⊤ ↔ X = ⊥ := by
    intro X
    constructor
    · intro h
      have h' : dual (dual X) = dual ⊤ := congrArg dual h
      rw [t23_dual_dual] at h'
      rw [h']
      exact LinearMap.BilinForm.orthogonal_top_eq_bot (dotB_nondegenerate n)
    · intro h
      rw [h]
      exact LinearMap.BilinForm.orthogonal_bot
  rw [approx, htop, lowWeight, Submodule.span_eq_bot]
  constructor
  · intro h c hc hne
    by_contra hle
    exact hne (h c ⟨hc, by omega⟩)
  · intro h c hc
    by_contra hne
    have hcD : c ∈ dual W := hc.1
    have hcw : (hsupp c).card ≤ r := hc.2
    have h1 : r < (hsupp c).card := h c hcD hne
    omega

end Track23

/-! # T2.4  Concrete linear codes: the even-parity code and its reconstruction gap -/

section Track24

theorem one_add_one_zmod_two : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1

theorem zmod_two_add_eq_zero_iff {a b : ZMod 2} : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc a = a + 0 := (add_zero a).symm
      _ = a + (b + b) := by rw [CharTwo.add_self_eq_zero b]
      _ = (a + b) + b := by abel
      _ = 0 + b := by rw [h]
      _ = b := zero_add b
  · intro h
    rw [h]
    exact CharTwo.add_self_eq_zero b

theorem sum_single {n : ℕ} (i : Fin n) (a : ZMod 2) : (∑ k, Pi.single i a k) = a := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hij : ¬ (i = j) := fun h' => hji h'.symm
    simp [hij]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem fdot_single_right {n : ℕ} (c : Fin n → ZMod 2) (i : Fin n) (a : ZMod 2) :
    fdot c (Pi.single i a) = c i * a := by
  rw [fdot, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hij : ¬ (i = j) := fun h' => hji h'.symm
    simp [hij]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The all-ones vector. -/
def ones (n : ℕ) : Fin n → ZMod 2 := fun _ => 1

theorem fdot_ones {n : ℕ} (x : Fin n → ZMod 2) : fdot (ones n) x = ∑ i, x i := by
  simp [fdot, ones]

/-- The even-parity code of length `n`. -/
def evenCode (n : ℕ) : Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {x | ∑ i, x i = 0}
  add_mem' := by
    intro a b ha hb
    change (∑ i, (a + b) i) = 0
    rw [show (∑ i, (a + b) i) = (∑ i, a i) + ∑ i, b i from by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by simp)]
    change (∑ i, a i) = 0 at ha
    change (∑ i, b i) = 0 at hb
    rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro a b hb
    change (∑ i, (a • b) i) = 0
    rw [show (∑ i, (a • b) i) = a * ∑ i, b i from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by simp)]
    change (∑ i, b i) = 0 at hb
    rw [hb, mul_zero]

theorem mem_evenCode {n : ℕ} {x : Fin n → ZMod 2} :
    x ∈ evenCode n ↔ ∑ i, x i = 0 := Iff.rfl

theorem hsupp_ones (n : ℕ) : hsupp (ones n) = Finset.univ := by
  ext i
  simp [mem_hsupp, ones]

theorem dual_evenCode_succ (m : ℕ) :
    dual (evenCode (m + 1)) = Submodule.span (ZMod 2) {ones (m + 1)} := by
  apply le_antisymm
  · intro c hc
    rw [Submodule.mem_span_singleton]
    have hconst : ∀ i, c i = c 0 := by
      intro i
      by_cases hi : i = (0 : Fin (m + 1))
      · rw [hi]
      · have hx : (Pi.single (0 : Fin (m + 1)) (1 : ZMod 2) + Pi.single i 1) ∈ evenCode (m + 1) := by
          rw [mem_evenCode]
          simp only [Pi.add_apply]
          rw [Finset.sum_add_distrib, sum_single, sum_single]
          exact one_add_one_zmod_two
        have h0 : fdot c (Pi.single (0 : Fin (m + 1)) (1 : ZMod 2) + Pi.single i 1) = 0 :=
          (mem_dual.mp hc) _ hx
        rw [fdot_add_right, fdot_single_right, fdot_single_right] at h0
        have h1 : c 0 + c i = 0 := by simpa using h0
        have h2 : c 0 = c i := zmod_two_add_eq_zero_iff.mp h1
        exact h2.symm
    refine ⟨c 0, ?_⟩
    ext i
    simp [Pi.smul_apply, smul_eq_mul, ones, hconst i]
  · rw [Submodule.span_le]
    rintro c hc
    rw [Set.mem_singleton_iff] at hc
    subst hc
    exact mem_dual.mpr (by
      intro x hx
      rw [mem_evenCode] at hx
      rw [fdot_ones]
      exact hx)

/-- The dual of the `n`-bit even-parity code is the span of the all-ones vector. -/
theorem dual_evenCode (n : ℕ) :
    dual (evenCode n) = Submodule.span (ZMod 2) {ones n} := by
  rcases n with _ | m
  · have htop : evenCode 0 = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rw [mem_evenCode]
      simp
    rw [htop]
    have hbot : dual (⊤ : Submodule (ZMod 2) (Fin 0 → ZMod 2)) = ⊥ :=
      LinearMap.BilinForm.orthogonal_top_eq_bot (dotB_nondegenerate 0)
    rw [hbot]
    symm
    rw [Submodule.span_singleton_eq_bot]
    funext i
    exact i.elim0
  · exact dual_evenCode_succ m

/-- For `r < n` the low-weight part of the even-parity dual space is trivial. -/
theorem lowWeight_evenCode_eq_bot {n r : ℕ} (hr : r < n) :
    lowWeight (evenCode n) r = ⊥ := by
  rw [lowWeight, Submodule.span_eq_bot]
  rintro c ⟨hcd, hcw⟩
  rw [dual_evenCode, Submodule.mem_span_singleton] at hcd
  obtain ⟨a, ha⟩ := hcd
  by_cases ha0 : a = 0
  · rw [← ha, ha0, zero_smul]
  · exfalso
    have hsupp_eq : hsupp c = Finset.univ := by
      ext i
      rw [mem_hsupp]
      constructor
      · intro _; exact Finset.mem_univ i
      · intro _; rw [← ha]; simp [Pi.smul_apply, ones, ha0]
    rw [hsupp_eq, Finset.card_univ, Fintype.card_fin] at hcw
    omega

/-- T2.4(1): the `n`-bit even-parity code has reconstruction gap exactly `n`:
`W_r = W` holds precisely when `r ≥ n` (the only nonzero dual words have weight `n`). -/
theorem t24_even_gap (n r : ℕ) :
    approx (evenCode n) r = evenCode n ↔ n ≤ r := by
  rw [t23_approx_eq_self_iff]
  constructor
  · intro h
    by_contra hlt
    have hbot : lowWeight (evenCode n) r = ⊥ := lowWeight_evenCode_eq_bot (by omega)
    have hbot2 : Submodule.span (ZMod 2) {ones n} = ⊥ := by
      rw [← dual_evenCode, h]
      exact hbot
    have hn1 : 0 < n := by omega
    have hmem : ones n ∈ (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) := by
      rw [← hbot2]
      exact Submodule.subset_span (Set.mem_singleton _)
    have hone : ones n = 0 := by simpa using hmem
    have hne : ones n ≠ 0 := by
      intro hz
      have h1 := congrFun hz ⟨0, hn1⟩
      simp [ones] at h1
    exact hne hone
  · intro hn
    rw [dual_evenCode]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro c hc
      rw [Set.mem_singleton_iff] at hc
      subst hc
      refine Submodule.subset_span ⟨?_, ?_⟩
      · rw [dual_evenCode]
        exact Submodule.subset_span (Set.mem_singleton _)
      · rw [hsupp_ones, Finset.card_univ, Fintype.card_fin]
        exact hn
    · rw [lowWeight, Submodule.span_le]
      rintro c hc
      rw [dual_evenCode] at hc
      exact hc.1

end Track24

/-! # T2.2(2)  Third-order `0-1` tensors: single outer product iff box support -/

section Track222

/-- T2.2(2): a `0-1` real third-order tensor is a single `0-1` outer product
`T i j k = a i * b j * c k` iff its support is a combinatorial box `P × Q × R`. -/
theorem t22_tensor_outer_iff_box (m n p : ℕ) (T : Fin m → Fin n → Fin p → ℝ)
    (h01 : ∀ i j k, T i j k = 0 ∨ T i j k = 1) :
    (∃ a : Fin m → ℝ, ∃ b : Fin n → ℝ, ∃ c : Fin p → ℝ,
        ∀ i j k, T i j k = a i * b j * c k) ↔
      (∃ P : Finset (Fin m), ∃ Q : Finset (Fin n), ∃ R : Finset (Fin p),
        ∀ i j k, T i j k = 1 ↔ (i ∈ P ∧ j ∈ Q ∧ k ∈ R)) := by
  constructor
  · rintro ⟨a, b, c, habc⟩
    classical
    refine ⟨Finset.univ.filter (fun i => a i ≠ 0),
            Finset.univ.filter (fun j => b j ≠ 0),
            Finset.univ.filter (fun k => c k ≠ 0), fun i j k => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h1
      have hmul : a i * b j * c k = 1 := by rw [← habc i j k]; exact h1
      have hnc : a i * b j ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hmul
        exact zero_ne_one hmul
      have hab : a i ≠ 0 ∧ b j ≠ 0 := mul_ne_zero_iff.mp hnc
      exact ⟨hab.1, hab.2, by
        intro hc0
        rw [hc0, mul_zero] at hmul
        exact zero_ne_one hmul⟩
    · rintro ⟨ha, hb, hc⟩
      have hmul : a i * b j * c k ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
      have hTne : T i j k ≠ 0 := by rw [habc i j k]; exact hmul
      rcases h01 i j k with h0 | h1
      · exact absurd h0 hTne
      · exact h1
  · rintro ⟨P, Q, R, hPQR⟩
    classical
    refine ⟨fun i => if i ∈ P then 1 else 0, fun j => if j ∈ Q then 1 else 0,
            fun k => if k ∈ R then 1 else 0, fun i j k => ?_⟩
    change T i j k = (if i ∈ P then (1 : ℝ) else 0) * (if j ∈ Q then (1 : ℝ) else 0)
      * (if k ∈ R then (1 : ℝ) else 0)
    have h := hPQR i j k
    by_cases hbox : i ∈ P ∧ j ∈ Q ∧ k ∈ R
    · have hPr : i ∈ P := hbox.1
      have hQr : j ∈ Q := hbox.2.1
      have hRr : k ∈ R := hbox.2.2
      simp [hPr, hQr, hRr]
      exact h.mpr hbox
    · have hTne : T i j k ≠ 1 := fun h1 => hbox (h.mp h1)
      have hT0 : T i j k = 0 := by
        rcases h01 i j k with h0 | h1
        · exact h0
        · exact absurd h1 hTne
      have hprod0 : (if i ∈ P then (1 : ℝ) else 0) * (if j ∈ Q then (1 : ℝ) else 0)
          * (if k ∈ R then (1 : ℝ) else 0) = 0 := by
        by_cases hi : i ∈ P
        · by_cases hj : j ∈ Q
          · have hk : k ∉ R := fun hk => hbox ⟨hi, hj, hk⟩
            simp [hi, hj, hk]
          · simp [hi, hj]
        · simp [hi]
      rw [hT0, hprod0]

/-- The tensor analogue of the rectangle closure: a single outer product is closed under
replacing one coordinate at a time by a value that already occurs together with the others. -/
theorem t22_tensor_closure_of_outer (m n p : ℕ) (T : Fin m → Fin n → Fin p → ℝ)
    (h01 : ∀ i j k, T i j k = 0 ∨ T i j k = 1)
    (h : ∃ a : Fin m → ℝ, ∃ b : Fin n → ℝ, ∃ c : Fin p → ℝ,
      ∀ i j k, T i j k = a i * b j * c k) :
    ∀ i j k i' j' k', T i j k = 1 → T i' j k = 1 → T i j' k = 1 → T i j k' = 1 →
      T i' j' k' = 1 := by
  obtain ⟨P, Q, R, hPQR⟩ := (t22_tensor_outer_iff_box m n p T h01).mp h
  intro i j k i' j' k' h1 h2 h3 h4
  have hb : i ∈ P ∧ j ∈ Q ∧ k ∈ R := (hPQR i j k).mp h1
  have h2' : i' ∈ P ∧ j ∈ Q ∧ k ∈ R := (hPQR i' j k).mp h2
  have h3' : i ∈ P ∧ j' ∈ Q ∧ k ∈ R := (hPQR i j' k).mp h3
  have h4' : i ∈ P ∧ j ∈ Q ∧ k' ∈ R := (hPQR i j k').mp h4
  exact (hPQR i' j' k').mpr ⟨h2'.1, h3'.2.1, h4'.2.2⟩

end Track222

/-! # T2.2(1) revisited: the literal rectangle-closure condition is strictly weaker -/

section Track221b

/-- The `3 × 3` `0-1` matrix with support `({0,1} × {0,1}) ∪ {(2,2)}`: its support is
rectangle-closed in the four-variable sense, yet it is not a single rectangle. -/
def closureCounterMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) then 1 else if i = 2 ∧ j = 2 then 1 else 0

theorem closureCounterMatrix_zero_one : ∀ i j, closureCounterMatrix i j = 0 ∨ closureCounterMatrix i j = 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [closureCounterMatrix]

/-- The literal four-variable closure condition of the task statement is *not* equivalent to
`rank ≤ 1`: this matrix satisfies it but is not a rectangle, hence has real rank `2`. -/
theorem t22_closure_not_imp_rank_le_one :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, M i j = 0 ∨ M i j = 1) ∧
      (∀ a b c d, M a b = 1 → M c b = 1 → M a d = 1 → M c d = 1) ∧
      ¬ M.rank ≤ 1 := by
  refine ⟨closureCounterMatrix, closureCounterMatrix_zero_one, ?_, ?_⟩
  · intro a b c d hab hcb had
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [closureCounterMatrix] at *
  · intro h
    obtain ⟨P, Q, hPQ⟩ := (t22_rank_le_one_iff_box 3 3 closureCounterMatrix
      closureCounterMatrix_zero_one).mp h
    have h00 : closureCounterMatrix 0 0 = 1 := by simp [closureCounterMatrix]
    have h22 : closureCounterMatrix 2 2 = 1 := by simp [closureCounterMatrix]
    have h02 : closureCounterMatrix 0 2 = 1 := by
      rw [hPQ 0 2]
      exact ⟨((hPQ 0 0).mp h00).1, ((hPQ 2 2).mp h22).2⟩
    have h0 : closureCounterMatrix 0 2 = 0 := by simp [closureCounterMatrix]
    rw [h0] at h02
    exact zero_ne_one h02

end Track221b

/-! # T2.2(2) revisited: the literal tensor closure condition is strictly weaker -/

section Track222b

/-- The `3 × 3 × 3` `0-1` tensor with support `{0,1}³ ∪ {(2,2,2)}`: it is closed under the
nine-variable tensor closure but is not a single `0-1` outer product. -/
def tensorCounter : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j k =>
  if (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) ∧ (k = 0 ∨ k = 1) then 1
  else if i = 2 ∧ j = 2 ∧ k = 2 then 1 else 0

theorem tensorCounter_zero_one :
    ∀ i j k, tensorCounter i j k = 0 ∨ tensorCounter i j k = 1 := by
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [tensorCounter]

theorem tensorCounter_eq_one_iff (i j k : Fin 3) :
    tensorCounter i j k = 1 ↔
      (((i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) ∧ (k = 0 ∨ k = 1)) ∨
        (i = 2 ∧ j = 2 ∧ k = 2)) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [tensorCounter]

set_option maxHeartbeats 4000000 in
/-- The counterexample satisfies the nine-variable tensor closure (the third index triple
appears only in the redundant last premise). -/
theorem tensorCounter_closure :
    ∀ i j k i' j' k' i'' j'' k'', tensorCounter i j k = 1 → tensorCounter i' j k = 1 →
      tensorCounter i j' k = 1 → tensorCounter i j k' = 1 →
      tensorCounter i'' j'' k'' = 1 → tensorCounter i' j' k' = 1 := by
  intro i j k i' j' k' i'' j'' k'' h1 h2 h3 h4 _h5
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    fin_cases i' <;> fin_cases j' <;> fin_cases k' <;> simp [tensorCounter] at *

/-- The literal nine-variable closure condition does *not* force a single `0-1` outer product. -/
theorem t22_tensor_closure_not_imp_outer :
    ∃ T : Fin 3 → Fin 3 → Fin 3 → ℝ,
      (∀ i j k, T i j k = 0 ∨ T i j k = 1) ∧
      (∀ i j k i' j' k' i'' j'' k'', T i j k = 1 → T i' j k = 1 → T i j' k = 1 →
        T i j k' = 1 → T i'' j'' k'' = 1 → T i' j' k' = 1) ∧
      ¬ (∃ a : Fin 3 → ℝ, ∃ b : Fin 3 → ℝ, ∃ c : Fin 3 → ℝ,
        ∀ i j k, T i j k = a i * b j * c k) := by
  refine ⟨tensorCounter, tensorCounter_zero_one, tensorCounter_closure, ?_⟩
  rintro ⟨a, b, c, habc⟩
  obtain ⟨P, Q, R, hPQR⟩ := (t22_tensor_outer_iff_box 3 3 3 tensorCounter
    tensorCounter_zero_one).mp ⟨a, b, c, habc⟩
  have h000 : tensorCounter 0 0 0 = 1 := by simp [tensorCounter]
  have h222 : tensorCounter 2 2 2 = 1 := by simp [tensorCounter]
  have h002 : tensorCounter 0 0 2 = 1 := by
    rw [hPQR 0 0 2]
    exact ⟨((hPQR 0 0 0).mp h000).1, ((hPQR 0 0 0).mp h000).2.1,
      ((hPQR 2 2 2).mp h222).2.2⟩
  have hz : tensorCounter 0 0 2 = 0 := by simp [tensorCounter]
  rw [hz] at h002
  exact zero_ne_one h002

end Track222b

/-! # T2.4(2)  The `[7,4,3]` Hamming code: full projection at `r = 3`, lossless at `r = 4` -/

section Track24Hamming

/-- The `3 × 7` Hamming parity-check matrix; its columns are the seven nonzero vectors of `F₂³`
(in the order `100, 010, 001, 110, 101, 011, 111`). -/
def hamH : Matrix (Fin 3) (Fin 7) (ZMod 2) := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 1 | 0, 4 => 1 | 0, 5 => 0 | 0, 6 => 1
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 1 | 1, 4 => 0 | 1, 5 => 1 | 1, 6 => 1
  | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 0 | 2, 4 => 1 | 2, 5 => 1 | 2, 6 => 1
  | _, _ => 0

/-- The `[7,4,3]` Hamming code: the kernel of the parity-check matrix. -/
def hammingW : Submodule (ZMod 2) (Fin 7 → ZMod 2) := LinearMap.ker hamH.mulVecLin

/-- The row map `y ↦ (∑ i, H i j * y i)`, whose image is the dual (Simplex) code. -/
def hamRowMap : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 7 → ZMod 2) where
  toFun := fun y j => ∑ i, hamH i j * y i
  map_add' := by
    intro a b
    funext j
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro a b
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl (fun i _ => by ring)

theorem hamH_mulVecLin_single_zero :
    hamH.mulVecLin (Pi.single (0 : Fin 7) (1 : ZMod 2)) = Pi.single (0 : Fin 3) 1 := by
  rw [Matrix.mulVecLin_apply]
  funext i
  fin_cases i <;> decide

theorem hamH_mulVecLin_single_one :
    hamH.mulVecLin (Pi.single (1 : Fin 7) (1 : ZMod 2)) = Pi.single (1 : Fin 3) 1 := by
  rw [Matrix.mulVecLin_apply]
  funext i
  fin_cases i <;> decide

theorem hamH_mulVecLin_single_two :
    hamH.mulVecLin (Pi.single (2 : Fin 7) (1 : ZMod 2)) = Pi.single (2 : Fin 3) 1 := by
  rw [Matrix.mulVecLin_apply]
  funext i
  fin_cases i <;> decide

theorem fin3_eq_sum_single (t : Fin 3 → ZMod 2) :
    t = ∑ i : Fin 3, t i • (Pi.single i (1 : ZMod 2) : Fin 3 → ZMod 2) := by
  revert t
  decide

theorem hamH_range_eq_top : hamH.mulVecLin.range = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro t
  rw [fin3_eq_sum_single t]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  refine Submodule.smul_mem _ (t i) ?_
  fin_cases i
  · exact ⟨Pi.single (0 : Fin 7) 1, hamH_mulVecLin_single_zero⟩
  · exact ⟨Pi.single (1 : Fin 7) 1, hamH_mulVecLin_single_one⟩
  · exact ⟨Pi.single (2 : Fin 7) 1, hamH_mulVecLin_single_two⟩

/-- The Hamming code has dimension `4`. -/
theorem hammingW_finrank : Module.finrank (ZMod 2) ↥hammingW = 4 := by
  change Module.finrank (ZMod 2) ↥(LinearMap.ker hamH.mulVecLin) = 4
  have hrn := LinearMap.finrank_range_add_finrank_ker hamH.mulVecLin
  rw [hamH_range_eq_top, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  omega

theorem hamRowMap_injective : Function.Injective hamRowMap := by
  have hker : ∀ y : Fin 3 → ZMod 2, hamRowMap y = 0 → y = 0 := by decide
  intro y₁ y₂ h
  have hsub : y₁ - y₂ = 0 := hker (y₁ - y₂) (by rw [map_sub, h, sub_self])
  exact sub_eq_zero.mp hsub

theorem hamRowMap_mem_dual (y : Fin 3 → ZMod 2) : hamRowMap y ∈ dual hammingW := by
  rw [mem_dual]
  intro x hx
  have hx0 : hamH.mulVecLin x = 0 := LinearMap.mem_ker.mp hx
  have hx1 : hamH *ᵥ x = 0 := by rwa [Matrix.mulVecLin_apply] at hx0
  have hkey : ∀ i : Fin 3, (∑ j : Fin 7, hamH i j * x j) = 0 := by
    intro i
    have h := congrFun hx1 i
    simpa [Matrix.mulVec_apply, dotProduct] using h
  rw [fdot]
  calc ∑ j : Fin 7, hamRowMap y j * x j
      = ∑ j : Fin 7, (∑ i : Fin 3, hamH i j * y i) * x j := rfl
    _ = ∑ j : Fin 7, ∑ i : Fin 3, (hamH i j * y i) * x j := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_mul]
    _ = ∑ i : Fin 3, ∑ j : Fin 7, (hamH i j * y i) * x j := by
        rw [Finset.sum_comm]
    _ = ∑ i : Fin 3, y i * (∑ j : Fin 7, hamH i j * x j) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
    _ = 0 := by simp [hkey]

theorem hamRowMap_range_le_dual : hamRowMap.range ≤ dual hammingW := by
  rintro c ⟨y, rfl⟩
  exact hamRowMap_mem_dual y

/-- The dual of the `[7,4,3]` Hamming code is the row space `Hᵀ y` (the Simplex code). -/
theorem dual_hammingW_eq_rowRange : dual hammingW = hamRowMap.range := by
  have hle : hamRowMap.range ≤ dual hammingW := hamRowMap_range_le_dual
  have hdual : Module.finrank (ZMod 2) ↥(dual hammingW) = 3 := by
    have h := LinearMap.BilinForm.finrank_orthogonal (dotB_nondegenerate 7) hammingW
    rw [dual]
    rw [h, hammingW_finrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hrange : Module.finrank (ZMod 2) ↥hamRowMap.range = 3 := by
    rw [LinearMap.finrank_range_of_inj hamRowMap_injective,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hfin : Module.finrank (ZMod 2) ↥hamRowMap.range
      = Module.finrank (ZMod 2) ↥(dual hammingW) := by
    rw [hdual, hrange]
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm

set_option maxRecDepth 10000 in
/-- Every nonzero word of the Simplex dual code has Hamming weight exactly `4`. -/
theorem hamRowMap_weight :
    ∀ y : Fin 3 → ZMod 2, y ≠ 0 → (hsupp (hamRowMap y)).card = 4 := by
  decide

/-- Every nonzero dual word of the `[7,4,3]` Hamming code has weight `4`. -/
theorem t24_hamming_dual_weight (c : Fin 7 → ZMod 2) (hc : c ∈ dual hammingW) (hne : c ≠ 0) :
    (hsupp c).card = 4 := by
  rw [dual_hammingW_eq_rowRange] at hc
  obtain ⟨y, rfl⟩ := hc
  have hy : y ≠ 0 := by
    intro h0
    exact hne (by rw [h0, map_zero])
  exact hamRowMap_weight y hy

/-- T2.4(2): for the `[7,4,3]` Hamming code and `r = 3` the local projection is the whole space
(zero exclusion: every nonzero dual word has weight `4 > 3`). -/
theorem t24_hamming_r3 : approx hammingW 3 = ⊤ := by
  rw [t23_approx_eq_top_iff]
  intro c hc hne
  have h4 : (hsupp c).card = 4 := t24_hamming_dual_weight c hc hne
  omega

/-- T2.4(2): for the `[7,4,3]` Hamming code and `r = 4` the local projection is the code itself
(instant lossless reconstruction, since the dual words all have weight exactly `4`). -/
theorem t24_hamming_r4 : approx hammingW 4 = hammingW := by
  rw [t23_approx_eq_self_iff]
  apply le_antisymm
  · intro c hc
    by_cases h0 : c = 0
    · rw [h0]
      exact Submodule.zero_mem _
    · refine Submodule.subset_span ⟨hc, ?_⟩
      rw [t24_hamming_dual_weight c hc h0]
  · rw [lowWeight, Submodule.span_le]
    rintro c ⟨hc, _⟩
    exact hc

/-- The code has dimension `4` (the `4` of `[7,4,3]`). -/
theorem t24_hamming_finrank : Module.finrank (ZMod 2) ↥hammingW = 4 := hammingW_finrank

set_option maxRecDepth 50000 in
theorem t24_hamming_minDist_aux :
    ∀ x : Fin 7 → ZMod 2, hamH *ᵥ x = 0 → x ≠ 0 → 3 ≤ (hsupp x).card := by decide

/-- The minimum distance is `3` (the `3` of `[7,4,3]`): all nonzero codewords have weight `≥ 3`. -/
theorem t24_hamming_minDist :
    ∀ x : Fin 7 → ZMod 2, x ∈ hammingW → x ≠ 0 → 3 ≤ (hsupp x).card := by
  intro x hx hne
  have hx0 : hamH *ᵥ x = 0 := by
    rw [← Matrix.mulVecLin_apply]
    exact LinearMap.mem_ker.mp hx
  exact t24_hamming_minDist_aux x hx0 hne

set_option maxRecDepth 10000 in
theorem t24_hamming_weight3_aux :
    ∃ x : Fin 7 → ZMod 2, hamH *ᵥ x = 0 ∧ x ≠ 0 ∧ (hsupp x).card = 3 := by decide

theorem t24_hamming_weight3 :
    ∃ x : Fin 7 → ZMod 2, x ∈ hammingW ∧ x ≠ 0 ∧ (hsupp x).card = 3 := by
  obtain ⟨x, hx0, hne, hw⟩ := t24_hamming_weight3_aux
  exact ⟨x, by rw [hammingW, LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hx0, hne, hw⟩

/-- The `[7,4,3]` Hamming code, summarised: dimension `4`, minimum distance `3`,
full projection at `r = 3`, lossless reconstruction at `r = 4`. -/
theorem t24_hamming_743 :
    Module.finrank (ZMod 2) ↥hammingW = 4 ∧
      (∀ x : Fin 7 → ZMod 2, x ∈ hammingW → x ≠ 0 → 3 ≤ (hsupp x).card) ∧
      (∃ x : Fin 7 → ZMod 2, x ∈ hammingW ∧ x ≠ 0 ∧ (hsupp x).card = 3) ∧
      approx hammingW 3 = ⊤ ∧ approx hammingW 4 = hammingW :=
  ⟨t24_hamming_finrank, t24_hamming_minDist, t24_hamming_weight3, t24_hamming_r3,
    t24_hamming_r4⟩

end Track24Hamming


/-! ## Hotfix (T2.2): Exact 2-premise rectangle closure & 3-premise tensor closure iff theorems -/

/-- **T2.2(1) 真正 2-前提矩形闭包**（`twoBlock_eq_iff` 口径，无多余前提 `M a b = 1`）
与 0-1 实矩阵 `M.rank ≤ 1` 的精确双向等价。 -/
theorem t22_rect_closure_iff_rank_le_one (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ)
    (h01 : ∀ i j, M i j = 0 ∨ M i j = 1) :
    (∀ u v u' v', M u v' = 1 → M u' v = 1 → M u v = 1) ↔ M.rank ≤ 1 := by
  classical
  rw [t22_rank_le_one_iff_box m n M h01]
  constructor
  · intro hcl
    refine ⟨Finset.univ.filter (fun u => ∃ v', M u v' = 1),
            Finset.univ.filter (fun v => ∃ u', M u' v = 1), ?_⟩
    intro i j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hij => ⟨⟨j, hij⟩, ⟨i, hij⟩⟩, fun ⟨⟨v', h1⟩, ⟨u', h2⟩⟩ => hcl i j u' v' h1 h2⟩
  · rintro ⟨P, Q, hPQ⟩ u v u' v' h1 h2
    exact (hPQ u v).mpr ⟨((hPQ u v').mp h1).1, ((hPQ u' v).mp h2).2⟩

/-- **T2.2(2) 真正 3-前提九变量闭包**（`threeBlock_eq_iff` 口径）与 0-1 三阶张量单一外积的精确双向等价。 -/
theorem t22_tensor_nine_var_closure_iff_outer (m n p : ℕ) (T : Fin m → Fin n → Fin p → ℝ)
    (h01 : ∀ i j k, T i j k = 0 ∨ T i j k = 1) :
    (∀ x y z x' y' z' x'' y'' z'',
        T x y' z' = 1 → T x' y z'' = 1 → T x'' y'' z = 1 → T x y z = 1) ↔
      ∃ a : Fin m → ℝ, ∃ b : Fin n → ℝ, ∃ c : Fin p → ℝ,
        ∀ i j k, T i j k = a i * b j * c k := by
  classical
  rw [t22_tensor_outer_iff_box m n p T h01]
  constructor
  · intro hcl
    refine ⟨Finset.univ.filter (fun x => ∃ y' z', T x y' z' = 1),
            Finset.univ.filter (fun y => ∃ x' z'', T x' y z'' = 1),
            Finset.univ.filter (fun z => ∃ x'' y'', T x'' y'' z = 1), ?_⟩
    intro i j k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨⟨j, k, h⟩, ⟨i, k, h⟩, ⟨i, j, h⟩⟩,
           fun ⟨⟨y', z', h1⟩, ⟨x', z'', h2⟩, ⟨x'', y'', h3⟩⟩ =>
             hcl i j k x' y' z' x'' y'' z'' h1 h2 h3⟩
  · rintro ⟨P, Q, R, hPQR⟩ x y z x' y' z' x'' y'' z'' h1 h2 h3
    exact (hPQR x y z).mpr ⟨((hPQR x y' z').mp h1).1,
      ((hPQR x' y z'').mp h2).2.1, ((hPQR x'' y'' z).mp h3).2.2⟩

end MathlibEnv.Track2
