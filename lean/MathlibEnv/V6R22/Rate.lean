/-
# MathlibEnv.V6R22.Rate

R22（题书 22 号）**极限与加强**（题书 §6 四个节点）：纸面 / 机检 / 条件桥严格分层。

本文件（`Rate.lean`）**无条件机检**以下内容（无 `hcond` 条件桥、无未证前提）：

* **解析引理**：`d(t) = ((1+t) ln(1+t) + (1−t) ln(1−t))/2`、`g(x) = d(√x)`（nats）；
  `g` 在 `[0,1]` 上凸（`g_convexOn`）、`g(x) ≥ x/2`（`g_ge_half`）、`g 0 = 0`、`g 1 = ln 2`，
  以及关键恒等式 `g_sq_eq : g((2t−1)²) = ln 2 − h₂(t)`。
* **有限熵上界**：在任意有限概率空间上（输入位向量均匀），对二元变量与有限取值变量 `Q`，
  `finite_window_entropy_bound : h g((1/h) ∑ E[z_m²]) ≤ ln #Q`（以及求和形式
  `finite_entropy_sum_le : ∑ E[g(z_m²)] ≤ ln #Q`）。证明走「条件分布的 min-entropy + 乘积分布
  Gibbs」初等路线，不需要一般熵链式法则；`Q` 的熵上界 `H(Q) ≤ ln #Q` 同法证明。
* **机器桥**：对 `V6R21.Machine` + 正平稳 `π`，用路径求和（`kernelWord`/`lagWeight`、
  `runFin`、`sum_snoc`）把 `z_m(q) = (iterVec M π (m−1) q)/π q` 识别为输入位的**真条件均值**
  （`hcondSign`），从而得到：
  `rate_window_upper : h·g((1/h)∑_{m=1}^h Λ(m)) ≤ ln r`（`r≥1`, 任意 `Machine r`, 正平稳 `π`）；
  `rate_window_sum_le : ∑_{m=1}^h Λ(m) ≤ 2 ln r`；
  `rateC_le_two_log : C(r) ≤ 2 ln r`（`rateC`：状态数 ≤ r、强连通、正平稳的机器的有限窗口和上确界）。
* **下界确定性部分**（分块机 `rate_block_lower`）在 `plan_v6/runs/R22/rate/draft/block_machine.lean`；
  随机码本、同机下界取极限、同步加强（节点 4）见 `plan_v6/runs/R22/rate/REPORT.md` 与 `RESULT.md`。

更正记录：题书「`K=⌈h/n⌉`、`h≤Kn+n−1`、逐点 `∀1≤m≤h, Λ(m)≥W/n`」若把 `h` 放宽到 `Kn+n−1`
且 `K` 任意则为假（`n=2,k=2,K=1,f=最新位`：`Λ=(1,1/2,0,0,0)`，`h=3` 时 `Λ(3)=0<1/2`）；
正确条件是 `h ≤ K*n`（应用 `K=⌈h/n⌉` 自动满足），详见 REPORT §4.1、§7。

纪律：本文件不使用占位证明或非安全特性；公理仅白名单。
-/
import Mathlib
import MathlibEnv.V6R21.Basic
import MathlibEnv.Common
import MathlibEnv.V6R22.LagBridge

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R22

open MathlibEnv.V6R21 (Machine)
open MathlibEnv.V6R21.Machine (wNormSq)
open MathlibEnv.V6R21.Machine

noncomputable def d (t : ℝ) : ℝ :=
  ((1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t)) / 2

noncomputable def g (x : ℝ) : ℝ := d (Real.sqrt x)

theorem continuous_d : Continuous d := by
  unfold d
  have h1 : Continuous fun t : ℝ => (1 + t) * Real.log (1 + t) :=
    Real.continuous_mul_log.comp (continuous_const.add continuous_id)
  have h2 : Continuous fun t : ℝ => (1 - t) * Real.log (1 - t) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  exact (h1.add h2).div_const 2

theorem continuous_g : Continuous g := continuous_d.comp Real.continuous_sqrt

@[simp] theorem d_zero : d 0 = 0 := by simp [d]

@[simp] theorem d_one : d 1 = Real.log 2 := by
  simp [d]
  ring

@[simp] theorem g_zero : g 0 = 0 := by simp [g]

@[simp] theorem g_one : g 1 = Real.log 2 := by simp [g]

theorem hasDerivAt_one_add_log {u : ℝ} (hu : 0 < 1 + u) :
    HasDerivAt (fun u : ℝ => Real.log (1 + u)) ((1 + u)⁻¹) u := by
  have hg : HasDerivAt (fun x : ℝ => 1 + x) 1 u := by
    simpa using (hasDerivAt_id u).const_add 1
  have h := (Real.hasDerivAt_log (x := 1 + u) hu.ne').comp u hg
  simpa only [Function.comp_def, mul_one] using h

theorem hasDerivAt_one_sub_log {u : ℝ} (hu : 0 < 1 - u) :
    HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-(1 - u)⁻¹) u := by
  have hg : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub 1
  have h := (Real.hasDerivAt_log (x := 1 - u) hu.ne').comp u hg
  simpa only [Function.comp_def, mul_neg, mul_one] using h

theorem hasDerivAt_N {u : ℝ} (h1 : -1 < u) (h2 : u < 1) :
    HasDerivAt (fun u : ℝ => Real.log (1 + u) - Real.log (1 - u)) (2 / (1 - u ^ 2)) u := by
  have hA := hasDerivAt_one_add_log (u := u) (by linarith)
  have hB := hasDerivAt_one_sub_log (u := u) (by linarith)
  have hsub := hA.sub hB
  convert hsub using 1
  have h1' : (1 + u) ≠ 0 := by linarith
  have h2' : (1 - u) ≠ 0 := by linarith
  have h3 : (1 - u ^ 2) ≠ 0 := by nlinarith
  field_simp
  ring

theorem hasDerivAt_mul_log {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log x + 1) x := by
  have hmul := (hasDerivAt_id x).mul (Real.hasDerivAt_log (x := x) hx)
  have hfun : (fun x : ℝ => x * Real.log x) = id * Real.log := rfl
  have hder : (1 : ℝ) * Real.log x + id x * x⁻¹ = Real.log x + 1 := by
    simp only [id_eq]
    field_simp
  rw [hfun]
  simpa only [hder] using hmul

theorem hasDerivAt_d {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    HasDerivAt d ((Real.log (1 + t) - Real.log (1 - t)) / 2) t := by
  have h1' : HasDerivAt (fun t : ℝ => (1 + t) * Real.log (1 + t))
      (Real.log (1 + t) + 1) t := by
    have hml := hasDerivAt_mul_log (x := 1 + t) (by linarith)
    have hg : HasDerivAt (fun t : ℝ => 1 + t) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    have h := hml.comp t hg
    simpa only [Function.comp_def, mul_one] using h
  have h2' : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
      (-(Real.log (1 - t) + 1)) t := by
    have hml := hasDerivAt_mul_log (x := 1 - t) (by linarith)
    have hg : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have h := hml.comp t hg
    have hfun : ((fun x : ℝ => x * Real.log x) ∘ fun t : ℝ => 1 - t)
        = (fun t : ℝ => (1 - t) * Real.log (1 - t)) := rfl
    rw [hfun] at h
    convert h using 1
    ring
  have hadd := h1'.add h2'
  have hdiv := hadd.div_const 2
  have hfun : d = fun x : ℝ => (((fun t : ℝ => (1 + t) * Real.log (1 + t)) +
      fun t : ℝ => (1 - t) * Real.log (1 - t)) x) / 2 := rfl
  rw [hfun]
  convert hdiv using 1
  ring

noncomputable def dSlope (t : ℝ) : ℝ := (Real.log (1 + t) - Real.log (1 - t)) / 2 - t

theorem hasDerivAt_dSlope {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    HasDerivAt dSlope (t ^ 2 / (1 - t ^ 2)) t := by
  have h := (hasDerivAt_N h1 h2).div_const 2
  have h' := h.sub (hasDerivAt_id t)
  have hfun : ((fun x : ℝ => (Real.log (1 + x) - Real.log (1 - x)) / 2) - id) = dSlope := rfl
  rw [hfun] at h'
  convert h' using 1
  have h3 : (1 - t ^ 2) ≠ 0 := by nlinarith
  field_simp
  ring

theorem continuousOn_dSlope : ContinuousOn dSlope (Set.Ico 0 1) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t < 1 := ht.2
  have hp : (1 + t) ≠ 0 := by linarith
  have hq : (1 - t) ≠ 0 := by linarith
  have hA : ContinuousAt (fun t : ℝ => Real.log (1 + t)) t :=
    (Real.continuousAt_log hp).comp (continuousAt_const.add continuousAt_id)
  have hB : ContinuousAt (fun t : ℝ => Real.log (1 - t)) t :=
    (Real.continuousAt_log hq).comp (continuousAt_const.sub continuousAt_id)
  exact ((hA.sub hB).div_const 2).sub continuousAt_id

theorem dSlope_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : 0 ≤ dSlope t := by
  have hmono : MonotoneOn dSlope (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) continuousOn_dSlope ?_ ?_
    · intro x hx
      rw [interior_Ico] at hx
      have hx0 : 0 < x := hx.1
      have hx1 : x < 1 := hx.2
      exact (hasDerivAt_dSlope (by linarith) hx1).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      have hx0 : 0 < x := hx.1
      have hx1 : x < 1 := hx.2
      rw [(hasDerivAt_dSlope (by linarith) hx1).deriv]
      have hpos : 0 < 1 - x ^ 2 := by nlinarith
      exact div_nonneg (sq_nonneg x) hpos.le
  have hmem : t ∈ Set.Ico 0 1 := ⟨h0, h1⟩
  have h0mem : (0 : ℝ) ∈ Set.Ico 0 1 := by simp
  have := hmono h0mem hmem h0
  simpa [dSlope] using this

theorem d_ge_sq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t ^ 2 / 2 ≤ d t := by
  have hcont : ContinuousOn (fun t : ℝ => d t - t ^ 2 / 2) (Set.Icc 0 1) := by
    have hq : Continuous fun t : ℝ => t ^ 2 / 2 := by
      have h : Continuous fun t : ℝ => t ^ 2 := continuous_id.pow 2
      exact h.div_const 2
    exact (continuous_d.sub hq).continuousOn
  have hmono : MonotoneOn (fun t : ℝ => d t - t ^ 2 / 2) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := hx.1
      have hx1 : x < 1 := hx.2
      have h1' := hasDerivAt_d (by linarith) hx1
      have h2' : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
        have hq := ((hasDerivAt_id x).pow 2).div_const 2
        convert hq using 1 <;> simp
      have hd := h1'.sub h2'
      have hd' : HasDerivAt (fun t : ℝ => d t - t ^ 2 / 2) (dSlope x) x := by
        convert hd using 1 <;> simp [dSlope]
      exact hd'.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := hx.1
      have hx1 : x < 1 := hx.2
      have h1' := hasDerivAt_d (by linarith) hx1
      have h2' : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
        have hq := ((hasDerivAt_id x).pow 2).div_const 2
        convert hq using 1 <;> simp
      have hd := h1'.sub h2'
      have hd' : HasDerivAt (fun t : ℝ => d t - t ^ 2 / 2) (dSlope x) x := by
        convert hd using 1 <;> simp [dSlope]
      rw [hd'.deriv]
      exact dSlope_nonneg hx0.le hx1
  have hmem : t ∈ Set.Icc 0 1 := ⟨h0, h1⟩
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 1 := by simp
  have := hmono h0mem hmem h0
  simp only at this
  norm_num at this
  linarith

theorem g_ge_half {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x / 2 ≤ g x := by
  have hsqrt0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hsqrt1 : Real.sqrt x ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact h1
  have h := d_ge_sq hsqrt0 hsqrt1
  rw [Real.sq_sqrt h0] at h
  simpa [g] using h



/-- `g` 在 `(0,1)` 上的导数公式。 -/
noncomputable def gDeriv (x : ℝ) : ℝ :=
  (Real.log (1 + Real.sqrt x) - Real.log (1 - Real.sqrt x)) / (4 * Real.sqrt x)

/-- `g` 在 `(0,1)` 上的二阶导数公式。 -/
noncomputable def gDeriv2 (x : ℝ) : ℝ :=
  (2 * Real.sqrt x / (1 - Real.sqrt x ^ 2) -
      (Real.log (1 + Real.sqrt x) - Real.log (1 - Real.sqrt x))) /
    (8 * Real.sqrt x ^ 3)

theorem hasDerivAt_g {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt g (gDeriv x) x := by
  have hu0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hu1 : Real.sqrt x < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    simpa using hx1
  have hd := hasDerivAt_d (by linarith) hu1
  have hs := Real.hasDerivAt_sqrt hx0.ne'
  have hcomp := hd.comp x hs
  have hfun : d ∘ Real.sqrt = g := rfl
  rw [hfun] at hcomp
  have heq : ((Real.log (1 + Real.sqrt x) - Real.log (1 - Real.sqrt x)) / 2) *
      (1 / (2 * Real.sqrt x)) = gDeriv x := by
    simp only [gDeriv]
    field_simp
    ring
  rw [← heq]
  exact hcomp

theorem hasDerivAt_gDeriv {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt gDeriv (gDeriv2 x) x := by
  have hu0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hu1 : Real.sqrt x < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    simpa using hx1
  set u : ℝ := Real.sqrt x with hu
  have hphi : HasDerivAt (fun y : ℝ => (Real.log (1 + y) - Real.log (1 - y)) / y)
      ((2 / (1 - u ^ 2) * u - (Real.log (1 + u) - Real.log (1 - u))) / u ^ 2) u := by
    have hN := hasDerivAt_N (by linarith) hu1
    have h := hN.div (hasDerivAt_id u) hu0.ne'
    have hfun : ((fun y : ℝ => Real.log (1 + y) - Real.log (1 - y)) / id)
        = fun y : ℝ => (Real.log (1 + y) - Real.log (1 - y)) / y := by
      funext y
      rfl
    rw [hfun] at h
    have hder : (2 / (1 - u ^ 2) * id u - (Real.log (1 + u) - Real.log (1 - u)) * 1) / id u ^ 2
        = (2 / (1 - u ^ 2) * u - (Real.log (1 + u) - Real.log (1 - u))) / u ^ 2 := by
      simp [id_eq]
    rw [hder] at h
    exact h
  have hpsi : HasDerivAt (fun y : ℝ => (Real.log (1 + y) - Real.log (1 - y)) / (4 * y))
      ((1 / 4) * ((2 / (1 - u ^ 2) * u - (Real.log (1 + u) - Real.log (1 - u))) / u ^ 2)) u := by
    have h := hphi.const_mul (1 / 4)
    have hfun : (fun y : ℝ => (1 / 4) * ((Real.log (1 + y) - Real.log (1 - y)) / y))
        = (fun y : ℝ => (Real.log (1 + y) - Real.log (1 - y)) / (4 * y)) := by
      funext y
      ring
    rw [hfun] at h
    exact h
  have hcomp := hpsi.comp x (Real.hasDerivAt_sqrt hx0.ne')
  have hfun : (fun y : ℝ => (Real.log (1 + y) - Real.log (1 - y)) / (4 * y)) ∘ Real.sqrt
      = gDeriv := rfl
  rw [hfun] at hcomp
  have heq : (1 / 4) * ((2 / (1 - Real.sqrt x ^ 2) * Real.sqrt x -
      (Real.log (1 + Real.sqrt x) - Real.log (1 - Real.sqrt x))) / Real.sqrt x ^ 2) *
      (1 / (2 * Real.sqrt x)) = gDeriv2 x := by
    simp only [gDeriv2]
    field_simp
    ring
  rw [← heq]
  exact hcomp

/-- 辅助函数 `B(u) = 2u/(1−u²) − (ln(1+u) − ln(1−u))`，用于证明 `g'' ≥ 0`。 -/
noncomputable def gAux (u : ℝ) : ℝ :=
  2 * u / (1 - u ^ 2) - (Real.log (1 + u) - Real.log (1 - u))

theorem continuousOn_gAux : ContinuousOn gAux (Set.Ico 0 1) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t < 1 := ht.2
  have hnum : ContinuousAt (fun t : ℝ => 2 * t) t := continuousAt_const.mul continuousAt_id
  have hden : ContinuousAt (fun t : ℝ => 1 - t ^ 2) t :=
    continuousAt_const.sub (continuousAt_id.pow 2)
  have hden0 : (1 - t ^ 2) ≠ 0 := by nlinarith
  have hq : ContinuousAt (fun t : ℝ => 2 * t / (1 - t ^ 2)) t := hnum.div hden hden0
  have hA : ContinuousAt (fun t : ℝ => Real.log (1 + t)) t :=
    (Real.continuousAt_log (by linarith : (1 + t) ≠ 0)).comp (continuousAt_const.add continuousAt_id)
  have hB : ContinuousAt (fun t : ℝ => Real.log (1 - t)) t :=
    (Real.continuousAt_log (by linarith : (1 - t) ≠ 0)).comp (continuousAt_const.sub continuousAt_id)
  exact hq.sub (hA.sub hB)

theorem hasDerivAt_gAux {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt gAux (4 * u ^ 2 / (1 - u ^ 2) ^ 2) u := by
  have hnum : HasDerivAt (fun u : ℝ => 2 * u) 2 u := by
    simpa using (hasDerivAt_id u).const_mul 2
  have hden : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-(2 * u)) u := by
    have hpow : HasDerivAt (fun u : ℝ => u ^ 2) (2 * u) u := by
      have h := hasDerivAt_pow 2 u
      have hder : ((2 : ℕ) : ℝ) * u ^ (2 - 1) = 2 * u := by norm_num
      rw [hder] at h
      exact h
    have hs := (hasDerivAt_const u (1 : ℝ)).sub hpow
    convert hs using 1
    ring
  have hden0 : (1 - u ^ 2) ≠ 0 := by nlinarith
  have hq := hnum.div hden hden0
  have hN := hasDerivAt_N (by linarith) hu1
  have h := hq.sub hN
  have hfun : (((fun u : ℝ => 2 * u) / fun u : ℝ => 1 - u ^ 2) -
      fun u : ℝ => Real.log (1 + u) - Real.log (1 - u)) = gAux := by
    funext y
    simp only [Pi.sub_apply, Pi.div_apply, gAux]
  rw [hfun] at h
  convert h using 1
  have h3 : (1 - u ^ 2) ≠ 0 := hden0
  field_simp
  ring

theorem gAux_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) : 0 ≤ gAux u := by
  have hmono : MonotoneOn gAux (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) continuousOn_gAux ?_ ?_
    · intro x hx
      rw [interior_Ico] at hx
      have hx0 : 0 < x := hx.1
      have hx1 : x < 1 := hx.2
      exact (hasDerivAt_gAux hx0 hx1).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      have hx0 : 0 < x := hx.1
      have hx1 : x < 1 := hx.2
      rw [(hasDerivAt_gAux hx0 hx1).deriv]
      have hden : 0 < (1 - x ^ 2) ^ 2 := by
        have : 0 < 1 - x ^ 2 := by nlinarith
        positivity
      exact div_nonneg (by positivity) hden.le
  have hmem : u ∈ Set.Ico 0 1 := ⟨hu0, hu1⟩
  have h0mem : (0 : ℝ) ∈ Set.Ico 0 1 := by simp
  have := hmono h0mem hmem hu0
  simpa [gAux] using this

theorem gDeriv2_nonneg {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 ≤ gDeriv2 x := by
  have hu0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hu1 : Real.sqrt x < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    simpa using hx1
  have hnum : 0 ≤ 2 * Real.sqrt x / (1 - Real.sqrt x ^ 2) -
      (Real.log (1 + Real.sqrt x) - Real.log (1 - Real.sqrt x)) :=
    gAux_nonneg hu0.le hu1
  have hden : 0 < 8 * Real.sqrt x ^ 3 := by positivity
  exact div_nonneg hnum hden.le

theorem g_convexOn : ConvexOn ℝ (Set.Icc 0 1) g := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (D := Set.Icc 0 1) (f := g) (f' := gDeriv)
    (f'' := gDeriv2) (convex_Icc 0 1) continuous_g.continuousOn ?_ ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_g hx.1 hx.2).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_gDeriv hx.1 hx.2).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact gDeriv2_nonneg hx.1 hx.2

/-! ## 二、有限概率空间：条件均值与熵上界 -/

section FiniteEntropy

variable {Ω Q : Type*} [Fintype Ω] [Fintype Q] [DecidableEq Q]

/-- `Q` 的边缘质量 `P(Q = x)`。 -/
noncomputable def qProb (P : Ω → ℝ) (q : Ω → Q) (x : Q) : ℝ :=
  ∑ ω, if q ω = x then P ω else 0

/-- `(X, Q)` 的联合质量（`X` 取 `b`）。 -/
noncomputable def jointBit (P : Ω → ℝ) (q : Ω → Q) (X : Ω → Bool) (b : Bool) (x : Q) : ℝ :=
  ∑ ω, if q ω = x ∧ X ω = b then P ω else 0

/-- `(X_1,…,X_h, Q)` 的联合质量（位向量取 `w`）。 -/
noncomputable def jointVec {h : ℕ} (P : Ω → ℝ) (q : Ω → Q) (X : Fin h → Ω → Bool)
    (w : Fin h → Bool) (x : Q) : ℝ :=
  ∑ ω, if q ω = x ∧ ∀ m, X m ω = w m then P ω else 0

/-- 条件位概率 `P(X = true | Q = x)`。 -/
noncomputable def condBit (P : Ω → ℝ) (q : Ω → Q) (X : Ω → Bool) (x : Q) : ℝ :=
  jointBit P q X true x / qProb P q x

/-- 条件均值 `E[2X − 1 | Q = x]`。 -/
noncomputable def condSign (P : Ω → ℝ) (q : Ω → Q) (X : Ω → Bool) (x : Q) : ℝ :=
  (∑ ω, if q ω = x then P ω * (if X ω then (1 : ℝ) else -1) else 0) / qProb P q x

/-- 二元熵（nats）：`h₂(t) = −t ln t − (1−t) ln(1−t)`。 -/
noncomputable def h2 (t : ℝ) : ℝ := -t * Real.log t - (1 - t) * Real.log (1 - t)

theorem bool_eq_false_of_ne_true {b : Bool} (h : b ≠ true) : b = false := by
  cases b <;> simp_all

theorem bool_eq_true_of_ne_false {b : Bool} (h : b ≠ false) : b = true := by
  cases b <;> simp_all

theorem h2_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ h2 t := by
  have ha : Real.log t ≤ 0 := Real.log_nonpos h0 h1
  have hb : Real.log (1 - t) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hp1 : 0 ≤ -t * Real.log t := by nlinarith [mul_nonneg h0 (neg_nonneg.mpr ha)]
  have hp2 : 0 ≤ -(1 - t) * Real.log (1 - t) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) (neg_nonneg.mpr hb)]
  unfold h2
  linarith

/-- 关键恒等式：`g((2t−1)²) = ln 2 − h₂(t)`（`t ∈ [0,1]`，nats）。 -/
theorem g_sq_eq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    g ((2 * t - 1) ^ 2) = Real.log 2 - h2 t := by
  rcases eq_or_lt_of_le h0 with h0' | h0'
  · subst h0'
    rw [show (2 * (0 : ℝ) - 1) ^ 2 = 1 by norm_num, g_one]
    simp [h2]
  rcases eq_or_lt_of_le h1 with h1' | h1'
  · subst h1'
    rw [show (2 * (1 : ℝ) - 1) ^ 2 = 1 by norm_num, g_one]
    simp [h2]
  have ht0 : 0 < t := h0'
  have ht1 : t < 1 := h1'
  rw [g, Real.sqrt_sq_eq_abs]
  rcases le_total (1 / 2) t with hhalf | hhalf
  · rw [abs_of_nonneg (by linarith)]
    unfold d h2
    have e1 : 1 + (2 * t - 1) = 2 * t := by ring
    have e2 : 1 - (2 * t - 1) = 2 * (1 - t) := by ring
    rw [e1, e2]
    have l1 : Real.log (2 * t) = Real.log 2 + Real.log t :=
      Real.log_mul (by norm_num) ht0.ne'
    have l2 : Real.log (2 * (1 - t)) = Real.log 2 + Real.log (1 - t) :=
      Real.log_mul (by norm_num) (by linarith : (1 - t) ≠ 0)
    rw [l1, l2]
    ring
  · rw [abs_of_nonpos (by linarith)]
    unfold d h2
    have e1 : 1 + -(2 * t - 1) = 2 * (1 - t) := by ring
    have e2 : 1 - -(2 * t - 1) = 2 * t := by ring
    rw [e1, e2]
    have l1 : Real.log (2 * (1 - t)) = Real.log 2 + Real.log (1 - t) :=
      Real.log_mul (by norm_num) (by linarith : (1 - t) ≠ 0)
    have l2 : Real.log (2 * t) = Real.log 2 + Real.log t :=
      Real.log_mul (by norm_num) ht0.ne'
    rw [l1, l2]
    ring

theorem qProb_nonneg {P : Ω → ℝ} (hP : IsPMF P) (q : Ω → Q) (x : Q) :
    0 ≤ qProb P q x :=
  Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact hP.nonneg ω; exact le_refl 0]

theorem qProb_sum {P : Ω → ℝ} (hP : IsPMF P) (q : Ω → Q) : ∑ x : Q, qProb P q x = 1 := by
  unfold qProb
  rw [Finset.sum_comm]
  have h : ∀ ω : Ω, (∑ x : Q, if q ω = x then P ω else 0) = P ω := by
    intro ω
    rw [Finset.sum_ite_eq]
    simp
  rw [Finset.sum_congr rfl (fun ω _ => h ω)]
  exact hP.sum_eq_one

theorem jointBit_nonneg {P : Ω → ℝ} (hP : IsPMF P) (q : Ω → Q) (X : Ω → Bool) (b : Bool)
    (x : Q) : 0 ≤ jointBit P q X b x :=
  Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact hP.nonneg ω; exact le_refl 0]

theorem jointBit_true_add_false {P : Ω → ℝ} (q : Ω → Q) (X : Ω → Bool) (x : Q) :
    jointBit P q X true x + jointBit P q X false x = qProb P q x := by
  unfold jointBit qProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases hq : q ω = x
  · cases hX : X ω <;> simp [hq, hX]
  · simp [hq]

theorem jointBit_le_qProb {P : Ω → ℝ} (hP : IsPMF P) (q : Ω → Q) (X : Ω → Bool) (b : Bool)
    (x : Q) : jointBit P q X b x ≤ qProb P q x := by
  unfold jointBit qProb
  refine Finset.sum_le_sum (fun ω _ => ?_)
  by_cases h : q ω = x ∧ X ω = b
  · rw [if_pos h, if_pos h.1]
  · rw [if_neg h]
    split_ifs <;> [exact hP.nonneg ω; exact le_refl 0]

theorem jointVec_nonneg {P : Ω → ℝ} (hP : IsPMF P) {h : ℕ} (q : Ω → Q)
    (X : Fin h → Ω → Bool) (w : Fin h → Bool) (x : Q) :
    0 ≤ jointVec P q X w x :=
  Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact hP.nonneg ω; exact le_refl 0]

theorem jointVec_le_qProb {P : Ω → ℝ} (hP : IsPMF P) {h : ℕ} (q : Ω → Q)
    (X : Fin h → Ω → Bool) (w : Fin h → Bool) (x : Q) :
    jointVec P q X w x ≤ qProb P q x := by
  unfold jointVec qProb
  refine Finset.sum_le_sum (fun ω _ => ?_)
  by_cases h : q ω = x ∧ ∀ m, X m ω = w m
  · rw [if_pos h, if_pos h.1]
  · rw [if_neg h]
    split_ifs <;> [exact hP.nonneg ω; exact le_refl 0]

theorem jointVec_sum_x {P : Ω → ℝ} {h : ℕ} (q : Ω → Q) (X : Fin h → Ω → Bool)
    (huniform : ∀ w : Fin h → Bool, (∑ ω : Ω, if (∀ m, X m ω = w m) then P ω else 0) = (1 / 2 : ℝ) ^ h)
    (w : Fin h → Bool) : ∑ x : Q, jointVec P q X w x = (1 / 2 : ℝ) ^ h := by
  unfold jointVec
  rw [Finset.sum_comm]
  have h : ∀ ω : Ω, (∑ x : Q, if q ω = x ∧ ∀ m, X m ω = w m then P ω else 0) =
      if (∀ m, X m ω = w m) then P ω else 0 := by
    intro ω
    by_cases hw : ∀ m, X m ω = w m
    · have h' : ∀ x : Q, (if q ω = x ∧ ∀ m, X m ω = w m then P ω else 0) =
          (if q ω = x then P ω else 0) := by
        intro x
        simp [hw]
      rw [Finset.sum_congr rfl (fun x _ => h' x), Finset.sum_ite_eq]
      simp [hw]
    · have h' : ∀ x : Q, (if q ω = x ∧ ∀ m, X m ω = w m then P ω else 0) = 0 := by
        intro x
        rw [if_neg (by tauto)]
      rw [Finset.sum_congr rfl (fun x _ => h' x), Finset.sum_const_zero, if_neg hw]
  rw [Finset.sum_congr rfl (fun ω _ => h ω)]
  exact huniform w

theorem jointVec_sum_u {P : Ω → ℝ} (hP : IsPMF P) {h : ℕ} (q : Ω → Q) (X : Fin h → Ω → Bool)
    (x : Q) : ∑ w : Fin h → Bool, jointVec P q X w x = qProb P q x := by
  unfold jointVec qProb
  rw [Finset.sum_comm]
  have h : ∀ ω : Ω, (∑ w : Fin h → Bool, if q ω = x ∧ ∀ m, X m ω = w m then P ω else 0) =
      if q ω = x then P ω else 0 := by
    intro ω
    by_cases hq : q ω = x
    · have h' : ∀ w : Fin h → Bool, (if q ω = x ∧ ∀ m, X m ω = w m then P ω else 0) =
          if w = (fun m => X m ω) then P ω else 0 := by
        intro w
        have hiff : (q ω = x ∧ ∀ m, X m ω = w m) ↔ w = (fun m => X m ω) := by
          constructor
          · rintro ⟨_, hw⟩
            funext m
            exact (hw m).symm
          · intro hw
            exact ⟨hq, fun m => by rw [hw]⟩
        by_cases hh : q ω = x ∧ ∀ m, X m ω = w m
        · rw [if_pos hh, if_pos (hiff.mp hh)]
        · rw [if_neg hh, if_neg (fun hw => hh (hiff.mpr hw))]
      rw [Finset.sum_congr rfl (fun w _ => h' w), Finset.sum_ite_eq']
      simp [hq]
    · have h' : ∀ w : Fin h → Bool, (if q ω = x ∧ ∀ m, X m ω = w m then P ω else 0) = 0 := by
        intro w
        rw [if_neg (by tauto)]
      rw [Finset.sum_congr rfl (fun w _ => h' w), Finset.sum_const_zero]
      simp [hq]
  rw [Finset.sum_congr rfl (fun ω _ => h ω)]

theorem jointVec_le_jointBit {P : Ω → ℝ} (hP : IsPMF P) {h : ℕ} (q : Ω → Q)
    (X : Fin h → Ω → Bool) (w : Fin h → Bool) (x : Q) (m : Fin h) :
    jointVec P q X w x ≤ jointBit P q (X m) (w m) x := by
  unfold jointVec jointBit
  refine Finset.sum_le_sum (fun ω _ => ?_)
  by_cases hh : q ω = x ∧ ∀ m', X m' ω = w m'
  · rw [if_pos hh, if_pos ⟨hh.1, hh.2 m⟩]
  · rw [if_neg hh]
    split_ifs <;> [exact hP.nonneg ω; exact le_refl 0]

theorem jointVec_marginal_true {P : Ω → ℝ} {h : ℕ} (q : Ω → Q) (X : Fin h → Ω → Bool)
    (m : Fin h) (x : Q) :
    (∑ w : Fin h → Bool, if w m = true then jointVec P q X w x else 0) =
      jointBit P q (X m) true x := by
  unfold jointVec jointBit
  have hpush : ∀ w : Fin h → Bool,
      (if w m = true then
          (∑ ω : Ω, if q ω = x ∧ ∀ m', X m' ω = w m' then P ω else 0) else 0) =
        ∑ ω : Ω, if w m = true then
          (if q ω = x ∧ ∀ m', X m' ω = w m' then P ω else 0) else 0 := by
    intro w
    by_cases hw : w m = true
    · rw [if_pos hw]
      congr 1
      funext ω
      rw [if_pos hw]
    · rw [if_neg hw]
      symm
      exact Finset.sum_eq_zero (fun ω _ => by rw [if_neg hw])
  rw [Finset.sum_congr rfl (fun w _ => hpush w), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases hq : q ω = x ∧ X m ω = true
  · rw [if_pos hq]
    have h' : ∀ w : Fin h → Bool,
        (if w m = true then (if q ω = x ∧ ∀ m', X m' ω = w m' then P ω else 0) else 0) =
          if w = (fun m' => X m' ω) then P ω else 0 := by
      intro w
      have hiff : (q ω = x ∧ ∀ m', X m' ω = w m') ↔ w = (fun m' => X m' ω) := by
        constructor
        · rintro ⟨_, hw⟩; funext m'; exact (hw m').symm
        · intro hw; exact ⟨hq.1, fun m' => by rw [hw]⟩
      by_cases hw : w = (fun m' => X m' ω)
      · have hwm : w m = true := by rw [hw]; exact hq.2
        rw [if_pos hwm, if_pos (hiff.mpr hw), if_pos hw]
      · have hnot : ¬ (q ω = x ∧ ∀ m', X m' ω = w m') := fun hh => hw (hiff.mp hh)
        rw [if_neg hnot, if_neg hw]
        by_cases hwm : w m = true <;> simp [hwm]
    rw [Finset.sum_congr rfl (fun w _ => h' w), Finset.sum_ite_eq']
    simp
  · rw [if_neg hq]
    refine Finset.sum_eq_zero (fun w _ => ?_)
    by_cases hwm : w m = true
    · rw [if_pos hwm]
      have hnot : ¬ (q ω = x ∧ ∀ m', X m' ω = w m') := by
        rintro ⟨hq', hX⟩
        exact hq ⟨hq', by rw [hX m]; exact hwm⟩
      rw [if_neg hnot]
    · rw [if_neg hwm]

theorem jointVec_marginal_false {P : Ω → ℝ} {h : ℕ} (q : Ω → Q) (X : Fin h → Ω → Bool)
    (m : Fin h) (x : Q) :
    (∑ w : Fin h → Bool, if w m = false then jointVec P q X w x else 0) =
      jointBit P q (X m) false x := by
  unfold jointVec jointBit
  have hpush : ∀ w : Fin h → Bool,
      (if w m = false then
          (∑ ω : Ω, if q ω = x ∧ ∀ m', X m' ω = w m' then P ω else 0) else 0) =
        ∑ ω : Ω, if w m = false then
          (if q ω = x ∧ ∀ m', X m' ω = w m' then P ω else 0) else 0 := by
    intro w
    by_cases hw : w m = false
    · rw [if_pos hw]
      congr 1
      funext ω
      rw [if_pos hw]
    · rw [if_neg hw]
      symm
      exact Finset.sum_eq_zero (fun ω _ => by rw [if_neg hw])
  rw [Finset.sum_congr rfl (fun w _ => hpush w), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases hq : q ω = x ∧ X m ω = false
  · rw [if_pos hq]
    have h' : ∀ w : Fin h → Bool,
        (if w m = false then (if q ω = x ∧ ∀ m', X m' ω = w m' then P ω else 0) else 0) =
          if w = (fun m' => X m' ω) then P ω else 0 := by
      intro w
      have hiff : (q ω = x ∧ ∀ m', X m' ω = w m') ↔ w = (fun m' => X m' ω) := by
        constructor
        · rintro ⟨_, hw⟩; funext m'; exact (hw m').symm
        · intro hw; exact ⟨hq.1, fun m' => by rw [hw]⟩
      by_cases hw : w = (fun m' => X m' ω)
      · have hwm : w m = false := by rw [hw]; exact hq.2
        rw [if_pos hwm, if_pos (hiff.mpr hw), if_pos hw]
      · have hnot : ¬ (q ω = x ∧ ∀ m', X m' ω = w m') := fun hh => hw (hiff.mp hh)
        rw [if_neg hnot, if_neg hw]
        by_cases hwm : w m = false <;> simp [hwm]
    rw [Finset.sum_congr rfl (fun w _ => h' w), Finset.sum_ite_eq']
    simp
  · rw [if_neg hq]
    refine Finset.sum_eq_zero (fun w _ => ?_)
    by_cases hwm : w m = false
    · rw [if_pos hwm]
      have hnot : ¬ (q ω = x ∧ ∀ m', X m' ω = w m') := by
        rintro ⟨hq', hX⟩
        exact hq ⟨hq', by rw [hX m]; exact hwm⟩
      rw [if_neg hnot]
    · rw [if_neg hwm]

theorem condBit_nonneg {P : Ω → ℝ} (hP : IsPMF P) (q : Ω → Q) (X : Ω → Bool) (x : Q) :
    0 ≤ condBit P q X x :=
  div_nonneg (jointBit_nonneg hP q X true x) (qProb_nonneg hP q x)

theorem condBit_le_one {P : Ω → ℝ} (hP : IsPMF P) (q : Ω → Q) (X : Ω → Bool) (x : Q) :
    condBit P q X x ≤ 1 := by
  unfold condBit
  rcases eq_or_lt_of_le (qProb_nonneg hP q x) with h | h
  · rw [← h]
    simp
  · rw [div_le_one h]
    exact jointBit_le_qProb hP q X true x

theorem condSign_eq {P : Ω → ℝ} (q : Ω → Q) (X : Ω → Bool) (x : Q)
    (hx : qProb P q x ≠ 0) : condSign P q X x = 2 * condBit P q X x - 1 := by
  unfold condSign condBit jointBit qProb
  have hnum : (∑ ω, if q ω = x then P ω * (if X ω then (1 : ℝ) else -1) else 0) =
      2 * (∑ ω, if q ω = x ∧ X ω = true then P ω else 0) -
        (∑ ω, if q ω = x then P ω else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    by_cases hq : q ω = x
    · cases hX : X ω <;> simp [hq, hX] <;> ring
    · simp [hq]
  rw [hnum]
  simp only [qProb] at hx ⊢
  field_simp

/-- 点态熵界：固定 `x`（`P(Q=x)>0`）时，`h ln 2 − ∑ h₂(P(X_m=1|Q=x)) ≤ −ln P(Q=x)`。 -/
theorem pointwise_entropy_bound {h : ℕ} (P : Ω → ℝ) (hP : IsPMF P) (q : Ω → Q)
    (X : Fin h → Ω → Bool)
    (huniform : ∀ w : Fin h → Bool,
      (∑ ω : Ω, if (∀ m, X m ω = w m) then P ω else 0) = (1 / 2 : ℝ) ^ h)
    (x : Q) (hx : 0 < qProb P q x) :
    (h : ℝ) * Real.log 2 - ∑ m : Fin h, h2 (condBit P q (X m) x) ≤
      - Real.log (qProb P q x) := by
  set p : ℝ := qProb P q x with hp
  have hp_pos : 0 < p := hx
  set μ : (Fin h → Bool) → ℝ := fun w => jointVec P q X w x / p with hμ
  set u : Fin h → ℝ := fun m => condBit P q (X m) x with hu
  set ν : (Fin h → Bool) → ℝ := fun w => ∏ m : Fin h, (if w m then u m else 1 - u m) with hν
  have hμ_nonneg : ∀ w, 0 ≤ μ w := fun w => div_nonneg (jointVec_nonneg hP q X w x) hp_pos.le
  have hμ_sum : ∑ w, μ w = 1 := by
    simp only [hμ]
    rw [← Finset.sum_div, jointVec_sum_u hP q X x, hp, div_self hp_pos.ne']
  have hu0 : ∀ m, 0 ≤ u m := fun m => condBit_nonneg hP q (X m) x
  have hu1 : ∀ m, u m ≤ 1 := fun m => condBit_le_one hP q (X m) x
  have hfac_nonneg : ∀ (w : Fin h → Bool) (m : Fin h), 0 ≤ (if w m then u m else 1 - u m) := by
    intro w m
    by_cases hw : w m = true
    · rw [if_pos hw]; exact hu0 m
    · have hw' : w m = false := bool_eq_false_of_ne_true hw
      rw [if_neg hw]; linarith [hu1 m]
  have hν_nonneg : ∀ w, 0 ≤ ν w := fun w =>
    Finset.prod_nonneg (fun m _ => hfac_nonneg w m)
  have hν_sum : ∑ w : Fin h → Bool, ν w = 1 := by
    simp only [hν]
    rw [← Fintype.prod_sum (fun (m : Fin h) (b : Bool) => if b then u m else 1 - u m)]
    refine Finset.prod_eq_one (fun m _ => ?_)
    rw [Fintype.sum_bool]
    simp
  have hν_pos_of_mu_pos : ∀ w, 0 < μ w → 0 < ν w := by
    intro w hw
    have hjv : 0 < jointVec P q X w x := by
      have h1 : jointVec P q X w x ≠ 0 := by
        intro h0
        rw [hμ] at hw
        simp [h0] at hw
      exact lt_of_le_of_ne (jointVec_nonneg hP q X w x) (Ne.symm h1)
    simp only [hν]
    refine Finset.prod_pos (fun m _ => ?_)
    have hbit : 0 < jointBit P q (X m) (w m) x :=
      lt_of_lt_of_le hjv (jointVec_le_jointBit hP q X w x m)
    by_cases hwm : w m = true
    · rw [if_pos hwm]
      have hm : u m = jointBit P q (X m) true x / p := by
        simp only [hu, condBit, hp]
      rw [hm]
      exact div_pos (by rwa [hwm] at hbit) hp_pos
    · have hwm' : w m = false := bool_eq_false_of_ne_true hwm
      rw [if_neg hwm]
      have hm : u m = jointBit P q (X m) true x / p := by
        simp only [hu, condBit, hp]
      have hsum : jointBit P q (X m) true x + jointBit P q (X m) false x = p := by
        rw [hp]; exact jointBit_true_add_false q (X m) x
      have hm' : 1 - u m = jointBit P q (X m) false x / p := by
        rw [hm]
        field_simp
        linarith
      rw [hm']
      exact div_pos (by rwa [hwm'] at hbit) hp_pos
  -- Gibbs：`0 ≤ ∑ μ log(μ/ν)`
  have hgibbs : 0 ≤ ∑ w, μ w * Real.log (μ w / ν w) := by
    have hterm : ∀ w, μ w - ν w ≤ μ w * Real.log (μ w / ν w) := by
      intro w
      by_cases hw0 : μ w = 0
      · rw [hw0]; simp only [zero_mul]
        linarith [hν_nonneg w]
      · have hwpos : 0 < μ w := lt_of_le_of_ne (hμ_nonneg w) (Ne.symm hw0)
        have hνpos : 0 < ν w := hν_pos_of_mu_pos w hwpos
        have hlog : 1 - ν w / μ w ≤ Real.log (μ w / ν w) := by
          have hxpos : 0 < ν w / μ w := div_pos hνpos hwpos
          have hle := Real.log_le_sub_one_of_pos hxpos
          have hdiv : Real.log (ν w / μ w) = - Real.log (μ w / ν w) := by
            rw [Real.log_div hνpos.ne' hwpos.ne', Real.log_div hwpos.ne' hνpos.ne']
            ring
          rw [hdiv] at hle
          linarith
        have hmul := mul_le_mul_of_nonneg_left hlog hwpos.le
        have hsimp : μ w * (1 - ν w / μ w) = μ w - ν w := by
          field_simp
        linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun w _ => hterm w)
    rw [Finset.sum_sub_distrib, hμ_sum, hν_sum] at hsum
    linarith
  -- 展开 `∑ μ log ν = −∑ h₂(u m)`
  have hlogν : ∑ w, μ w * Real.log (ν w) = - ∑ m : Fin h, h2 (u m) := by
    have hterm : ∀ w : Fin h → Bool,
        μ w * Real.log (ν w) = μ w * ∑ m : Fin h, Real.log (if w m then u m else 1 - u m) := by
      intro w
      by_cases hw0 : μ w = 0
      · rw [hw0]; simp
      · have hwpos : 0 < μ w := lt_of_le_of_ne (hμ_nonneg w) (Ne.symm hw0)
        have hνpos : 0 < ν w := hν_pos_of_mu_pos w hwpos
        have hfac : ∀ m ∈ (Finset.univ : Finset (Fin h)), (if w m then u m else 1 - u m) ≠ 0 := by
          intro m _
          exact (Finset.prod_ne_zero_iff.mp hνpos.ne') m (Finset.mem_univ m)
        have hprod : ν w = ∏ m : Fin h, (if w m then u m else 1 - u m) := by simp only [hν]
        rw [hprod, Real.log_prod hfac]
    calc ∑ w, μ w * Real.log (ν w)
        = ∑ w, μ w * ∑ m : Fin h, Real.log (if w m then u m else 1 - u m) :=
            Finset.sum_congr rfl (fun w _ => hterm w)
      _ = ∑ w, ∑ m : Fin h, μ w * Real.log (if w m then u m else 1 - u m) := by
            refine Finset.sum_congr rfl (fun w _ => ?_)
            rw [Finset.mul_sum]
      _ = ∑ m : Fin h, ∑ w, μ w * Real.log (if w m then u m else 1 - u m) := Finset.sum_comm
      _ = - ∑ m : Fin h, h2 (u m) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl (fun m _ => ?_)
            have hsplit : ∀ w : Fin h → Bool,
                μ w * Real.log (if w m then u m else 1 - u m) =
                  (if w m = true then μ w * Real.log (u m) else 0) +
                    (if w m = false then μ w * Real.log (1 - u m) else 0) := by
              intro w
              by_cases hw : w m = true
              · rw [if_pos hw]; simp [hw]
              · have hw' : w m = false := bool_eq_false_of_ne_true hw
                rw [if_neg hw]; simp [hw']
            rw [Finset.sum_congr rfl (fun w _ => hsplit w), Finset.sum_add_distrib]
            have ht : ∑ w : Fin h → Bool, (if w m = true then μ w * Real.log (u m) else 0) =
                u m * Real.log (u m) := by
              have h1 : ∀ w : Fin h → Bool,
                  (if w m = true then μ w * Real.log (u m) else 0) =
                    (if w m = true then μ w else 0) * Real.log (u m) := by
                intro w
                by_cases hw : w m = true <;> simp [hw]
              rw [Finset.sum_congr rfl (fun w _ => h1 w), ← Finset.sum_mul]
              congr 1
              have h2 : ∀ w : Fin h → Bool,
                  (if w m = true then μ w else 0) =
                    (if w m = true then jointVec P q X w x else 0) / p := by
                intro w
                by_cases hw : w m = true <;> simp [hw, hμ]
              rw [Finset.sum_congr rfl (fun w _ => h2 w), ← Finset.sum_div,
                jointVec_marginal_true (P := P) q X m x]
              simp only [hu, condBit, hp]
            have hf : ∑ w : Fin h → Bool, (if w m = false then μ w * Real.log (1 - u m) else 0) =
                (1 - u m) * Real.log (1 - u m) := by
              have h1 : ∀ w : Fin h → Bool,
                  (if w m = false then μ w * Real.log (1 - u m) else 0) =
                    (if w m = false then μ w else 0) * Real.log (1 - u m) := by
                intro w
                by_cases hw : w m = false <;> simp [hw]
              rw [Finset.sum_congr rfl (fun w _ => h1 w), ← Finset.sum_mul]
              congr 1
              have h2 : ∀ w : Fin h → Bool,
                  (if w m = false then μ w else 0) =
                    (if w m = false then jointVec P q X w x else 0) / p := by
                intro w
                by_cases hw : w m = false <;> simp [hw, hμ]
              rw [Finset.sum_congr rfl (fun w _ => h2 w), ← Finset.sum_div,
                jointVec_marginal_false (P := P) q X m x]
              have hm : u m = jointBit P q (X m) true x / p := by
                simp only [hu, condBit, hp]
              have hsum : jointBit P q (X m) true x + jointBit P q (X m) false x = p := by
                rw [hp]; exact jointBit_true_add_false q (X m) x
              rw [hm]
              field_simp
              linarith
            rw [ht, hf]
            simp only [h2]
            ring
  -- `∑ μ log μ ≤ log M`，其中 `M = max μ`
  obtain ⟨wstar, -, hwstar⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin h → Bool)) μ
    ⟨fun _ => false, Finset.mem_univ _⟩
  set M : ℝ := μ wstar with hM
  have hMmax : ∀ w, μ w ≤ M := fun w => hwstar w (Finset.mem_univ w)
  have hMpos : 0 < M := by
    by_contra hle
    push_neg at hle
    have hsum0 : ∑ w, μ w = 0 :=
      Finset.sum_eq_zero (fun w _ => le_antisymm (le_trans (hMmax w) hle) (hμ_nonneg w))
    linarith [hμ_sum]
  have hlogμ : ∑ w, μ w * Real.log (μ w) ≤ Real.log M := by
    have hterm : ∀ w, μ w * Real.log (μ w) ≤ μ w * Real.log M := by
      intro w
      by_cases hw0 : μ w = 0
      · rw [hw0]; simp
      · have hwpos : 0 < μ w := lt_of_le_of_ne (hμ_nonneg w) (Ne.symm hw0)
        exact mul_le_mul_of_nonneg_left (Real.log_le_log hwpos (hMmax w)) hwpos.le
    calc ∑ w, μ w * Real.log (μ w) ≤ ∑ w, μ w * Real.log M :=
          Finset.sum_le_sum (fun w _ => hterm w)
      _ = (∑ w, μ w) * Real.log M := by rw [Finset.sum_mul]
      _ = Real.log M := by rw [hμ_sum]; ring
  have hgibbs_expand : ∑ w, μ w * Real.log (μ w / ν w) =
      ∑ w, μ w * Real.log (μ w) - ∑ w, μ w * Real.log (ν w) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases hw0 : μ w = 0
    · rw [hw0]; simp
    · have hwpos : 0 < μ w := lt_of_le_of_ne (hμ_nonneg w) (Ne.symm hw0)
      have hνpos : 0 < ν w := hν_pos_of_mu_pos w hwpos
      rw [Real.log_div hwpos.ne' hνpos.ne']
      ring
  have hlogM_ge : - ∑ m : Fin h, h2 (u m) ≤ Real.log M := by
    linarith [hgibbs, hgibbs_expand, hlogν, hlogμ]
  -- `p * M ≤ 2^{-h}`
  have hM_le : p * M ≤ (1 / 2 : ℝ) ^ h := by
    have h1 : p * M = jointVec P q X wstar x := by
      rw [hM]
      simp only [hμ]
      field_simp
    rw [h1]
    calc jointVec P q X wstar x ≤ ∑ y : Q, jointVec P q X wstar y :=
          Finset.single_le_sum (fun y _ => jointVec_nonneg hP q X wstar y) (Finset.mem_univ x)
      _ = (1 / 2 : ℝ) ^ h := jointVec_sum_x q X huniform wstar
  have hlogM_le : Real.log p + Real.log M ≤ - (h : ℝ) * Real.log 2 := by
    have hpos : 0 < p * M := mul_pos hp_pos hMpos
    have h1 := Real.log_le_log hpos hM_le
    rw [Real.log_mul hp_pos.ne' hMpos.ne'] at h1
    calc Real.log p + Real.log M ≤ Real.log ((1 / 2 : ℝ) ^ h) := h1
      _ = - (h : ℝ) * Real.log 2 := by
          rw [Real.log_pow, show Real.log (1 / 2 : ℝ) = - Real.log 2 by
            rw [one_div, Real.log_inv]]
          ring
  have hlogM_ge' : -Real.log M ≤ ∑ m : Fin h, h2 (u m) := by linarith
  have hfinal : Real.log p + (h : ℝ) * Real.log 2 ≤ ∑ m : Fin h, h2 (u m) := by linarith
  have hgoal : (h : ℝ) * Real.log 2 - ∑ m : Fin h, h2 (u m) ≤ -Real.log p := by linarith
  simpa only [hp, hu] using hgoal

/-- 有限概率空间熵上界（求和形式）：`∑_m E[g(z_m²)] ≤ ln #Q`。 -/
theorem finite_entropy_sum_le {h : ℕ} (P : Ω → ℝ) (hP : IsPMF P) (q : Ω → Q)
    (X : Fin h → Ω → Bool)
    (huniform : ∀ w : Fin h → Bool,
      (∑ ω : Ω, if (∀ m, X m ω = w m) then P ω else 0) = (1 / 2 : ℝ) ^ h) :
    ∑ m : Fin h, ∑ x : Q, qProb P q x * g (condSign P q (X m) x ^ 2) ≤
      Real.log (Fintype.card Q) := by
  -- 逐项用 `g((2u−1)²) = ln 2 − h₂(u)`
  have hterm : ∀ (m : Fin h) (x : Q),
      qProb P q x * g (condSign P q (X m) x ^ 2) =
        qProb P q x * (Real.log 2 - h2 (condBit P q (X m) x)) := by
    intro m x
    by_cases hx0 : qProb P q x = 0
    · simp [hx0]
    · rw [condSign_eq q (X m) x hx0,
        g_sq_eq (condBit_nonneg hP q (X m) x) (condBit_le_one hP q (X m) x)]
  rw [Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun x _ => hterm m x))]
  -- 化简左边为 `h ln 2 − ∑∑ pQ h₂`
  have hL : ∑ m : Fin h, ∑ x : Q, qProb P q x * (Real.log 2 - h2 (condBit P q (X m) x)) =
      (h : ℝ) * Real.log 2 -
        ∑ m : Fin h, ∑ x : Q, qProb P q x * h2 (condBit P q (X m) x) := by
    calc ∑ m : Fin h, ∑ x : Q, qProb P q x * (Real.log 2 - h2 (condBit P q (X m) x))
        = ∑ m : Fin h, (∑ x : Q, qProb P q x * Real.log 2 -
            ∑ x : Q, qProb P q x * h2 (condBit P q (X m) x)) := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          ring
      _ = ∑ m : Fin h, (Real.log 2 - ∑ x : Q, qProb P q x * h2 (condBit P q (X m) x)) := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          congr 1
          rw [← Finset.sum_mul, qProb_sum hP q, one_mul]
      _ = (h : ℝ) * Real.log 2 -
            ∑ m : Fin h, ∑ x : Q, qProb P q x * h2 (condBit P q (X m) x) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp [nsmul_eq_mul]
  -- 写成对 `x` 求和
  have hswap : ∑ m : Fin h, ∑ x : Q, qProb P q x * (Real.log 2 - h2 (condBit P q (X m) x)) =
      ∑ x : Q, qProb P q x * ((h : ℝ) * Real.log 2 -
        ∑ m : Fin h, h2 (condBit P q (X m) x)) := by
    have hR : ∑ x : Q, qProb P q x * ((h : ℝ) * Real.log 2 -
          ∑ m : Fin h, h2 (condBit P q (X m) x)) =
        (h : ℝ) * Real.log 2 -
          ∑ x : Q, ∑ m : Fin h, qProb P q x * h2 (condBit P q (X m) x) := by
      calc ∑ x : Q, qProb P q x * ((h : ℝ) * Real.log 2 -
            ∑ m : Fin h, h2 (condBit P q (X m) x))
          = ∑ x : Q, (qProb P q x * ((h : ℝ) * Real.log 2) -
              qProb P q x * ∑ m : Fin h, h2 (condBit P q (X m) x)) := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              rw [mul_sub]
        _ = (∑ x : Q, qProb P q x * ((h : ℝ) * Real.log 2)) -
              ∑ x : Q, qProb P q x * ∑ m : Fin h, h2 (condBit P q (X m) x) := by
              rw [Finset.sum_sub_distrib]
        _ = (h : ℝ) * Real.log 2 -
              ∑ x : Q, ∑ m : Fin h, qProb P q x * h2 (condBit P q (X m) x) := by
              congr 1
              · rw [← Finset.sum_mul, qProb_sum hP q, one_mul]
              · refine Finset.sum_congr rfl (fun x _ => ?_)
                rw [Finset.mul_sum]
    rw [hL, hR, Finset.sum_comm]
  rw [hswap]
  -- 点态比较
  have hpoint : ∑ x : Q, qProb P q x * ((h : ℝ) * Real.log 2 -
        ∑ m : Fin h, h2 (condBit P q (X m) x)) ≤
      - ∑ x : Q, qProb P q x * Real.log (qProb P q x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum (fun x _ => ?_)
    by_cases hx0 : qProb P q x = 0
    · simp [hx0]
    · have hxpos : 0 < qProb P q x := lt_of_le_of_ne (qProb_nonneg hP q x) (Ne.symm hx0)
      have hpt := pointwise_entropy_bound P hP q X huniform x hxpos
      have hmul := mul_le_mul_of_nonneg_left hpt hxpos.le
      calc qProb P q x * ((h : ℝ) * Real.log 2 - ∑ m : Fin h, h2 (condBit P q (X m) x))
          ≤ qProb P q x * -Real.log (qProb P q x) := hmul
        _ = -(qProb P q x * Real.log (qProb P q x)) := by ring
  -- 熵上界 `H(Q) ≤ ln #Q`
  have hent : - ∑ x : Q, qProb P q x * Real.log (qProb P q x) ≤
      Real.log (Fintype.card Q) := by
    have hne : (Finset.univ : Finset Q).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have : ∑ x : Q, qProb P q x = 0 := by simp [h]
      rw [qProb_sum hP q] at this
      norm_num at this
    have hNpos : (0 : ℝ) < (Fintype.card Q : ℝ) := by
      obtain ⟨x, -⟩ := hne
      have hpos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨x⟩
      exact_mod_cast hpos
    -- Gibbs：`0 ≤ ∑ pQ log(pQ / (1/N))`
    have hgibbs : 0 ≤ ∑ x : Q, qProb P q x *
        Real.log (qProb P q x / (1 / (Fintype.card Q : ℝ))) := by
      have hterm : ∀ x, qProb P q x - 1 / (Fintype.card Q : ℝ) ≤
          qProb P q x * Real.log (qProb P q x / (1 / (Fintype.card Q : ℝ))) := by
        intro x
        by_cases hx0 : qProb P q x = 0
        · rw [hx0]; simp only [zero_mul]
          have hνpos : 0 < 1 / (Fintype.card Q : ℝ) := by positivity
          linarith
        · have hxpos : 0 < qProb P q x := lt_of_le_of_ne (qProb_nonneg hP q x) (Ne.symm hx0)
          have hνpos : 0 < 1 / (Fintype.card Q : ℝ) := by positivity
          have hxpos' : 0 < (1 / (Fintype.card Q : ℝ)) / qProb P q x := div_pos hνpos hxpos
          have hle := Real.log_le_sub_one_of_pos hxpos'
          have hdiv : Real.log ((1 / (Fintype.card Q : ℝ)) / qProb P q x) =
              - Real.log (qProb P q x / (1 / (Fintype.card Q : ℝ))) := by
            rw [Real.log_div hνpos.ne' hxpos.ne', Real.log_div hxpos.ne' hνpos.ne']
            ring
          rw [hdiv] at hle
          have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 - (1 / (Fintype.card Q : ℝ)) / qProb P q x ≤
              Real.log (qProb P q x / (1 / (Fintype.card Q : ℝ)))) hxpos.le
          have hsimp : qProb P q x * (1 - (1 / (Fintype.card Q : ℝ)) / qProb P q x) =
              qProb P q x - 1 / (Fintype.card Q : ℝ) := by
            field_simp
          linarith
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hterm x)
      rw [Finset.sum_sub_distrib, qProb_sum hP q] at hsum
      have hsumN : ∑ _x : Q, (1 / (Fintype.card Q : ℝ)) = 1 := by
        rw [Finset.sum_const, Finset.card_univ]
        simp [hNpos.ne']
      rw [hsumN] at hsum
      linarith
    have hexp : ∑ x : Q, qProb P q x *
        Real.log (qProb P q x / (1 / (Fintype.card Q : ℝ))) =
        ∑ x : Q, qProb P q x * Real.log (qProb P q x) +
          Real.log (Fintype.card Q : ℝ) := by
      have hterm : ∀ x, qProb P q x * Real.log (qProb P q x / (1 / (Fintype.card Q : ℝ))) =
          qProb P q x * Real.log (qProb P q x) -
            qProb P q x * Real.log (1 / (Fintype.card Q : ℝ)) := by
        intro x
        by_cases hx0 : qProb P q x = 0
        · simp [hx0]
        · rw [Real.log_div hx0 (by positivity), mul_sub]
      rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, qProb_sum hP q, one_mul, one_div, Real.log_inv]
      ring
    rw [hexp] at hgibbs
    linarith
  linarith

/-- 有限窗口 Jensen + 熵上界：`h g((1/h) ∑_m E[z_m²]) ≤ ln #Q`。 -/
theorem finite_window_entropy_bound {h : ℕ} (hh : 1 ≤ h)
    (P : Ω → ℝ) (hP : IsPMF P) (q : Ω → Q) (X : Fin h → Ω → Bool)
    (huniform : ∀ w : Fin h → Bool,
      (∑ ω : Ω, if (∀ m, X m ω = w m) then P ω else 0) = (1 / 2 : ℝ) ^ h) :
    (h : ℝ) * g ((1 / (h : ℝ)) * ∑ m : Fin h, ∑ x : Q, qProb P q x *
        condSign P q (X m) x ^ 2) ≤ Real.log (Fintype.card Q) := by
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  -- 权重与取值
  let w : Fin h × Q → ℝ := fun p => qProb P q p.2 / (h : ℝ)
  let z : Fin h × Q → ℝ := fun p => condSign P q (X p.1) p.2 ^ 2
  have hw_nonneg : ∀ p ∈ (Finset.univ : Finset (Fin h × Q)), 0 ≤ w p := by
    intro p _
    exact div_nonneg (qProb_nonneg hP q p.2) hhpos.le
  have hw_sum : ∑ p ∈ (Finset.univ : Finset (Fin h × Q)), w p = 1 := by
    simp only [w]
    rw [← Finset.sum_div]
    have h1 : ∑ p : Fin h × Q, qProb P q p.2 = (h : ℝ) := by
      rw [Fintype.sum_prod_type]
      simp only [qProb_sum hP q]
      simp
    rw [h1, div_self hhpos.ne']
  have hz_mem : ∀ p ∈ (Finset.univ : Finset (Fin h × Q)), z p ∈ Set.Icc (0 : ℝ) 1 := by
    intro p _
    have hz : condSign P q (X p.1) p.2 ^ 2 = z p := rfl
    have hbound : -1 ≤ condSign P q (X p.1) p.2 ∧ condSign P q (X p.1) p.2 ≤ 1 := by
      by_cases hx0 : qProb P q p.2 = 0
      · have : condSign P q (X p.1) p.2 = 0 := by simp [condSign, hx0]
        rw [this]; norm_num
      · rw [condSign_eq q (X p.1) p.2 hx0]
        have h0 := condBit_nonneg hP q (X p.1) p.2
        have h1 := condBit_le_one hP q (X p.1) p.2
        constructor <;> linarith
    constructor
    · exact sq_nonneg _
    · nlinarith [hbound.1, hbound.2]
  have hjensen := g_convexOn.map_sum_le (t := (Finset.univ : Finset (Fin h × Q))) (w := w) (p := z)
    hw_nonneg hw_sum hz_mem
  -- Jensen 的左边/右边整理
  have harg : ∑ p ∈ (Finset.univ : Finset (Fin h × Q)), w p • z p =
      (1 / (h : ℝ)) * ∑ m : Fin h, ∑ x : Q, qProb P q x * condSign P q (X m) x ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [w, z, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  have hrhs : ∑ p ∈ (Finset.univ : Finset (Fin h × Q)), w p • g (z p) =
      (1 / (h : ℝ)) * ∑ m : Fin h, ∑ x : Q, qProb P q x * g (condSign P q (X m) x ^ 2) := by
    rw [Fintype.sum_prod_type]
    simp only [w, z, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  rw [harg, hrhs] at hjensen
  have hsum := finite_entropy_sum_le P hP q X huniform
  have hmul := mul_le_mul_of_nonneg_left hsum hhpos.le
  have h1 : (h : ℝ) * ((1 / (h : ℝ)) * ∑ m : Fin h, ∑ x : Q, qProb P q x * g (condSign P q (X m) x ^ 2)) =
      ∑ m : Fin h, ∑ x : Q, qProb P q x * g (condSign P q (X m) x ^ 2) := by
    field_simp
  have h2 : (h : ℝ) * ((1 / (h : ℝ)) * Real.log (Fintype.card Q)) = Real.log (Fintype.card Q) := by
    field_simp
  calc (h : ℝ) * g ((1 / (h : ℝ)) * ∑ m : Fin h, ∑ x : Q, qProb P q x * condSign P q (X m) x ^ 2)
      ≤ (h : ℝ) * ((1 / (h : ℝ)) * ∑ m : Fin h, ∑ x : Q, qProb P q x * g (condSign P q (X m) x ^ 2)) :=
        mul_le_mul_of_nonneg_left hjensen hhpos.le
    _ = ∑ m : Fin h, ∑ x : Q, qProb P q x * g (condSign P q (X m) x ^ 2) := h1
    _ ≤ Real.log (Fintype.card Q) := hsum

end FiniteEntropy

/-! ## 三、机器桥：路径求和与条件均值 -/

section MachinePath

/-- 在长度 `n+1` 的词空间上按「最后一位」拆分。 -/
def snocEquiv (n : ℕ) : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun u := (Fin.init u, u (Fin.last n))
  left_inv p := by
    cases p with
    | mk v b => simp only [Fin.init_snoc, Fin.snoc_last]
  right_inv u := by
    simp only [Fin.snoc_init_self]

theorem sum_snoc {M : Type*} [AddCommMonoid M] (n : ℕ) (f : (Fin (n + 1) → Bool) → M) :
    ∑ u : Fin (n + 1) → Bool, f u = ∑ v : Fin n → Bool, ∑ b : Bool, f (Fin.snoc v b) := by
  rw [← Fintype.sum_prod_type (fun p : (Fin n → Bool) × Bool => f (Fin.snoc p.1 p.2))]
  exact (Fintype.sum_equiv (snocEquiv n) (fun p : (Fin n → Bool) × Bool => f (Fin.snoc p.1 p.2))
    (fun u => f u) (fun p => rfl)).symm

variable {r : ℕ} (M : Machine r)

/-- 按输入位 `b` 的单步确定性转移。 -/
def stepB (M : Machine r) (b : Bool) (q : Fin r) : Fin r := if b then M.step1 q else M.step0 q

/-- 按「从旧到新」读入一个长度 `n` 的词后所在状态。 -/
def runFin (M : Machine r) (p : Fin r) : {n : ℕ} → (Fin n → Bool) → Fin r
  | 0, _ => p
  | n + 1, u => stepB M (u (Fin.last n)) (runFin M p (Fin.init u))

theorem runFin_snoc (p : Fin r) (n : ℕ) (v : Fin n → Bool) (b : Bool) :
    runFin M p (Fin.snoc v b) = stepB M b (runFin M p v) := by
  simp only [runFin, Fin.snoc_last, Fin.init_snoc]

/-- 位 `u i` 的正负号（`true ↦ 1`，`false ↦ −1`）。 -/
def signAt {n : ℕ} (u : Fin n → Bool) (i : Fin n) : ℚ := if u i then 1 else -1

/-- 长度 `n` 的路径核：`2^{-n} #{u : runFin p u = q}`。 -/
def kernelWord (M : Machine r) (n : ℕ) (p q : Fin r) : ℚ :=
  (∑ u : Fin n → Bool, if runFin M p u = q then (1 : ℚ) else 0) / 2 ^ n

/-- 长度 `n`、读头位 `i` 的带符号路径权重。 -/
def lagWeight (M : Machine r) (n : ℕ) (i : Fin n) (p q : Fin r) : ℚ :=
  (∑ u : Fin n → Bool, if runFin M p u = q then signAt u i else 0) / 2 ^ n

theorem Pmat_eq_stepB (p' q : Fin r) :
    M.Pmat p' q = ((if M.step0 p' = q then (1 : ℚ) else 0) +
      (if M.step1 p' = q then (1 : ℚ) else 0)) / 2 := by
  rw [Pmat_unfold, Tmat_unfold, Tmat_unfold]
  simp

theorem Dmat_eq_stepB (p' q : Fin r) :
    M.Dmat p' q = ((if M.step1 p' = q then (1 : ℚ) else 0) -
      (if M.step0 p' = q then (1 : ℚ) else 0)) / 2 := by
  rw [Dmat_unfold, Tmat_unfold, Tmat_unfold]
  simp

theorem sum_stepB (p' q : Fin r) :
    (∑ b : Bool, if stepB M b p' = q then (1 : ℚ) else 0) = 2 * M.Pmat p' q := by
  rw [Fintype.sum_bool]
  unfold stepB
  simp
  rw [Pmat_eq_stepB]
  ring

theorem sum_sign_stepB (p' q : Fin r) :
    (∑ b : Bool, (if b then (1 : ℚ) else -1) * (if stepB M b p' = q then (1 : ℚ) else 0)) =
      2 * M.Dmat p' q := by
  rw [Fintype.sum_bool]
  unfold stepB
  simp
  rw [Dmat_eq_stepB]
  split_ifs <;> ring

theorem kernelWord_zero (p q : Fin r) :
    kernelWord M 0 p q = if p = q then (1 : ℚ) else 0 := by
  unfold kernelWord
  have hconst : ∀ u : Fin 0 → Bool, (if runFin M p u = q then (1 : ℚ) else 0) =
      if p = q then (1 : ℚ) else 0 := by
    intro u
    have hrun : runFin M p u = p := rfl
    rw [hrun]
  rw [Finset.sum_congr rfl (fun u _ => hconst u), Finset.sum_const, Finset.card_univ]
  have hc : Fintype.card (Fin 0 → Bool) = 1 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    norm_num
  rw [hc, pow_zero, div_one]
  simp

theorem kernelWord_succ (n : ℕ) (p q : Fin r) :
    kernelWord M (n + 1) p q = ∑ p' : Fin r, kernelWord M n p p' * M.Pmat p' q := by
  unfold kernelWord
  rw [sum_snoc (n := n) (fun u => if runFin M p u = q then (1 : ℚ) else 0)]
  have h1 : ∀ v : Fin n → Bool,
      (∑ b : Bool, if runFin M p (Fin.snoc v b) = q then (1 : ℚ) else 0) =
      ∑ p' : Fin r, (if runFin M p v = p' then (1 : ℚ) else 0) *
        (∑ b : Bool, if stepB M b p' = q then (1 : ℚ) else 0) := by
    intro v
    have hb : ∀ b : Bool, (if runFin M p (Fin.snoc v b) = q then (1 : ℚ) else 0) =
        (if stepB M b (runFin M p v) = q then (1 : ℚ) else 0) := by
      intro b
      rw [runFin_snoc]
    rw [Finset.sum_congr rfl (fun b _ => hb b)]
    symm
    rw [Finset.sum_eq_single (runFin M p v)]
    · simp
    · intro p' _ hp'
      rw [if_neg (Ne.symm hp')]
      simp
    · intro h
      simp at h
  rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_comm]
  have h2 : ∀ p' : Fin r,
      (∑ v : Fin n → Bool, (if runFin M p v = p' then (1 : ℚ) else 0) *
        (∑ b : Bool, if stepB M b p' = q then (1 : ℚ) else 0)) =
      (∑ v : Fin n → Bool, if runFin M p v = p' then (1 : ℚ) else 0) *
        (∑ b : Bool, if stepB M b p' = q then (1 : ℚ) else 0) := by
    intro p'
    rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun p' _ => h2 p')]
  have hA : ∀ p' : Fin r,
      (∑ v : Fin n → Bool, if runFin M p v = p' then (1 : ℚ) else 0) =
        kernelWord M n p p' * 2 ^ n := by
    intro p'
    unfold kernelWord
    rw [div_mul_cancel₀ _ (by positivity : (2 : ℚ) ^ n ≠ 0)]
  have hB : ∀ p' : Fin r,
      (∑ b : Bool, if stepB M b p' = q then (1 : ℚ) else 0) = 2 * M.Pmat p' q :=
    fun p' => sum_stepB M p' q
  have hL : (∑ p' : Fin r, (∑ v : Fin n → Bool, if runFin M p v = p' then (1 : ℚ) else 0) *
        (∑ b : Bool, if stepB M b p' = q then (1 : ℚ) else 0)) =
      (2 ^ n * 2) * ∑ p' : Fin r, kernelWord M n p p' * M.Pmat p' q := by
    calc ∑ p' : Fin r, (∑ v : Fin n → Bool, if runFin M p v = p' then (1 : ℚ) else 0) *
          (∑ b : Bool, if stepB M b p' = q then (1 : ℚ) else 0)
        = ∑ p' : Fin r, (kernelWord M n p p' * 2 ^ n) * (2 * M.Pmat p' q) := by
            refine Finset.sum_congr rfl (fun p' _ => ?_)
            rw [hA p', hB p']
      _ = (2 ^ n * 2) * ∑ p' : Fin r, kernelWord M n p p' * M.Pmat p' q := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun p' _ => ?_)
            ring
  rw [hL, pow_succ, mul_div_cancel_left₀ _ (by positivity : (2 : ℚ) ^ n * 2 ≠ 0)]
  rfl

theorem kernelWord_eq (n : ℕ) (p q : Fin r) :
    kernelWord M n p q = (M.Pmat ^ n) p q := by
  induction n generalizing p q with
  | zero =>
    rw [kernelWord_zero, pow_zero, Matrix.one_apply]
  | succ n ih =>
    rw [kernelWord_succ, pow_succ, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun p' _ => ?_)
    rw [ih]

theorem lagWeight_succ_last (n : ℕ) (p q : Fin r) :
    lagWeight M (n + 1) (Fin.last n) p q =
      ∑ p' : Fin r, kernelWord M n p p' * M.Dmat p' q := by
  unfold lagWeight
  rw [sum_snoc (n := n) (fun u => if runFin M p u = q then signAt u (Fin.last n) else 0)]
  have h1 : ∀ v : Fin n → Bool,
      (∑ b : Bool, if runFin M p (Fin.snoc v b) = q then signAt (Fin.snoc v b) (Fin.last n) else 0) =
      ∑ p' : Fin r, (if runFin M p v = p' then (1 : ℚ) else 0) *
        (∑ b : Bool, (if b then (1 : ℚ) else -1) *
          (if stepB M b p' = q then (1 : ℚ) else 0)) := by
    intro v
    have hb : ∀ b : Bool,
        (if runFin M p (Fin.snoc v b) = q then signAt (Fin.snoc v b) (Fin.last n) else 0) =
        (if b then (1 : ℚ) else -1) * (if stepB M b (runFin M p v) = q then (1 : ℚ) else 0) := by
      intro b
      rw [runFin_snoc]
      have hs : signAt (Fin.snoc v b) (Fin.last n) = if b then (1 : ℚ) else -1 := by
        simp [signAt, Fin.snoc_last]
      rw [hs]
      by_cases hC : stepB M b (runFin M p v) = q <;> simp [hC]
    rw [Finset.sum_congr rfl (fun b _ => hb b)]
    symm
    rw [Finset.sum_eq_single (runFin M p v)]
    · simp
    · intro p' _ hp'
      rw [if_neg (Ne.symm hp')]
      simp
    · intro h
      simp at h
  rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_comm]
  have h2 : ∀ p' : Fin r,
      (∑ v : Fin n → Bool, (if runFin M p v = p' then (1 : ℚ) else 0) *
        (∑ b : Bool, (if b then (1 : ℚ) else -1) *
          (if stepB M b p' = q then (1 : ℚ) else 0))) =
      (∑ v : Fin n → Bool, if runFin M p v = p' then (1 : ℚ) else 0) *
        (∑ b : Bool, (if b then (1 : ℚ) else -1) *
          (if stepB M b p' = q then (1 : ℚ) else 0)) := by
    intro p'
    rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun p' _ => h2 p')]
  have hA : ∀ p' : Fin r,
      (∑ v : Fin n → Bool, if runFin M p v = p' then (1 : ℚ) else 0) =
        kernelWord M n p p' * 2 ^ n := by
    intro p'
    unfold kernelWord
    rw [div_mul_cancel₀ _ (by positivity : (2 : ℚ) ^ n ≠ 0)]
  have hB : ∀ p' : Fin r,
      (∑ b : Bool, (if b then (1 : ℚ) else -1) *
          (if stepB M b p' = q then (1 : ℚ) else 0)) = 2 * M.Dmat p' q :=
    fun p' => sum_sign_stepB M p' q
  have hL : (∑ p' : Fin r, (∑ v : Fin n → Bool, if runFin M p v = p' then (1 : ℚ) else 0) *
        (∑ b : Bool, (if b then (1 : ℚ) else -1) * (if stepB M b p' = q then (1 : ℚ) else 0))) =
      (2 ^ n * 2) * ∑ p' : Fin r, kernelWord M n p p' * M.Dmat p' q := by
    calc ∑ p' : Fin r, (∑ v : Fin n → Bool, if runFin M p v = p' then (1 : ℚ) else 0) *
          (∑ b : Bool, (if b then (1 : ℚ) else -1) * (if stepB M b p' = q then (1 : ℚ) else 0))
        = ∑ p' : Fin r, (kernelWord M n p p' * 2 ^ n) * (2 * M.Dmat p' q) := by
            refine Finset.sum_congr rfl (fun p' _ => ?_)
            rw [hA p', hB p']
      _ = (2 ^ n * 2) * ∑ p' : Fin r, kernelWord M n p p' * M.Dmat p' q := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun p' _ => ?_)
            ring
  rw [hL, pow_succ, mul_div_cancel_left₀ _ (by positivity : (2 : ℚ) ^ n * 2 ≠ 0)]

theorem lagWeight_succ_cast (n : ℕ) (i : Fin n) (p q : Fin r) :
    lagWeight M (n + 1) i.castSucc p q = ∑ p' : Fin r, lagWeight M n i p p' * M.Pmat p' q := by
  unfold lagWeight
  rw [sum_snoc (n := n) (fun u => if runFin M p u = q then signAt u i.castSucc else 0)]
  have h1 : ∀ v : Fin n → Bool,
      (∑ b : Bool, if runFin M p (Fin.snoc v b) = q then signAt (Fin.snoc v b) i.castSucc else 0) =
      ∑ p' : Fin r, (if runFin M p v = p' then signAt v i else 0) *
        (∑ b : Bool, if stepB M b p' = q then (1 : ℚ) else 0) := by
    intro v
    have hb : ∀ b : Bool,
        (if runFin M p (Fin.snoc v b) = q then signAt (Fin.snoc v b) i.castSucc else 0) =
        signAt v i * (if stepB M b (runFin M p v) = q then (1 : ℚ) else 0) := by
      intro b
      rw [runFin_snoc]
      have hs : signAt (Fin.snoc v b) i.castSucc = signAt v i := by
        simp [signAt, Fin.snoc_castSucc]
      rw [hs]
      by_cases hC : stepB M b (runFin M p v) = q <;> simp [hC]
    rw [Finset.sum_congr rfl (fun b _ => hb b), ← Finset.mul_sum]
    symm
    rw [Finset.sum_eq_single (runFin M p v)]
    · simp
    · intro p' _ hp'
      rw [if_neg (Ne.symm hp')]
      simp
    · intro h
      simp at h
  rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_comm]
  have h2 : ∀ p' : Fin r,
      (∑ v : Fin n → Bool, (if runFin M p v = p' then signAt v i else 0) *
        (∑ b : Bool, if stepB M b p' = q then (1 : ℚ) else 0)) =
      (∑ v : Fin n → Bool, if runFin M p v = p' then signAt v i else 0) *
        (∑ b : Bool, if stepB M b p' = q then (1 : ℚ) else 0) := by
    intro p'
    rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun p' _ => h2 p')]
  have hA : ∀ p' : Fin r,
      (∑ v : Fin n → Bool, if runFin M p v = p' then signAt v i else 0) =
        lagWeight M n i p p' * 2 ^ n := by
    intro p'
    unfold lagWeight
    rw [div_mul_cancel₀ _ (by positivity : (2 : ℚ) ^ n ≠ 0)]
  have hB : ∀ p' : Fin r,
      (∑ b : Bool, if stepB M b p' = q then (1 : ℚ) else 0) = 2 * M.Pmat p' q :=
    fun p' => sum_stepB M p' q
  have hL : (∑ p' : Fin r, (∑ v : Fin n → Bool, if runFin M p v = p' then signAt v i else 0) *
        (∑ b : Bool, if stepB M b p' = q then (1 : ℚ) else 0)) =
      (2 ^ n * 2) * ∑ p' : Fin r, lagWeight M n i p p' * M.Pmat p' q := by
    calc ∑ p' : Fin r, (∑ v : Fin n → Bool, if runFin M p v = p' then signAt v i else 0) *
          (∑ b : Bool, if stepB M b p' = q then (1 : ℚ) else 0)
        = ∑ p' : Fin r, (lagWeight M n i p p' * 2 ^ n) * (2 * M.Pmat p' q) := by
            refine Finset.sum_congr rfl (fun p' _ => ?_)
            rw [hA p', hB p']
      _ = (2 ^ n * 2) * ∑ p' : Fin r, lagWeight M n i p p' * M.Pmat p' q := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun p' _ => ?_)
            ring
  rw [hL, pow_succ, mul_div_cancel_left₀ _ (by positivity : (2 : ℚ) ^ n * 2 ≠ 0)]
  rfl

theorem lagWeight_eq (n : ℕ) (i : Fin n) (p q : Fin r) :
    lagWeight M n i p q =
      ((M.Pmat ^ i.val) * M.Dmat * (M.Pmat ^ (n - 1 - i.val))) p q := by
  induction n generalizing p q with
  | zero => exact i.elim0
  | succ n ih =>
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · rw [lagWeight_succ_cast]
      have hsum : (∑ p' : Fin r, lagWeight M n j p p' * M.Pmat p' q) =
          ∑ p' : Fin r, ((M.Pmat ^ j.val) * M.Dmat * (M.Pmat ^ (n - 1 - j.val))) p p' *
            M.Pmat p' q := by
        refine Finset.sum_congr rfl (fun p' _ => ?_)
        rw [ih j p p']
      rw [hsum, ← Matrix.mul_apply, Matrix.mul_assoc, ← pow_succ,
        show n - 1 - j.val + 1 = n - j.val by omega]
      simp only [Fin.val_castSucc]
      rw [show n + 1 - 1 - j.val = n - j.val by omega]
    · rw [lagWeight_succ_last]
      simp only [kernelWord_eq]
      have hsum : (∑ p' : Fin r, (M.Pmat ^ n) p p' * M.Dmat p' q) =
          ((M.Pmat ^ n) * M.Dmat) p q := by
        rw [Matrix.mul_apply]
      rw [hsum]
      rw [Fin.val_last, show n + 1 - 1 - n = 0 by omega, pow_zero, Matrix.mul_one]

end MachinePath

section MachineBridge

open MathlibEnv.V6R21.Machine

variable {r : ℕ} (M : Machine r)

theorem vecMul_pow_of_stationary {π : Fin r → ℚ} (hstat : M.IsStationary π) (n : ℕ) :
    Matrix.vecMul π (M.Pmat ^ n) = π := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih]
    funext q
    rw [Matrix.vecMul_apply_eq_sum]
    exact hstat.2.2 q

theorem uVec_eq_vecMul_D (π : Fin r → ℚ) :
    M.uVec π = Matrix.vecMul π M.Dmat := by
  funext q
  rw [Matrix.vecMul_apply_eq_sum]
  rfl

theorem sum_pi_kernel {π : Fin r → ℚ} (hstat : M.IsStationary π) (n : ℕ) (q : Fin r) :
    ∑ p : Fin r, π p * kernelWord M n p q = π q := by
  have h1 : ∀ p : Fin r, π p * kernelWord M n p q = π p * (M.Pmat ^ n) p q := by
    intro p
    rw [kernelWord_eq]
  rw [Finset.sum_congr rfl (fun p _ => h1 p)]
  have h2 : (∑ p : Fin r, π p * (M.Pmat ^ n) p q) = Matrix.vecMul π (M.Pmat ^ n) q := by
    rw [Matrix.vecMul_apply_eq_sum]
  rw [h2, vecMul_pow_of_stationary M hstat n]

theorem sum_pi_lagWeight {π : Fin r → ℚ} (hstat : M.IsStationary π) (n : ℕ) (i : Fin n)
    (q : Fin r) :
    ∑ p : Fin r, π p * lagWeight M n i p q = iterVec M π (n - 1 - i.val) q := by
  have h1 : ∀ p : Fin r, π p * lagWeight M n i p q =
      π p * ((M.Pmat ^ i.val) * M.Dmat * (M.Pmat ^ (n - 1 - i.val))) p q := by
    intro p
    rw [lagWeight_eq]
  rw [Finset.sum_congr rfl (fun p _ => h1 p)]
  set A : Matrix (Fin r) (Fin r) ℚ := (M.Pmat ^ i.val) * M.Dmat * (M.Pmat ^ (n - 1 - i.val))
  have h2 : (∑ p : Fin r, π p * A p q) = Matrix.vecMul π A q := by
    rw [Matrix.vecMul_apply_eq_sum]
  rw [h2]
  have hA : A = (M.Pmat ^ i.val * M.Dmat) * (M.Pmat ^ (n - 1 - i.val)) := rfl
  rw [hA, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
    vecMul_pow_of_stationary M hstat i.val, ← uVec_eq_vecMul_D M π, vecMul_pow_eq_iterVec]

theorem abs_lagWeight_le_kernelWord (n : ℕ) (i : Fin n) (p q : Fin r) :
    |lagWeight M n i p q| ≤ kernelWord M n p q := by
  unfold lagWeight kernelWord
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℚ) ≤ 2 ^ n)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc |∑ u : Fin n → Bool, if runFin M p u = q then signAt u i else 0|
      ≤ ∑ u : Fin n → Bool, |if runFin M p u = q then signAt u i else 0| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u : Fin n → Bool, (if runFin M p u = q then (1 : ℚ) else 0) := by
        refine Finset.sum_le_sum (fun u _ => ?_)
        by_cases hh : runFin M p u = q
        · rw [if_pos hh, if_pos hh]
          rw [abs_le]
          constructor <;> (by_cases hu : u i <;> simp [signAt, hu])
        · rw [if_neg hh, if_neg hh, abs_zero]

theorem abs_iterVec_le_pi {π : Fin r → ℚ} (hstat : M.IsStationary π) (hpos : ∀ q, 0 < π q)
    (k : ℕ) (q : Fin r) : |iterVec M π k q| ≤ π q := by
  have h1 : iterVec M π k q = ∑ p : Fin r, π p * lagWeight M (k + 1) (0 : Fin (k + 1)) p q := by
    have h := sum_pi_lagWeight M hstat (k + 1) 0 q
    rw [show k + 1 - 1 - (0 : Fin (k + 1)).val = k by simp] at h
    exact h.symm
  rw [h1]
  calc |∑ p : Fin r, π p * lagWeight M (k + 1) (0 : Fin (k + 1)) p q|
      ≤ ∑ p : Fin r, |π p * lagWeight M (k + 1) (0 : Fin (k + 1)) p q| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : Fin r, π p * kernelWord M (k + 1) p q := by
        refine Finset.sum_le_sum (fun p _ => ?_)
        rw [abs_mul, abs_of_nonneg (le_of_lt (hpos p))]
        exact mul_le_mul_of_nonneg_left (abs_lagWeight_le_kernelWord M (k + 1) 0 p q) (le_of_lt (hpos p))
    _ = π q := sum_pi_kernel M hstat (k + 1) q

/-- 每个滞后得分不超过 1：`Λ(m) ≤ ∑ π = 1`。 -/
theorem lamM_le_one {π : Fin r → ℚ} (hstat : M.IsStationary π) (hpos : ∀ q, 0 < π q)
    (m : ℕ) : M.lamM π m ≤ 1 := by
  rw [lamM_eq_iterVec]
  unfold wNormSq
  have hz : ∀ q : Fin r, (iterVec M π (m - 1) q) ^ 2 / π q ≤ π q := by
    intro q
    have hposq : 0 < π q := hpos q
    rw [div_le_iff₀ hposq]
    have habs := abs_iterVec_le_pi M hstat hpos (m - 1) q
    have hsq : (iterVec M π (m - 1) q) ^ 2 ≤ (π q) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    nlinarith [hposq]
  calc ∑ q : Fin r, (iterVec M π (m - 1) q) ^ 2 / π q
      ≤ ∑ q : Fin r, π q := Finset.sum_le_sum (fun q _ => hz q)
    _ = 1 := hstat.2.1

end MachineBridge

section RateUpper

open MathlibEnv.V6R21.Machine

/-- **窗口上界（机检、无条件）**：同一台 `r` 态机、同一正平稳律 `π`，任意窗口长 `h ≥ 1`，
`h · g((1/h) ∑_{m=1}^h Λ(m)) ≤ ln r`。 -/
theorem rate_window_upper {r : ℕ} (hr : 1 ≤ r) (M : Machine r) (π : Fin r → ℚ)
    (hstat : M.IsStationary π) (hpos : ∀ q, 0 < π q) (h : ℕ) (hh : 1 ≤ h) :
    (h : ℝ) * g ((1 / (h : ℝ)) * ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ)) ≤
      Real.log r := by
  set Ω := Fin r × (Fin h → Bool) with hΩ
  set P : Ω → ℝ := fun ω => (π ω.1 : ℝ) * (1 / 2 : ℝ) ^ h with hP_def
  set qmap : Ω → Fin r := fun ω => runFin M ω.1 ω.2 with hqmap
  set X : Fin h → Ω → Bool := fun m ω => ω.2 (Fin.rev m) with hX
  have hπcast : (∑ p : Fin r, (π p : ℝ)) = 1 := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) hstat.2.1
    have hcast : ((∑ p : Fin r, π p : ℚ) : ℝ) = ∑ p : Fin r, (π p : ℝ) := by
      push_cast
      rfl
    rw [hcast] at h
    simpa using h
  have hP : IsPMF P := by
    refine ⟨?_, ?_⟩
    · rintro ⟨p, u⟩
      exact mul_nonneg (by exact_mod_cast (hpos p).le) (by positivity)
    · rw [Fintype.sum_prod_type]
      have hinner : ∀ p : Fin r,
          (∑ u : Fin h → Bool, (π p : ℝ) * (1 / 2 : ℝ) ^ h) = (π p : ℝ) := by
        intro p
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul]
        push_cast
        have hpow : ((2 : ℝ) ^ h) * (1 / 2 : ℝ) ^ h = 1 := by
          rw [← mul_pow]
          norm_num
        calc ((2 : ℝ) ^ h) * ((π p : ℝ) * (1 / 2) ^ h)
            = (π p : ℝ) * (((2 : ℝ) ^ h) * (1 / 2) ^ h) := by ring
          _ = (π p : ℝ) := by rw [hpow, mul_one]
      rw [Finset.sum_congr rfl (fun p _ => hinner p)]
      exact hπcast
  have huniform : ∀ w : Fin h → Bool,
      (∑ ω : Ω, if (∀ m, X m ω = w m) then P ω else 0) = (1 / 2 : ℝ) ^ h := by
    intro w
    rw [Fintype.sum_prod_type]
    have hinner : ∀ p : Fin r,
        (∑ u : Fin h → Bool, (if (∀ m, u (Fin.rev m) = w m) then (π p : ℝ) * (1 / 2 : ℝ) ^ h else 0)) =
          (π p : ℝ) * (1 / 2 : ℝ) ^ h := by
      intro p
      have hcond : ∀ u : Fin h → Bool, (∀ m, u (Fin.rev m) = w m) ↔ u = fun m => w (Fin.rev m) := by
        intro u
        constructor
        · intro hu
          funext j
          have := hu (Fin.rev j)
          simpa [Fin.rev_rev] using this
        · intro hu m
          rw [hu]
          simp [Fin.rev_rev]
      have h1 : ∀ u : Fin h → Bool,
          (if (∀ m, u (Fin.rev m) = w m) then (π p : ℝ) * (1 / 2 : ℝ) ^ h else 0) =
            if u = (fun m => w (Fin.rev m)) then (π p : ℝ) * (1 / 2 : ℝ) ^ h else 0 := by
        intro u
        by_cases hc : (∀ m, u (Fin.rev m) = w m)
        · rw [if_pos hc, if_pos ((hcond u).mp hc)]
        · rw [if_neg hc, if_neg (fun hh => hc ((hcond u).mpr hh))]
      rw [Finset.sum_congr rfl (fun u _ => h1 u), Finset.sum_ite_eq']
      simp
    rw [Finset.sum_congr rfl (fun p _ => hinner p)]
    rw [← Finset.sum_mul, hπcast, one_mul]
  have hqProb : ∀ x : Fin r, qProb P qmap x = (π x : ℝ) := by
    intro x
    unfold qProb
    rw [Fintype.sum_prod_type]
    have hinner : ∀ p : Fin r,
        (∑ u : Fin h → Bool, if runFin M p u = x then (π p : ℝ) * (1 / 2 : ℝ) ^ h else 0) =
          (π p : ℝ) * (kernelWord M h p x : ℝ) := by
      intro p
      have h1 : ∀ u : Fin h → Bool,
          (if runFin M p u = x then (π p : ℝ) * (1 / 2 : ℝ) ^ h else 0) =
            (if runFin M p u = x then (1 : ℝ) else 0) * ((π p : ℝ) * (1 / 2 : ℝ) ^ h) := by
        intro u
        by_cases hh : runFin M p u = x <;> simp [hh]
      rw [Finset.sum_congr rfl (fun u _ => h1 u), ← Finset.sum_mul]
      have hcast : ((∑ u : Fin h → Bool, if runFin M p u = x then (1 : ℚ) else 0 : ℚ) : ℝ) =
          ∑ u : Fin h → Bool, if runFin M p u = x then (1 : ℝ) else 0 := by
        push_cast
        refine Finset.sum_congr rfl (fun u _ => ?_)
        split_ifs <;> norm_num
      have hkw : (kernelWord M h p x : ℝ) * (2 : ℝ) ^ h =
          ∑ u : Fin h → Bool, if runFin M p u = x then (1 : ℝ) else 0 := by
        rw [← hcast]
        unfold kernelWord
        have h2 : ((2 : ℚ) ^ h : ℝ) = (2 : ℝ) ^ h := by push_cast; rfl
        rw [Rat.cast_div, Rat.cast_pow, h2]
        have hne : (2 : ℝ) ^ h ≠ 0 := by positivity
        field_simp
      rw [← hkw]
      have hpow : (2 : ℝ) ^ h * (1 / 2 : ℝ) ^ h = 1 := by
        rw [← mul_pow]
        norm_num
      calc (kernelWord M h p x : ℝ) * (2 : ℝ) ^ h * ((π p : ℝ) * (1 / 2 : ℝ) ^ h)
          = (π p : ℝ) * (kernelWord M h p x : ℝ) * ((2 : ℝ) ^ h * (1 / 2 : ℝ) ^ h) := by ring
        _ = (π p : ℝ) * (kernelWord M h p x : ℝ) := by rw [hpow, mul_one]
    rw [Finset.sum_congr rfl (fun p _ => hinner p)]
    have hcast2 : (∑ p : Fin r, (π p : ℝ) * (kernelWord M h p x : ℝ)) =
        ((∑ p : Fin r, π p * kernelWord M h p x : ℚ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl (fun p _ => ?_)
      ring
    rw [hcast2, sum_pi_kernel M hstat h x]
  have hqne : ∀ x : Fin r, qProb P qmap x ≠ 0 := by
    intro x
    rw [hqProb x]
    have hposR : (0 : ℝ) < (π x : ℝ) := by exact_mod_cast hpos x
    exact ne_of_gt hposR
  have hcondSign : ∀ (m : Fin h) (x : Fin r),
      condSign P qmap (X m) x = ((iterVec M π m.val x : ℚ) : ℝ) / (π x : ℝ) := by
    intro m x
    have hqposR : (0 : ℝ) < (π x : ℝ) := by exact_mod_cast hpos x
    have hnum : (∑ ω : Ω, if qmap ω = x then P ω * (if X m ω then (1 : ℝ) else -1) else 0) =
        ((iterVec M π m.val x : ℚ) : ℝ) := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ p : Fin r,
          (∑ u : Fin h → Bool, if runFin M p u = x then
              ((π p : ℝ) * (1 / 2 : ℝ) ^ h) * (if u (Fin.rev m) then (1 : ℝ) else -1) else 0) =
            (π p : ℝ) * (lagWeight M h (Fin.rev m) p x : ℝ) := by
        intro p
        have h1 : ∀ u : Fin h → Bool,
            (if runFin M p u = x then ((π p : ℝ) * (1 / 2 : ℝ) ^ h) *
                (if u (Fin.rev m) then (1 : ℝ) else -1) else 0) =
              ((π p : ℝ) * (1 / 2 : ℝ) ^ h) *
                (if runFin M p u = x then (signAt u (Fin.rev m) : ℝ) else 0) := by
          intro u
          by_cases hh : runFin M p u = x
          · rw [if_pos hh, if_pos hh]
            simp only [signAt]
            by_cases hu : u (Fin.rev m) <;> simp [hu]
          · rw [if_neg hh, if_neg hh, mul_zero]
        rw [Finset.sum_congr rfl (fun u _ => h1 u), ← Finset.mul_sum]
        have hcast : ((∑ u : Fin h → Bool, if runFin M p u = x then signAt u (Fin.rev m) else 0 : ℚ) : ℝ) =
            ∑ u : Fin h → Bool, if runFin M p u = x then (signAt u (Fin.rev m) : ℝ) else 0 := by
          push_cast
          refine Finset.sum_congr rfl (fun u _ => ?_)
          by_cases hh : runFin M p u = x <;> simp [hh]
        have hlw : (lagWeight M h (Fin.rev m) p x : ℝ) * (2 : ℝ) ^ h =
            ∑ u : Fin h → Bool, if runFin M p u = x then (signAt u (Fin.rev m) : ℝ) else 0 := by
          rw [← hcast]
          unfold lagWeight
          have h2 : ((2 : ℚ) ^ h : ℝ) = (2 : ℝ) ^ h := by push_cast; rfl
          rw [Rat.cast_div, Rat.cast_pow, h2]
          have hne : (2 : ℝ) ^ h ≠ 0 := by positivity
          field_simp
        rw [← hlw]
        have hpow : (2 : ℝ) ^ h * (1 / 2 : ℝ) ^ h = 1 := by
          rw [← mul_pow]
          norm_num
        calc ((π p : ℝ) * (1 / 2 : ℝ) ^ h) * ((lagWeight M h (Fin.rev m) p x : ℝ) * (2 : ℝ) ^ h)
            = (π p : ℝ) * (lagWeight M h (Fin.rev m) p x : ℝ) * ((2 : ℝ) ^ h * (1 / 2 : ℝ) ^ h) := by ring
          _ = (π p : ℝ) * (lagWeight M h (Fin.rev m) p x : ℝ) := by rw [hpow, mul_one]
      rw [Finset.sum_congr rfl (fun p _ => hinner p)]
      have hcast2 : (∑ p : Fin r, (π p : ℝ) * (lagWeight M h (Fin.rev m) p x : ℝ)) =
          ((∑ p : Fin r, π p * lagWeight M h (Fin.rev m) p x : ℚ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl (fun p _ => ?_)
        ring
      rw [hcast2, sum_pi_lagWeight M hstat h (Fin.rev m) x]
      have hrev : h - 1 - (Fin.rev m).val = m.val := by
        rw [Fin.val_rev]
        omega
      rw [hrev]
    unfold condSign
    rw [hnum, hqProb x]
  have hterm : ∀ (m : Fin h) (x : Fin r),
      qProb P qmap x * condSign P qmap (X m) x ^ 2 =
        ((iterVec M π m.val x ^ 2 / π x : ℚ) : ℝ) := by
    intro m x
    rw [hqProb x, hcondSign m x]
    have hposR : (0 : ℝ) < (π x : ℝ) := by exact_mod_cast hpos x
    rw [Rat.cast_div, Rat.cast_pow]
    field_simp
  have hsum : ∑ m : Fin h, ∑ x : Fin r, qProb P qmap x * condSign P qmap (X m) x ^ 2 =
      ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (M.lamM π (i + 1) : ℝ)) h]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have hcastF : ((∑ x : Fin r, (iterVec M π m.val x ^ 2 / π x : ℚ) : ℚ) : ℝ) =
        ∑ x : Fin r, ((iterVec M π m.val x ^ 2 / π x : ℚ) : ℝ) := by
      push_cast
      rfl
    calc ∑ x : Fin r, qProb P qmap x * condSign P qmap (X m) x ^ 2
        = ∑ x : Fin r, ((iterVec M π m.val x ^ 2 / π x : ℚ) : ℝ) :=
          Finset.sum_congr rfl (fun x _ => by simpa using hterm m x)
      _ = ((∑ x : Fin r, (iterVec M π m.val x ^ 2 / π x : ℚ) : ℚ) : ℝ) := hcastF.symm
      _ = (M.lamM π (m.val + 1) : ℝ) := by
          rw [lamM_eq_iterVec, wNormSq_unfold, show m.val + 1 - 1 = m.val by omega]
  have hmain := finite_window_entropy_bound hh P hP qmap X huniform
  rw [Fintype.card_fin, hsum] at hmain
  exact hmain

/-- 窗口和上界：`∑_{m=1}^h Λ(m) ≤ 2 ln r`。 -/
theorem rate_window_sum_le {r : ℕ} (hr : 1 ≤ r) (M : Machine r) (π : Fin r → ℚ)
    (hstat : M.IsStationary π) (hpos : ∀ q, 0 < π q) (h : ℕ) (hh : 1 ≤ h) :
    ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) ≤ 2 * Real.log r := by
  have h0 := rate_window_upper hr M π hstat hpos h hh
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hS0 : 0 ≤ ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) := by
    refine Finset.sum_nonneg (fun i _ => ?_)
    have hpos' : (0 : ℚ) ≤ M.lamM π (i + 1) := by
      rw [lamM_eq_iterVec]
      unfold wNormSq
      refine Finset.sum_nonneg (fun q _ => ?_)
      exact div_nonneg (sq_nonneg _) (le_of_lt (hpos q))
    exact_mod_cast hpos'
  have hS1 : ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) ≤ (h : ℝ) := by
    calc ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ)
        ≤ ∑ _i ∈ Finset.range h, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have hle : M.lamM π (i + 1) ≤ 1 := lamM_le_one M hstat hpos (i + 1)
          exact_mod_cast hle
      _ = (h : ℝ) := by simp
  have hA0 : 0 ≤ (1 / (h : ℝ)) * ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) :=
    mul_nonneg (by positivity) hS0
  have hA1 : (1 / (h : ℝ)) * ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul]
    exact (div_le_one hhpos).mpr hS1
  have hg := g_ge_half hA0 hA1
  have hmul := mul_le_mul_of_nonneg_left hg hhpos.le
  have heq : (h : ℝ) * (((1 / (h : ℝ)) * ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ)) / 2) =
      (1 / 2 : ℝ) * ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) := by
    have hhne : (h : ℝ) ≠ 0 := hhpos.ne'
    field_simp
  have h1 : (1 / 2 : ℝ) * ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) ≤ Real.log r := by
    rw [← heq]
    exact le_trans hmul h0
  linarith

end RateUpper

/-! ## 四、`C(r)` 与上界 `C(r) ≤ 2 ln r` -/

section RateC

/-- `C(r)`：状态数不超过 `r`、强连通、具有严格正平稳律的机器的所有有限窗口得分和的上确界。 -/
noncomputable def rateC (r : ℕ) : ℝ :=
  sSup { x : ℝ | ∃ (r' : ℕ) (M : Machine r') (π : Fin r' → ℚ),
    r' ≤ r ∧ M.StronglyConnected ∧ M.IsStationary π ∧ (∀ q, 0 < π q) ∧
      ∃ h : ℕ, x = ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) }

/-- 单状态机（同时保证 `rateC` 的定义集非空）。 -/
def oneMachine : Machine 1 := ⟨fun _ => 0, fun _ => 0⟩

theorem oneMachine_stronglyConnected : oneMachine.StronglyConnected := by
  intro i j
  have hij : i = j := Subsingleton.elim i j
  subst hij
  exact Relation.ReflTransGen.refl

theorem oneMachine_isStationary : oneMachine.IsStationary (fun _ : Fin 1 => (1 : ℚ)) := by
  refine ⟨fun i => by norm_num, by simp, fun j => ?_⟩
  fin_cases j
  simp [MathlibEnv.V6R21.Machine.Pmat_unfold, MathlibEnv.V6R21.Machine.Tmat_unfold,
    oneMachine]

/-- **`C(r) ≤ 2 ln r`**（`r ≥ 1`，无条件机检）。 -/
theorem rateC_le_two_log {r : ℕ} (hr : 1 ≤ r) : rateC r ≤ 2 * Real.log r := by
  refine csSup_le ?_ ?_
  · -- 非空：1 状态机 + 窗口长 0
    refine ⟨0, 1, oneMachine, fun _ => 1, hr, oneMachine_stronglyConnected,
      oneMachine_isStationary, fun q => by norm_num, 0, ?_⟩
    simp
  · rintro x ⟨r', M, π, hr', hsc, hstat, hpos, h, rfl⟩
    have hr'1 : 1 ≤ r' := by
      by_contra hlt
      have h0 : r' = 0 := by omega
      subst h0
      have hsum := hstat.2.1
      simp at hsum
    rcases Nat.eq_zero_or_pos h with h0 | hpos'
    · subst h0
      have hlog : 0 ≤ Real.log r := by
        apply Real.log_nonneg
        exact_mod_cast hr
      simp
      linarith
    · have h1 := rate_window_sum_le hr'1 M π hstat hpos h hpos'
      have hrr : Real.log (r' : ℝ) ≤ Real.log r := by
        apply Real.log_le_log
        · exact_mod_cast hr'1
        · exact_mod_cast hr'
      have h2 : 2 * Real.log (r' : ℝ) ≤ 2 * Real.log r := by linarith
      exact le_trans h1 h2

end RateC

/-! ## 附：分块机（题书 §2 / 节点 3 确定性部分；`RateBlock` 子命名空间 + 根 `alias`）

来源：`draft/block_merged_v4.lean`（`rate` 第二轮：green `block_machine.lean` + 封块前驱求和 + 平稳 + 强连通 + 相位下界 + 读头 upTo 准则 + 读头两条递推）。
已机检（均无占位、公理白名单）：定义/转移/状态数、`blockPi` 与求和、前驱、**`blockIsStationary`**、
**`blockStronglyConnected`**、**`blockPhase_lower`**、**读头准则 upTo 版**（`lamM_eq_of_readhead_upTo` /
`lamM_eq_of_readheadQ_upTo` / `blockLamM_eq_upTo`；`hstep` 只需 `m < K*n`）、**`blockHead_QU`**、
**`blockHead_QAdvance`**（`m < K*n` 版）、**条件主定理 `rate_block_lower_cond`**、**`rate_block_lower_of_readhead`**、
以及**无假设分块机下界 `rate_block_lower`**（`∃ R=k^K(2^n−1), M, π`；`StronglyConnected ∧ IsStationary ∧ 0<π ∧ ∀1≤m≤h, W(f)/n ≤ lamM π m`，仅范围条件 `h≤K*n`）。
读头准则采用 upTo 版：`hstep` 只需 `m<K*n`（足以得 `1≤m≤K*n`）；旧全 `m` 版本轮未 Lean 化（独立穷举显示为真，非假）。窗口条件为 `h≤K*n`。 -/

namespace RateBlock

/-! ## 一、状态类型与转移 -/

section Defs

variable {n k K : ℕ}

/-- 未完成块的前缀：长度 `j : Fin n`，词按旧→新。 -/
abbrev Prefix (n : ℕ) := Σ j : Fin n, (Fin j.val → Bool)

/-- 分块机状态：标签队列 `Fin K → Fin k`（`0` 最新、`K-1` 最老）乘前缀。 -/
abbrev BlockQ (n k K : ℕ) := (Fin K → Fin k) × Prefix n

/-- 空前缀（`n ≥ 1`）。 -/
def emptyPrefix (hn : 1 ≤ n) : Prefix n :=
  ⟨⟨0, by omega⟩, fun i => Fin.elim0 i⟩

/-- 队首压入新标签 `x`：新标签下标 `0`，旧 `a i` 移到 `i+1`，旧最老被丢弃。 -/
def pushQueue (a : Fin K → Fin k) (x : Fin k) : Fin K → Fin k :=
  fun i => if h : i.val = 0 then x else a ⟨i.val - 1, by have := i.isLt; omega⟩

@[simp] theorem pushQueue_apply_zero (a : Fin K → Fin k) (x : Fin k) {i : Fin K}
    (hi : i.val = 0) : pushQueue a x i = x := by
  simp [pushQueue, hi]

theorem pushQueue_apply_pos (a : Fin K → Fin k) (x : Fin k) {i : Fin K}
    (hi : i.val ≠ 0) : pushQueue a x i = a ⟨i.val - 1, by have := i.isLt; omega⟩ := by
  simp [pushQueue, hi]

/-- 封块时的长度 `n` 词：前缀 `w : Fin j → Bool` 后追加 `b`，其余位置填 `b`。 -/
def sealWordFrom {j : ℕ} (w : Fin j → Bool) (b : Bool) (i : Fin n) : Bool :=
  if h : i.val < j then w ⟨i.val, h⟩ else b

/-- 一步转移。`j+1<n` 时追加；`j+1=n` 时封块、压队首、清空前缀。 -/
def step (f : (Fin n → Bool) → Fin k) (b : Bool) : BlockQ n k K → BlockQ n k K
  | (a, ⟨j, w⟩) =>
    if h : j.val + 1 < n then
      (a, ⟨⟨j.val + 1, h⟩, Fin.snoc w b⟩)
    else
      (pushQueue a (f (sealWordFrom (n := n) w b)), ⟨⟨0, by omega⟩, fun i => Fin.elim0 i⟩)

/-- 输入 `false` 的后继。 -/
def step0 (f : (Fin n → Bool) → Fin k) : BlockQ n k K → BlockQ n k K := step f false

/-- 输入 `true` 的后继。 -/
def step1 (f : (Fin n → Bool) → Fin k) : BlockQ n k K → BlockQ n k K := step f true

/-! ## 二、标签计数、条件均值与读头 -/

/-- 标签 `a` 的原像个数。 -/
def fiberCard (f : (Fin n → Bool) → Fin k) (a : Fin k) : ℕ :=
  Fintype.card {x : Fin n → Bool // f x = a}

/-- `p_a = #{x : f x = a} / 2^n`。 -/
def pOf (f : (Fin n → Bool) → Fin k) (a : Fin k) : ℚ :=
  (fiberCard f a : ℚ) / 2 ^ n

/-- 字 `x` 第 `i` 位的正负号（`true ↦ 1`，`false ↦ −1`）。 -/
def signWord {m : ℕ} (x : Fin m → Bool) (i : Fin m) : ℚ := if x i then 1 else -1

/-- 给定标签 `f x = a` 时坐标 `i` 的条件均值 `E[sign(X_i) | f(X) = a]`。 -/
def condMean (f : (Fin n → Bool) → Fin k) (a : Fin k) (i : Fin n) : ℚ :=
  (∑ x : Fin n → Bool, if f x = a then signWord x i else 0) / (fiberCard f a : ℚ)

/-- 坐标 `i` 的静态得分 `w_i = ∑_a p_a * condMean a i ^ 2`。 -/
def wCoord (f : (Fin n → Bool) → Fin k) (i : Fin n) : ℚ :=
  ∑ a : Fin k, pOf f a * (condMean f a i) ^ 2

/-- 整块静态总分 `W(f) = ∑_i w_i`。 -/
def blockW (f : (Fin n → Bool) → Fin k) : ℚ :=
  ∑ i : Fin n, wCoord f i

/-- 读头（`m ≥ 1`；`m = 0` 时按 `0` 处理）。 -/
def blockHead (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (m : ℕ) :
    BlockQ n k K → ℚ
  | (a, ⟨j, w⟩) =>
    if h1 : 1 ≤ m ∧ m ≤ j.val then
      signWord w ⟨j.val - m, by omega⟩
    else if h2 : 1 ≤ m - j.val ∧ m - j.val ≤ K * n then
      condMean f (a ⟨(m - j.val - 1) / n, by
        obtain ⟨hs1, hs2⟩ := h2
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < n)]
        omega⟩)
        ⟨n - 1 - (m - j.val - 1) % n, by
        obtain ⟨hs1, hs2⟩ := h2
        have := Nat.mod_lt (m - j.val - 1) (by omega : 0 < n)
        omega⟩
    else 0

/-! ## 三、基数与状态数 -/

theorem card_prefix_fiber (j : Fin n) :
    Fintype.card (Fin j.val → Bool) = 2 ^ j.val := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

theorem sum_two_pow_fin (n : ℕ) : (∑ j : Fin n, 2 ^ j.val) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, pow_succ]
    omega

theorem card_prefix (n : ℕ) : Fintype.card (Prefix n) = 2 ^ n - 1 := by
  unfold Prefix
  rw [Fintype.card_sigma]
  simp only [card_prefix_fiber]
  exact sum_two_pow_fin n

theorem card_queue (k K : ℕ) : Fintype.card (Fin K → Fin k) = k ^ K := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

theorem card_blockQ (n k K : ℕ) :
    Fintype.card (BlockQ n k K) = k ^ K * (2 ^ n - 1) := by
  unfold BlockQ
  rw [Fintype.card_prod, card_queue, card_prefix]

/-! ## 四、`p_a` 与 `blockPi` 的基本性质 -/

/-- `p_a` 非负。 -/
theorem pOf_nonneg (f : (Fin n → Bool) → Fin k) (a : Fin k) : 0 ≤ pOf f a := by
  unfold pOf
  positivity

/-- 满射时 `p_a > 0`。 -/
theorem pOf_pos {f : (Fin n → Bool) → Fin k} (hf : Function.Surjective f) (a : Fin k) :
    0 < pOf f a := by
  unfold pOf
  have hcard : 0 < fiberCard f a := by
    obtain ⟨x, hx⟩ := hf a
    unfold fiberCard
    exact Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
  have hcardq : (0 : ℚ) < (fiberCard f a : ℚ) := by exact_mod_cast hcard
  positivity

/-- `∑_a p_a = 1`。 -/
theorem sum_pOf (f : (Fin n → Bool) → Fin k) : (∑ a : Fin k, pOf f a) = 1 := by
  unfold pOf fiberCard
  rw [← Finset.sum_div]
  have hfibnat : (∑ a : Fin k, Fintype.card {x : Fin n → Bool // f x = a})
      = Fintype.card (Fin n → Bool) := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr
      { toFun := fun p => p.2.1
        invFun := fun x => ⟨f x, x, rfl⟩
        left_inv := fun p => by
          obtain ⟨a, x, hx⟩ := p
          subst hx
          rfl
        right_inv := fun x => rfl }
  have hfib : (∑ a : Fin k, ((Fintype.card {x : Fin n → Bool // f x = a} : ℕ) : ℚ))
      = ((Fintype.card (Fin n → Bool) : ℕ) : ℚ) := by
    exact_mod_cast hfibnat
  rw [hfib, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  norm_num

/-- 平稳权：`π(a, ⟨j,w⟩) = 2^{-j}/n * ∏_i p_{a_i}`。 -/
def blockPi (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (q : BlockQ n k K) : ℚ :=
  ((2 : ℚ) ^ q.2.1.val)⁻¹ / (n : ℚ) * ∏ i : Fin K, pOf f (q.1 i)

theorem blockPi_pos {f : (Fin n → Bool) → Fin k} (hn : 1 ≤ n) (hf : Function.Surjective f)
    (q : BlockQ n k K) : 0 < blockPi f hn q := by
  unfold blockPi
  have h1 : (0 : ℚ) < ((2 : ℚ) ^ q.2.1.val)⁻¹ := by positivity
  have h2 : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have h3 : (0 : ℚ) < ∏ i : Fin K, pOf f (q.1 i) :=
    Finset.prod_pos (fun i _ => pOf_pos hf (q.1 i))
  positivity

theorem blockPi_nonneg {f : (Fin n → Bool) → Fin k} (hn : 1 ≤ n) (hf : Function.Surjective f)
    (q : BlockQ n k K) : 0 ≤ blockPi f hn q := le_of_lt (blockPi_pos hn hf q)

/-- 固定队列 `a` 时，相位层和：`∑_{w : Fin j → Bool} π(a,⟨j,w⟩) = (1/n) * ∏ p`。 -/
theorem sum_prefix_layer (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n)
    (a : Fin K → Fin k) (j : Fin n) :
    (∑ w : Fin j.val → Bool, blockPi f hn (a, ⟨j, w⟩)) =
      1 / (n : ℚ) * ∏ i : Fin K, pOf f (a i) := by
  unfold blockPi
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, card_prefix_fiber, nsmul_eq_mul]
  push_cast
  have hpow : ((2 : ℚ) ^ j.val) ≠ 0 := by positivity
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp [hpow]

/-- 固定队列 `a` 时，对所有前缀求和得 `∏ p`。 -/
theorem sum_prefix_all (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n)
    (a : Fin K → Fin k) :
    (∑ p : Prefix n, blockPi f hn (a, p)) = ∏ i : Fin K, pOf f (a i) := by
  rw [Fintype.sum_sigma]
  simp_rw [sum_prefix_layer]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp

/-- 平稳权归一：`∑_q π q = 1`。 -/
theorem blockPi_sum (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) :
    (∑ q : BlockQ n k K, blockPi f hn q) = 1 := by
  unfold BlockQ
  rw [Fintype.sum_prod_type]
  simp_rw [sum_prefix_all]
  have hq : (∑ a : Fin K → Fin k, ∏ i : Fin K, pOf f (a i)) = 1 := by
    calc (∑ a : Fin K → Fin k, ∏ i : Fin K, pOf f (a i))
        = ∏ i : Fin K, ∑ a : Fin k, pOf f a :=
          (Fintype.prod_sum (f := fun (_ : Fin K) (a : Fin k) => pOf f a)).symm
      _ = ∏ i : Fin K, (1 : ℚ) := by simp [sum_pOf]
      _ = 1 := by simp
  rw [hq]

end Defs

/-! ## 五、前驱结构：正相位与封块 -/

section Predecessors

variable {n k K : ℕ}

/-- 正相位目标前缀 `(j,w)` 的前驱前缀：长度 `j-1`，词为 `w` 去掉最后一位。 -/
def predPrefix (j : Fin n) (w : Fin j.val → Bool) : Prefix n :=
  ⟨⟨j.val - 1, by have := j.isLt; omega⟩,
    fun i => w ⟨i.val, by
      have hi : i.val < j.val - 1 := i.isLt
      omega⟩⟩

@[simp] theorem predPrefix_val (j : Fin n) (w : Fin j.val → Bool) :
    (predPrefix j w).1.val = j.val - 1 := rfl

@[simp] theorem predPrefix_snd (j : Fin n) (w : Fin j.val → Bool) (i : Fin (j.val - 1)) :
    (predPrefix j w).2 i = w ⟨i.val, by have hi : i.val < j.val - 1 := i.isLt; omega⟩ := rfl

/-- `w` 的最后一位（`j = 0` 时约定为 `false`）。 -/
def lastBit (j : Fin n) (w : Fin j.val → Bool) : Bool :=
  if hj : 0 < j.val then w ⟨j.val - 1, by omega⟩ else false

@[simp] theorem lastBit_of_pos {j : Fin n} (hj : 0 < j.val) (w : Fin j.val → Bool) :
    lastBit j w = w ⟨j.val - 1, by omega⟩ := by
  simp [lastBit, hj]

/-- 前缀外延：长度相等且逐位相等则前缀相等。 -/
theorem prefix_ext {p q : Prefix n}
    (hlen : p.1.val = q.1.val)
    (hword : ∀ i : Fin p.1.val, p.2 i = q.2 ⟨i.val, by rw [← hlen]; exact i.isLt⟩) :
    p = q := by
  obtain ⟨j, w⟩ := p
  obtain ⟨j', w'⟩ := q
  dsimp only at hlen hword
  have hfin : j = j' := Fin.ext hlen
  subst hfin
  have hw : w = w' := by
    funext i
    simpa using hword i
  rw [hw]

/-- 从前缀相等提取逐位相等。 -/
theorem prefix_word_eq {p q : Prefix n} (h : p = q) (i : Fin p.1.val) :
    p.2 i = q.2 ⟨i.val, by rw [← congrArg (fun x : Prefix n => x.1.val) h]; exact i.isLt⟩ := by
  cases h
  rfl

/-- `step` 在追加分支的展开。 -/
theorem step_append (f : (Fin n → Bool) → Fin k) {j : Fin n} {w : Fin j.val → Bool}
    (h : j.val + 1 < n) (a : Fin K → Fin k) (b : Bool) :
    step f b (a, ⟨j, w⟩) = (a, ⟨⟨j.val + 1, h⟩, Fin.snoc w b⟩) := by
  unfold step
  dsimp only
  rw [dif_pos h]

/-- `step` 在封块分支的展开。 -/
theorem step_seal (f : (Fin n → Bool) → Fin k) {j : Fin n} {w : Fin j.val → Bool}
    (h : j.val + 1 = n) (a : Fin K → Fin k) (b : Bool) :
    step f b (a, ⟨j, w⟩) =
      (pushQueue a (f (sealWordFrom (n := n) w b)), ⟨⟨0, by omega⟩, fun i => Fin.elim0 i⟩) := by
  unfold step
  dsimp only
  rw [dif_neg (by omega)]

/-- 正相位前驱的构造：`step` 从 `predPrefix` 以末位输入回到目标。 -/
theorem step_pred (f : (Fin n → Bool) → Fin k) {j : Fin n} {w : Fin j.val → Bool}
    (hj : 0 < j.val) (a : Fin K → Fin k) :
    step f (lastBit j w) (a, predPrefix j w) = (a, ⟨j, w⟩) := by
  have hlt : (predPrefix j w).1.val + 1 < n := by
    rw [predPrefix_val]
    have := j.isLt; omega
  rw [step_append f hlt]
  congr 1
  refine prefix_ext ?_ ?_
  · show (predPrefix j w).1.val + 1 = j.val
    rw [predPrefix_val]
    have := j.isLt; omega
  · intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · dsimp only
      rw [Fin.snoc_last]
      rw [lastBit_of_pos hj]
      congr 1
    · dsimp only
      rw [Fin.snoc_castSucc]
      congr 1

/-- 正相位目标的前驱判据。 -/
theorem step_eq_pred_iff (f : (Fin n → Bool) → Fin k) {a : Fin K → Fin k} {j : Fin n}
    {w : Fin j.val → Bool} (hj : 0 < j.val) (b : Bool) (p : BlockQ n k K) :
    step f b p = (a, ⟨j, w⟩) ↔ p = (a, predPrefix j w) ∧ b = lastBit j w := by
  constructor
  · intro hstepEq
    obtain ⟨a', ⟨j', w'⟩⟩ := p
    by_cases hlt : j'.val + 1 < n
    · rw [step_append f hlt] at hstepEq
      have ha : a' = a := congrArg Prod.fst hstepEq
      have hp : (⟨⟨j'.val + 1, hlt⟩, Fin.snoc w' b⟩ : Prefix n) = ⟨j, w⟩ :=
        congrArg Prod.snd hstepEq
      have hlen : j'.val + 1 = j.val := by
        have := congrArg (fun x : Prefix n => x.1.val) hp
        simpa using this
      have hword := prefix_word_eq hp
      have hw' : ∀ i : Fin j'.val, w' i = w ⟨i.val, by omega⟩ := by
        intro i
        have hi := hword i.castSucc
        simp only [Fin.snoc_castSucc, Fin.val_castSucc] at hi
        exact hi
      have hb : b = lastBit j w := by
        have hi := hword (Fin.last j'.val)
        simp only [Fin.snoc_last, Fin.val_last] at hi
        have hlen' : j'.val = j.val - 1 := by omega
        have hlast : (⟨j'.val, by omega⟩ : Fin j.val) = ⟨j.val - 1, by omega⟩ :=
          Fin.ext hlen'
        rw [lastBit_of_pos hj]
        rw [← hlast]
        exact hi
      refine ⟨?_, hb⟩
      apply Prod.ext
      · exact ha
      · refine prefix_ext (p := ⟨j', w'⟩) (q := predPrefix j w) ?_ ?_
        · show j'.val = j.val - 1; omega
        · intro i
          dsimp only [predPrefix]
          exact hw' i
    · have hseal : j'.val + 1 = n := by have := j'.isLt; omega
      rw [step_seal f hseal] at hstepEq
      have hp : (⟨⟨0, by omega⟩, fun i => Fin.elim0 i⟩ : Prefix n) = ⟨j, w⟩ :=
        congrArg Prod.snd hstepEq
      have := congrArg (fun x : Prefix n => x.1.val) hp
      simp at this
      omega
  · rintro ⟨rfl, rfl⟩
    exact step_pred f hj a

end Predecessors

/-! ## 五·二、封块前驱求和（平稳/读头递推的公共换元） -/

section SealSums

variable {n k K : ℕ}

/-- 压入 `x` 后得到 `a` 的前驱队列族：前 `K-1` 格平移自 `a`，被丢弃的最老格任取 `c`。 -/
def predQueue (a : Fin K → Fin k) (c : Fin k) : Fin K → Fin k :=
  fun i => if h : i.val + 1 < K then a ⟨i.val + 1, h⟩ else c

theorem pushQueue_predQueue (a : Fin K → Fin k) (c : Fin k) (hK : 1 ≤ K)
    (x : Fin k) (hx : x = a ⟨0, by omega⟩) :
    pushQueue (predQueue a c) x = a := by
  funext i
  by_cases hi : i.val = 0
  · rw [pushQueue_apply_zero _ _ hi, hx]
    congr 1
    apply Fin.ext
    show (0 : ℕ) = i.val
    omega
  · rw [pushQueue_apply_pos _ _ hi]
    have hlt : i.val - 1 + 1 < K := by have := i.isLt; omega
    simp only [predQueue]
    rw [dif_pos hlt]
    congr 1
    apply Fin.ext
    show i.val - 1 + 1 = i.val
    omega

theorem predQueue_apply_last (a : Fin K → Fin k) (c : Fin k) (hK : 1 ≤ K) :
    predQueue a c ⟨K - 1, by omega⟩ = c := by
  simp only [predQueue]
  rw [dif_neg (by show ¬ (K - 1 + 1 < K); omega)]

/-- `pushQueue a' x = a` 当且仅当 `a'` 是某个 `predQueue a c` 且 `x = a 0`。 -/
theorem eq_predQueue_of_pushQueue {a a' : Fin K → Fin k} {x : Fin k} (hK : 1 ≤ K)
    (h : pushQueue a' x = a) :
    a' = predQueue a (a' ⟨K - 1, by omega⟩) ∧ x = a ⟨0, by omega⟩ := by
  constructor
  · funext i
    by_cases hi : i.val + 1 < K
    · have hpos : (⟨i.val + 1, by omega⟩ : Fin K).val ≠ 0 := by simp
      have hval := congrFun h ⟨i.val + 1, by omega⟩
      rw [pushQueue_apply_pos _ _ hpos] at hval
      have hidx : (⟨i.val + 1 - 1, by omega⟩ : Fin K) = i :=
        Fin.ext (Nat.add_sub_cancel i.val 1)
      rw [hidx] at hval
      simp only [predQueue]
      rw [dif_pos hi]
      simpa using hval
    · have hiK : i.val = K - 1 := by have := i.isLt; omega
      simp only [predQueue]
      rw [dif_neg hi]
      congr 1
      apply Fin.ext
      show i.val = K - 1
      omega
  · have h0 := congrFun h ⟨0, by omega⟩
    rw [pushQueue_apply_zero _ _ rfl] at h0
    exact h0

/-- 对队列 `a'` 求和：`pushQueue a' x = a` 的前驱是全部 `predQueue a c`（`x = a 0` 时）。 -/
theorem sum_queue_push (a : Fin K → Fin k) (hK : 1 ≤ K) (x : Fin k)
    (C : (Fin K → Fin k) → ℚ) :
    (∑ a' : Fin K → Fin k, if pushQueue a' x = a then C a' else 0)
      = if x = a ⟨0, by omega⟩ then ∑ c : Fin k, C (predQueue a c) else 0 := by
  by_cases hx : x = a ⟨0, by omega⟩
  · rw [if_pos hx]
    let e : Fin k ≃ {a' : Fin K → Fin k // pushQueue a' x = a} :=
      { toFun := fun c => ⟨predQueue a c, pushQueue_predQueue a c hK x hx⟩
        invFun := fun a' => a'.1 ⟨K - 1, by omega⟩
        left_inv := fun c => predQueue_apply_last a c hK
        right_inv := fun a' => by
          apply Subtype.ext
          exact (eq_predQueue_of_pushQueue hK a'.2).1.symm }
    have hsum : (∑ a' : Fin K → Fin k, if pushQueue a' x = a then C a' else 0)
        = ∑ a' : {a' : Fin K → Fin k // pushQueue a' x = a}, C a'.1 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype (p := fun a' => pushQueue a' x = a)
        (Finset.univ.filter (fun a' => pushQueue a' x = a)) (by intro a'; simp) C
    rw [hsum]
    exact (Fintype.sum_equiv e (fun c => C (predQueue a c))
      (fun a' : {a' : Fin K → Fin k // pushQueue a' x = a} => C a'.1)
      (fun c => rfl)).symm
  · rw [if_neg hx]
    refine Finset.sum_eq_zero (fun a' _ => ?_)
    by_cases h : pushQueue a' x = a
    · exfalso
      exact hx (eq_predQueue_of_pushQueue hK h).2
    · simp [h]

/-- 封块词换元：`(w, b) ↦ sealWordFrom w b` 是 `(Fin (n-1) → Bool) × Bool ≃ (Fin n → Bool)`。 -/
def sealEquiv (n : ℕ) (hn : 1 ≤ n) : (Fin (n - 1) → Bool) × Bool ≃ (Fin n → Bool) where
  toFun p := sealWordFrom (n := n) p.1 p.2
  invFun u := (fun i => u ⟨i.val, by omega⟩, u ⟨n - 1, by omega⟩)
  left_inv := by
    rintro ⟨w, b⟩
    apply Prod.ext
    · funext i
      simp only [sealWordFrom]
      rw [dif_pos i.isLt]
    · simp only [sealWordFrom]
      rw [dif_neg (by omega : ¬ (n - 1 < n - 1))]
  right_inv := by
    intro u
    funext i
    simp only [sealWordFrom]
    by_cases hi : i.val < n - 1
    · rw [dif_pos hi]
    · rw [dif_neg hi]
      congr 1
      apply Fin.ext
      show n - 1 = i.val
      have := i.isLt
      omega

/-- 封块词最后一位是追加位 `b`。 -/
theorem sealWordFrom_last (hn : 1 ≤ n) (w : Fin (n - 1) → Bool) (b : Bool) :
    sealWordFrom (n := n) w b ⟨n - 1, by omega⟩ = b := by
  simp only [sealWordFrom]
  rw [dif_neg (by simp)]

/-- 封块词前 `n-1` 位是前缀 `w`。 -/
theorem sealWordFrom_init (hn : 1 ≤ n) (w : Fin (n - 1) → Bool) (b : Bool) (i : Fin (n - 1)) :
    sealWordFrom (n := n) w b ⟨i.val, by omega⟩ = w i := by
  simp only [sealWordFrom]
  rw [dif_pos i.isLt]

/-- 把 `b = false/true` 两支（按 `w` 分别求和）合并成对全部 `u : Fin n → Bool` 的求和。 -/
theorem sum_seal_words_both (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n)
    (a a' : Fin K → Fin k) (G : Bool → (Fin (n - 1) → Bool) → ℚ) :
    (∑ w : Fin (n - 1) → Bool,
        if pushQueue a' (f (sealWordFrom (n := n) w false)) = a then G false w else 0)
      + (∑ w : Fin (n - 1) → Bool,
        if pushQueue a' (f (sealWordFrom (n := n) w true)) = a then G true w else 0)
      = ∑ u : Fin n → Bool,
          if pushQueue a' (f u) = a then
            G (u ⟨n - 1, by omega⟩) (fun i : Fin (n - 1) => u ⟨i.val, by omega⟩)
          else 0 := by
  have h := Fintype.sum_equiv (sealEquiv n hn)
    (fun p : (Fin (n - 1) → Bool) × Bool =>
      if pushQueue a' (f (sealWordFrom (n := n) p.1 p.2)) = a then G p.2 p.1 else 0)
    (fun u : Fin n → Bool =>
      if pushQueue a' (f u) = a then
        G (u ⟨n - 1, by omega⟩) (fun i : Fin (n - 1) => u ⟨i.val, by omega⟩)
      else 0)
    (fun p => by
      rcases p with ⟨w, b⟩
      have hlast : sealWordFrom (n := n) w b ⟨n - 1, by omega⟩ = b := sealWordFrom_last hn w b
      have hinit : (fun i : Fin (n - 1) => sealWordFrom (n := n) w b ⟨i.val, by omega⟩) = w := by
        funext i
        exact sealWordFrom_init hn w b i
      change (if pushQueue a' (f (sealWordFrom (n := n) w b)) = a then G b w else 0) =
        if pushQueue a' (f (sealWordFrom (n := n) w b)) = a then
          G (sealWordFrom (n := n) w b ⟨n - 1, by omega⟩)
            (fun i : Fin (n - 1) => sealWordFrom (n := n) w b ⟨i.val, by omega⟩) else 0
      rw [hlast, hinit])
  rw [← h]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  rw [Finset.sum_add_distrib]
  exact add_comm _ _

/-- 封块分支的“两支合并”前驱和（对任意状态函数 `F`；`j = 0` 目标）。 -/
theorem sum_step_seal_combined (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (a : Fin K → Fin k) (F : Bool → BlockQ n k K → ℚ) :
    (∑ p : BlockQ n k K, if step f false p = (a, emptyPrefix hn) then F false p else 0)
      + (∑ p : BlockQ n k K, if step f true p = (a, emptyPrefix hn) then F true p else 0)
      = ∑ u : Fin n → Bool,
          if f u = a ⟨0, by omega⟩ then
            ∑ c : Fin k, F (u ⟨n - 1, by omega⟩)
              (predQueue a c, ⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩)
          else 0 := by
  have hb : ∀ b : Bool,
      (∑ p : BlockQ n k K, if step f b p = (a, emptyPrefix hn) then F b p else 0)
        = ∑ a' : Fin K → Fin k, ∑ w : Fin (n - 1) → Bool,
            if pushQueue a' (f (sealWordFrom (n := n) w b)) = a then
              F b (a', ⟨⟨n - 1, by omega⟩, w⟩) else 0 := by
    intro b
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    rw [Fintype.sum_sigma]
    rw [Fintype.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
    · refine Finset.sum_congr rfl (fun w _ => ?_)
      have hj : (⟨n - 1, by omega⟩ : Fin n).val + 1 = n := by
        show n - 1 + 1 = n
        omega
      rw [step_seal f hj]
      by_cases h : pushQueue a' (f (sealWordFrom (n := n) w b)) = a
      · have hst : (pushQueue a' (f (sealWordFrom (n := n) w b)),
            (⟨⟨0, by omega⟩, fun i => Fin.elim0 i⟩ : Prefix n)) = (a, emptyPrefix hn) := by
          rw [h]
          rfl
        rw [if_pos hst, if_pos h]
      · have hst : (pushQueue a' (f (sealWordFrom (n := n) w b)),
            (⟨⟨0, by omega⟩, fun i => Fin.elim0 i⟩ : Prefix n)) ≠ (a, emptyPrefix hn) := by
          intro heq
          exact h (congrArg Prod.fst heq)
        rw [if_neg hst, if_neg h]
    · intro j' hj'
      have hjlt : j'.val + 1 < n := by
        have := j'.isLt
        have hne : j'.val ≠ n - 1 := fun h => hj' (Fin.ext h)
        omega
      refine Finset.sum_eq_zero (fun w _ => ?_)
      rw [step_append f hjlt]
      have hne : (a', (⟨⟨j'.val + 1, hjlt⟩, Fin.snoc w b⟩ : Prefix n)) ≠ (a, emptyPrefix hn) := by
        intro heq
        have hp := congrArg Prod.snd heq
        have hval : j'.val + 1 = 0 := by
          have := congrArg (fun x : Fin n => x.val) (congrArg Sigma.fst hp)
          simpa [emptyPrefix] using this
        omega
      rw [if_neg hne]
  rw [hb false, hb true, ← Finset.sum_add_distrib]
  have hstep : ∀ a' : Fin K → Fin k,
      ((∑ w : Fin (n - 1) → Bool,
          if pushQueue a' (f (sealWordFrom (n := n) w false)) = a then
            F false (a', (⟨⟨n - 1, by omega⟩, w⟩ : Prefix n)) else 0) +
        (∑ w : Fin (n - 1) → Bool,
          if pushQueue a' (f (sealWordFrom (n := n) w true)) = a then
            F true (a', (⟨⟨n - 1, by omega⟩, w⟩ : Prefix n)) else 0)) =
      ∑ u : Fin n → Bool,
        if pushQueue a' (f u) = a then
          F (u ⟨n - 1, by omega⟩)
            (a', (⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩ : Prefix n))
        else 0 := by
    intro a'
    exact sum_seal_words_both (K := K) f hn a a'
      (fun b (w : Fin (n - 1) → Bool) => F b (a', (⟨⟨n - 1, by omega⟩, w⟩ : Prefix n)))
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  exact sum_queue_push a hK (f u) (fun a' => F (u ⟨n - 1, by omega⟩)
    (a', (⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩ : Prefix n)))

end SealSums

/-! ## 五·二、平稳律 -/

section Stationary

variable {n k K : ℕ}

/-- 队首/尾部乘积分解。 -/
theorem prod_head_mul_tail (f : (Fin n → Bool) → Fin k) (hK : 1 ≤ K) (a : Fin K → Fin k) :
    (∏ i : Fin K, pOf f (a i)) =
      pOf f (a ⟨0, by omega⟩) *
        (∏ i : Fin (K - 1), pOf f (a ⟨i.val + 1, by have := i.isLt; omega⟩)) := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  rw [Fin.prod_univ_succ]
  rfl

/-- 前驱队列的乘积和：`∑ c, ∏ i, p_{predQueue a c i} = ∏_{j=1}^{K-1} p_{a j}`。 -/
theorem sum_predQueue_prod (f : (Fin n → Bool) → Fin k) (hK : 1 ≤ K) (a : Fin K → Fin k) :
    (∑ c : Fin k, ∏ i : Fin K, pOf f (predQueue a c i)) =
      ∏ i : Fin (K - 1), pOf f (a ⟨i.val + 1, by have := i.isLt; omega⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  have hpred : ∀ c : Fin k, predQueue a c = Fin.snoc (fun i : Fin m => a i.succ) c := by
    intro c
    funext i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp [predQueue, Fin.snoc_last]
    · simp [predQueue, Fin.snoc_castSucc, Fin.succ]
  have hprod : ∀ c : Fin k, (∏ i : Fin (m + 1), pOf f (predQueue a c i)) =
      pOf f c * ∏ i : Fin m, pOf f (a i.succ) := by
    intro c
    rw [hpred c, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.succ]
    rw [mul_comm]
  calc (∑ c : Fin k, ∏ i : Fin (m + 1), pOf f (predQueue a c i))
      = ∑ c : Fin k, (pOf f c * ∏ i : Fin m, pOf f (a i.succ)) :=
        Finset.sum_congr rfl (fun c _ => hprod c)
    _ = (∑ c : Fin k, pOf f c) * ∏ i : Fin m, pOf f (a i.succ) := by
        rw [Finset.sum_mul]
    _ = ∏ i : Fin m, pOf f (a i.succ) := by rw [sum_pOf, one_mul]

/-- 指示函数求和 = 纤维大小。 -/
theorem sum_fiber_indicator (f : (Fin n → Bool) → Fin k) (a : Fin k) :
    (∑ u : Fin n → Bool, if f u = a then (1 : ℚ) else 0) = (fiberCard f a : ℚ) := by
  rw [fiberCard, Finset.sum_boole, Fintype.card_subtype]

/-- 正相位前驱权重：`π(predPrefix) = 2 * π(target)`。 -/
theorem blockPi_predPrefix (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n)
    {j : Fin n} (hj : 0 < j.val) (w : Fin j.val → Bool) (a : Fin K → Fin k) :
    blockPi f hn (a, predPrefix j w) = 2 * blockPi f hn (a, ⟨j, w⟩) := by
  unfold blockPi
  simp only [predPrefix_val]
  have hpow : ((2 : ℚ) ^ (j.val - 1))⁻¹ = 2 * ((2 : ℚ) ^ j.val)⁻¹ := by
    conv_rhs => rw [show j.val = (j.val - 1) + 1 by omega, pow_succ]
    rw [mul_inv]
    field_simp
  rw [hpow]
  ring

/-- 封块前驱对旧最老标签 `c` 求和。 -/
theorem sum_predQueue_blockPi (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (a : Fin K → Fin k) (u : Fin n → Bool) :
    (∑ c : Fin k, blockPi f hn
        (predQueue a c, (⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩ : Prefix n)))
      = ((2 : ℚ) ^ (n - 1))⁻¹ / (n : ℚ) *
          (∏ i : Fin (K - 1), pOf f (a ⟨i.val + 1, by have := i.isLt; omega⟩)) := by
  have hterm : ∀ c : Fin k,
      blockPi f hn (predQueue a c,
        (⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩ : Prefix n))
        = ((2 : ℚ) ^ (n - 1))⁻¹ / (n : ℚ) * ∏ i : Fin K, pOf f (predQueue a c i) := by
    intro c
    unfold blockPi
    rfl
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_predQueue_prod f hK a]

/-- 一步质量恒等式：所有前驱（按两个输入位）的平稳质量之和 = `2 * π(q)`。 -/
theorem block_step_mass (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (q : BlockQ n k K) :
    (∑ p : BlockQ n k K, if step f false p = q then blockPi f hn p else 0) +
    (∑ p : BlockQ n k K, if step f true p = q then blockPi f hn p else 0) = 2 * blockPi f hn q := by
  obtain ⟨a, ⟨j, w⟩⟩ := q
  by_cases hj : 0 < j.val
  · -- 正相位：唯一前驱 `(a, predPrefix j w)`，输入位 `lastBit j w`
    have hsum : ∀ b : Bool,
        (∑ p : BlockQ n k K, if step f b p = (a, ⟨j, w⟩) then blockPi f hn p else 0) =
          if b = lastBit j w then blockPi f hn (a, predPrefix j w) else 0 := by
      intro b
      by_cases hb : b = lastBit j w
      · rw [if_pos hb]
        rw [Finset.sum_eq_single (a, predPrefix j w)]
        · rw [if_pos (by rw [hb]; exact step_pred f hj a)]
        · intro p _ hp
          have hne : step f b p ≠ (a, ⟨j, w⟩) := by
            intro he
            have hh := (step_eq_pred_iff f hj b p).mp he
            exact hp hh.1
          rw [if_neg hne]
        · intro hmem
          simp at hmem
      · rw [if_neg hb]
        refine Finset.sum_eq_zero (fun p _ => ?_)
        have hne : step f b p ≠ (a, ⟨j, w⟩) := by
          intro he
          have hh := (step_eq_pred_iff f hj b p).mp he
          exact hb hh.2
        rw [if_neg hne]
    rw [hsum false, hsum true]
    have hp := blockPi_predPrefix f hn hj w a
    cases hlb : lastBit j w <;> simp [hlb, hp]
  · -- 相位 0：封块前驱
    have hj0 : j.val = 0 := by omega
    have hq : (a, (⟨j, w⟩ : Prefix n)) = (a, emptyPrefix hn) := by
      congr 1
      refine prefix_ext ?_ ?_
      · show j.val = 0; omega
      · intro i
        have hi : i.val < j.val := i.isLt
        simp [hj0] at hi
    rw [hq]
    rw [sum_step_seal_combined f hn hK a (fun _ p => blockPi f hn p)]
    have hinner : ∀ u : Fin n → Bool,
        (if f u = a ⟨0, by omega⟩ then
            ∑ c : Fin k, blockPi f hn (predQueue a c,
              (⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩ : Prefix n))
          else 0)
        = if f u = a ⟨0, by omega⟩ then
            ((2 : ℚ) ^ (n - 1))⁻¹ / (n : ℚ) *
              (∏ i : Fin (K - 1), pOf f (a ⟨i.val + 1, by have := i.isLt; omega⟩))
          else 0 := by
      intro u
      by_cases hu : f u = a ⟨0, by omega⟩
      · rw [if_pos hu, if_pos hu, sum_predQueue_blockPi f hn hK a u]
      · rw [if_neg hu, if_neg hu]
    rw [Finset.sum_congr rfl (fun u _ => hinner u)]
    -- 计算：纤维数 × C = 2 * blockPi(empty)
    have hfiber : (∑ u : Fin n → Bool, if f u = a ⟨0, by omega⟩ then
        ((2 : ℚ) ^ (n - 1))⁻¹ / (n : ℚ) *
          (∏ i : Fin (K - 1), pOf f (a ⟨i.val + 1, by have := i.isLt; omega⟩)) else 0)
        = 2 * blockPi f hn (a, emptyPrefix hn) := by
      set T : ℚ := ∏ i : Fin (K - 1), pOf f (a ⟨i.val + 1, by have := i.isLt; omega⟩) with hT
      set p0 : ℚ := pOf f (a ⟨0, by omega⟩) with hp0
      have hcard := sum_fiber_indicator f (a ⟨0, by omega⟩)
      have hcard2 : (∑ u : Fin n → Bool, if f u = a ⟨0, by omega⟩ then
          ((2 : ℚ) ^ (n - 1))⁻¹ / (n : ℚ) * T else 0)
          = (∑ u : Fin n → Bool, if f u = a ⟨0, by omega⟩ then (1 : ℚ) else 0) *
            (((2 : ℚ) ^ (n - 1))⁻¹ / (n : ℚ) * T) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        by_cases hu : f u = a ⟨0, by omega⟩ <;> simp [hu]
      rw [hcard2]
      have hfiberq : (fiberCard f (a ⟨0, by omega⟩) : ℚ) = (2 : ℚ) ^ n * p0 := by
        rw [hp0]
        unfold pOf
        have h2n : ((2 : ℚ) ^ n) ≠ 0 := by positivity
        field_simp
      rw [hcard, hfiberq]
      have hblk : blockPi f hn (a, emptyPrefix hn) = (1 / (n : ℚ)) * (p0 * T) := by
        unfold blockPi
        simp only [emptyPrefix, Fin.val_mk, pow_zero, inv_one, one_div, one_mul]
        rw [prod_head_mul_tail f hK a, ← hp0, ← hT]
      rw [hblk]
      have hpow : (2 : ℚ) ^ n * ((2 : ℚ) ^ (n - 1))⁻¹ = 2 := by
        have h2 : (2 : ℚ) ^ n = 2 * (2 : ℚ) ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
          ring
        rw [h2]
        field_simp
      calc (2 : ℚ) ^ n * p0 * (((2 : ℚ) ^ (n - 1))⁻¹ / (n : ℚ) * T)
          = (p0 * T) * (((2 : ℚ) ^ n * ((2 : ℚ) ^ (n - 1))⁻¹) / (n : ℚ)) := by ring
        _ = (p0 * T) * (2 / (n : ℚ)) := by rw [hpow]
        _ = 2 * ((1 / (n : ℚ)) * (p0 * T)) := by ring
    exact hfiber

/-- **平稳律**：`QIsStationary (step0 f) (step1 f) (blockPi f hn)`。 -/
theorem blockIsStationary (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (hK : 1 ≤ K) :
    QIsStationary (step0 (K := K) f) (step1 (K := K) f) (blockPi (K := K) f hn) := by
  intro q
  have hm := block_step_mass f hn hK q
  have hL : (∑ p : BlockQ n k K, blockPi f hn p * (if step0 (K := K) f p = q then (1 : ℚ) else 0)) =
      ∑ p : BlockQ n k K, if step f false p = q then blockPi f hn p else 0 := by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [step0]
    by_cases h : step f false p = q <;> simp [h]
  have hR : (∑ p : BlockQ n k K, blockPi f hn p * (if step1 (K := K) f p = q then (1 : ℚ) else 0)) =
      ∑ p : BlockQ n k K, if step f true p = q then blockPi f hn p else 0 := by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [step1]
    by_cases h : step f true p = q <;> simp [h]
  rw [hL, hR, hm]
  field_simp

end Stationary


-- === SC CONTRIB ===
/-! ## 七、强连通性 `blockStronglyConnected` -/

section StronglyConnected

variable {n k K : ℕ}

/-- 全零块词。 -/
def sc_zeroWord : Fin n → Bool := fun _ => false

/-- 以 `u : Fin n → Bool` 的前 `j` 位为词的前缀。 -/
abbrev sc_prefixOf (u : Fin n → Bool) (j : Fin n) : Prefix n :=
  ⟨j, fun i => u ⟨i.val, by have := i.isLt; omega⟩⟩

/-- 从状态 `q` 依次喂入 `u : Fin t → Bool` 的各位。 -/
def sc_feed (f : (Fin n → Bool) → Fin k) : BlockQ n k K → (t : ℕ) → (Fin t → Bool) → BlockQ n k K
  | q, 0, _ => q
  | q, t + 1, u => step f (u (Fin.last t)) (sc_feed f q t (fun i => u i.castSucc))

theorem sc_feed_succ (f : (Fin n → Bool) → Fin k) (q : BlockQ n k K) (t : ℕ) (u : Fin (t+1) → Bool) :
    sc_feed f q (t + 1) u = step f (u (Fin.last t)) (sc_feed f q t (fun i => u i.castSucc)) := rfl

/-- 正长度的 `sc_feed` 展开（避免在目标中对 `n - j` 做依赖改写）。 -/
theorem sc_feed_succ' (f : (Fin n → Bool) → Fin k) (q : BlockQ n k K) (m : ℕ) (hm : 0 < m)
    (u : Fin m → Bool) :
    sc_feed f q m u =
      step f (u ⟨m - 1, by omega⟩)
        (sc_feed f q (m - 1) (fun i : Fin (m - 1) => u ⟨i.val, by omega⟩)) := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  exact sc_feed_succ f q t u

theorem sc_rel_step (f : (Fin n → Bool) → Fin k) (q : BlockQ n k K) (b : Bool) :
    step0 (K := K) f q = step f b q ∨ step1 (K := K) f q = step f b q := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem sc_reach_of_feed (f : (Fin n → Bool) → Fin k) (q : BlockQ n k K) :
    ∀ (t : ℕ) (u : Fin t → Bool),
      Relation.ReflTransGen (fun a b => step0 (K := K) f a = b ∨ step1 (K := K) f a = b)
        q (sc_feed f q t u)
  | 0, u => Relation.ReflTransGen.refl
  | t + 1, u => by
      rw [sc_feed_succ]
      exact (sc_reach_of_feed f q t (fun i => u i.castSucc)).tail
        (sc_rel_step f _ (u (Fin.last t)))

theorem sc_prefixOf_zero (u : Fin n → Bool) (hn : 1 ≤ n) :
    sc_prefixOf u ⟨0, hn⟩ = emptyPrefix hn := by
  refine prefix_ext rfl ?_
  intro i
  exact Fin.elim0 i

theorem sc_prefixOf_ext {u : Fin n → Bool} {j j' : Fin n} (h : j.val = j'.val) :
    sc_prefixOf u j = sc_prefixOf u j' := by
  refine prefix_ext h ?_
  intro i
  rfl

theorem sc_prefixOf_snoc (u : Fin n → Bool) (j : Fin n) (h : j.val + 1 < n) :
    (sc_prefixOf u ⟨j.val + 1, h⟩).2 =
      Fin.snoc (sc_prefixOf u j).2 (u ⟨j.val, by omega⟩) := by
  have hfun : (fun i : Fin (j.val + 1) => u ⟨i.val, by omega⟩) =
      Fin.snoc (sc_prefixOf u j).2 (u ⟨j.val, by omega⟩) := by
    funext i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · rw [Fin.snoc_last]
      rfl
    · rw [Fin.snoc_castSucc]
      rfl
  exact hfun

/-- 从 `(a, sc_prefixOf u j)` 再喂 `t` 位（`j + t < n`），前缀增长为 `u` 的前 `j+t` 位。 -/
theorem sc_feed_prefixOf_lt (f : (Fin n → Bool) → Fin k) (a : Fin K → Fin k)
    (u : Fin n → Bool) (j : Fin n) :
    ∀ (t : ℕ) (ht : j.val + t < n),
      sc_feed f (a, sc_prefixOf u j) t (fun i : Fin t => u ⟨j.val + i.val, by omega⟩) =
        (a, sc_prefixOf u ⟨j.val + t, ht⟩)
  | 0, _ => by
      exact Prod.ext rfl (sc_prefixOf_ext rfl)
  | t + 1, ht => by
      rw [sc_feed_succ]
      simp only [Fin.val_castSucc, Fin.val_last]
      have ht' : j.val + t < n := by omega
      rw [sc_feed_prefixOf_lt f a u j t ht']
      rw [step_append f (j := ⟨j.val + t, ht'⟩)
        (w := (sc_prefixOf u ⟨j.val + t, ht'⟩).2) (by dsimp; omega)]
      have hsn : Fin.snoc (sc_prefixOf u ⟨j.val + t, ht'⟩).2 (u ⟨j.val + t, by omega⟩) =
          (sc_prefixOf u ⟨(j.val + t) + 1, by omega⟩).2 :=
        (sc_prefixOf_snoc u ⟨j.val + t, ht'⟩ (by dsimp; omega)).symm
      rw [hsn]
      exact Prod.ext rfl (sc_prefixOf_ext rfl)

/-- 从 `(a, sc_prefixOf u j)` 喂完 `u` 的第 `j` 位之后的所有位（共 `n - j` 位），
封块得到标签 `f u`。 -/
theorem sc_feed_prefixOf (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (a : Fin K → Fin k)
    (u : Fin n → Bool) (j : Fin n) :
    sc_feed f (a, sc_prefixOf u j) (n - j.val)
      (fun i : Fin (n - j.val) => u ⟨j.val + i.val, by omega⟩) =
      (pushQueue a (f u), emptyPrefix hn) := by
  have hjlt : j.val < n := j.isLt
  have hm : 0 < n - j.val := by omega
  rw [sc_feed_succ' f (a, sc_prefixOf u j) (n - j.val) hm
    (fun i : Fin (n - j.val) => u ⟨j.val + i.val, by omega⟩)]
  have hlt : j.val + (n - j.val - 1) < n := by omega
  rw [sc_feed_prefixOf_lt f a u j (n - j.val - 1) hlt]
  rw [step_seal f (j := ⟨j.val + (n - j.val - 1), hlt⟩)
    (w := (sc_prefixOf u ⟨j.val + (n - j.val - 1), hlt⟩).2) (by dsimp; omega)]
  have hword : sealWordFrom (n := n) (sc_prefixOf u ⟨j.val + (n - j.val - 1), hlt⟩).2
      (u ⟨j.val + (n - j.val - 1), by omega⟩) = u := by
    funext i
    unfold sealWordFrom
    dsimp only
    split_ifs with hi
    · rfl
    · have hieq : i.val = j.val + (n - j.val - 1) := by omega
      congr 1
      exact Fin.ext hieq.symm
  rw [hword]
  rfl

/-- 补完当前前缀 `(j,w)`：喂 `n - j` 个 `false`，封块后前缀清空。 -/
theorem sc_fill_prefix (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (a : Fin K → Fin k)
    (j : Fin n) (w : Fin j.val → Bool) :
    sc_feed f (a, ⟨j, w⟩) (n - j.val) (fun _ => false) =
      (pushQueue a (f (sealWordFrom (n := n) w false)), emptyPrefix hn) := by
  have hp : sc_prefixOf (sealWordFrom (n := n) w false) j = ⟨j, w⟩ := by
    refine prefix_ext rfl ?_
    intro i
    simp only [sc_prefixOf, sealWordFrom]
    rw [dif_pos i.isLt]
  have hbits : (fun i : Fin (n - j.val) =>
      (sealWordFrom (n := n) w false) ⟨j.val + i.val, by omega⟩) = fun _ => false := by
    funext i
    simp only [sealWordFrom]
    rw [dif_neg (by omega)]
  have h := sc_feed_prefixOf f hn a (sealWordFrom (n := n) w false) j
  rw [hp, hbits] at h
  exact h

/-- 从空前缀出发喂满一个块 `u : Fin n → Bool`：前缀清空，队首压入 `f u`。 -/
theorem sc_feed_full (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (a : Fin K → Fin k)
    (u : Fin n → Bool) :
    sc_feed f (a, emptyPrefix hn) n u = (pushQueue a (f u), emptyPrefix hn) := by
  have hz : sc_prefixOf u ⟨0, hn⟩ = emptyPrefix hn := sc_prefixOf_zero u hn
  have hbits : (fun i : Fin (n - (⟨0, hn⟩ : Fin n).val) =>
      u ⟨(⟨0, hn⟩ : Fin n).val + i.val, by dsimp; omega⟩) = u := by
    funext i
    congr 1
    exact Fin.ext (by dsimp; omega)
  have h := sc_feed_prefixOf f hn a u ⟨0, hn⟩
  rw [hz, hbits] at h
  exact h

/-- 从空前缀出发喂入 `w : Fin j → Bool` 的 `j` 位（`j < n`），得到前缀 `(j,w)`。 -/
theorem sc_feed_prefix_from_empty (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n)
    (a : Fin K → Fin k) {j : Fin n} (w : Fin j.val → Bool) :
    sc_feed f (a, emptyPrefix hn) j.val w = (a, ⟨j, w⟩) := by
  have hz : sc_prefixOf (sealWordFrom (n := n) w false) ⟨0, hn⟩ = emptyPrefix hn :=
    sc_prefixOf_zero _ hn
  have hbits : (fun i : Fin j.val =>
      (sealWordFrom (n := n) w false) ⟨(⟨0, hn⟩ : Fin n).val + i.val, by dsimp; omega⟩) = w := by
    funext i
    simp only [sealWordFrom]
    rw [dif_pos (by dsimp; omega : (⟨0, hn⟩ : Fin n).val + i.val < j.val)]
    congr 1
    exact Fin.ext (by dsimp; omega)
  have hpre : sc_prefixOf (sealWordFrom (n := n) w false)
      ⟨(⟨0, hn⟩ : Fin n).val + j.val, by dsimp; omega⟩ = ⟨j, w⟩ := by
    rw [sc_prefixOf_ext (u := sealWordFrom (n := n) w false)
      (by dsimp; omega : (⟨0, hn⟩ : Fin n).val + j.val = j.val)]
    refine prefix_ext rfl ?_
    intro i
    simp only [sealWordFrom]
    rw [dif_pos i.isLt]
  have h := sc_feed_prefixOf_lt f a (sealWordFrom (n := n) w false) ⟨0, hn⟩ j.val
    (by dsimp; omega)
  rw [hz, hbits, hpre] at h
  exact h

/-- 逆序喂块：`blocks : Fin m → (Fin n → Bool)`，喂入次序为 `blocks (m-1), …, blocks 0`。 -/
def sc_feedBlocksRev (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) :
    BlockQ n k K → (m : ℕ) → (Fin m → (Fin n → Bool)) → BlockQ n k K
  | q, 0, _ => q
  | q, m + 1, blocks =>
      sc_feedBlocksRev f hn (sc_feed f q n (blocks (Fin.last m))) m (fun i => blocks i.castSucc)

theorem sc_reach_of_feedBlocksRev (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n)
    (q : BlockQ n k K) :
    ∀ (m : ℕ) (blocks : Fin m → (Fin n → Bool)),
      Relation.ReflTransGen (fun a b => step0 (K := K) f a = b ∨ step1 (K := K) f a = b)
        q (sc_feedBlocksRev f hn q m blocks)
  | 0, _ => Relation.ReflTransGen.refl
  | m + 1, blocks => by
      change Relation.ReflTransGen
        (fun a b => step0 (K := K) f a = b ∨ step1 (K := K) f a = b)
        q (sc_feedBlocksRev f hn (sc_feed f q n (blocks (Fin.last m))) m (fun i => blocks i.castSucc))
      exact (sc_reach_of_feed f q n (blocks (Fin.last m))).trans
        (sc_reach_of_feedBlocksRev f hn _ m (fun i => blocks i.castSucc))

theorem sc_feedBlocksRev_spec (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (a : Fin K → Fin k) :
    ∀ (m : ℕ) (_hm : m ≤ K) (blocks : Fin m → (Fin n → Bool)),
      sc_feedBlocksRev f hn (a, emptyPrefix hn) m blocks =
        (fun i : Fin K => if h : i.val < m then f (blocks ⟨i.val, h⟩)
                          else a ⟨i.val - m, by omega⟩,
         emptyPrefix hn)
  | 0, _, blocks => by
      change (a, emptyPrefix hn) =
        (fun i : Fin K => if h : i.val < 0 then f (blocks ⟨i.val, h⟩) else a ⟨i.val - 0, by omega⟩,
         emptyPrefix hn)
      refine Prod.ext ?_ rfl
      funext i
      dsimp only
      rw [dif_neg (by omega : ¬ i.val < 0)]
      exact congrArg a (Fin.ext rfl)
  | m + 1, hm, blocks => by
      change sc_feedBlocksRev f hn
        (sc_feed f (a, emptyPrefix hn) n (blocks (Fin.last m))) m (fun i => blocks i.castSucc) = _
      rw [sc_feed_full f hn a (blocks (Fin.last m))]
      rw [sc_feedBlocksRev_spec f hn (pushQueue a (f (blocks (Fin.last m)))) m (by omega)
        (fun i => blocks i.castSucc)]
      refine Prod.ext ?_ rfl
      funext i
      dsimp only
      by_cases h1 : i.val < m
      · have h2 : i.val < m + 1 := by omega
        rw [dif_pos h1, dif_pos h2]
        exact congrArg f (congrArg blocks (Fin.ext rfl))
      · by_cases h2 : i.val = m
        · have h3 : i.val < m + 1 := by omega
          rw [dif_neg h1, dif_pos h3]
          have hpush : pushQueue a (f (blocks (Fin.last m))) ⟨i.val - m, by omega⟩ =
              f (blocks (Fin.last m)) :=
            pushQueue_apply_zero a (f (blocks (Fin.last m))) (i := ⟨i.val - m, by omega⟩)
              (by dsimp; omega)
          rw [hpush]
          exact congrArg f (congrArg blocks (Fin.ext (by simp only [Fin.val_last, Fin.val_mk]; omega)))
        · have h3 : ¬ i.val < m + 1 := by omega
          rw [dif_neg h1, dif_neg h3]
          have hpos : (⟨i.val - m, by omega⟩ : Fin K).val ≠ 0 := by dsimp; omega
          rw [pushQueue_apply_pos _ _ hpos]
          exact congrArg a (Fin.ext (by dsimp; omega))

/-- 规范态：队列全为 `f sc_zeroWord`，前缀空。 -/
def sc_canon (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) : BlockQ n k K :=
  (fun _ => f sc_zeroWord, emptyPrefix hn)

theorem sc_reach_to_canon (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (q : BlockQ n k K) :
    Relation.ReflTransGen (fun a b => step0 (K := K) f a = b ∨ step1 (K := K) f a = b)
      q (sc_canon f hn) := by
  obtain ⟨a, ⟨j, w⟩⟩ := q
  have hfill := sc_fill_prefix f hn a j w
  have h1 : Relation.ReflTransGen
      (fun a b => step0 (K := K) f a = b ∨ step1 (K := K) f a = b)
      (a, ⟨j, w⟩) (pushQueue a (f (sealWordFrom (n := n) w false)), emptyPrefix hn) := by
    rw [← hfill]
    exact sc_reach_of_feed f (a, ⟨j, w⟩) (n - j.val) (fun _ => false)
  have h2 : Relation.ReflTransGen
      (fun a b => step0 (K := K) f a = b ∨ step1 (K := K) f a = b)
      (pushQueue a (f (sealWordFrom (n := n) w false)), emptyPrefix hn) (sc_canon f hn) := by
    have hreach := sc_reach_of_feedBlocksRev (K := K) f hn
      (pushQueue a (f (sealWordFrom (n := n) w false)), emptyPrefix hn) K
      (fun _ : Fin K => sc_zeroWord)
    have hEq : sc_feedBlocksRev f hn
        (pushQueue a (f (sealWordFrom (n := n) w false)), emptyPrefix hn) K
        (fun _ : Fin K => sc_zeroWord) = sc_canon f hn := by
      rw [sc_feedBlocksRev_spec f hn (pushQueue a (f (sealWordFrom (n := n) w false))) K (le_refl K)
        (fun _ : Fin K => sc_zeroWord)]
      change (fun i : Fin K => if h : i.val < K then f sc_zeroWord
          else pushQueue a (f (sealWordFrom (n := n) w false)) ⟨i.val - K, by omega⟩,
        emptyPrefix hn) = (fun _ => f sc_zeroWord, emptyPrefix hn)
      refine Prod.ext ?_ rfl
      funext i
      dsimp only
      rw [dif_pos i.isLt]
    rwa [hEq] at hreach
  exact h1.trans h2

theorem sc_reach_from_canon (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hf : Function.Surjective f) {a : Fin K → Fin k} {j : Fin n} (w : Fin j.val → Bool) :
    Relation.ReflTransGen (fun a b => step0 (K := K) f a = b ∨ step1 (K := K) f a = b)
      (sc_canon f hn) (a, ⟨j, w⟩) := by
  let pre : Fin k → (Fin n → Bool) := fun c => Classical.choose (hf c)
  have hpre : ∀ c : Fin k, f (pre c) = c := fun c => Classical.choose_spec (hf c)
  let blocks : Fin K → (Fin n → Bool) := fun i => pre (a i)
  have hreach : Relation.ReflTransGen
      (fun a b => step0 (K := K) f a = b ∨ step1 (K := K) f a = b)
      (sc_canon f hn) (sc_feedBlocksRev f hn (sc_canon f hn) K blocks) :=
    sc_reach_of_feedBlocksRev f hn (sc_canon (K := K) f hn) K blocks
  have hEq : sc_feedBlocksRev f hn (sc_canon f hn) K blocks = (a, emptyPrefix hn) := by
    change sc_feedBlocksRev f hn ((fun _ : Fin K => f sc_zeroWord), emptyPrefix hn) K blocks =
      (a, emptyPrefix hn)
    rw [sc_feedBlocksRev_spec f hn (fun _ : Fin K => f sc_zeroWord) K (le_refl K) blocks]
    change (fun i : Fin K => if h : i.val < K then f (blocks ⟨i.val, h⟩)
        else (fun _ : Fin K => f sc_zeroWord) ⟨i.val - K, by omega⟩,
      emptyPrefix hn) = (a, emptyPrefix hn)
    refine Prod.ext ?_ rfl
    funext i
    dsimp only
    rw [dif_pos i.isLt]
    exact hpre (a i)
  rw [hEq] at hreach
  have h2 : Relation.ReflTransGen
      (fun a b => step0 (K := K) f a = b ∨ step1 (K := K) f a = b)
      (a, emptyPrefix hn) (a, ⟨j, w⟩) := by
    rw [← sc_feed_prefix_from_empty f hn a w]
    exact sc_reach_of_feed f (a, emptyPrefix hn) j.val w
  exact hreach.trans h2

/-- **强连通性**：分块机的 `step0/step1` 转移图强连通（`f` 满射、`n, K ≥ 1`）。 -/
theorem blockStronglyConnected (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hf : Function.Surjective f) :
    QStronglyConnected (step0 (K := K) f) (step1 (K := K) f) := by
  intro p q
  obtain ⟨a, ⟨j, w⟩⟩ := q
  exact (sc_reach_to_canon f hn hK p).trans
    (sc_reach_from_canon f hn hK hf (a := a) (j := j) w)

-- === SC END ===

end StronglyConnected

-- === PHASE CONTRIB ===

/-! ## 八、逐滞后相位下界 `blockPhase_lower`

对固定滞后 `m`，按相位 `j = 前缀长度` 分解
`∑_q π q * (g m q)^2 = (1/n) * ∑_j V j`，再分 `n ≤ m` 与 `m < n` 两种情形计数。 -/

section PhaseContrib

variable {n k K : ℕ}

/-- 符号位平方为 `1`。 -/
theorem phase_signWord_sq {m : ℕ} (x : Fin m → Bool) (i : Fin m) :
    (signWord x i) ^ 2 = 1 := by
  unfold signWord
  cases x i <;> norm_num

/-- 符号位绝对值为 `1`。 -/
theorem phase_abs_signWord {m : ℕ} (x : Fin m → Bool) (i : Fin m) :
    |signWord x i| = 1 := by
  unfold signWord
  cases x i <;> norm_num

/-- 满射时条件均值的绝对值不超过 `1`。 -/
theorem phase_abs_condMean_le_one {f : (Fin n → Bool) → Fin k}
    (hf : Function.Surjective f) (a : Fin k) (i : Fin n) :
    |condMean f a i| ≤ 1 := by
  have hcard : 0 < fiberCard f a := by
    obtain ⟨x, hx⟩ := hf a
    unfold fiberCard
    exact Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
  have hCpos : (0 : ℚ) < (fiberCard f a : ℚ) := by exact_mod_cast hcard
  unfold condMean
  rw [abs_div, abs_of_pos hCpos, div_le_one hCpos]
  calc |∑ x : Fin n → Bool, (if f x = a then signWord x i else 0)|
      ≤ ∑ x : Fin n → Bool, |if f x = a then signWord x i else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : Fin n → Bool, (if f x = a then (1 : ℚ) else 0) := by
        refine Finset.sum_congr rfl ?_
        intro x _
        by_cases h : f x = a
        · simp [h, phase_abs_signWord]
        · simp [h]
    _ = (fiberCard f a : ℚ) := by
        have hboole : (∑ x : Fin n → Bool, (if f x = a then (1 : ℚ) else 0))
            = ((Finset.univ.filter (fun x : Fin n → Bool => f x = a)).card : ℚ) := by
          simpa using (Finset.sum_boole (fun x : Fin n → Bool => f x = a) Finset.univ :
            (∑ x ∈ Finset.univ, (if f x = a then (1 : ℚ) else 0)) = _)
        rw [hboole]
        unfold fiberCard
        rw [Fintype.card_subtype]

/-- `wCoord f i ≤ 1`：条件均值的平方不超过 `1`，再对概率分布求和。 -/
theorem phase_wCoord_le_one {f : (Fin n → Bool) → Fin k}
    (hf : Function.Surjective f) (i : Fin n) :
    wCoord f i ≤ 1 := by
  unfold wCoord
  calc (∑ a : Fin k, pOf f a * (condMean f a i) ^ 2)
      ≤ ∑ a : Fin k, pOf f a * 1 := by
        refine Finset.sum_le_sum ?_
        intro a _
        exact mul_le_mul_of_nonneg_left
          ((sq_le_one_iff_abs_le_one _).mpr (phase_abs_condMean_le_one hf a i)) (pOf_nonneg f a)
    _ = 1 := by simp [sum_pOf]

/-- 队列权重乘积和：`∑_a ∏_i p_{a_i} = 1`。 -/
theorem phase_sum_queue_prod (f : (Fin n → Bool) → Fin k) :
    (∑ a : Fin K → Fin k, ∏ i : Fin K, pOf f (a i)) = 1 := by
  calc (∑ a : Fin K → Fin k, ∏ i : Fin K, pOf f (a i))
      = ∏ i : Fin K, ∑ a : Fin k, pOf f a :=
        (Fintype.prod_sum (f := fun (_ : Fin K) (a : Fin k) => pOf f a)).symm
    _ = ∏ i : Fin K, (1 : ℚ) := by simp [sum_pOf]
    _ = 1 := by simp

/-- 指定槽位带条件均值平方的队列求和：`∑_a (∏ p) * condMean(a slot, i)^2 = wCoord f i`。 -/
theorem phase_sum_queue_prod_cond (f : (Fin n → Bool) → Fin k)
    (slot : Fin K) (i : Fin n) :
    (∑ a : Fin K → Fin k, (∏ r : Fin K, pOf f (a r)) * (condMean f (a slot) i) ^ 2)
      = wCoord f i := by
  let g : Fin K → Fin k → ℚ :=
    fun r x => pOf f x * (if r = slot then (condMean f x i) ^ 2 else 1)
  have hg : ∀ a : Fin K → Fin k,
      (∏ r : Fin K, pOf f (a r)) * (condMean f (a slot) i) ^ 2
        = ∏ r : Fin K, g r (a r) := by
    intro a
    have hprod : ∏ r : Fin K, g r (a r)
        = (∏ r : Fin K, pOf f (a r)) *
            ∏ r : Fin K, (if r = slot then (condMean f (a slot) i) ^ 2 else 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl ?_
      intro r _
      by_cases h : r = slot
      · subst h; simp [g]
      · simp [g, h]
    rw [hprod]
    have hite : (∏ r : Fin K, (if r = slot then (condMean f (a slot) i) ^ 2 else 1))
        = (condMean f (a slot) i) ^ 2 := by
      simpa using (Finset.prod_ite_eq' Finset.univ slot
        (fun _ : Fin K => (condMean f (a slot) i) ^ 2))
    rw [hite]
  calc (∑ a : Fin K → Fin k, (∏ r : Fin K, pOf f (a r)) * (condMean f (a slot) i) ^ 2)
      = ∑ a : Fin K → Fin k, ∏ r : Fin K, g r (a r) :=
        Finset.sum_congr rfl (fun a _ => hg a)
    _ = ∏ r : Fin K, ∑ x : Fin k, g r x := (Fintype.prod_sum (f := g)).symm
    _ = (∑ x : Fin k, g slot x) * ∏ r ∈ Finset.univ.erase slot, ∑ x : Fin k, g r x := by
        rw [Finset.mul_prod_erase Finset.univ (fun r : Fin K => ∑ x : Fin k, g r x)
          (Finset.mem_univ slot)]
    _ = wCoord f i := by
        have hslot : (∑ x : Fin k, g slot x) = wCoord f i := by
          simp only [g]
          rfl
        have hrest : (∏ r ∈ Finset.univ.erase slot, ∑ x : Fin k, g r x) = 1 := by
          refine Finset.prod_eq_one ?_
          intro r hr
          have hne : r ≠ slot := Finset.ne_of_mem_erase hr
          simp only [g, if_neg hne]
          simpa using sum_pOf f
        rw [hslot, hrest, mul_one]

/-- 读头在前缀相位（`1 ≤ m ≤ j`）的取值。 -/
theorem phase_blockHead_prefix (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) {m : ℕ}
    (hm : 1 ≤ m) {j : Fin n} (hj : m ≤ j.val) (a : Fin K → Fin k) (w : Fin j.val → Bool) :
    blockHead (K := K) f hn m (a, ⟨j, w⟩) = signWord w ⟨j.val - m, by omega⟩ := by
  unfold blockHead
  dsimp only
  rw [dif_pos ⟨hm, hj⟩]

/-- 读头在块相位（`j < m` 且 `m - j ≤ K*n`）的取值。 -/
theorem phase_blockHead_block (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) {m : ℕ}
    (hm : 1 ≤ m) {j : Fin n} (hj : j.val < m) (hK : m - j.val ≤ K * n)
    (a : Fin K → Fin k) (w : Fin j.val → Bool) :
    blockHead (K := K) f hn m (a, ⟨j, w⟩) =
      condMean f (a ⟨(m - j.val - 1) / n, by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < n)]; omega⟩)
        ⟨n - 1 - (m - j.val - 1) % n, by
        have := Nat.mod_lt (m - j.val - 1) (by omega : 0 < n); omega⟩ := by
  unfold blockHead
  dsimp only
  rw [dif_neg (by omega), dif_pos (by omega)]

/-- 读头在窗口外（`j < m` 且 `K*n < m - j`）取 `0`。 -/
theorem phase_blockHead_zero (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) {m : ℕ}
    (hm : 1 ≤ m) {j : Fin n} (hj : j.val < m) (hK : K * n < m - j.val)
    (a : Fin K → Fin k) (w : Fin j.val → Bool) :
    blockHead (K := K) f hn m (a, ⟨j, w⟩) = 0 := by
  unfold blockHead
  dsimp only
  rw [dif_neg (by omega), dif_neg (by omega)]

/-- 相位 `j` 的总贡献 `V j`：前缀相位为 `1`，块相位为对应坐标的 `wCoord`，窗口外为 `0`。 -/
noncomputable def phaseV (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (m : ℕ) (j : Fin n) : ℚ :=
  if m ≤ j.val then 1
  else if m - j.val ≤ K * n then
    wCoord f ⟨n - 1 - (m - j.val - 1) % n, by
      have := Nat.mod_lt (m - j.val - 1) (by omega : 0 < n); omega⟩
  else 0

/-- 固定相位 `j` 的层和 `= (1/n) * V j`。 -/
theorem phase_layer_eq (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m)
    (j : Fin n) :
    (∑ a : Fin K → Fin k, ∑ w : Fin j.val → Bool,
        blockPi (K := K) f hn (a, ⟨j, w⟩) * (blockHead (K := K) f hn m (a, ⟨j, w⟩)) ^ 2)
      = (1 / (n : ℚ)) * phaseV (K := K) f hn m j := by
  by_cases hA : m ≤ j.val
  · simp only [phaseV, if_pos hA]
    have hrow : ∀ a : Fin K → Fin k,
        (∑ w : Fin j.val → Bool,
          blockPi (K := K) f hn (a, ⟨j, w⟩) * (blockHead (K := K) f hn m (a, ⟨j, w⟩)) ^ 2)
          = 1 / (n : ℚ) * ∏ i : Fin K, pOf f (a i) := by
      intro a
      have hw : ∀ w : Fin j.val → Bool,
          blockPi (K := K) f hn (a, ⟨j, w⟩) * (blockHead (K := K) f hn m (a, ⟨j, w⟩)) ^ 2
            = blockPi (K := K) f hn (a, ⟨j, w⟩) := by
        intro w
        rw [phase_blockHead_prefix (K := K) f hn hm hA a w, phase_signWord_sq, mul_one]
      rw [Finset.sum_congr rfl (fun w _ => hw w)]
      exact sum_prefix_layer f hn a j
    rw [Finset.sum_congr rfl (fun a _ => hrow a)]
    rw [← Finset.mul_sum, phase_sum_queue_prod, mul_one]
  · have hjm : j.val < m := by omega
    by_cases hB : m - j.val ≤ K * n
    · simp only [phaseV, if_neg hA, if_pos hB]
      have hrow : ∀ a : Fin K → Fin k,
          (∑ w : Fin j.val → Bool,
            blockPi (K := K) f hn (a, ⟨j, w⟩) * (blockHead (K := K) f hn m (a, ⟨j, w⟩)) ^ 2)
            = 1 / (n : ℚ) * ((∏ i : Fin K, pOf f (a i)) *
                (condMean f (a ⟨(m - j.val - 1) / n, by
                  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < n)]; omega⟩)
                  ⟨n - 1 - (m - j.val - 1) % n, by
                  have := Nat.mod_lt (m - j.val - 1) (by omega : 0 < n); omega⟩) ^ 2) := by
        intro a
        have hw : ∀ w : Fin j.val → Bool,
            blockPi (K := K) f hn (a, ⟨j, w⟩) * (blockHead (K := K) f hn m (a, ⟨j, w⟩)) ^ 2
              = blockPi (K := K) f hn (a, ⟨j, w⟩) *
                  (condMean f (a ⟨(m - j.val - 1) / n, by
                    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < n)]; omega⟩)
                    ⟨n - 1 - (m - j.val - 1) % n, by
                    have := Nat.mod_lt (m - j.val - 1) (by omega : 0 < n); omega⟩) ^ 2 := by
          intro w
          rw [phase_blockHead_block (K := K) f hn hm hjm hB a w]
        rw [Finset.sum_congr rfl (fun w _ => hw w)]
        rw [← Finset.sum_mul, sum_prefix_layer f hn a j]
        ring
      rw [Finset.sum_congr rfl (fun a _ => hrow a)]
      rw [← Finset.mul_sum]
      congr 1
      exact phase_sum_queue_prod_cond (K := K) (f := f)
        (slot := ⟨(m - j.val - 1) / n, by
          rw [Nat.div_lt_iff_lt_mul (by omega : 0 < n)]; omega⟩)
        (i := ⟨n - 1 - (m - j.val - 1) % n, by
          have := Nat.mod_lt (m - j.val - 1) (by omega : 0 < n); omega⟩)
    · have hB' : K * n < m - j.val := by omega
      simp only [phaseV, if_neg hA, if_neg hB]
      have hzero : ∀ a : Fin K → Fin k, ∀ w : Fin j.val → Bool,
          blockPi (K := K) f hn (a, ⟨j, w⟩) * (blockHead (K := K) f hn m (a, ⟨j, w⟩)) ^ 2 = 0 := by
        intro a w
        rw [phase_blockHead_zero (K := K) f hn hm hjm hB' a w]
        ring
      simp only [hzero, Finset.sum_const_zero, mul_zero]

/-- 相位分解恒等式：`∑_q π q g_m(q)^2 = (1/n) * ∑_j V j`。 -/
theorem phase_total_eq (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m) :
    (∑ q : BlockQ n k K,
        blockPi (K := K) f hn q * (blockHead (K := K) f hn m q) ^ 2)
      = (1 / (n : ℚ)) * ∑ j : Fin n, phaseV (K := K) f hn m j := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sigma]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => phase_layer_eq f hn hm j)

/-- `n ≤ m` 时，相位贡献之和恰为整块得分 `W(f)`：坐标下标是循环移位。 -/
theorem phaseV_sum_eq (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) {m : ℕ}
    (hmn : n ≤ m) (hmK : m ≤ K * n) :
    (∑ j : Fin n, phaseV (K := K) f hn m j) = blockW f := by
  haveI : NeZero n := ⟨by omega⟩
  set r := m % n with hr
  set c : Fin n := ⟨(n - r) % n, Nat.mod_lt _ (by omega)⟩ with hc
  have hbij : Function.Bijective (fun j : Fin n => j + c) := (Equiv.addRight c).bijective
  have hnr : r < n := by rw [hr]; exact Nat.mod_lt _ (by omega)
  have hdm : m = n * (m / n) + r := by rw [hr]; exact (Nat.div_add_mod m n).symm
  unfold blockW
  rw [← hbij.sum_comp (wCoord f)]
  apply Finset.sum_congr rfl
  intro j _
  have hnot : ¬ m ≤ j.val := by omega
  have hle : m - j.val ≤ K * n := by omega
  simp only [phaseV, if_neg hnot, if_pos hle]
  congr 1
  apply Fin.ext
  change n - 1 - (m - j.val - 1) % n = (j + c).val
  have hval : (j + c).val = (j.val + n - r) % n := by
    simp only [Fin.val_add, hc]
    rw [Nat.add_mod_mod]
    congr 1
    omega
  rw [hval]
  by_cases hjr : j.val < r
  · have hmod : (m - j.val - 1) % n = r - 1 - j.val := by
      have hnum : m - j.val - 1 = n * (m / n) + (r - 1 - j.val) := by omega
      rw [hnum, Nat.mul_add_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hmod2 : (j.val + n - r) % n = j.val + n - r := by
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod2]
    omega
  · have hmod : (m - j.val - 1) % n = n - 1 - (j.val - r) := by
      have hq1 : 1 ≤ m / n := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < n)]
        omega
      have hqmul : n * (m / n) = n * (m / n - 1) + n := by
        conv_lhs => rw [show m / n = (m / n - 1) + 1 from by omega]
        rw [Nat.mul_add, Nat.mul_one]
      have hnum : m - j.val - 1 = n * (m / n - 1) + (n - 1 - (j.val - r)) := by omega
      rw [hnum, Nat.mul_add_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hmod2 : (j.val + n - r) % n = j.val - r := by
      have h1 : j.val + n - r = (j.val - r) + n * 1 := by omega
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod2]
    omega

/-- 把 `Fin n` 上的求和改写成 `Finset.range n` 上的求和（越界处补 `0`）。 -/
theorem phase_sum_fin_range (g : Fin n → ℚ) :
    (∑ j : Fin n, g j) = ∑ j ∈ Finset.range n, (if h : j < n then g ⟨j, h⟩ else 0) := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < n then g ⟨j, h⟩ else 0) n]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [dif_pos i.isLt]

/-- `m < n` 时，相位贡献之和至少为整块得分 `W(f)`：前缀相位贡献 `1`，块相位补齐坐标。 -/
theorem phaseV_sum_ge {f : (Fin n → Bool) → Fin k} (hn : 1 ≤ n)
    (hf : Function.Surjective f) {m : ℕ} (hm : 1 ≤ m) (hmn : m < n) (hmK : m ≤ K * n) :
    blockW f ≤ ∑ j : Fin n, phaseV (K := K) f hn m j := by
  let Vbar : ℕ → ℚ := fun j => if h : j < n then phaseV (K := K) f hn m ⟨j, h⟩ else 0
  let Wbar : ℕ → ℚ := fun i => if h : i < n then wCoord f ⟨i, h⟩ else 0
  let U : ℕ → ℚ := fun j => if h : j < m then wCoord f ⟨n - m + j, by omega⟩ else 0
  have hfinV : (∑ j : Fin n, phaseV (K := K) f hn m j) = ∑ j ∈ Finset.range n, Vbar j :=
    phase_sum_fin_range (fun j => phaseV (K := K) f hn m j)
  have hfinW : blockW f = ∑ i ∈ Finset.range n, Wbar i := by
    unfold blockW
    exact phase_sum_fin_range (fun i => wCoord f i)
  have hV1 : ∀ j (hj : j ∈ Finset.range m), Vbar j = U j := by
    intro j hj
    have hjlt : j < m := Finset.mem_range.mp hj
    have hjn : j < n := by omega
    have hnot' : ¬ m ≤ (⟨j, hjn⟩ : Fin n).val := by simp only [Fin.val_mk]; omega
    have hle' : m - (⟨j, hjn⟩ : Fin n).val ≤ K * n := by simp only [Fin.val_mk]; omega
    simp only [Vbar, U, dif_pos hjn, dif_pos hjlt, phaseV, if_neg hnot', if_pos hle']
    congr 1
    apply Fin.ext
    change n - 1 - (m - j - 1) % n = n - m + j
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hV2 : ∀ t (ht : t ∈ Finset.range (n - m)), Vbar (m + t) = 1 := by
    intro t ht
    have htlt : t < n - m := Finset.mem_range.mp ht
    have hjn : m + t < n := by omega
    have hle' : m ≤ (⟨m + t, hjn⟩ : Fin n).val := by simp only [Fin.val_mk]; omega
    simp only [Vbar, dif_pos hjn, phaseV, if_pos hle']
  have hR : (∑ j ∈ Finset.range n, Vbar j)
      = (∑ j ∈ Finset.range m, U j) + ((n - m : ℕ) : ℚ) := by
    conv_lhs => rw [show n = m + (n - m) from by omega]
    rw [Finset.sum_range_add]
    have h1 : (∑ x ∈ Finset.range m, Vbar x) = ∑ x ∈ Finset.range m, U x :=
      Finset.sum_congr rfl hV1
    have h2 : (∑ x ∈ Finset.range (n - m), Vbar (m + x))
        = ∑ _x ∈ Finset.range (n - m), (1 : ℚ) :=
      Finset.sum_congr rfl hV2
    rw [h1, h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
  have hLs : (∑ i ∈ Finset.range n, Wbar i)
      = (∑ i ∈ Finset.range (n - m), Wbar i) + (∑ j ∈ Finset.range m, U j) := by
    conv_lhs => rw [show n = (n - m) + m from by omega]
    rw [Finset.sum_range_add]
    have h2 : (∑ x ∈ Finset.range m, Wbar ((n - m) + x)) = ∑ x ∈ Finset.range m, U x := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj' : j < m := Finset.mem_range.mp hj
      have hjn : (n - m) + j < n := by omega
      simp only [Wbar, U, dif_pos hjn, dif_pos hj']
    rw [h2]
  have hbound : (∑ i ∈ Finset.range (n - m), Wbar i) ≤ ((n - m : ℕ) : ℚ) := by
    calc (∑ i ∈ Finset.range (n - m), Wbar i)
        ≤ ∑ _i ∈ Finset.range (n - m), (1 : ℚ) := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have hi' : i < n - m := Finset.mem_range.mp hi
          have hin : i < n := by omega
          simp only [Wbar, dif_pos hin]
          exact phase_wCoord_le_one hf ⟨i, hin⟩
      _ = ((n - m : ℕ) : ℚ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          norm_num
  calc blockW f = ∑ i ∈ Finset.range n, Wbar i := hfinW
    _ = (∑ i ∈ Finset.range (n - m), Wbar i) + (∑ j ∈ Finset.range m, U j) := hLs
    _ ≤ ((n - m : ℕ) : ℚ) + (∑ j ∈ Finset.range m, U j) := by linarith
    _ = (∑ j ∈ Finset.range m, U j) + ((n - m : ℕ) : ℚ) := by ring
    _ = ∑ j ∈ Finset.range n, Vbar j := hR.symm
    _ = ∑ j : Fin n, phaseV (K := K) f hn m j := hfinV.symm

/-- **逐滞后相位下界**：`1 ≤ m ≤ K*n` 时，`W(f)/n ≤ ∑_q π q * g_m(q)^2`。 -/
theorem blockPhase_lower (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (hf : Function.Surjective f) :
    ∀ m : ℕ, 1 ≤ m → m ≤ K * n →
      blockW f / n ≤ ∑ q : BlockQ n k K,
        blockPi (K := K) f hn q * (blockHead (K := K) f hn m q) ^ 2 := by
  intro m hm hmK
  rw [phase_total_eq f hn hm]
  have hsum : blockW f ≤ ∑ j : Fin n, phaseV (K := K) f hn m j := by
    by_cases hnm : n ≤ m
    · exact le_of_eq (phaseV_sum_eq f hn hnm hmK).symm
    · exact phaseV_sum_ge hn hf hm (by omega) hmK
  calc blockW f / n = (1 / (n : ℚ)) * blockW f := by
        rw [div_eq_inv_mul, one_div]
    _ ≤ (1 / (n : ℚ)) * ∑ j : Fin n, phaseV (K := K) f hn m j :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

end PhaseContrib

/-! ## 六、读头准则、条件主定理与缺口 -/

section Readhead

variable {n k K : ℕ}

/-- **机内读头准则（到 `H` 为止）**：若 `π·g m` 对 `1 ≤ m < H` 一步推进到 `π·g (m+1)`，
则对 `1 ≤ m ≤ H`，`lamM m = ∑ π q (g m q)²`。（只要求 `m < H` 的递推；`m = H` 处不需要。） -/
theorem lamM_eq_of_readhead_upTo {r : ℕ} (M : Machine r) (π : Fin r → ℚ) (g : ℕ → Fin r → ℚ) (H : ℕ)
    (hpos : ∀ q, π q ≠ 0)
    (h1 : M.uVec π = fun q => π q * g 1 q)
    (hstep : ∀ m : ℕ, 1 ≤ m → m < H →
      advance M (fun q => π q * g m q) = fun q => π q * g (m + 1) q) :
    ∀ m : ℕ, 1 ≤ m → m ≤ H → M.lamM π m = ∑ q, π q * (g m q) ^ 2 := by
  have hiter : ∀ n : ℕ, n < H → iterVec M π n = fun q => π q * g (n + 1) q := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [iterVec_zero]
      exact h1
    | succ n ih =>
      intro hn
      rw [iterVec_succ, ih (by omega)]
      exact hstep (n + 1) (by omega) hn
  intro m hm hH
  rw [lamM_eq_iterVec, hiter (m - 1) (by omega)]
  have hm' : m - 1 + 1 = m := by omega
  rw [hm']
  unfold wNormSq
  refine Finset.sum_congr rfl (fun q _ => ?_)
  have hq := hpos q
  field_simp [hq]

/-- **抽象读头准则（到 `H` 为止）**。 -/
theorem lamM_eq_of_readheadQ_upTo {Q : Type*} [Fintype Q] [DecidableEq Q] {r : ℕ}
    (e : Q ≃ Fin r) (s0 s1 : Q → Q) (π : Q → ℚ) (g : ℕ → Q → ℚ) (H : ℕ)
    (hpos : ∀ q, π q ≠ 0)
    (h1 : ∀ q, QU s0 s1 π q = π q * g 1 q)
    (hstep : ∀ m : ℕ, 1 ≤ m → m < H → ∀ q,
      QAdvance s0 s1 (fun p => π p * g m p) q = π q * g (m + 1) q) :
    ∀ m : ℕ, 1 ≤ m → m ≤ H →
      (toMachine e s0 s1).lamM (pushPi e π) m = ∑ q : Q, π q * (g m q) ^ 2 := by
  intro m hm hH
  have hmain := lamM_eq_of_readhead_upTo (toMachine e s0 s1) (pushPi e π)
    (fun m i => g m (e.symm i)) H ?hpos' ?h1' ?hstep' m hm hH
  · rw [hmain, sum_Fin_eq_sum_Q e]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    simp [pushPi]
  · intro i
    exact hpos (e.symm i)
  · funext i
    have := uVec_push e s0 s1 π (e.symm i)
    simpa [pushPi, pushF] using this.trans (h1 (e.symm i))
  · intro m' hm1 hmH
    funext i
    have h2 := hstep m' hm1 hmH (e.symm i)
    have hthis : advance (toMachine e s0 s1) (pushF e (fun p => π p * g m' p)) i
        = QAdvance s0 s1 (fun p => π p * g m' p) (e.symm i) := by
      simpa using advance_push e s0 s1 (fun p => π p * g m' p) (e.symm i)
    have hleft : advance (toMachine e s0 s1) (fun i => pushPi e π i * g m' (e.symm i))
        = advance (toMachine e s0 s1) (pushF e (fun p => π p * g m' p)) := rfl
    rw [hleft, hthis, h2]
    rfl

/-- 分块机读头准则（到 `K*n` 为止；`hstep` 只需 `m < K*n`）。 -/
theorem blockLamM_eq_upTo (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n)
    (hf : Function.Surjective f) {R : ℕ} (e : BlockQ n k K ≃ Fin R)
    (h1 : ∀ q : BlockQ n k K,
      QU (step0 (K := K) f) (step1 (K := K) f) (blockPi (K := K) f hn) q =
        blockPi (K := K) f hn q * blockHead (K := K) f hn 1 q)
    (hstep : ∀ m : ℕ, 1 ≤ m → m < K * n → ∀ q : BlockQ n k K,
      QAdvance (step0 (K := K) f) (step1 (K := K) f)
          (fun p => blockPi (K := K) f hn p * blockHead (K := K) f hn m p) q =
        blockPi (K := K) f hn q * blockHead (K := K) f hn (m + 1) q) :
    ∀ m : ℕ, 1 ≤ m → m ≤ K * n →
      (toMachine e (step0 (K := K) f) (step1 (K := K) f)).lamM
        (pushPi e (blockPi (K := K) f hn)) m =
        ∑ q : BlockQ n k K, blockPi (K := K) f hn q * (blockHead (K := K) f hn m q) ^ 2 :=
  lamM_eq_of_readheadQ_upTo e (step0 (K := K) f) (step1 (K := K) f)
    (blockPi (K := K) f hn) (blockHead (K := K) f hn) (K * n)
    (fun q => ne_of_gt (blockPi_pos hn hf q)) h1 hstep

/-- 取标准等价 `BlockQ ≃ Fin (k^K * (2^n − 1))` 的 `blockLamM_eq`。 -/
theorem blockLamM_eq (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n)
    (hf : Function.Surjective f)
    (h1 : ∀ q : BlockQ n k K,
      QU (step0 (K := K) f) (step1 (K := K) f) (blockPi (K := K) f hn) q =
        blockPi (K := K) f hn q * blockHead (K := K) f hn 1 q)
    (hstep : ∀ m : ℕ, 1 ≤ m → m < K * n → ∀ q : BlockQ n k K,
      QAdvance (step0 (K := K) f) (step1 (K := K) f)
          (fun p => blockPi (K := K) f hn p * blockHead (K := K) f hn m p) q =
        blockPi (K := K) f hn q * blockHead (K := K) f hn (m + 1) q) :
    ∀ m : ℕ, 1 ≤ m → m ≤ K * n →
      (toMachine (Fintype.equivFinOfCardEq (card_blockQ n k K)) (step0 (K := K) f) (step1 (K := K) f)).lamM
        (pushPi (Fintype.equivFinOfCardEq (card_blockQ n k K)) (blockPi (K := K) f hn)) m =
        ∑ q : BlockQ n k K, blockPi (K := K) f hn q * (blockHead (K := K) f hn m q) ^ 2 :=
  blockLamM_eq_upTo f hn hf _ h1 hstep

/-- **条件主定理（修订版）**：`hstep` 只需 `m < K*n`；结论对 `1≤m≤h≤K*n`。 -/
theorem rate_block_lower_cond
    {n k K h : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hK : 1 ≤ K) (hh : h ≤ K * n)
    (f : (Fin n → Bool) → Fin k) (hf : Function.Surjective f)
    (hstat : QIsStationary (step0 (K := K) f) (step1 (K := K) f) (blockPi (K := K) f hn))
    (hsc : QStronglyConnected (step0 (K := K) f) (step1 (K := K) f))
    (h1 : ∀ q : BlockQ n k K,
      QU (step0 (K := K) f) (step1 (K := K) f) (blockPi (K := K) f hn) q =
        blockPi (K := K) f hn q * blockHead (K := K) f hn 1 q)
    (hstep : ∀ m : ℕ, 1 ≤ m → m < K * n → ∀ q : BlockQ n k K,
      QAdvance (step0 (K := K) f) (step1 (K := K) f)
          (fun p => blockPi (K := K) f hn p * blockHead (K := K) f hn m p) q =
        blockPi (K := K) f hn q * blockHead (K := K) f hn (m + 1) q)
    (hphase : ∀ m : ℕ, 1 ≤ m → m ≤ K * n →
      blockW f / n ≤ ∑ q : BlockQ n k K, blockPi (K := K) f hn q * (blockHead (K := K) f hn m q) ^ 2) :
    ∃ (R : ℕ) (M : Machine R) (π : Fin R → ℚ),
      R = k ^ K * (2 ^ n - 1) ∧
      M.StronglyConnected ∧ M.IsStationary π ∧ (∀ q, 0 < π q) ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ h → blockW f / n ≤ M.lamM π m := by
  let e : BlockQ n k K ≃ Fin (k ^ K * (2 ^ n - 1)) :=
    Fintype.equivFinOfCardEq (card_blockQ n k K)
  refine ⟨k ^ K * (2 ^ n - 1), toMachine e (step0 (K := K) f) (step1 (K := K) f),
    pushPi e (blockPi (K := K) f hn), rfl, ?_, ?_, ?_, ?_⟩
  · exact toMachine_stronglyConnected e _ _ hsc
  · refine toMachine_isStationary e _ _ (blockPi (K := K) f hn) (fun q => blockPi_nonneg hn hf q)
      (blockPi_sum f hn) hstat
  · intro i
    exact blockPi_pos hn hf (e.symm i)
  · intro m hm1 hmh
    rw [blockLamM_eq_upTo f hn hf e h1 hstep m hm1 (by omega)]
    exact hphase m hm1 (by omega)


/-- **分块机下界（仅余读头两条递推 h1 / hstep 作为条件）**：平稳、强连通、相位下界已机检消去，
给定 `blockHead_QU` 与 `blockHead_QAdvance`（`m < K*n` 版）即得无条件形。 -/
theorem rate_block_lower_of_readhead
    {n k K h : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hK : 1 ≤ K) (hh : h ≤ K * n)
    (f : (Fin n → Bool) → Fin k) (hf : Function.Surjective f)
    (h1 : ∀ q : BlockQ n k K,
      QU (step0 (K := K) f) (step1 (K := K) f) (blockPi (K := K) f hn) q =
        blockPi (K := K) f hn q * blockHead (K := K) f hn 1 q)
    (hstep : ∀ m : ℕ, 1 ≤ m → m < K * n → ∀ q : BlockQ n k K,
      QAdvance (step0 (K := K) f) (step1 (K := K) f)
          (fun p => blockPi (K := K) f hn p * blockHead (K := K) f hn m p) q =
        blockPi (K := K) f hn q * blockHead (K := K) f hn (m + 1) q) :
    ∃ (R : ℕ) (M : Machine R) (π : Fin R → ℚ),
      R = k ^ K * (2 ^ n - 1) ∧
      M.StronglyConnected ∧ M.IsStationary π ∧ (∀ q, 0 < π q) ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ h → blockW f / n ≤ M.lamM π m :=
  rate_block_lower_cond hn hk hK hh f hf
    (blockIsStationary f hn hK)
    (blockStronglyConnected f hn hK hf)
    h1 hstep
    (blockPhase_lower f hn hf)

end Readhead


-- === READHEAD CONTRIB ===

/-! ## 五·三、封块前驱求和（读头递推所需的 `rh_` 前缀版本） -/

section RhSealSums

variable {n k K : ℕ}

/-- 压入 `x` 后得到 `a` 的前驱队列族：前 `K-1` 格平移自 `a`，被丢弃的最老格任取 `c`。 -/
def rh_predQueue (a : Fin K → Fin k) (c : Fin k) : Fin K → Fin k :=
  fun i => if h : i.val + 1 < K then a ⟨i.val + 1, h⟩ else c

theorem rh_pushQueue_predQueue (a : Fin K → Fin k) (c : Fin k) (hK : 1 ≤ K)
    (x : Fin k) (hx : x = a ⟨0, by omega⟩) :
    pushQueue (rh_predQueue a c) x = a := by
  funext i
  by_cases hi : i.val = 0
  · rw [pushQueue_apply_zero _ _ hi, hx]
    congr 1
    apply Fin.ext
    show (0 : ℕ) = i.val
    omega
  · rw [pushQueue_apply_pos _ _ hi]
    have hlt : i.val - 1 + 1 < K := by have := i.isLt; omega
    simp only [rh_predQueue]
    rw [dif_pos hlt]
    congr 1
    apply Fin.ext
    show i.val - 1 + 1 = i.val
    omega

theorem rh_predQueue_apply_last (a : Fin K → Fin k) (c : Fin k) (hK : 1 ≤ K) :
    rh_predQueue a c ⟨K - 1, by omega⟩ = c := by
  simp only [rh_predQueue]
  rw [dif_neg (by show ¬ (K - 1 + 1 < K); omega)]

theorem rh_eq_predQueue_of_pushQueue {a a' : Fin K → Fin k} {x : Fin k} (hK : 1 ≤ K)
    (h : pushQueue a' x = a) :
    a' = rh_predQueue a (a' ⟨K - 1, by omega⟩) ∧ x = a ⟨0, by omega⟩ := by
  constructor
  · funext i
    by_cases hi : i.val + 1 < K
    · have hpos : (⟨i.val + 1, by omega⟩ : Fin K).val ≠ 0 := by simp
      have hval := congrFun h ⟨i.val + 1, by omega⟩
      rw [pushQueue_apply_pos _ _ hpos] at hval
      have hidx : (⟨i.val + 1 - 1, by omega⟩ : Fin K) = i :=
        Fin.ext (Nat.add_sub_cancel i.val 1)
      rw [hidx] at hval
      simp only [rh_predQueue]
      rw [dif_pos hi]
      simpa using hval
    · have hiK : i.val = K - 1 := by have := i.isLt; omega
      simp only [rh_predQueue]
      rw [dif_neg hi]
      congr 1
      apply Fin.ext
      show i.val = K - 1
      omega
  · have h0 := congrFun h ⟨0, by omega⟩
    rw [pushQueue_apply_zero _ _ rfl] at h0
    exact h0

/-- 对队列 `a'` 求和：`pushQueue a' x = a` 的前驱是全部 `rh_predQueue a c`（`x = a 0` 时）。 -/
theorem rh_sum_queue_push (a : Fin K → Fin k) (hK : 1 ≤ K) (x : Fin k)
    (C : (Fin K → Fin k) → ℚ) :
    (∑ a' : Fin K → Fin k, if pushQueue a' x = a then C a' else 0)
      = if x = a ⟨0, by omega⟩ then ∑ c : Fin k, C (rh_predQueue a c) else 0 := by
  by_cases hx : x = a ⟨0, by omega⟩
  · rw [if_pos hx]
    let e : Fin k ≃ {a' : Fin K → Fin k // pushQueue a' x = a} :=
      { toFun := fun c => ⟨rh_predQueue a c, rh_pushQueue_predQueue a c hK x hx⟩
        invFun := fun a' => a'.1 ⟨K - 1, by omega⟩
        left_inv := fun c => rh_predQueue_apply_last a c hK
        right_inv := fun a' => by
          apply Subtype.ext
          exact (rh_eq_predQueue_of_pushQueue hK a'.2).1.symm }
    have hsum : (∑ a' : Fin K → Fin k, if pushQueue a' x = a then C a' else 0)
        = ∑ a' : {a' : Fin K → Fin k // pushQueue a' x = a}, C a'.1 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype (p := fun a' => pushQueue a' x = a)
        (Finset.univ.filter (fun a' => pushQueue a' x = a)) (by intro a'; simp) C
    rw [hsum]
    exact (Fintype.sum_equiv e (fun c => C (rh_predQueue a c))
      (fun a' : {a' : Fin K → Fin k // pushQueue a' x = a} => C a'.1)
      (fun c => rfl)).symm
  · rw [if_neg hx]
    refine Finset.sum_eq_zero (fun a' _ => ?_)
    by_cases h : pushQueue a' x = a
    · exfalso
      exact hx (rh_eq_predQueue_of_pushQueue hK h).2
    · simp [h]

/-- 封块词换元：`(w, b) ↦ sealWordFrom w b` 是 `(Fin (n-1) → Bool) × Bool ≃ (Fin n → Bool)`。 -/
def rh_sealEquiv (n : ℕ) (hn : 1 ≤ n) : (Fin (n - 1) → Bool) × Bool ≃ (Fin n → Bool) where
  toFun p := sealWordFrom (n := n) p.1 p.2
  invFun u := (fun i => u ⟨i.val, by omega⟩, u ⟨n - 1, by omega⟩)
  left_inv := by
    rintro ⟨w, b⟩
    apply Prod.ext
    · funext i
      simp only [sealWordFrom]
      rw [dif_pos i.isLt]
    · simp only [sealWordFrom]
      rw [dif_neg (by omega : ¬ (n - 1 < n - 1))]
  right_inv := by
    intro u
    funext i
    simp only [sealWordFrom]
    by_cases hi : i.val < n - 1
    · rw [dif_pos hi]
    · rw [dif_neg hi]
      congr 1
      apply Fin.ext
      show n - 1 = i.val
      have := i.isLt
      omega

/-- 封块词最后一位是追加位 `b`。 -/
theorem rh_sealWordFrom_last (hn : 1 ≤ n) (w : Fin (n - 1) → Bool) (b : Bool) :
    sealWordFrom (n := n) w b ⟨n - 1, by omega⟩ = b := by
  simp only [sealWordFrom]
  rw [dif_neg (by omega : ¬ (n - 1 < n - 1))]

/-- 封块词前 `n-1` 位是前缀 `w`。 -/
theorem rh_sealWordFrom_init (hn : 1 ≤ n) (w : Fin (n - 1) → Bool) (b : Bool)
    (i : Fin (n - 1)) :
    sealWordFrom (n := n) w b ⟨i.val, by omega⟩ = w i := by
  simp only [sealWordFrom]
  rw [dif_pos i.isLt]

/-- 把 `b = false/true` 两支（按 `w` 分别求和）合并成对全部 `u : Fin n → Bool` 的求和。 -/
theorem rh_sum_seal_words_both (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n)
    (a a' : Fin K → Fin k) (G : Bool → (Fin (n - 1) → Bool) → ℚ) :
    (∑ w : Fin (n - 1) → Bool,
        if pushQueue a' (f (sealWordFrom (n := n) w false)) = a then G false w else 0)
      + (∑ w : Fin (n - 1) → Bool,
        if pushQueue a' (f (sealWordFrom (n := n) w true)) = a then G true w else 0)
      = ∑ u : Fin n → Bool,
          if pushQueue a' (f u) = a then
            G (u ⟨n - 1, by omega⟩) (fun i : Fin (n - 1) => u ⟨i.val, by omega⟩)
          else 0 := by
  have h := Fintype.sum_equiv (rh_sealEquiv n hn)
    (fun p : (Fin (n - 1) → Bool) × Bool =>
      if pushQueue a' (f (sealWordFrom (n := n) p.1 p.2)) = a then G p.2 p.1 else 0)
    (fun u : Fin n → Bool =>
      if pushQueue a' (f u) = a then
        G (u ⟨n - 1, by omega⟩) (fun i : Fin (n - 1) => u ⟨i.val, by omega⟩)
      else 0)
    (fun p => by
      rcases p with ⟨w, b⟩
      have hlast : sealWordFrom (n := n) w b ⟨n - 1, by omega⟩ = b := rh_sealWordFrom_last hn w b
      have hinit : (fun i : Fin (n - 1) => sealWordFrom (n := n) w b ⟨i.val, by omega⟩) = w := by
        funext i
        exact rh_sealWordFrom_init hn w b i
      change (if pushQueue a' (f (sealWordFrom (n := n) w b)) = a then G b w else 0) =
        if pushQueue a' (f (sealWordFrom (n := n) w b)) = a then
          G (sealWordFrom (n := n) w b ⟨n - 1, by omega⟩)
            (fun i : Fin (n - 1) => sealWordFrom (n := n) w b ⟨i.val, by omega⟩) else 0
      rw [hlast, hinit])
  rw [← h]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  rw [Finset.sum_add_distrib]
  exact add_comm _ _

/-- 封块分支的“两支合并”前驱和（对任意状态函数 `F`；`j = 0` 目标）。 -/
theorem rh_sum_step_seal_combined (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (a : Fin K → Fin k) (F : Bool → BlockQ n k K → ℚ) :
    (∑ p : BlockQ n k K, if step f false p = (a, emptyPrefix hn) then F false p else 0)
      + (∑ p : BlockQ n k K, if step f true p = (a, emptyPrefix hn) then F true p else 0)
      = ∑ u : Fin n → Bool,
          if f u = a ⟨0, by omega⟩ then
            ∑ c : Fin k, F (u ⟨n - 1, by omega⟩)
              (rh_predQueue a c, ⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩)
          else 0 := by
  have hb : ∀ b : Bool,
      (∑ p : BlockQ n k K, if step f b p = (a, emptyPrefix hn) then F b p else 0)
        = ∑ a' : Fin K → Fin k, ∑ w : Fin (n - 1) → Bool,
            if pushQueue a' (f (sealWordFrom (n := n) w b)) = a then
              F b (a', ⟨⟨n - 1, by omega⟩, w⟩) else 0 := by
    intro b
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    rw [Fintype.sum_sigma]
    rw [Fintype.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
    · refine Finset.sum_congr rfl (fun w _ => ?_)
      have hj : (⟨n - 1, by omega⟩ : Fin n).val + 1 = n := by
        show n - 1 + 1 = n
        omega
      rw [step_seal f hj]
      by_cases h : pushQueue a' (f (sealWordFrom (n := n) w b)) = a
      · have hst : (pushQueue a' (f (sealWordFrom (n := n) w b)),
            (⟨⟨0, by omega⟩, fun i => Fin.elim0 i⟩ : Prefix n)) = (a, emptyPrefix hn) := by
          rw [h]
          rfl
        rw [if_pos hst, if_pos h]
      · have hst : (pushQueue a' (f (sealWordFrom (n := n) w b)),
            (⟨⟨0, by omega⟩, fun i => Fin.elim0 i⟩ : Prefix n)) ≠ (a, emptyPrefix hn) := by
          intro heq
          exact h (congrArg Prod.fst heq)
        rw [if_neg hst, if_neg h]
    · intro j' hj'
      have hjlt : j'.val + 1 < n := by
        have := j'.isLt
        have hne : j'.val ≠ n - 1 := fun h => hj' (Fin.ext h)
        omega
      refine Finset.sum_eq_zero (fun w _ => ?_)
      rw [step_append f hjlt]
      have hne : (a', (⟨⟨j'.val + 1, hjlt⟩, Fin.snoc w b⟩ : Prefix n)) ≠ (a, emptyPrefix hn) := by
        intro heq
        have hp := congrArg Prod.snd heq
        have hval : j'.val + 1 = 0 := by
          have h1 := congrArg (fun x : Fin n => x.val) (congrArg Sigma.fst hp)
          simpa [emptyPrefix] using h1
        omega
      rw [if_neg hne]
  rw [hb false, hb true, ← Finset.sum_add_distrib]
  have hstep' : ∀ a' : Fin K → Fin k,
      ((∑ w : Fin (n - 1) → Bool,
          if pushQueue a' (f (sealWordFrom (n := n) w false)) = a then
            F false (a', (⟨⟨n - 1, by omega⟩, w⟩ : Prefix n)) else 0) +
        (∑ w : Fin (n - 1) → Bool,
          if pushQueue a' (f (sealWordFrom (n := n) w true)) = a then
            F true (a', (⟨⟨n - 1, by omega⟩, w⟩ : Prefix n)) else 0)) =
      ∑ u : Fin n → Bool,
        if pushQueue a' (f u) = a then
          F (u ⟨n - 1, by omega⟩)
            (a', (⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩ : Prefix n))
        else 0 := by
    intro a'
    exact rh_sum_seal_words_both (K := K) f hn a a'
      (fun b (w : Fin (n - 1) → Bool) => F b (a', (⟨⟨n - 1, by omega⟩, w⟩ : Prefix n)))
  simp_rw [hstep']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  exact rh_sum_queue_push a hK (f u) (fun a' => F (u ⟨n - 1, by omega⟩)
    (a', (⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩ : Prefix n)))

end RhSealSums

/-! ## 五·四、读头展开与权重计算 -/

section RhReadhead

variable {n k K : ℕ}

/-! ### 读头的基本展开 -/

theorem rh_blockHead_prefix (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n)
    (a : Fin K → Fin k) (p : Prefix n) (m : ℕ)
    (hm : 1 ≤ m) (hmj : m ≤ p.1.val) :
    blockHead f hn m (a, p) = signWord p.2 ⟨p.1.val - m, by omega⟩ := by
  obtain ⟨j, w⟩ := p
  unfold blockHead
  dsimp only
  rw [dif_pos ⟨hm, hmj⟩]

theorem rh_blockHead_queue (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n)
    (aq : Fin K → Fin k) (p : Prefix n) (m : ℕ)
    (hmj : p.1.val < m) (hmK : m - p.1.val ≤ K * n) :
    blockHead f hn m (aq, p) =
      condMean f (aq ⟨(m - p.1.val - 1) / n, by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < n)]
        omega⟩)
        ⟨n - 1 - (m - p.1.val - 1) % n, by
        have := Nat.mod_lt (m - p.1.val - 1) (by omega : 0 < n)
        omega⟩ := by
  obtain ⟨j, w⟩ := p
  dsimp only at hmj hmK
  unfold blockHead
  dsimp only
  have h1 : ¬ (1 ≤ m ∧ m ≤ j.val) := by omega
  rw [dif_neg h1]
  have h2 : 1 ≤ m - j.val ∧ m - j.val ≤ K * n := by omega
  rw [dif_pos h2]

theorem rh_blockHead_zero (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n)
    (a : Fin K → Fin k) (m : ℕ) (hm : 1 ≤ m) (hmK : m ≤ K * n) :
    blockHead f hn m (a, emptyPrefix hn) =
      condMean f (a ⟨(m - 1) / n, by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < n)]; omega⟩)
        ⟨n - 1 - (m - 1) % n, by
        have := Nat.mod_lt (m - 1) (by omega : 0 < n); omega⟩ := by
  unfold blockHead
  dsimp only
  have h0 : (emptyPrefix hn).1.val = 0 := rfl
  have h1 : ¬ (1 ≤ m ∧ m ≤ (emptyPrefix hn).1.val) := by rw [h0]; omega
  rw [dif_neg h1]
  have h2 : 1 ≤ m - (emptyPrefix hn).1.val ∧ m - (emptyPrefix hn).1.val ≤ K * n := by
    rw [h0, Nat.sub_zero]; exact ⟨hm, hmK⟩
  rw [dif_pos h2]
  simp only [h0, Nat.sub_zero]

theorem rh_blockHead_eq_zero (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n)
    (aq : Fin K → Fin k) (p : Prefix n) (m : ℕ)
    (h1 : ¬ (1 ≤ m ∧ m ≤ p.1.val)) (h2 : ¬ (1 ≤ m - p.1.val ∧ m - p.1.val ≤ K * n)) :
    blockHead f hn m (aq, p) = 0 := by
  obtain ⟨j, w⟩ := p
  dsimp only at h1 h2
  unfold blockHead
  dsimp only
  rw [dif_neg h1, dif_neg h2]

theorem rh_signWord_predPrefix {n : ℕ} (j : Fin n) (w : Fin j.val → Bool)
    (i : Fin (predPrefix j w).1.val) :
    signWord (predPrefix j w).2 i =
      signWord w ⟨i.val, by
        have h := i.isLt
        have h2 := predPrefix_val j w
        omega⟩ := by
  simp only [signWord, predPrefix]
  rfl

theorem rh_signWord_init (u : Fin n → Bool) (i : Fin (n - 1)) :
    signWord (fun j : Fin (n - 1) => u ⟨j.val, by omega⟩) i =
      signWord u ⟨i.val, by omega⟩ := by
  simp only [signWord]

theorem rh_blockHead_predPrefix_shift (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n)
    (a : Fin K → Fin k) {j : Fin n} (w : Fin j.val → Bool) (hj : 0 < j.val) (m : ℕ) (hm : 1 ≤ m) :
    blockHead f hn m (a, predPrefix j w) = blockHead f hn (m + 1) (a, ⟨j, w⟩) := by
  by_cases hle : m + 1 ≤ j.val
  · have hmj : m ≤ (predPrefix j w).1.val := by rw [predPrefix_val]; omega
    rw [rh_blockHead_prefix f hn a (predPrefix j w) m hm hmj]
    rw [rh_blockHead_prefix f hn a (⟨j, w⟩ : Prefix n) (m + 1) (by omega) hle]
    rw [rh_signWord_predPrefix]
    congr 1
    apply Fin.ext
    dsimp only
    rw [predPrefix_val]
    omega
  · by_cases hb : m + 1 - j.val ≤ K * n
    · have hp : m - (predPrefix j w).1.val ≤ K * n := by rw [predPrefix_val]; omega
      rw [rh_blockHead_queue f hn a (predPrefix j w) m (by rw [predPrefix_val]; omega) hp]
      rw [rh_blockHead_queue f hn a (⟨j, w⟩ : Prefix n) (m + 1)
        (by show j.val < m + 1; omega) hb]
      congr 1
      · congr 1
        apply Fin.ext
        simp only [predPrefix_val]
        rw [show m - (j.val - 1) - 1 = m - j.val by omega,
          show m + 1 - j.val - 1 = m - j.val by omega]
      · apply Fin.ext
        simp only [predPrefix_val]
        rw [show m - (j.val - 1) - 1 = m - j.val by omega,
          show m + 1 - j.val - 1 = m - j.val by omega]
    · have hq1 : ¬ (1 ≤ m + 1 ∧ m + 1 ≤ j.val) := by omega
      have hq2 : ¬ (1 ≤ m + 1 - j.val ∧ m + 1 - j.val ≤ K * n) := by omega
      have hp1 : ¬ (1 ≤ m ∧ m ≤ (predPrefix j w).1.val) := by
        intro h
        rw [predPrefix_val] at h
        exact hle (by omega)
      have hp2 : ¬ (1 ≤ m - (predPrefix j w).1.val ∧ m - (predPrefix j w).1.val ≤ K * n) := by
        intro h
        rw [predPrefix_val] at h
        exact hb (by omega)
      rw [rh_blockHead_eq_zero f hn a (predPrefix j w) m hp1 hp2]
      rw [rh_blockHead_eq_zero f hn a (⟨j, w⟩ : Prefix n) (m + 1) hq1 hq2]

/-! ### 权重与条件均值 -/

theorem rh_prod_head_mul_tail (f : (Fin n → Bool) → Fin k) (hK : 1 ≤ K) (a : Fin K → Fin k) :
    (∏ i : Fin K, pOf f (a i)) =
      pOf f (a ⟨0, by omega⟩) *
        (∏ i : Fin (K - 1), pOf f (a ⟨i.val + 1, by have := i.isLt; omega⟩)) := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  rw [Fin.prod_univ_succ]
  rfl

theorem rh_sum_predQueue_prod (f : (Fin n → Bool) → Fin k) (hK : 1 ≤ K) (a : Fin K → Fin k) :
    (∑ c : Fin k, ∏ i : Fin K, pOf f (rh_predQueue a c i)) =
      ∏ i : Fin (K - 1), pOf f (a ⟨i.val + 1, by have := i.isLt; omega⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  have hpred : ∀ c : Fin k, rh_predQueue a c = Fin.snoc (fun i : Fin m => a i.succ) c := by
    intro c
    funext i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp [rh_predQueue, Fin.snoc_last]
    · simp [rh_predQueue, Fin.snoc_castSucc, Fin.succ]
  have hprod : ∀ c : Fin k, (∏ i : Fin (m + 1), pOf f (rh_predQueue a c i)) =
      pOf f c * ∏ i : Fin m, pOf f (a i.succ) := by
    intro c
    rw [hpred c, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.succ]
    rw [mul_comm]
  calc (∑ c : Fin k, ∏ i : Fin (m + 1), pOf f (rh_predQueue a c i))
      = ∑ c : Fin k, (pOf f c * ∏ i : Fin m, pOf f (a i.succ)) :=
        Finset.sum_congr rfl (fun c _ => hprod c)
    _ = (∑ c : Fin k, pOf f c) * ∏ i : Fin m, pOf f (a i.succ) := by
        rw [Finset.sum_mul]
    _ = ∏ i : Fin m, pOf f (a i.succ) := by rw [sum_pOf, one_mul]

theorem rh_sum_fiber_indicator (f : (Fin n → Bool) → Fin k) (a : Fin k) :
    (∑ u : Fin n → Bool, if f u = a then (1 : ℚ) else 0) = (fiberCard f a : ℚ) := by
  rw [fiberCard, Finset.sum_boole, Fintype.card_subtype]

theorem rh_sum_signWord (f : (Fin n → Bool) → Fin k) (a : Fin k) (i : Fin n) :
    (∑ x : Fin n → Bool, if f x = a then signWord x i else 0) =
      (fiberCard f a : ℚ) * condMean f a i := by
  unfold condMean
  by_cases hc : (fiberCard f a : ℚ) = 0
  · have hcard : fiberCard f a = 0 := by exact_mod_cast hc
    have hsum : (∑ x : Fin n → Bool, if f x = a then signWord x i else 0) = 0 := by
      refine Finset.sum_eq_zero (fun x _ => ?_)
      by_cases h : f x = a
      · exfalso
        have hpos : 0 < fiberCard f a := by
          unfold fiberCard
          exact Fintype.card_pos_iff.mpr ⟨⟨x, h⟩⟩
        omega
      · simp [h]
    rw [hsum, hc, zero_mul]
  · rw [mul_comm]
    exact (div_mul_cancel₀ _ hc).symm

theorem rh_blockPi_predPrefix (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n)
    {j : Fin n} (hj : 0 < j.val) (w : Fin j.val → Bool) (a : Fin K → Fin k) :
    blockPi f hn (a, predPrefix j w) = 2 * blockPi f hn (a, ⟨j, w⟩) := by
  unfold blockPi
  simp only [predPrefix_val]
  have hpow : ((2 : ℚ) ^ (j.val - 1))⁻¹ = 2 * ((2 : ℚ) ^ j.val)⁻¹ := by
    conv_rhs => rw [show j.val = (j.val - 1) + 1 by omega, pow_succ]
    rw [mul_inv]
    field_simp
  rw [hpow]
  ring

theorem rh_sum_predQueue_blockPi (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (a : Fin K → Fin k) (u : Fin n → Bool) :
    (∑ c : Fin k, blockPi (K := K) f hn (rh_predQueue a c,
        (⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩ : Prefix n)))
      = ((2 : ℚ) ^ (n - 1))⁻¹ / (n : ℚ) *
          (∏ i : Fin (K - 1), pOf f (a ⟨i.val + 1, by have := i.isLt; omega⟩)) := by
  have hterm : ∀ c : Fin k,
      blockPi (K := K) f hn (rh_predQueue a c,
        (⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩ : Prefix n))
        = ((2 : ℚ) ^ (n - 1))⁻¹ / (n : ℚ) * ∏ i : Fin K, pOf f (rh_predQueue a c i) := by
    intro c
    unfold blockPi
    rfl
  simp_rw [hterm]
  rw [← Finset.mul_sum, rh_sum_predQueue_prod f hK a]

theorem rh_blockPi_empty (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (a : Fin K → Fin k) :
    blockPi (K := K) f hn (a, emptyPrefix hn)
      = (1 / (n : ℚ)) * (pOf f (a ⟨0, by omega⟩) *
          ∏ i : Fin (K - 1), pOf f (a ⟨i.val + 1, by have := i.isLt; omega⟩)) := by
  unfold blockPi
  simp only [emptyPrefix, Fin.val_mk, pow_zero, inv_one, one_div, one_mul]
  rw [rh_prod_head_mul_tail f hK a]

/-! ### 封块读头所需的算术 -/

theorem rh_div_sub_one (hn : 0 < n) (hmn : n ≤ m) : (m - n) / n = m / n - 1 := by
  have hm : (m - n) + 1 * n = m := by omega
  have h := Nat.add_mul_div_right (m - n) 1 hn
  rw [hm] at h
  rw [h, Nat.add_sub_cancel]

theorem rh_mod_sub (hn : 0 < n) (hmn : n ≤ m) : (m - n) % n = m % n := by
  have hm : (m - n) + 1 * n = m := by omega
  have h := Nat.add_mul_mod_self_right (m - n) 1 n
  rw [hm] at h
  exact h.symm

theorem rh_final_algebra (hn : 1 ≤ n) {C T F M : ℚ}
    (hC : C = ((2 : ℚ) ^ (n - 1))⁻¹ / (n : ℚ)) :
    ((C * T) * (F * M)) / 2 = ((1 / (n : ℚ)) * ((F / 2 ^ n) * T)) * M := by
  subst hC
  have hpow : ((2 : ℚ) ^ n) = 2 * (2 : ℚ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    ring
  rw [hpow]
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h2 : ((2 : ℚ) ^ (n - 1) * 2) ≠ 0 := by positivity
  field_simp

/-! ### 正相位两条递推 -/

theorem rh_QU_pos (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n)
    (a : Fin K → Fin k) {j : Fin n} (w : Fin j.val → Bool) (hj : 0 < j.val) :
    QU (step0 (K := K) f) (step1 (K := K) f) (blockPi (K := K) f hn) (a, ⟨j, w⟩)
      = blockPi (K := K) f hn (a, ⟨j, w⟩) * blockHead (K := K) f hn 1 (a, ⟨j, w⟩) := by
  have hsum : ∀ b : Bool,
      (∑ p : BlockQ n k K, if step f b p = (a, ⟨j, w⟩) then blockPi (K := K) f hn p else 0)
        = if b = lastBit j w then blockPi (K := K) f hn (a, predPrefix j w) else 0 := by
    intro b
    by_cases hb : b = lastBit j w
    · rw [if_pos hb]
      rw [Finset.sum_eq_single (a, predPrefix j w)]
      · rw [if_pos (by rw [hb]; exact step_pred f hj a)]
      · intro p _ hp
        have hne : step f b p ≠ (a, ⟨j, w⟩) := by
          intro he
          exact hp ((step_eq_pred_iff f hj b p).mp he).1
        rw [if_neg hne]
      · intro hmem
        simp at hmem
    · rw [if_neg hb]
      refine Finset.sum_eq_zero (fun p _ => ?_)
      have hne : step f b p ≠ (a, ⟨j, w⟩) := by
        intro he
        exact hb ((step_eq_pred_iff f hj b p).mp he).2
      rw [if_neg hne]
  rw [QU_unfold]
  change ((∑ p : BlockQ n k K, if step f true p = (a, ⟨j, w⟩) then blockPi (K := K) f hn p else 0)
      - (∑ p : BlockQ n k K, if step f false p = (a, ⟨j, w⟩) then blockPi (K := K) f hn p else 0)) / 2
      = blockPi (K := K) f hn (a, ⟨j, w⟩) * blockHead (K := K) f hn 1 (a, ⟨j, w⟩)
  rw [hsum true, hsum false]
  have hp := rh_blockPi_predPrefix f hn hj w a
  have hhead : blockHead (K := K) f hn 1 (a, ⟨j, w⟩) = if lastBit j w then (1 : ℚ) else -1 := by
    rw [rh_blockHead_prefix f hn a (⟨j, w⟩ : Prefix n) 1 (le_refl 1)
      (by show 1 ≤ j.val; omega)]
    rw [lastBit_of_pos hj]
    rfl
  cases hlb : lastBit j w <;> simp [hlb, hp, hhead] <;> ring

theorem rh_QAdvance_pos (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n)
    (a : Fin K → Fin k) {j : Fin n} (w : Fin j.val → Bool) (hj : 0 < j.val)
    (m : ℕ) (hm : 1 ≤ m) :
    QAdvance (step0 (K := K) f) (step1 (K := K) f)
        (fun p => blockPi (K := K) f hn p * blockHead (K := K) f hn m p) (a, ⟨j, w⟩)
      = blockPi (K := K) f hn (a, ⟨j, w⟩) * blockHead (K := K) f hn (m + 1) (a, ⟨j, w⟩) := by
  have hsum : ∀ b : Bool,
      (∑ p : BlockQ n k K, if step f b p = (a, ⟨j, w⟩) then
          blockPi (K := K) f hn p * blockHead (K := K) f hn m p else 0)
        = if b = lastBit j w then
            blockPi (K := K) f hn (a, predPrefix j w) * blockHead (K := K) f hn m (a, predPrefix j w)
          else 0 := by
    intro b
    by_cases hb : b = lastBit j w
    · rw [if_pos hb]
      rw [Finset.sum_eq_single (a, predPrefix j w)]
      · rw [if_pos (by rw [hb]; exact step_pred f hj a)]
      · intro p _ hp
        have hne : step f b p ≠ (a, ⟨j, w⟩) := by
          intro he
          exact hp ((step_eq_pred_iff f hj b p).mp he).1
        rw [if_neg hne]
      · intro hmem
        simp at hmem
    · rw [if_neg hb]
      refine Finset.sum_eq_zero (fun p _ => ?_)
      have hne : step f b p ≠ (a, ⟨j, w⟩) := by
        intro he
        exact hb ((step_eq_pred_iff f hj b p).mp he).2
      rw [if_neg hne]
  rw [QAdvance_unfold]
  change ((∑ p : BlockQ n k K, if step f false p = (a, ⟨j, w⟩) then
        blockPi (K := K) f hn p * blockHead (K := K) f hn m p else 0)
      + (∑ p : BlockQ n k K, if step f true p = (a, ⟨j, w⟩) then
        blockPi (K := K) f hn p * blockHead (K := K) f hn m p else 0)) / 2
      = blockPi (K := K) f hn (a, ⟨j, w⟩) * blockHead (K := K) f hn (m + 1) (a, ⟨j, w⟩)
  rw [hsum true, hsum false]
  have hp := rh_blockPi_predPrefix f hn hj w a
  have hshift := rh_blockHead_predPrefix_shift f hn a w hj m hm
  cases hlb : lastBit j w <;> simp [hlb, hp, hshift] <;> ring

/-! ### 封块相位两条递推 -/

theorem rh_QU_empty (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (a : Fin K → Fin k) :
    QU (step0 (K := K) f) (step1 (K := K) f) (blockPi (K := K) f hn) (a, emptyPrefix hn)
      = blockPi (K := K) f hn (a, emptyPrefix hn) * blockHead (K := K) f hn 1 (a, emptyPrefix hn) := by
  set C : ℚ := ((2 : ℚ) ^ (n - 1))⁻¹ / (n : ℚ) with hCdef
  set T : ℚ := ∏ i : Fin (K - 1), pOf f (a ⟨i.val + 1, by have := i.isLt; omega⟩) with hTdef
  have hsumc : ∀ u : Fin n → Bool,
      (∑ c : Fin k, blockPi (K := K) f hn (rh_predQueue a c,
          (⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩ : Prefix n))) = C * T := by
    intro u
    rw [rh_sum_predQueue_blockPi f hn hK a u, hCdef, hTdef]
  rw [QU_unfold]
  change ((∑ p : BlockQ n k K, if step f true p = (a, emptyPrefix hn) then blockPi (K := K) f hn p else 0)
      - (∑ p : BlockQ n k K, if step f false p = (a, emptyPrefix hn) then blockPi (K := K) f hn p else 0)) / 2
      = blockPi (K := K) f hn (a, emptyPrefix hn) * blockHead (K := K) f hn 1 (a, emptyPrefix hn)
  have hcomb := rh_sum_step_seal_combined (K := K) f hn hK a
    (fun b p => if b then blockPi (K := K) f hn p else -blockPi (K := K) f hn p)
  have hA : (∑ p : BlockQ n k K, if step f false p = (a, emptyPrefix hn) then
        (if false then blockPi (K := K) f hn p else -blockPi (K := K) f hn p) else 0)
      = -(∑ p : BlockQ n k K, if step f false p = (a, emptyPrefix hn) then blockPi (K := K) f hn p else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    by_cases h : step f false p = (a, emptyPrefix hn)
    · rw [if_pos h, if_pos h] <;> simp
    · rw [if_neg h, if_neg h] <;> simp
  have hB : (∑ p : BlockQ n k K, if step f true p = (a, emptyPrefix hn) then
        (if true then blockPi (K := K) f hn p else -blockPi (K := K) f hn p) else 0)
      = (∑ p : BlockQ n k K, if step f true p = (a, emptyPrefix hn) then blockPi (K := K) f hn p else 0) := by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    by_cases h : step f true p = (a, emptyPrefix hn)
    · rw [if_pos h, if_pos h] <;> simp
    · rw [if_neg h, if_neg h] <;> simp
  have hnum_eq : (∑ p : BlockQ n k K, if step f true p = (a, emptyPrefix hn) then blockPi (K := K) f hn p else 0)
      - (∑ p : BlockQ n k K, if step f false p = (a, emptyPrefix hn) then blockPi (K := K) f hn p else 0)
      = ∑ u : Fin n → Bool, if f u = a ⟨0, by omega⟩ then
          ∑ c : Fin k, (if u ⟨n - 1, by omega⟩ then
              blockPi (K := K) f hn (rh_predQueue a c,
                (⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩ : Prefix n))
            else -blockPi (K := K) f hn (rh_predQueue a c,
                (⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩ : Prefix n)))
        else 0 := by
    rw [sub_eq_add_neg, add_comm, ← hA, ← hB]
    exact hcomb
  rw [hnum_eq]
  have hnum : (∑ u : Fin n → Bool, if f u = a ⟨0, by omega⟩ then
        ∑ c : Fin k, (if u ⟨n - 1, by omega⟩ then
            blockPi (K := K) f hn (rh_predQueue a c,
              (⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩ : Prefix n))
          else -blockPi (K := K) f hn (rh_predQueue a c,
              (⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩ : Prefix n)))
      else 0)
      = (C * T) * (∑ u : Fin n → Bool, if f u = a ⟨0, by omega⟩ then signWord u ⟨n - 1, by omega⟩ else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases hf : f u = a ⟨0, by omega⟩
    · rw [if_pos hf, if_pos hf]
      cases hu : u ⟨n - 1, by omega⟩
      · simp [hu, signWord, Finset.sum_neg_distrib, hsumc u] <;> ring
      · simp [hu, signWord, hsumc u] <;> ring
    · rw [if_neg hf, if_neg hf]; ring
  rw [hnum, rh_sum_signWord]
  have hhead : blockHead (K := K) f hn 1 (a, emptyPrefix hn)
      = condMean f (a ⟨0, by omega⟩) ⟨n - 1, by omega⟩ := by
    have h := rh_blockHead_zero f hn a 1 (by omega) (by exact Nat.mul_pos hK hn)
    simpa [Nat.sub_self, Nat.zero_div, Nat.zero_mod, Nat.sub_zero] using h
  rw [hhead, rh_blockPi_empty f hn hK a, ← hTdef]
  have hpof : pOf f (a ⟨0, by omega⟩) = (fiberCard f (a ⟨0, by omega⟩) : ℚ) / 2 ^ n := rfl
  rw [hpof]
  exact rh_final_algebra hn hCdef

theorem rh_QAdvance_empty (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (m : ℕ) (hm : 1 ≤ m) (hmK : m < K * n) (a : Fin K → Fin k) :
    QAdvance (step0 (K := K) f) (step1 (K := K) f)
        (fun p => blockPi (K := K) f hn p * blockHead (K := K) f hn m p) (a, emptyPrefix hn) =
      blockPi (K := K) f hn (a, emptyPrefix hn) * blockHead (K := K) f hn (m + 1) (a, emptyPrefix hn) := by
  set C : ℚ := ((2 : ℚ) ^ (n - 1))⁻¹ / (n : ℚ) with hCdef
  set T : ℚ := ∏ i : Fin (K - 1), pOf f (a ⟨i.val + 1, by have := i.isLt; omega⟩) with hTdef
  have hsumc : ∀ u : Fin n → Bool,
      (∑ c : Fin k, blockPi (K := K) f hn (rh_predQueue a c,
          (⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩ : Prefix n))) = C * T := by
    intro u
    rw [rh_sum_predQueue_blockPi f hn hK a u, hCdef, hTdef]
  rw [QAdvance_unfold]
  change ((∑ p : BlockQ n k K, if step f false p = (a, emptyPrefix hn) then
        blockPi (K := K) f hn p * blockHead (K := K) f hn m p else 0)
      + (∑ p : BlockQ n k K, if step f true p = (a, emptyPrefix hn) then
        blockPi (K := K) f hn p * blockHead (K := K) f hn m p else 0)) / 2
      = blockPi (K := K) f hn (a, emptyPrefix hn) * blockHead (K := K) f hn (m + 1) (a, emptyPrefix hn)
  have hcomb := rh_sum_step_seal_combined (K := K) f hn hK a
    (fun _ p => blockPi (K := K) f hn p * blockHead (K := K) f hn m p)
  rw [hcomb]
  by_cases hcase : m ≤ n - 1
  · have hg : ∀ (u : Fin n → Bool) (c : Fin k),
        blockHead (K := K) f hn m (rh_predQueue a c,
          (⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩ : Prefix n))
          = signWord u ⟨n - 1 - m, by omega⟩ := by
      intro u c
      rw [rh_blockHead_prefix f hn (rh_predQueue a c)
        (⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩ : Prefix n) m hm
        (by show m ≤ (⟨n - 1, by omega⟩ : Fin n).val; omega)]
      rw [rh_signWord_init]
    have hinner : ∀ u : Fin n → Bool,
        (∑ c : Fin k, blockPi (K := K) f hn (rh_predQueue a c,
            (⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩ : Prefix n))
          * blockHead (K := K) f hn m (rh_predQueue a c,
            (⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩ : Prefix n)))
          = (C * T) * signWord u ⟨n - 1 - m, by omega⟩ := by
      intro u
      simp_rw [hg u]
      rw [← Finset.sum_mul, hsumc u]
    have houter : (∑ u : Fin n → Bool,
        if f u = a ⟨0, by omega⟩ then
          ∑ c : Fin k, blockPi (K := K) f hn (rh_predQueue a c,
            (⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩ : Prefix n))
            * blockHead (K := K) f hn m (rh_predQueue a c,
            (⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩ : Prefix n))
        else 0)
        = (C * T) * (∑ u : Fin n → Bool, if f u = a ⟨0, by omega⟩ then
            signWord u ⟨n - 1 - m, by omega⟩ else 0) := by
      simp_rw [hinner]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases hf : f u = a ⟨0, by omega⟩
      · rw [if_pos hf, if_pos hf]
      · rw [if_neg hf, if_neg hf]; ring
    rw [houter, rh_sum_signWord]
    have hhead : blockHead (K := K) f hn (m + 1) (a, emptyPrefix hn)
        = condMean f (a ⟨0, by omega⟩) ⟨n - 1 - m, by omega⟩ := by
      have h := rh_blockHead_zero f hn a (m + 1) (by omega) (by omega)
      have hdiv : m / n = 0 := Nat.div_eq_of_lt (by omega)
      have hmod : m % n = m := Nat.mod_eq_of_lt (by omega)
      simpa [Nat.add_sub_cancel, hdiv, hmod] using h
    rw [hhead, rh_blockPi_empty f hn hK a, ← hTdef]
    have hpof : pOf f (a ⟨0, by omega⟩) = (fiberCard f (a ⟨0, by omega⟩) : ℚ) / 2 ^ n := rfl
    rw [hpof]
    exact rh_final_algebra hn hCdef
  · have hmn : n ≤ m := by omega
    have hn0 : 0 < n := by omega
    have hltK : m / n < K := (Nat.div_lt_iff_lt_mul hn0).2 hmK
    have hge1 : 1 ≤ m / n := (Nat.one_le_div_iff hn0).2 hmn
    have hg : ∀ (u : Fin n → Bool) (c : Fin k),
        blockHead (K := K) f hn m (rh_predQueue a c,
          (⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩ : Prefix n))
          = condMean f (a ⟨m / n, hltK⟩)
              ⟨n - 1 - m % n, by have := Nat.mod_lt m hn0; omega⟩ := by
      intro u c
      rw [rh_blockHead_queue f hn (rh_predQueue a c)
        (⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩ : Prefix n) m
        (by show n - 1 < m; omega)
        (by show m - (n - 1) ≤ K * n; omega)]
      congr 1
      · unfold rh_predQueue
        have hdiv : (m - (⟨n - 1, by omega⟩ : Fin n).val - 1) / n = m / n - 1 := by
          have hsub : m - (⟨n - 1, by omega⟩ : Fin n).val - 1 = m - n := by
            show m - (n - 1) - 1 = m - n
            omega
          rw [hsub, rh_div_sub_one hn0 hmn]
        rw [dif_pos (by show (m - (⟨n - 1, by omega⟩ : Fin n).val - 1) / n + 1 < K; omega)]
        congr 1
        apply Fin.ext
        dsimp only
        rw [hdiv, Nat.sub_add_cancel hge1]
      · apply Fin.ext
        have hmod : (m - (⟨n - 1, by omega⟩ : Fin n).val - 1) % n = m % n := by
          have hsub : m - (⟨n - 1, by omega⟩ : Fin n).val - 1 = m - n := by
            show m - (n - 1) - 1 = m - n
            omega
          rw [hsub, rh_mod_sub hn0 hmn]
        dsimp only
        rw [hmod]
    have hinner : ∀ u : Fin n → Bool,
        (∑ c : Fin k, blockPi (K := K) f hn (rh_predQueue a c,
            (⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩ : Prefix n))
          * blockHead (K := K) f hn m (rh_predQueue a c,
            (⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩ : Prefix n)))
          = (C * T) * condMean f (a ⟨m / n, hltK⟩)
              ⟨n - 1 - m % n, by have := Nat.mod_lt m hn0; omega⟩ := by
      intro u
      simp_rw [hg u]
      rw [← Finset.sum_mul, hsumc u]
    have houter : (∑ u : Fin n → Bool,
        if f u = a ⟨0, by omega⟩ then
          ∑ c : Fin k, blockPi (K := K) f hn (rh_predQueue a c,
            (⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩ : Prefix n))
            * blockHead (K := K) f hn m (rh_predQueue a c,
            (⟨⟨n - 1, by omega⟩, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩ : Prefix n))
        else 0)
        = ((C * T) * condMean f (a ⟨m / n, hltK⟩)
              ⟨n - 1 - m % n, by have := Nat.mod_lt m hn0; omega⟩) *
            (fiberCard f (a ⟨0, by omega⟩) : ℚ) := by
      simp_rw [hinner]
      have hc : (∑ u : Fin n → Bool, if f u = a ⟨0, by omega⟩ then
          (C * T) * condMean f (a ⟨m / n, hltK⟩)
              ⟨n - 1 - m % n, by have := Nat.mod_lt m hn0; omega⟩ else 0)
          = (∑ u : Fin n → Bool, if f u = a ⟨0, by omega⟩ then (1 : ℚ) else 0) *
            ((C * T) * condMean f (a ⟨m / n, hltK⟩)
              ⟨n - 1 - m % n, by have := Nat.mod_lt m hn0; omega⟩) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        by_cases hf : f u = a ⟨0, by omega⟩ <;> simp [hf]
      rw [hc, rh_sum_fiber_indicator f (a ⟨0, by omega⟩)]
      ring
    rw [houter]
    have hhead : blockHead (K := K) f hn (m + 1) (a, emptyPrefix hn)
        = condMean f (a ⟨m / n, hltK⟩)
            ⟨n - 1 - m % n, by have := Nat.mod_lt m hn0; omega⟩ := by
      have h := rh_blockHead_zero f hn a (m + 1) (by omega) (by omega)
      simpa [Nat.add_sub_cancel] using h
    rw [hhead, rh_blockPi_empty f hn hK a, ← hTdef]
    have hpof : pOf f (a ⟨0, by omega⟩) = (fiberCard f (a ⟨0, by omega⟩) : ℚ) / 2 ^ n := rfl
    rw [hpof]
    rw [← rh_final_algebra hn hCdef]
    ring

/-! ### 读头两条递推 -/

theorem blockHead_QU (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (hK : 1 ≤ K) :
    ∀ q : BlockQ n k K,
      QU (step0 (K := K) f) (step1 (K := K) f) (blockPi (K := K) f hn) q =
        blockPi (K := K) f hn q * blockHead (K := K) f hn 1 q := by
  intro q
  obtain ⟨a, ⟨j, w⟩⟩ := q
  by_cases hj : 0 < j.val
  · exact rh_QU_pos f hn a w hj
  · have hj0 : j.val = 0 := by omega
    have hq : (a, (⟨j, w⟩ : Prefix n)) = (a, emptyPrefix hn) := by
      congr 1
      refine prefix_ext ?_ ?_
      · show j.val = 0
        omega
      · intro i
        have hi : i.val < j.val := i.isLt
        simp [hj0] at hi
    rw [hq]
    exact rh_QU_empty f hn hK a

theorem blockHead_QAdvance (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (hK : 1 ≤ K) :
    ∀ m : ℕ, 1 ≤ m → m < K * n → ∀ q : BlockQ n k K,
      QAdvance (step0 (K := K) f) (step1 (K := K) f)
          (fun p => blockPi (K := K) f hn p * blockHead (K := K) f hn m p) q =
        blockPi (K := K) f hn q * blockHead (K := K) f hn (m + 1) q := by
  intro m hm hmK q
  obtain ⟨a, ⟨j, w⟩⟩ := q
  by_cases hj : 0 < j.val
  · exact rh_QAdvance_pos f hn a w hj m hm
  · have hj0 : j.val = 0 := by omega
    have hq : (a, (⟨j, w⟩ : Prefix n)) = (a, emptyPrefix hn) := by
      congr 1
      refine prefix_ext ?_ ?_
      · show j.val = 0
        omega
      · intro i
        have hi : i.val < j.val := i.isLt
        simp [hj0] at hi
    rw [hq]
    exact rh_QAdvance_empty f hn hK m hm hmK a

end RhReadhead

/-- **无条件分块机下界 `rate_block_lower`**：把 `rate_block_lower_of_readhead` 的两条读头递推条件
替换为已机检的 `blockHead_QU` / `blockHead_QAdvance`，得到题书要求的分块机下界（无条件）。 -/
theorem rate_block_lower
    {n k K h : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hK : 1 ≤ K) (hh : h ≤ K * n)
    (f : (Fin n → Bool) → Fin k) (hf : Function.Surjective f) :
    ∃ (R : ℕ) (M : Machine R) (π : Fin R → ℚ),
      R = k ^ K * (2 ^ n - 1) ∧
      M.StronglyConnected ∧ M.IsStationary π ∧ (∀ q, 0 < π q) ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ h → blockW f / n ≤ M.lamM π m :=
  rate_block_lower_of_readhead hn hk hK hh f hf
    (blockHead_QU f hn hK) (blockHead_QAdvance f hn hK)

end RateBlock

/-! ## 七、根命名空间别名（便于 `Rate.lean` 直接引用） -/

alias blockW := RateBlock.blockW
alias blockHead := RateBlock.blockHead
alias condMean := RateBlock.condMean
alias blockPi := RateBlock.blockPi
alias blockLamM_eq := RateBlock.blockLamM_eq
alias blockLamM_eq_upTo := RateBlock.blockLamM_eq_upTo
alias lamM_eq_of_readheadQ_upTo := RateBlock.lamM_eq_of_readheadQ_upTo
alias lamM_eq_of_readhead_upTo := RateBlock.lamM_eq_of_readhead_upTo
alias rate_block_lower_cond := RateBlock.rate_block_lower_cond
alias rate_block_lower_of_readhead := RateBlock.rate_block_lower_of_readhead
alias rate_block_lower := RateBlock.rate_block_lower
alias blockHead_QU := RateBlock.blockHead_QU
alias blockHead_QAdvance := RateBlock.blockHead_QAdvance
alias blockIsStationary := RateBlock.blockIsStationary
alias blockStronglyConnected := RateBlock.blockStronglyConnected
alias blockPhase_lower := RateBlock.blockPhase_lower

end MathlibEnv.V6R22
