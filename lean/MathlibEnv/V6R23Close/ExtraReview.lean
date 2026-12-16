import MathlibEnv.V6R23.Moment
import MathlibEnv.V6R23.Scorecard

open MathlibEnv.V6R23
open MathlibEnv.V6R22
namespace ExtraReview

theorem bound_alg (x h v l : ℚ)
    (hx : 51 ≤ x) (hy : x ≤ 185*h) (hl : x ≤ l)
    (hv : v ≤ 751*x - 35598) (hh : 0 ≤ h)
    (hs : l^2 ≤ h*v) : (17799 : ℚ)/52355 ≤ h := by
  have hpos : 0 < h := by linarith
  have hx2 : x^2 ≤ l^2 := pow_le_pow_left₀ (by linarith : 0 ≤ x) hl 2
  by_contra! he
  have hp : 0 < h*(35598-104710*h) :=
    mul_pos hpos (by linarith)
  have hp' : 0 ≤ h*(185*h-x) := mul_nonneg hh (by linarith)
  have heq : x^2 - h*(751*x-35598) =
      (185*h-x)^2 + 381*(h*(185*h-x)) + h*(35598-104710*h) := by ring
  linarith only [hx2,hs,mul_le_mul_of_nonneg_left hv hh,heq,hp,hp',sq_nonneg (185*h-x)]

/-- 同一联合码级模型下，保守间隔由 5/1024 增至 1/40。 -/
theorem sharpA (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) :
    ReadoutJoint.J2Joint 187 255 (ReadoutJoint.jointBit Φ) < 202 - 1/40 := by
  have h1 := Moment.I_ge_561 Φ
  have h2 := Moment.I_le Φ
  have h3 := Moment.I_le_510_add_L Φ
  have h4 := Moment.V_le Φ
  unfold Moment.u at h4
  have he := bound_alg (Moment.I Φ - 510) (Moment.H Φ) (Moment.V Φ) (Moment.L Φ)
    (by linarith only [h1]) (by linarith only [h2]) (by linarith only [h3])
    (by linarith only [h4]) (Moment.H_nonneg Φ) (Moment.L_sq_le_HV Φ)
  rw [ReadoutJoint.J2Joint_eq]
  change 7 + (49/64 : ℚ) * (255 - Moment.H Φ) < 202 - 1/40
  linarith only [he]

/-- 估计器仅接收每项的边缘律。两台机使用同一个估计器、同一个固定任务。 -/
theorem missedMI (k : ℕ) [NeZero k] (est : (Finset ℕ → ℚ → ℚ) → ℝ) :
    (k : ℝ) / 2 ≤ max
      |est (rotLaw maskA k) - MathlibEnv.mutualInfo (rotJoint maskA k)|
      |est (rotLaw maskB k) - MathlibEnv.mutualInfo (rotJoint maskB k)| := by
  have heq : rotLaw maskA k = rotLaw maskB k := funext fun U => funext fun v => rotLaw_eq k U v
  rw [← rotMI_eq_mutualInfo, ← rotMI_eq_mutualInfo, rotMI_A, rotMI_B, heq, sub_zero]
  generalize est (rotLaw maskB k) = a
  rcases le_total ((k : ℝ)/2) a with ha|ha
  · exact le_max_of_le_right (ha.trans (le_abs_self _))
  · exact le_max_of_le_left (le_trans (by linarith : (k : ℝ)/2 ≤ -(a-k)) (neg_le_abs _))

end ExtraReview
