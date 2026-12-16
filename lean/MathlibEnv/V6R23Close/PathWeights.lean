import MathlibEnv.V6R22.Profile
import MathlibEnv.V6R22.Rate

open MathlibEnv.V6R22

namespace MathlibEnv.V6R23Close.PathWeights

/-- R22 原队列的带符号流，而非事后从平方得分反推的向量。 -/
theorem iterVec_at_state (t : ℕ) (q : Q) :
    iterVec (toMachine eQ step0 step1) (pushPi eQ pi) t (eQ q) =
      pi q * Profile.g (t + 1) q := by
  induction t generalizing q with
  | zero =>
    rw [iterVec, uVec_push]
    exact Profile.h1 q
  | succ t ih =>
    have h : iterVec (toMachine eQ step0 step1) (pushPi eQ pi) t =
        pushF eQ (fun p => pi p * Profile.g (t + 1) p) := by
      funext i
      obtain ⟨p, rfl⟩ := eQ.surjective i
      rw [pushF_e, ih]
    rw [iterVec, h, advance_push]
    exact Profile.hstep (t + 1) (by omega) q

/-- 由真实长度 N 的输入词计数得到末态的带符号联合质量和边缘质量。
    词按时间从旧到新排列；索引 i 对应滞后 N-i。 -/
theorem signed_and_mass (N : ℕ) (i : Fin N) (q : Q) :
    (∑ p : Fin R22, pushPi eQ pi p *
      lagWeight (toMachine eQ step0 step1) N i p (eQ q)) =
        pi q * Profile.g (N - i.val) q ∧
    (∑ p : Fin R22, pushPi eQ pi p *
      kernelWord (toMachine eQ step0 step1) N p (eQ q)) = pi q := by
  have stat := toMachine_isStationary eQ step0 step1 pi
    (fun p => le_of_lt (pi_pos p)) pi_sum Q_stat
  constructor
  · rw [sum_pi_lagWeight _ stat, iterVec_at_state]
    rw [show N - 1 - i.val + 1 = N - i.val by omega]
  · rw [sum_pi_kernel _ stat, pushPi_e]

/-- 按终态分组的真实词期望。只用输入词计数与平稳初态，允许任意实值状态读头。 -/
noncomputable def wordScore (N : ℕ) (i : Fin N) (h : Q → ℝ) : ℝ :=
  ∑ q : Q,
    (2 * ((∑ p : Fin R22, pushPi eQ pi p *
      lagWeight (toMachine eQ step0 step1) N i p (eQ q) : ℚ) : ℝ) * h q -
    ((∑ p : Fin R22, pushPi eQ pi p *
      kernelWord (toMachine eQ step0 step1) N p (eQ q) : ℚ) : ℝ) * (h q)^2)

theorem wordScore_eq (N : ℕ) (i : Fin N) (h : Q → ℝ) :
    wordScore N i h = ∑ q : Q, (pi q : ℝ) *
      (2 * (Profile.g (N - i.val) q : ℝ) * h q - (h q)^2) := by
  unfold wordScore
  apply Finset.sum_congr rfl
  intro q _
  rw [(signed_and_mass N i q).1, (signed_and_mass N i q).2, Rat.cast_mul]
  ring

end MathlibEnv.V6R23Close.PathWeights
