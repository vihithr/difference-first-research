/-
# MathlibEnv.V4.Omega.Selection — Ω2: selection, evidence and ignoring inputs

Track Ω2 (plan_v4 `12_...` §Ω2, brief J). Two separate experiments must not be
conflated:

* **Ω2.1 (`o2_ignore_monotone`, `o2_ignore_monotone_min`).** Same data-generating
  mechanism, same evaluation target, same cost accounting. If the new strategy
  family contains every old strategy *ignoring the new input* (here: an embedding
  `emb : ι → κ` of the old family into the new one, with equal risks on its
  image), then the optimal risk does not rise: the new minimum / infimum is at
  most the old one. Freely ignoring the new input cannot hurt the optimum.

* **Ω2.2 (`o2_strict_evidence`, `o2_hit_probability`,
  `o2_more_evidence_less_accuracy`).** A *fixed* learning rule — one labelled
  training record, pick uniformly among the channels that answered correctly
  (uniformly among all channels if all were wrong), lock that channel, read only
  it at test time. There are `m` channels: one strong channel, correct with
  probability `7/8`; every other channel correct with probability `3/4`;
  independent given the fair label. As `m` grows the fixed rule's test accuracy
  `A_m = 3/4 + h_m / 8` strictly decreases to `3/4`, where
  `h_m = (7 - (1/4)^(m-1)) / (6m)` is the probability that the strong channel is
  the one picked.

**Why Ω2.2 is NOT a counterexample to Ω2.1.** The hypothesis absent in Ω2.2 is
exactly the Ω2.1 inclusion hypothesis: the new strategy family must *contain
every old strategy, ignoring the new input, within the same budget*. In Ω2.2
the training-sample count and the number of test reads are frozen while the
candidate set grows, the deployed rule is one fixed rule (not the optimum over
the enlarged family), and that rule is *forced* to pick uniformly among the
correctly answering channels — it may not simply retain the known strong
channel. A known strong channel can always be kept (that kept strategy is the
embedding of Ω2.1), and with free choice the optimum cannot degrade. What
degrades is the fixed fragile rule: with more weak channels, a correct weak
chance answer increasingly often ties/coincides in the uniform pick and dilutes
the chance of selecting the strong channel. Each weak channel is nevertheless
genuine evidence (`o2_strict_evidence`: posterior odds are multiplied by `3`
or divided by `3`, posterior stays strictly inside `(0,1)`); the degradation
comes from the fixed selection rule and the frozen budget, not from the new
inputs being noise or copies of the old ones.
-/
import MathlibEnv.V4.Core

open Finset

namespace MathlibEnv.V4.Omega

/-! ## Ω2.1 — freely ignoring the new input cannot increase the optimal risk -/

/-- Finite-minimum form of Ω2.1: if the new strategy family (indexed by `κ`)
contains the old one (indexed by `ι`) via `emb`, with the same risk on the
image, then the new optimal (minimum) risk is at most the old one. -/
theorem o2_ignore_monotone_min {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ]
    (emb : ι → κ) (riskNew : κ → ℝ) (riskOld : ι → ℝ)
    (h : ∀ i, riskNew (emb i) = riskOld i) :
    (Finset.univ.image riskNew).min' (Finset.univ_nonempty.image riskNew) ≤
      (Finset.univ.image riskOld).min' (Finset.univ_nonempty.image riskOld) := by
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp
    (Finset.min'_mem (Finset.univ.image riskOld)
      (Finset.univ_nonempty.image riskOld))
  have hmem : riskNew (emb i) ∈ Finset.univ.image riskNew :=
    Finset.mem_image.mpr ⟨emb i, Finset.mem_univ _, rfl⟩
  have hle := Finset.min'_le _ _ hmem
  exact (hle.trans_eq (h i)).trans_eq hi

/-- Infimum form of Ω2.1: same inclusion hypothesis, with a bounded-below
hypothesis on the new risk range (the old range is then automatically
nonempty when `ι` is nonempty). -/
theorem o2_ignore_monotone {ι κ : Type*} [Nonempty ι]
    (emb : ι → κ) (riskNew : κ → ℝ) (riskOld : ι → ℝ)
    (h : ∀ i, riskNew (emb i) = riskOld i)
    (hbdd : BddBelow (Set.range riskNew)) :
    sInf (Set.range riskNew) ≤ sInf (Set.range riskOld) := by
  obtain ⟨i0⟩ : Nonempty ι := inferInstance
  apply csInf_le_csInf hbdd ⟨riskOld i0, Set.mem_range_self i0⟩
  rintro y ⟨i, rfl⟩
  exact ⟨emb i, h i⟩

/-! ## Ω2.2(a) — a weak channel is strict evidence

The old evidence (any observation, however obtained) is summarised by the
current posterior probability `p = P(Y = 1 | old evidence) ∈ (0,1)` — this is
preserved by every old observation with strictly positive likelihoods for both
labels. A new weak channel answers `1` with probability `3/4` when `Y = 1` and
with probability `1/4` when `Y = 0` (and symmetrically for answer `0`),
independently of the old evidence given `Y`. Bayes' rule then gives the two
updates below: the posterior stays strictly inside `(0,1)`, and the posterior
odds are multiplied by `3` (answer `1`) or divided by `3` (answer `0`). -/

/-- Posterior odds `p / (1 - p)`. -/
def posteriorOdds (p : ℚ) : ℚ := p / (1 - p)

/-- Posterior after a weak channel answers `1` (correct with probability
`3/4` under `Y = 1`, `1/4` under `Y = 0`): Bayes update of `p`. -/
def posteriorAfterOne (p : ℚ) : ℚ := (3 * p) / (3 * p + (1 - p))

/-- Posterior after a weak channel answers `0`: Bayes update of `p`. -/
def posteriorAfterZero (p : ℚ) : ℚ := p / (p + 3 * (1 - p))

/-- Ω2.2(a): given any old evidence (posterior `p ∈ (0,1)`), the posterior
after seeing either answer of a new weak channel stays strictly in `(0,1)`;
answer `1` multiplies the posterior odds by `3`, answer `0` divides them
by `3`. In particular the new channel is neither pure noise nor a copy of
the old reading. -/
theorem o2_strict_evidence {p : ℚ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < posteriorAfterOne p ∧ posteriorAfterOne p < 1 ∧
      posteriorOdds (posteriorAfterOne p) = 3 * posteriorOdds p ∧
    0 < posteriorAfterZero p ∧ posteriorAfterZero p < 1 ∧
      posteriorOdds (posteriorAfterZero p) = posteriorOdds p / 3 := by
  have h1p : (0 : ℚ) < 1 - p := by linarith
  have hd1 : (0 : ℚ) < 3 * p + (1 - p) := by linarith
  have hd0 : (0 : ℚ) < p + 3 * (1 - p) := by linarith
  have h1p' : (1 : ℚ) - p ≠ 0 := ne_of_gt h1p
  have hd1' : 3 * p + (1 - p) ≠ 0 := ne_of_gt hd1
  have hd0' : p + 3 * (1 - p) ≠ 0 := ne_of_gt hd0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_pos (by linarith) hd1
  · rw [posteriorAfterOne, div_lt_one hd1]; linarith
  · have hsub : (1 : ℚ) - (3 * p) / (3 * p + (1 - p)) =
        (1 - p) / (3 * p + (1 - p)) := by
      field_simp
      ring
    unfold posteriorOdds posteriorAfterOne
    rw [hsub]
    field_simp
  · exact div_pos hp0 hd0
  · rw [posteriorAfterZero, div_lt_one hd0]; linarith
  · unfold posteriorOdds posteriorAfterZero
    field_simp
    ring

/-- Unconditional sanity check: with a fair prior (`p = 1/2`), a weak channel
answering the hypothesised label `1` moves the posterior to `3/4` (odds `3`),
and answering `0` moves it to `1/4` (odds `1/3`). -/
theorem o2_strict_evidence_fair :
    posteriorAfterOne (1 / 2 : ℚ) = 3 / 4 ∧
      posteriorAfterZero (1 / 2 : ℚ) = 1 / 4 ∧
      posteriorOdds (posteriorAfterOne (1 / 2 : ℚ)) = 3 ∧
      posteriorOdds (posteriorAfterZero (1 / 2 : ℚ)) = 1 / 3 := by
  norm_num [posteriorAfterOne, posteriorAfterZero, posteriorOdds]

/-! ## Ω2.2(b) — hit probability of the strong channel

Let `K` be the number of correct weak channels among the `m - 1` weak ones,
`K ~ Bin(m - 1, 3/4)`. The fixed rule picks the strong channel with
probability `1 / (K + 1)` when the strong channel answered correctly
(probability `7/8`), and — the strong channel being wrong, probability `1/8` —
only in the all-wrong fallback branch, which requires `K = 0` and then picks
uniformly among all `m` channels. Hence, with `E[1 / (K + 1)]` the expectation
of the reciprocal,

`h_m = (7/8) · E[1/(K+1)] + (1/8) · P(K=0) · (1/m)`,
`E[1/(K+1)] = (1 - (1/4)^m) / (m · (3/4))`,  `P(K=0) = (1/4)^(m-1)`,

giving `h_m = (7 - (1/4)^(m-1)) / (6m)`. The expectation identity is proved
below in full generality from `C(n+1, k+1)·(k+1) = (n+1)·C(n, k)` and the
binomial theorem (`add_pow`), by reindexing — no induction on `m` is needed. -/

/-- Auxiliary numeric bound: `3m + 4 < 7 · 4^m` for all `m` (in `ℕ`). -/
lemma three_mul_add_four_lt (m : ℕ) : 3 * m + 4 < 7 * 4 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hpos : 0 < 4 ^ m := pow_pos (by norm_num : (0 : ℕ) < 4) m
    have hpow : 7 * 4 ^ (m + 1) = 28 * 4 ^ m := by
      rw [pow_succ]; ring
    omega

/-- The choose identity behind `E[1/(K+1)]`, in `ℚ`:
`C(n+1, k+1) · (k+1) = (n+1) · C(n, k)`. -/
lemma choose_succ_mul_cast (n k : ℕ) :
    (((n + 1).choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) =
      ((n : ℚ) + 1) * ((n.choose k : ℕ) : ℚ) := by
  have hℕ : (n + 1).choose (k + 1) * (k + 1) = (n + 1) * n.choose k := by
    calc (n + 1).choose (k + 1) * (k + 1)
        = (n + 1).choose k * (n + 1 - k) :=
          Nat.choose_succ_right_eq (n + 1) k
      _ = n.choose k * (n + 1) := (Nat.choose_mul_succ_eq n k).symm
      _ = (n + 1) * n.choose k := by ring
  have h := congrArg (fun t : ℕ => (t : ℚ)) hℕ
  push_cast at h
  exact h

/-- Expected reciprocal for `Bin(n, 3/4)`:
`∑_k C(n,k) (3/4)^k (1/4)^(n-k) / (k+1) = (1 - (1/4)^(n+1)) / ((n+1)(3/4))`.
Proved in full generality by reindexing `k ↦ k+1` and the binomial theorem. -/
lemma expected_recip (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℕ) : ℚ) * (3 / 4 : ℚ) ^ k * (1 / 4 : ℚ) ^ (n - k) *
          (1 / ((k : ℚ) + 1))) =
      (1 - (1 / 4 : ℚ) ^ (n + 1)) / (((n : ℚ) + 1) * (3 / 4)) := by
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  -- Step 1: rewrite each summand using `C(n+1,k+1)·(k+1) = (n+1)·C(n,k)`.
  have hterm : ∀ k : ℕ,
      ((n.choose k : ℕ) : ℚ) * (3 / 4 : ℚ) ^ k * (1 / 4 : ℚ) ^ (n - k) *
          (1 / ((k : ℚ) + 1)) =
        (((n + 1).choose (k + 1) : ℕ) : ℚ) * (3 / 4 : ℚ) ^ (k + 1) *
          (1 / 4 : ℚ) ^ (n - k) / (((n : ℚ) + 1) * (3 / 4)) := by
    intro k
    have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
    have hc := choose_succ_mul_cast n k
    have hC : ((n.choose k : ℕ) : ℚ) =
        (((n + 1).choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) / ((n : ℚ) + 1) := by
      rw [eq_div_iff hn1]
      linear_combination -hc
    rw [hC]
    field_simp
    ring
  rw [Finset.sum_congr rfl (fun k _ => hterm k), ← Finset.sum_div]
  -- Step 2: the reindexed sum equals the full binomial sum minus its `j = 0` term.
  have htotal :
      (∑ j ∈ Finset.range (n + 2),
          (((n + 1).choose j : ℕ) : ℚ) * (3 / 4 : ℚ) ^ j *
            (1 / 4 : ℚ) ^ (n + 1 - j)) =
        (∑ k ∈ Finset.range (n + 1),
            (((n + 1).choose (k + 1) : ℕ) : ℚ) * (3 / 4 : ℚ) ^ (k + 1) *
              (1 / 4 : ℚ) ^ (n - k)) + (1 / 4 : ℚ) ^ (n + 1) := by
    rw [Finset.sum_range_succ']
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Nat.succ_sub_succ]
    · simp
  -- Step 3: the full binomial sum is `((3/4) + (1/4))^(n+1) = 1`.
  have hbin :
      (∑ j ∈ Finset.range (n + 2),
          (((n + 1).choose j : ℕ) : ℚ) * (3 / 4 : ℚ) ^ j *
            (1 / 4 : ℚ) ^ (n + 1 - j)) = 1 := by
    have h := add_pow (3 / 4 : ℚ) (1 / 4 : ℚ) (n + 1)
    have hsum : (∑ j ∈ Finset.range (n + 2),
          (((n + 1).choose j : ℕ) : ℚ) * (3 / 4 : ℚ) ^ j *
            (1 / 4 : ℚ) ^ (n + 1 - j)) =
        ∑ j ∈ Finset.range (n + 2),
          (3 / 4 : ℚ) ^ j * (1 / 4 : ℚ) ^ (n + 1 - j) *
            (((n + 1).choose j : ℕ) : ℚ) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, ← h]
    norm_num
  have hreindex :
      (∑ k ∈ Finset.range (n + 1),
          (((n + 1).choose (k + 1) : ℕ) : ℚ) * (3 / 4 : ℚ) ^ (k + 1) *
            (1 / 4 : ℚ) ^ (n - k)) = 1 - (1 / 4 : ℚ) ^ (n + 1) := by
    linarith [htotal, hbin]
  rw [hreindex]

/-- The hit probability `h_m` as an explicit finite binomial sum over
`k = ` #correct weak channels:
`(7/8) · E[1/(K+1)] + (1/8) · P(K=0) · (1/m)`. -/
def hitProbSum (m : ℕ) : ℚ :=
  (7 / 8) * (∑ k ∈ Finset.range m,
      ((m - 1).choose k : ℕ) * (3 / 4 : ℚ) ^ k * (1 / 4 : ℚ) ^ (m - 1 - k) *
        (1 / ((k : ℚ) + 1))) +
    (1 / 8) * (1 / 4 : ℚ) ^ (m - 1) * (1 / (m : ℚ))

/-- Closed form `(7 - (1/4)^(m-1)) / (6m)` for `h_m`. -/
def hitProbClosed (m : ℕ) : ℚ := (7 - (1 / 4 : ℚ) ^ (m - 1)) / (6 * (m : ℚ))

/-- Test accuracy of the fixed rule with `m` channels:
`A_m = 3/4 + h_m / 8` (a weak channel is correct with probability `3/4`; the
strong one, picked with probability `h_m`, is correct with probability `7/8`,
and `3/4 + (7/8 - 3/4)·h_m = 3/4 + h_m/8`). -/
def testAccuracy (m : ℕ) : ℚ := 3 / 4 + hitProbSum m / 8

/-- Ω2.2(b): the sum formula for the hit probability equals the closed form
`h_m = (7 - (1/4)^(m-1)) / (6m)`, for every `m ≥ 1`. -/
theorem o2_hit_probability {m : ℕ} (hm : 1 ≤ m) :
    hitProbSum m = (7 - (1 / 4 : ℚ) ^ (m - 1)) / (6 * (m : ℚ)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have hmn : (n + 1 : ℕ) - 1 = n := Nat.add_sub_cancel n 1
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hmne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have htn : (1 / 4 : ℚ) ^ n = 4 * (1 / 4 : ℚ) ^ (n + 1) := by
    rw [pow_succ]; ring
  unfold hitProbSum
  rw [hmn, expected_recip n, htn]
  push_cast
  field_simp
  ring

/-- `o2_hit_probability` restated with the closed form packaged as
`hitProbClosed`. -/
theorem o2_hit_probability_closed {m : ℕ} (hm : 1 ≤ m) :
    hitProbSum m = hitProbClosed m :=
  o2_hit_probability hm

/-- `A_m` in closed form: `A_m = 3/4 + (7 - (1/4)^(m-1)) / (48m)` for `m ≥ 1`. -/
theorem testAccuracy_eq_closed {m : ℕ} (hm : 1 ≤ m) :
    testAccuracy m = 3 / 4 + (7 - (1 / 4 : ℚ) ^ (m - 1)) / (48 * (m : ℚ)) := by
  unfold testAccuracy
  rw [o2_hit_probability hm]
  ring

/-- Ω2.2(b), values: `A_1 = 7/8 = 0.875`, `A_2 = 105/128 = 0.8203125`,
`A_3 = 613/768 = 0.7981770833…` (decimals from the plan; note
`613/768`, not `1533/1920 = 511/640 = 0.7984375`, matches the plan decimal
`0.7981770833…`). -/
theorem o2_accuracy_values :
    testAccuracy 1 = 7 / 8 ∧ testAccuracy 2 = 105 / 128 ∧
      testAccuracy 3 = 613 / 768 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [testAccuracy_eq_closed (by norm_num)]; norm_num
  · rw [testAccuracy_eq_closed (by norm_num)]; norm_num
  · rw [testAccuracy_eq_closed (by norm_num)]; norm_num

/-! ## Ω2.2(c) — more weak channels, strictly less accuracy, limit `3/4` -/

/-- Ω2.2(c), strict decrease: `A_{m+1} < A_m` for all `m ≥ 1`, in `ℚ`.
Cross-multiplying, the inequality is exactly
`(3m + 4) · (1/4)^m < 7`, from `three_mul_add_four_lt`. -/
theorem o2_more_evidence_less_accuracy {m : ℕ} (hm : 1 ≤ m) :
    testAccuracy (m + 1) < testAccuracy m := by
  have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hboundNat := three_mul_add_four_lt m
  have hbound : (3 * (m : ℚ) + 4) * (1 / 4 : ℚ) ^ m < 7 := by
    have hcast : ((3 * m + 4 : ℕ) : ℚ) < ((7 * 4 ^ m : ℕ) : ℚ) := by
      exact_mod_cast hboundNat
    push_cast at hcast
    have h4pos : (0 : ℚ) < (4 : ℚ) ^ m := by positivity
    have h14 : (1 / 4 : ℚ) ^ m = ((4 : ℚ) ^ m)⁻¹ := by
      rw [one_div, inv_pow]
    rw [h14, ← div_eq_mul_inv, div_lt_iff₀ h4pos]
    linarith [hcast]
  have ht4 : (1 / 4 : ℚ) ^ (m - 1) = 4 * (1 / 4 : ℚ) ^ m := by
    have h1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
    calc (1 / 4 : ℚ) ^ (m - 1) = 4 * ((1 / 4 : ℚ) ^ (m - 1) * (1 / 4)) := by ring
      _ = 4 * (1 / 4 : ℚ) ^ m := by rw [← pow_succ, h1]
  rw [testAccuracy_eq_closed (show 1 ≤ m + 1 by omega),
    testAccuracy_eq_closed hm]
  simp only [Nat.add_sub_cancel]
  rw [ht4]
  push_cast
  have hm' : (m : ℚ) ≠ 0 := ne_of_gt hmpos
  have hm1' : ((m : ℚ) + 1) ≠ 0 := by positivity
  field_simp
  nlinarith [hbound, hmpos, mul_pos hmpos (show (0 : ℚ) < (1 / 4) ^ m by positivity)]

/-- Ω2.2(c), limit: `A_m → 3/4`, in epsilon form over `ℚ`:
for every `ε > 0` there is `N` such that `|A_m - 3/4| < ε` for all `m ≥ N`.
(Here `0 < A_m - 3/4 < 1/m`, and `N` is chosen with `1/ε < N`.) -/
theorem o2_accuracy_limit :
    ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      |testAccuracy m - 3 / 4| < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨max N 1, fun m hmge => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right N 1) hmge
  have hmN : N ≤ m := le_trans (le_max_left N 1) hmge
  have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hNm : (N : ℚ) ≤ (m : ℚ) := by exact_mod_cast hmN
  have h1εm : (1 : ℚ) / ε < (m : ℚ) := hN.trans_le hNm
  have hεm : (1 : ℚ) < (m : ℚ) * ε := (div_lt_iff₀ hε).mp h1εm
  have htpos : (0 : ℚ) < (1 / 4 : ℚ) ^ (m - 1) := by positivity
  have ht_le : (1 / 4 : ℚ) ^ (m - 1) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hdiff : testAccuracy m - 3 / 4 =
      (7 - (1 / 4 : ℚ) ^ (m - 1)) / (48 * (m : ℚ)) := by
    rw [testAccuracy_eq_closed hm1]; ring
  have hden : (0 : ℚ) < 48 * (m : ℚ) := by positivity
  have hdiff_pos : 0 < testAccuracy m - 3 / 4 := by
    rw [hdiff]; exact div_pos (by linarith) hden
  have hdiff_lt : testAccuracy m - 3 / 4 < ε := by
    rw [hdiff, div_lt_iff₀ hden]
    nlinarith [htpos, hεm, hmpos]
  rw [abs_of_pos hdiff_pos]
  exact hdiff_lt

/-- Ω2.2(c) packaged: the fixed rule's accuracy strictly decreases at every
step and converges to `3/4` (the weak-channel accuracy) from above. -/
theorem o2_more_evidence_less_accuracy_limit :
    (∀ m : ℕ, 1 ≤ m → testAccuracy (m + 1) < testAccuracy m) ∧
      ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
        |testAccuracy m - 3 / 4| < ε :=
  ⟨fun _m hm => o2_more_evidence_less_accuracy hm, o2_accuracy_limit⟩

end MathlibEnv.V4.Omega
