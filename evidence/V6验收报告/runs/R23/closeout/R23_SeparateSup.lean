import MathlibEnv.V6R23Close

open MathlibEnv.V6R23 MathlibEnv.V6R23Close
open MathlibEnv.V6R23Close.RealReadout

namespace R23FinalReview

/-- 若总分上界可达且各项独立选择，那么每一项也同时达到自己的上确界。 -/
theorem sum_of_sups {X : Type} (P : X → Prop) (F : ℕ → X → ℝ)
    (s : Finset ℕ) (c : ℝ)
    (upper : ∀ h : ℕ → X, (∀ t, P (h t)) → (∑ t ∈ s, F t (h (t+1))) ≤ c)
    (attain : ∃ h : ℕ → X, (∀ t, P (h t)) ∧ (∑ t ∈ s, F t (h (t+1))) = c) :
    (∑ t ∈ s, sSup {v : ℝ | ∃ x : X, P x ∧ F t x = v}) = c := by
  obtain ⟨h, hp, hc⟩ := attain
  refine Eq.trans (Finset.sum_congr rfl ?_) hc
  intro i hi
  apply IsGreatest.csSup_eq
  refine ⟨⟨h (i+1), hp _, rfl⟩, ?_⟩
  rintro _ ⟨x, px, rfl⟩
  by_contra! hlt
  let g : ℕ → X := fun j => if j = i+1 then x else h j
  have hg : ∀ j, P (g j) := by
    intro j
    unfold g
    split
    · exact px
    · exact hp j
  have hsum : (∑ t ∈ s, F t (h (t+1))) < (∑ t ∈ s, F t (g (t+1))) := by
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hji : j = i
      · subst j
        simpa [g] using hlt.le
      · simp [g, hji]
    · exact ⟨i, hi, by simpa [g] using hlt⟩
  exact (not_lt_of_ge (upper g hg)) (hc ▸ hsum)

abbrev Head := ∀ j : Fin 15, (Fin 187 → Bool) → (Fin j.val → Bool) → ℝ

noncomputable def separateScore
    (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) (d : ℕ) : ℝ :=
  ∑ t ∈ Finset.range 269, sSup {v : ℝ | ∃ h : Head, FamilyReadheadR d h ∧
    PathWeights.wordScore 269 ⟨268-t, by omega⟩ (evalFamilyR Φ h) = v}

theorem separate_eq (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (d : ℕ) (hd : 1 ≤ d) :
    separateScore Φ d = (ReadoutBridge.JdPhi Φ d : ℝ) := by
  obtain ⟨hu, ha⟩ := path_sup_sum_eq_JdPhi Φ d hd
  exact sum_of_sups (X := Head) (FamilyReadheadR d)
    (fun t h => PathWeights.wordScore 269 ⟨268-t, by omega⟩ (evalFamilyR Φ h))
    (Finset.range 269) _ hu ha

theorem separate_two_lt (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) :
    separateScore Φ 2 < 202 - 1/40 := by
  rw [separate_eq Φ 2 (by decide)]
  exact RealConsequences.JdPhi_two_lt_real Φ

theorem separate_three : separateScore JointCode.jointCodePhi 3 = 12943 / 64 := by
  rw [separate_eq _ 3 (by decide)]
  exact RealConsequences.JdPhi_jointCodePhi_three_real

#print axioms separate_eq
#print axioms separate_two_lt
#print axioms separate_three
#print axioms ExtraReview.missedMI
#print axioms SyncEfficiency.exists_efficient_block_strict
#check SyncLimit.syncRateC_div_log_tendsto_of_all_lower
#print axioms SyncLimit.syncRateC_div_log_tendsto_of_all_lower
end R23FinalReview
