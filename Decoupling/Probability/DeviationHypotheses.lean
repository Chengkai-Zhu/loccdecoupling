import Decoupling.Probability.ModerateExponentBounds
import Decoupling.Probability.TiltRateBridge
import Decoupling.Probability.RateFunction

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

noncomputable section

/-! Concrete hypotheses for the flagged deviation principles. -/
section FlagDeviationHypotheses

variable (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

include hp0 hp1

private lemma flagVariance_pos : 0 < p * (1 - p) :=
  mul_pos hp0 (sub_pos.mpr hp1)

private lemma flagVariance_lt_half : p * (1 - p) < 1 / 2 := by
  nlinarith [sq_nonneg (2 * p - 1)]

/-- Positive thresholds below the maximal signed sum have positive tail probability. -/
theorem flagDeviation_tail_pos :
    ∀ {n t : ℕ}, t ≤ n → 0 < flagProb p n (fun ω => (t : ℝ) ≤ flagBlockSum ω) := by
  intro n t ht
  let p' : unitInterval := ⟨p, hp0.le, hp1.le⟩
  exact flagProb_tail_pos p' hp0 hp1 ht

omit hp0 hp1 in
/-- The finite-model MGF agrees with the CGF model at `v = p(1-p)`. -/
theorem flagDeviation_mgf (t : ℝ) :
    flagSampleMGF p t = rateMGF (p * (1 - p)) t :=
  flagSampleMGF_eq_rateMGF p t

/-- The concrete Markov upper tail estimate. -/
theorem flagDeviation_markov :
    ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → ∀ b : ℝ,
      flagProb p n (fun ω => b ≤ flagBlockSum ω) ≤
        Real.exp (-t * b) * (flagSampleMGF p t) ^ n := by
  intro n t ht b
  exact flagProb_le_exp hp0.le hp1.le n ht b

/-- The concrete two-sided-band change-of-measure estimate. -/
theorem flagDeviation_change :
    ∀ (n : ℕ) {t l u : ℝ}, 0 ≤ t → 0 ≤ l → 0 ≤ u →
      (flagSampleMGF p t) ^ n * Real.exp (-t * n * u) *
          flagTiltProb p n t (fun ω =>
            n * l ≤ flagBlockSum ω ∧ flagBlockSum ω < n * u) ≤
        flagProb p n (fun ω =>
          n * l ≤ flagBlockSum ω ∧ flagBlockSum ω < n * u) := by
  classical
  intro n t l u ht _ _
  exact flagProb_ge_tilt hp0.le hp1.le ht _ (fun _ hω => hω.2)

/-- Product probability is monotone in the event. -/
theorem flagDeviation_prob_mono :
    ∀ (n : ℕ) (A B : FlagBlock n → Prop) [DecidablePred A] [DecidablePred B],
      (∀ ω, A ω → B ω) → flagProb p n A ≤ flagProb p n B := by
  intro n A B _ _ hAB
  exact flagProb_mono hp0.le hp1.le A B hAB

/-- The concrete centered-band lower bound. -/
theorem flagDeviation_band :
    ∀ (n : ℕ) (t : ℝ) {a : ℝ}, 0 < a →
      1 - (n : ℝ) * ratePsiSecond (p * (1 - p)) t / a ^ 2 ≤
        flagTiltProb p n t (fun ω =>
          |flagBlockSum ω - n * ratePsiDeriv (p * (1 - p)) t| < a) := by
  intro n t a ha
  exact one_sub_mul_ratePsiSecond_div_sq_le_flagTiltProb hp0.le hp1.le n t ha

/-- Every slope strictly between zero and one has a positive matching tilt. -/
theorem flagDeviation_ivt :
    ∀ {y : ℝ}, 0 < y → y < 1 →
      ∃ t, 0 < t ∧ ratePsiDeriv (p * (1 - p)) t = y := by
  intro y hy0 hy1
  exact exists_ratePsiDeriv_eq (flagVariance_pos p hp0 hp1)
    (flagVariance_lt_half p hp0 hp1) hy0 hy1

/-- Continuity of the concrete natural-log rate function on `[0,1]`. -/
theorem flagDeviation_rate_continuous :
    ContinuousOn (rateFunction (p * (1 - p))) (Set.Icc 0 1) := by
  exact continuous_rateFunction (flagVariance_pos p hp0 hp1)
    (flagVariance_lt_half p hp0 hp1)
    (rateMGF_pos (flagVariance_pos p hp0 hp1))
    (ratePsi_nonneg (flagVariance_pos p hp0 hp1))
    (hasDerivAt_ratePsi (flagVariance_pos p hp0 hp1))
    (strictMono_ratePsiDeriv (flagVariance_pos p hp0 hp1)
      (flagVariance_lt_half p hp0 hp1))
    (tendsto_ratePsiDeriv (flagVariance_pos p hp0 hp1))
    (tendsto_ratePsi_sub (flagVariance_pos p hp0 hp1))

/-- The concrete rate is attained at the matching positive tilt. -/
theorem flagDeviation_rate_eq :
    ∀ {y : ℝ}, 0 < y → y < 1 → ∀ {t : ℝ}, 0 < t →
      ratePsiDeriv (p * (1 - p)) t = y →
      rateFunction (p * (1 - p)) y = t * y - ratePsi (p * (1 - p)) t := by
  intro y hy0 hy1 t ht h
  exact rateFunction_eq_of_ratePsiDeriv_eq (flagVariance_pos p hp0 hp1)
    (flagVariance_lt_half p hp0 hp1) hy0 hy1 ht h
    (rateMGF_pos (flagVariance_pos p hp0 hp1))
    (hasDerivAt_ratePsi (flagVariance_pos p hp0 hp1))
    (strictMono_ratePsiDeriv (flagVariance_pos p hp0 hp1)
      (flagVariance_lt_half p hp0 hp1))

/-- The concrete rate vanishes at slope zero. -/
theorem flagDeviation_rate_zero : rateFunction (p * (1 - p)) 0 = 0 :=
  rateFunction_zero (flagVariance_pos p hp0 hp1).le

/-- The second CGF derivative has its variance limit at zero. -/
theorem flagDeviation_var_zero :
    Tendsto (ratePsiSecond (p * (1 - p))) (𝓝 0) (𝓝 (2 * p * (1 - p))) := by
  have h : Tendsto (ratePsiSecond (p * (1 - p))) (𝓝 0)
      (𝓝 (ratePsiSecond (p * (1 - p)) 0)) :=
    (continuous_ratePsiSecond (flagVariance_pos p hp0 hp1)).continuousAt
  rw [ratePsiSecond_zero] at h
  simpa only [mul_assoc] using h

omit hp0 hp1 in
/-- First-order expansion of the concrete tilted mean. -/
theorem flagDeviation_derivative_zero :
    Tendsto (fun t =>
      (ratePsiDeriv (p * (1 - p)) t - 2 * p * (1 - p) * t) / t)
      (𝓝 0) (𝓝 0) := by
  simpa only [mul_assoc] using
    (tendsto_ratePsiDeriv_div (v := p * (1 - p)))

omit hp0 hp1 in
/-- Second-order expansion of the concrete cumulant generating function. -/
theorem flagDeviation_psi_zero :
    Tendsto (fun t =>
      (ratePsi (p * (1 - p)) t - p * (1 - p) * t ^ 2) / t ^ 2)
      (𝓝 0) (𝓝 0) :=
  tendsto_ratePsi_div

/-- Eventual lower bound for the large-deviation normalization with natural budgets. -/
theorem flagDeviation_log_div_eventual_lower (b : ℕ → ℕ) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      C ≤ -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) / (n : ℝ) := by
  let p' : unitInterval := ⟨p, hp0.le, hp1.le⟩
  simpa using flagProb_log_div_eventual_lower p' hp0 hp1 (fun n => (b n : ℤ))

/-- Eventual upper bound for the large-deviation normalization with natural budgets. -/
theorem flagDeviation_log_div_eventual_upper (b : ℕ → ℕ) {β : ℝ}
    (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 β)) (hβ : β < 1) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) / (n : ℝ) ≤ C := by
  let p' : unitInterval := ⟨p, hp0.le, hp1.le⟩
  have hb' : Tendsto (fun n => ((b n : ℤ) : ℝ) / (n : ℝ)) atTop (𝓝 β) := by
    simpa using hb
  simpa using flagProb_log_div_eventual_upper p' hp0 hp1 (fun n => (b n : ℤ)) hb' hβ

/-- Eventual lower bound for the moderate-deviation normalization with natural budgets. -/
theorem flagDeviation_log_div_md_eventual_lower (b : ℕ → ℕ)
    (hb2 : Tendsto (fun n => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      C ≤ -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) /
        ((b n : ℝ) ^ 2 / (4 * p * (1 - p) * (n : ℝ))) := by
  let p' : unitInterval := ⟨p, hp0.le, hp1.le⟩
  have hb2' : Tendsto (fun n => ((b n : ℤ) : ℝ) ^ 2 / (n : ℝ)) atTop atTop := by
    simpa using hb2
  simpa using flagProb_log_div_md_eventual_lower p' hp0 hp1 (fun n => (b n : ℤ)) hb2'

/-- Eventual constant upper bound for the moderate-deviation normalization with
natural budgets. -/
theorem flagDeviation_log_div_md_eventual_upper (b : ℕ → ℕ)
    (hb0 : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hb2 : Tendsto (fun n => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) /
        ((b n : ℝ) ^ 2 / (4 * p * (1 - p) * (n : ℝ))) ≤ C := by
  let p' : unitInterval := ⟨p, hp0.le, hp1.le⟩
  have hb0' : Tendsto (fun n => ((b n : ℤ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa using hb0
  have hb2' : Tendsto (fun n => ((b n : ℤ) : ℝ) ^ 2 / (n : ℝ)) atTop atTop := by
    simpa using hb2
  simpa using flagProb_log_div_md_eventual_upper p' hp0 hp1
    (fun n => (b n : ℤ)) hb0' hb2'

end FlagDeviationHypotheses

end

end Decoupling.Probability
