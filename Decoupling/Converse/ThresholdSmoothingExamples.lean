import Decoupling.Converse.ThresholdSmoothing

/-! Regression checks for the fixed-tolerance and threshold interfaces. -/

open QIT Filter Decoupling.LOCC Decoupling.Converse
open scoped Topology

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  (ρ : State (a × b))

example : thresholdTestingExponent ρ 0 0 = testingExponent a b ρ 0 0 :=
  thresholdTestingExponent_eq ρ 0 le_rfl zero_lt_one

example (hGL : GLSmoothingEstimate (dimAB a b)) (he : ThresholdIsEntangled ρ) :
    CentreHypothesis ρ ∧ GainHypothesis ρ :=
  ⟨centreHypothesis_of_gl ρ hGL, gainHypothesis_of_gl ρ he hGL⟩

example (he : ThresholdIsEntangled ρ) (hp : ThresholdSupportContainsProductVector ρ)
    (hGL : GLSmoothingEstimate (dimAB a b)) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ n₀ : ℕ, ∀ n budget : ℕ,
      n₀ ≤ n → (budget : ℝ) ≤ δ * n →
        (2 : ℝ) ^ (-(C * (1 + (budget : ℝ) ^ 2 / n))) ≤ iidOperationalError n budget ρ :=
  threshold_lower_bound_of_gl ρ he hp hGL

example (he : ThresholdIsEntangled ρ) (hp : ThresholdSupportContainsProductVector ρ)
    (hGL : GLSmoothingEstimate (dimAB a b)) (hu : BudgetUpperHypothesis ρ) (b : ℕ → ℕ) :
    Tendsto (fun n ↦ iidOperationalError n (b n) ρ) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ (b n : ℝ) / Real.sqrt n) atTop atTop :=
  threshold_tendsto_error_zero_iff_of_gl ρ he hp hGL hu b

#print axioms thresholdTestingExponent_eq
#print axioms centreHypothesis_of_gl
#print axioms gainHypothesis_of_gl
#print axioms threshold_lower_bound_of_gl
#print axioms threshold_oneBit_protocol_lower_bound_of_gl
#print axioms threshold_tendsto_error_zero_iff_of_gl

example : ∃ K : ℕ, ∀ n : ℕ, 1 ≤ n → iidOperationalError n (K * n) ρ = 0 :=
  linearZeroErrorBudget ρ

example (he : ThresholdIsEntangled ρ) (hp : ThresholdSupportContainsProductVector ρ)
    (hGL : GLSmoothingEstimate (dimAB a b)) (budget : ℕ → ℕ)
    (hz : Tendsto (fun n ↦ iidOperationalError n (budget n) ρ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (budget n : ℝ) / Real.sqrt n) atTop atTop :=
  threshold_necessary_of_gl ρ he hp hGL budget hz

#print axioms linearZeroErrorBudget
#print axioms threshold_necessary_of_gl
#print axioms threshold_match_of_gl
#print axioms threshold_minBudget_theta_of_gl
