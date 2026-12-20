import Decoupling.Achievability.Universal
import Decoupling.Converse.ThresholdExtension

/-!
# The square-root threshold and budget inversion

Universal achievability gives the upper bounds for every fixed state. Matching
lower bounds use entanglement and a product vector in the support.
-/

open scoped Topology
open Filter QIT Decoupling.LOCC Decoupling.Achievability

namespace Decoupling.Converse

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The exponential upper bound of Eq. `eq:budget-upper` for all integer budgets. -/
theorem budgetUpper_general (ρ : State (a × b)) : BudgetUpperHypothesis ρ :=
  budgetUpper_of_eqFree ρ (eqFree_general ρ)

/-- Two-sided exponents in the range of Eq. `eq:match`. -/
theorem threshold_match_general (ρ : State (a × b))
    (he : ThresholdIsEntangled ρ) (hp : ThresholdSupportContainsProductVector ρ) :
    ∃ B u v δ : ℝ, 0 < B ∧ 0 < u ∧ 0 < v ∧ 0 < δ ∧ ∃ n₀ : ℕ,
      ∀ n budget : ℕ, n₀ ≤ n → B * Real.sqrt n ≤ (budget : ℝ) → (budget : ℝ) ≤ δ * n →
        (2 : ℝ) ^ (-(v * (budget : ℝ) ^ 2 / n)) ≤ iidOperationalError n budget ρ ∧
          iidOperationalError n budget ρ ≤ (2 : ℝ) ^ (-(u * (budget : ℝ) ^ 2 / n)) :=
  threshold_match_of_eqFree ρ he hp (eqFree_general ρ)

/-- The square-root threshold for arbitrary nonnegative integer budgets. -/
theorem threshold_iff_general (ρ : State (a × b)) (he : ThresholdIsEntangled ρ)
    (hp : ThresholdSupportContainsProductVector ρ) (budget : ℕ → ℕ) :
    Tendsto (fun n ↦ iidOperationalError n (budget n) ρ) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ (budget n : ℝ) / Real.sqrt n) atTop atTop :=
  threshold_iff_of_eqFree ρ he hp (eqFree_general ρ) budget

/-- Eq. `eq:moderate` for every positive tolerance sequence tending to zero. -/
theorem threshold_minBudget_theta_general (ρ : State (a × b))
    (he : ThresholdIsEntangled ρ) (hp : ThresholdSupportContainsProductVector ρ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) → ∃ n₀ : ℕ,
        ∀ n : ℕ, n₀ ≤ n →
          c₁ * min (n : ℝ) (Real.sqrt ((n : ℝ) * Real.logb 2 (1 / ε n))) ≤
            thresholdMinBudget ρ n (ε n) ∧
          thresholdMinBudget ρ n (ε n) ≤
            c₂ * min (n : ℝ) (Real.sqrt ((n : ℝ) * Real.logb 2 (1 / ε n))) :=
  threshold_minBudget_theta_of_eqFree ρ he hp (eqFree_general ρ)

/-- Sufficiency of super-square-root growth for every state. -/
theorem threshold_sufficient_general (ρ : State (a × b))
    (budget : ℕ → ℕ) (hb : Tendsto (fun n ↦ (budget n : ℝ) / Real.sqrt n) atTop atTop) :
    Tendsto (fun n ↦ iidOperationalError n (budget n) ρ) atTop (𝓝 0) :=
  threshold_sufficient_of_eqFree ρ (eqFree_general ρ) budget hb

/-- The logarithmic constants are uniform over moderate budget sequences. -/
theorem threshold_moderate_log_general (ρ : State (a × b)) (he : ThresholdIsEntangled ρ)
    (hp : ThresholdSupportContainsProductVector ρ) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ ∀ k : ℕ → ℕ,
      Tendsto (fun n ↦ (k n : ℝ) / Real.sqrt n) atTop atTop →
      Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0) →
      ∀ᶠ n in atTop, 0 < iidOperationalError n (k n) ρ ∧
        u * (k n : ℝ) ^ 2 / n ≤ -Real.logb 2 (iidOperationalError n (k n) ρ) ∧
        -Real.logb 2 (iidOperationalError n (k n) ρ) ≤ v * (k n : ℝ) ^ 2 / n :=
  threshold_moderate_log_of_eqFree ρ he hp (eqFree_general ρ)

/-- A rounded upper bound capped by the linear cost of exact preparation. -/
theorem threshold_minBudget_upper_general (ρ : State (a × b)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ K : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      thresholdMinBudget ρ n ε ≤
        min ((K : ℝ) * n) (⌈Real.sqrt (n * (Real.logb 2 (C / ε) / c))⌉₊ : ℝ) :=
  threshold_minBudget_upper_of_eqFree ρ (eqFree_general ρ)

/-- Uniform inversion for all sufficiently large lengths and small positive tolerances. -/
theorem threshold_minBudget_uniform_general (ρ : State (a × b)) (he : ThresholdIsEntangled ρ)
    (hp : ThresholdSupportContainsProductVector ρ) :
    ∃ u v η : ℝ, 0 < u ∧ 0 < v ∧ 0 < η ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ ε : ℝ, 0 < ε → ε ≤ η →
        u * min (n : ℝ) (Real.sqrt (n * Real.logb 2 (1 / ε))) ≤ thresholdMinBudget ρ n ε ∧
        thresholdMinBudget ρ n ε ≤ v * min (n : ℝ) (Real.sqrt (n * Real.logb 2 (1 / ε))) :=
  threshold_minBudget_uniform_of_eqFree ρ he hp (eqFree_general ρ)

/-- The moderate-deviation exponent in asymptotic notation. -/
theorem threshold_moderate_isTheta_general (ρ : State (a × b)) (he : ThresholdIsEntangled ρ)
    (hp : ThresholdSupportContainsProductVector ρ) (k : ℕ → ℕ)
    (hk : Tendsto (fun n ↦ (k n : ℝ) / Real.sqrt n) atTop atTop)
    (hk' : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0)) :
    (fun n ↦ -Real.logb 2 (iidOperationalError n (k n) ρ)) =Θ[atTop]
      (fun n ↦ (k n : ℝ) ^ 2 / n) :=
  threshold_moderate_isTheta_of_eqFree ρ he hp (eqFree_general ρ) k hk hk'

/-- The minimum-budget estimate in the joint limit, with no prescribed relative rate. -/
theorem threshold_minBudget_isTheta_general (ρ : State (a × b)) (he : ThresholdIsEntangled ρ)
    (hp : ThresholdSupportContainsProductVector ρ) :
    (fun p : ℕ × ℝ ↦ thresholdMinBudget ρ p.1 p.2) =Θ[atTop ×ˢ 𝓝[>] 0]
      (fun p ↦ min (p.1 : ℝ) (Real.sqrt (p.1 * Real.logb 2 (1 / p.2)))) :=
  threshold_minBudget_isTheta_of_eqFree ρ he hp (eqFree_general ρ)

end Decoupling.Converse
