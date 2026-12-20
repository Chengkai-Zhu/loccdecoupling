import Decoupling.Converse.IIDBlurring
import Decoupling.Converse.BudgetUpper

/-!
# The square-root converse

The one-bit and operational converse and the necessary budget growth use
only the state assumptions. General two-sided results additionally use the
fixed-state achievability statement `eqFree`.
-/

open scoped Topology
open Filter QIT Decoupling.LOCC

namespace Decoupling.Converse

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Lemma `sm:lem:centre` at every positive block length. -/
theorem fixedTolerances_unconditional (ρ : State (Prod a b)) :
    ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j →
      testingExponent a b ρ j (1 / 2) - testingExponent a b ρ j (1 / 4) ≤
        C * Real.sqrt (j : ℝ) :=
  fixedTolerances_of_gl ρ (iidSmoothingEstimate _)

/-- Lemma `sm:lem:gain` for arbitrary adaptive LOCC trees. -/
theorem additionalCopies_unconditional (ρ : State (Prod a b)) (hent : ¬ Decoupling.Converse.IsSeparable ρ) :
    ∃ u C0 : ℝ, 0 < u ∧ 0 < C0 ∧
      ∀ (n k budget : ℕ), 1 ≤ k → k ≤ n →
        ∀ P : MultiRoundLOCC (Prod (TensorPower a (n - k)) (BellHalf budget))
            (Prod (TensorPower b (n - k)) (BellHalf budget)) (TensorPower a n) (TensorPower b n),
          traceNorm (((P.realization.comp (appendBellResource budget)).applyState
              (ρ.tensorPowerBipartite (n - k))).matrix - (ρ.tensorPowerBipartite n).matrix) ≤ 1 / 4 →
          (budget : ℝ) ≥ (k : ℝ) * u - C0 * Real.sqrt (n : ℝ) :=
  additionalCopies ρ hent (iidSmoothingEstimate _) (minimaxIdentification ρ)

/-- Theorem `th:threshold` for the operational error. -/
theorem threshold_operational_converse (ρ : State (a × b)) (hent : ThresholdIsEntangled ρ)
    (hprod : ThresholdSupportContainsProductVector ρ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ n₀ : ℕ, ∀ n budget : ℕ,
      n₀ ≤ n → (budget : ℝ) ≤ δ * n →
        (2 : ℝ) ^ (-(C * (1 + (budget : ℝ) ^ 2 / n))) ≤ iidOperationalError n budget ρ :=
  threshold_lower_bound_of_gl ρ hent hprod (iidSmoothingEstimate _)

/-- One classical reference bit already forces the lower bound. -/
theorem threshold_oneBit_converse (ρ : State (a × b))
    (hent : ThresholdIsEntangled ρ) (hprod : ThresholdSupportContainsProductVector ρ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ n₀ : ℕ, ∀ n budget : ℕ,
      n₀ ≤ n → (budget : ℝ) ≤ δ * n →
        ∀ P : MultiRoundLOCC (TensorPower a n × BellHalf budget)
            (TensorPower b n × BellHalf budget) (TensorPower a n) (TensorPower b n),
          (2 : ℝ) ^ (-(C * (1 + (budget : ℝ) ^ 2 / n))) ≤
            thresholdOneBitProtocolError ρ n budget P :=
  threshold_oneBit_protocol_lower_bound_of_gl ρ hent hprod (iidSmoothingEstimate _)

/-- The necessary growth condition for any vanishing-error budget sequence. -/
theorem threshold_necessary (ρ : State (a × b))
    (hent : ThresholdIsEntangled ρ) (hprod : ThresholdSupportContainsProductVector ρ)
    (budget : ℕ → ℕ)
    (he : Tendsto (fun n ↦ iidOperationalError n (budget n) ρ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (budget n : ℝ) / Real.sqrt n) atTop atTop :=
  threshold_necessary_of_gl ρ hent hprod (iidSmoothingEstimate _) budget he

/-- Matching exponents in the moderate range assuming achievability. -/
theorem threshold_match_of_eqFree (ρ : State (a × b))
    (hent : ThresholdIsEntangled ρ) (hprod : ThresholdSupportContainsProductVector ρ)
    (hf : eqFree ρ) :
    ∃ B u v δ : ℝ, 0 < B ∧ 0 < u ∧ 0 < v ∧ 0 < δ ∧ ∃ n₀ : ℕ,
      ∀ n budget : ℕ, n₀ ≤ n → B * Real.sqrt n ≤ (budget : ℝ) → (budget : ℝ) ≤ δ * n →
        (2 : ℝ) ^ (-(v * (budget : ℝ) ^ 2 / n)) ≤ iidOperationalError n budget ρ ∧
          iidOperationalError n budget ρ ≤ (2 : ℝ) ^ (-(u * (budget : ℝ) ^ 2 / n)) :=
  threshold_match_of_gl ρ hent hprod (iidSmoothingEstimate _) (budgetUpper_of_eqFree ρ hf)

/-- The minimum-budget corollary assuming achievability. -/
theorem threshold_minBudget_theta_of_eqFree (ρ : State (a × b))
    (hent : ThresholdIsEntangled ρ) (hprod : ThresholdSupportContainsProductVector ρ)
    (hf : eqFree ρ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) → ∃ n₀ : ℕ,
        ∀ n : ℕ, n₀ ≤ n →
          c₁ * min (n : ℝ) (Real.sqrt ((n : ℝ) * Real.logb 2 (1 / ε n))) ≤
            thresholdMinBudget ρ n (ε n) ∧
          thresholdMinBudget ρ n (ε n) ≤
            c₂ * min (n : ℝ) (Real.sqrt ((n : ℝ) * Real.logb 2 (1 / ε n))) :=
  threshold_minBudget_theta_of_gl ρ hent hprod (iidSmoothingEstimate _) (budgetUpper_of_eqFree ρ hf)

/-- The full equivalence assuming achievability. -/
theorem threshold_iff_of_eqFree (ρ : State (a × b)) (he : ThresholdIsEntangled ρ)
    (hp : ThresholdSupportContainsProductVector ρ)
    (hf : eqFree ρ) (budget : ℕ → ℕ) :
    Tendsto (fun n ↦ iidOperationalError n (budget n) ρ) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ (budget n : ℝ) / Real.sqrt n) atTop atTop :=
  threshold_iff_of_gl_eqFree ρ he hp (iidSmoothingEstimate _) hf budget

end Decoupling.Converse
