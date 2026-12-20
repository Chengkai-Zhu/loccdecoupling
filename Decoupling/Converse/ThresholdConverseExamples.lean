import Decoupling.Converse.ThresholdConverse

open scoped Topology
open Filter QIT Decoupling.LOCC
namespace Decoupling.Converse

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (ρ : State (a × b)) (hent : ThresholdIsEntangled ρ)
    (hprod : ThresholdSupportContainsProductVector ρ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ n₀ : ℕ, ∀ n budget : ℕ,
      n₀ ≤ n → (budget : ℝ) ≤ δ * n →
        (2 : ℝ) ^ (-(C * (1 + (budget : ℝ) ^ 2 / n))) ≤ iidOperationalError n budget ρ :=
  threshold_operational_converse ρ hent hprod

example (ρ : State (a × b))
    (hent : ThresholdIsEntangled ρ) (hprod : ThresholdSupportContainsProductVector ρ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ n₀ : ℕ, ∀ n budget : ℕ,
      n₀ ≤ n → (budget : ℝ) ≤ δ * n →
        ∀ P : MultiRoundLOCC (TensorPower a n × BellHalf budget)
            (TensorPower b n × BellHalf budget) (TensorPower a n) (TensorPower b n),
          (2 : ℝ) ^ (-(C * (1 + (budget : ℝ) ^ 2 / n))) ≤
            thresholdOneBitProtocolError ρ n budget P :=
  threshold_oneBit_converse ρ hent hprod

example (ρ : State (a × b))
    (hent : ThresholdIsEntangled ρ) (hprod : ThresholdSupportContainsProductVector ρ)
    (budget : ℕ → ℕ)
    (he : Tendsto (fun n ↦ iidOperationalError n (budget n) ρ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (budget n : ℝ) / Real.sqrt n) atTop atTop :=
  threshold_necessary ρ hent hprod budget he

example (ρ : State (a × b)) (he : ThresholdIsEntangled ρ)
    (hp : ThresholdSupportContainsProductVector ρ)
    (hf : eqFree ρ) (budget : ℕ → ℕ) :
    Tendsto (fun n ↦ iidOperationalError n (budget n) ρ) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ (budget n : ℝ) / Real.sqrt n) atTop atTop :=
  threshold_iff_of_eqFree ρ he hp hf budget

#print axioms fixedTolerances_unconditional
#print axioms additionalCopies_unconditional
#print axioms threshold_operational_converse
#print axioms threshold_oneBit_converse
#print axioms threshold_necessary
#print axioms threshold_match_of_eqFree
#print axioms threshold_minBudget_theta_of_eqFree
#print axioms threshold_iff_of_eqFree

end Decoupling.Converse
