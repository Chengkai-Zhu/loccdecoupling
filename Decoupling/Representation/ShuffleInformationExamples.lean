import Decoupling.Representation.ShuffleInformationPhysical
import QIT.Information.AlickiFannesWinter

/-! # Regression tests for Eq. `sm:eq:shuffleinfo` -/

open QIT QIT.TensorPower Decoupling.Representation

namespace Decoupling.Representation

variable {A B R : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype R] [DecidableEq R] {n r : ℕ}

-- Both inequalities use exactly the same Young diagrams and collective factors.
example (hr : 0 < r) (ρ : State ((Fin n → Fin r) × R)) :
    mutualInformation (shuffledState ρ) ≤
        Real.logb 2 (Fintype.card (BoundedYoungDiagram r n) : ℝ) +
          2 * (⨆ Y : BoundedYoungDiagram r n,
            Real.logb 2 (Module.finrank ℂ (WeylFactor Y) : ℝ)) ∧
      Real.logb 2 (Fintype.card (BoundedYoungDiagram r n) : ℝ) +
          2 * (⨆ Y : BoundedYoungDiagram r n,
            Real.logb 2 (Module.finrank ℂ (WeylFactor Y) : ℝ)) ≤
        ((r : ℝ) ^ 2 - 1) * Real.logb 2 ((n : ℝ) + 1) := by
  refine ⟨shuffle_mutualInformation_le_weyl hr ρ, ?_⟩
  simpa only [(diagramMultiplicityEquiv _).finrank_eq, WeylFactor] using
    shuffle_dimension_log_le r n hr

-- The state in the physical theorem is the shared permutation channel itself.
example (ω : State (A × B)) (ρ : State ((TensorPower A n × TensorPower B n) × R))
    (hρ : ρ.marginalA = ω.tensorPowerBipartite n) :
    mutualInformation (((sharedShuffle (physicalPermutation A n) (physicalPermutation B n)).prod
      (Channel.idChannel R)).applyState ρ) ≤
      ((ω.matrix.rank : ℝ) ^ 2 - 1) * Real.logb 2 ((n : ℝ) + 1) :=
  physicalShuffle_mutualInformation_le_log n ω ρ hρ

-- A rank-one single-pair marginal leaves no information about the reference.
example (ω : State (A × B)) (hr : ω.matrix.rank = 1)
    (ρ : State ((TensorPower A n × TensorPower B n) × R))
    (hρ : ρ.marginalA = ω.tensorPowerBipartite n) :
    mutualInformation (physicalShuffledState n ρ) = 0 := by
  refine le_antisymm ?_ (State.mutualInformation_nonneg _)
  simpa [hr] using physicalShuffle_mutualInformation_le_log n ω ρ hρ

-- The empty word also leaves no information, in every positive support dimension.
example (hr : 0 < r) (ρ : State ((Fin 0 → Fin r) × R)) :
    mutualInformation (shuffledState ρ) = 0 := by
  refine le_antisymm ?_ (State.mutualInformation_nonneg _)
  simpa using shuffle_mutualInformation_le_log hr ρ

#print axioms shuffle_mutualInformation_le_log_sum
#print axioms shuffle_mutualInformation_le
#print axioms physicalShuffle_mutualInformation_le
#print axioms physicalShuffle_mutualInformation_le_log

end Decoupling.Representation
