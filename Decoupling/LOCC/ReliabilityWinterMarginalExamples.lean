import Decoupling.LOCC.ReliabilityWinterMarginal

open scoped ENNReal
open Filter QIT
namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (ρ : State (a × b)) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ ξ : State (a × b), ξ.relativeEntropy ρ ≤ (γ : EReal) ∧
      ∀ τ : State (a × b), τ.relativeEntropy ρ ≤ (γ : EReal) →
        marginalPreparationCost ξ ≤ marginalPreparationCost τ := by
  have hne : {ξ : State (a × b) | ξ.relativeEntropy ρ ≤ (γ : EReal)}.Nonempty :=
    ⟨ρ, by simp [Decoupling.Information.relativeEntropy_self, hγ]⟩
  obtain ⟨ξ, hξ, hm⟩ := LowerSemicontinuousOn.exists_isMinOn hne
    (reliabilityFeasible_compact ρ γ)
    ((marginalPreparationCost_lowerSemicontinuous a b).lowerSemicontinuousOn _)
  exact ⟨ξ, hξ, fun _ hτ ↦ hm hτ⟩

#print axioms mixedMarginalBlock_of_preparation
#print axioms MixedMarginalBlock.changeTarget
#print axioms marginalPreparationCost_le_of_sparse
#print axioms marginalPreparationCost_lowerSemicontinuous

end Decoupling.LOCC
