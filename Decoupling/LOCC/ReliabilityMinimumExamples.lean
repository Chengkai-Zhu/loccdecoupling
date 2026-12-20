import Decoupling.LOCC.ReliabilityMinimum

open scoped ENNReal
open QIT
namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  (ρ : State (a × b))

example {γ : ℝ} (h : γ = 0 ∨ reverseRelativeEntropy ρ ≤ (γ : EReal)) :
    ∃ ξ : State (a × b), ξ.relativeEntropy ρ ≤ (γ : EReal) ∧
      (entanglementCost ξ).toReal = converseCostMin ρ γ := by
  rcases h with rfl | hr
  · exact (reliabilityMinimum_zero ρ).attained
  exact (reliabilityMinimum_of_reverse ρ hr).2.attained

#print axioms reliabilityMinimum_of_optimizer
#print axioms ReliabilityCostMinimum.attained
#print axioms reliabilityMinimum_of_lscOn
#print axioms reliabilityMinimum_of_lsc
#print axioms reliabilityFeasibleAttainment_of_lsc
#print axioms reliabilityFeasible_zero
#print axioms reliabilityMinimum_zero
#print axioms reliabilityMinimum_of_reverse
#print axioms reliabilityFeasibleAttainment_separable

end Decoupling.LOCC
