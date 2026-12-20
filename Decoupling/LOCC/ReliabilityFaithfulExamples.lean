import Decoupling.LOCC.ReliabilityFaithful

open QIT Decoupling.LOCC

variable {X : Type} [Fintype X] [DecidableEq X] (ξ ρ : State X)

example : ξ.relativeEntropy ρ = 0 ↔ ξ = ρ := by
  refine ⟨reliabilityRelativeEntropy_faithful ξ ρ, ?_⟩
  rintro rfl
  exact Decoupling.Information.relativeEntropy_self ξ

#print axioms Decoupling.LOCC.reliabilityRelativeEntropy_faithful
