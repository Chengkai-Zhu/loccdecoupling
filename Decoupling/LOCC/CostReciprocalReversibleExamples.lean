import Decoupling.LOCC.CostReciprocalReversible

/-! Catalytic and marginal criteria for a reversible source. -/

open QIT Decoupling.LOCC

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

example (ρ : State (a × b)) (σ : State (c × d)) (hED : 0 < distillableEntanglement ρ)
    (hrev : distillableEntanglement ρ = entanglementCost ρ) :
    conversionRateCatalyticMarginal ρ σ = conversionRateMarginal ρ σ := by
  obtain ⟨h₁,_,h₂⟩ := mixedConversion_reversible ρ σ hED hrev
  exact h₂.symm.trans h₁

#print axioms entanglementCost_le_of_marginal_rate
#print axioms achievable_joint_of_distillable
#print axioms mixedConversion_reversible
