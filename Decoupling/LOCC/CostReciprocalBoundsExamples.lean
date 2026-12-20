import Decoupling.LOCC.CostReciprocalBounds

/-! The cost-ratio formula applies to catalytic marginal conversion as well. -/

open QIT Decoupling.LOCC

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

example (ρ : State (a × b)) (σ : State (c × d)) (hED : 0 < distillableEntanglement ρ)
    (hrev : distillableEntanglement ρ = entanglementCost ρ) :
    conversionRateCatalyticMarginal ρ σ = entanglementCost ρ / entanglementCost σ :=
  (mixedConversion_reversible ρ σ hED hrev).2.2.symm.trans
    (conversionRate_reversible ρ σ hED hrev)

#print axioms distillable_div_cost_le_conversionRate
#print axioms conversionRateMarginal_le_cost_div
#print axioms conversionRate_reversible
