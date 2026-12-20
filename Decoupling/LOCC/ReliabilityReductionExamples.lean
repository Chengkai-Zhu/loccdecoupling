import Decoupling.LOCC.ReliabilityReduction

open QIT Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  (ρ : State (a × b)) (h : ReliabilityCostProperties a b)
include h

example (γ : ℝ) (hγ : 0 ≤ γ) :
    ENNReal.ofReal (reliabilityCost ρ γ) ≤ reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2)) := by
  rw [← converseCost_eq_reliabilityCost]
  exact converseCostHypothesis_of_costProperties ρ h γ hγ

#print axioms Decoupling.LOCC.reliabilityMixtureContinuity
#print axioms Decoupling.LOCC.reliabilityConverse_of_costProperties
#print axioms Decoupling.LOCC.reliabilityConverse_oneBit_of_costProperties
#print axioms Decoupling.LOCC.converseCostHypothesis_of_costProperties
