import Decoupling.LOCC.ReliabilityAdditivity

open QIT Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  (ρ : State (a × b))

example : entanglementCost (ρ.tensorPowerBipartite 2) = 2 * entanglementCost ρ := by
  simpa using entanglementCost_tensorPowerBipartite ρ 2 (by decide)

example (h : ReliabilityWinter a b) :
    FeasibleCostAttainmentHypothesis ρ :=
  reliabilityFeasibleAttainment ρ (reliabilityCostProperties_of_winter h)

example (h : ReliabilityWinter a b) : ConverseCostHypothesis ρ :=
  converseCostHypothesis_of_costProperties ρ (reliabilityCostProperties_of_winter h)

#print axioms Decoupling.LOCC.entanglementCost_tensorPowerBipartite
#print axioms Decoupling.LOCC.reliabilityCostProperties_of_winter
#print axioms Decoupling.LOCC.reliabilityRate_ge_of_winter
