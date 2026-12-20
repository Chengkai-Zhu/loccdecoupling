import Decoupling.LOCC.ReliabilitySeparable

open QIT Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (ξ : State a) (τ : State b) : entanglementCost (ξ.prod τ) = 0 :=
  reliabilitySeparable_zero (.product ξ τ)

example (ρ : State (a × b)) (hs : QIT.IsSeparable.{0, 0, 0} ρ) :
    converseCost ρ 0 = (entanglementCost ρ).toReal := by
  apply reliabilityCost_saturated
  rw [(reliabilityReverse_zero_iff ρ).mpr hs, EReal.coe_zero]

#print axioms Decoupling.LOCC.reliabilitySeparable_schmidtNumber
#print axioms Decoupling.LOCC.reliabilitySeparable_zero
#print axioms Decoupling.LOCC.reliabilityCost_saturated
#print axioms Decoupling.LOCC.reliabilityCost_saturated_iff
