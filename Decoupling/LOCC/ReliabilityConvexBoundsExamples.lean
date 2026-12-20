import Decoupling.LOCC.ReliabilityConvexBounds

open QIT Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  (ρ : State (a × b))

example (hent : ¬ QIT.IsSeparable.{0, 0, 0} ρ)
    (hprod : Decoupling.Converse.ThresholdSupportContainsProductVector ρ) :
    0 < reliabilityRate ρ (ENNReal.ofReal (Real.log 2)) := by
  simpa using reliabilityRate_pos_of_product_support ρ hent hprod zero_lt_one

#print axioms Decoupling.LOCC.reliabilitySupport_weight
#print axioms Decoupling.LOCC.reliabilityMix_of_weight
#print axioms Decoupling.LOCC.reliabilityRate_ge_root_of_weight
#print axioms Decoupling.LOCC.reliabilityRate_ge_root_of_support
#print axioms Decoupling.LOCC.reliabilityReverse_product_support
#print axioms Decoupling.LOCC.reliabilityRate_ge_reverse_of_product_support
#print axioms Decoupling.LOCC.reliabilityRate_pos_of_product_support
