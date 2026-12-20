import Decoupling.LOCC.ReliabilityFaithfulness

open QIT
namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (ρ : State (a × b)) :
    0 < entanglementCost ρ ↔ ¬ QIT.IsSeparable.{0, 0, 0} ρ := by
  rw [← reliabilityECFaithfulness ρ]
  exact pos_iff_ne_zero

example (ρ : State (a × b)) (hρ : entanglementCost ρ = 0) : schmidtNumber ρ = 1 :=
  reliabilitySeparable_schmidtNumber ((reliabilityECFaithfulness ρ).mp hρ)

#print axioms reliabilityPreparation_lower
#print axioms reliabilityPreparation_rate
#print axioms entanglementCost_pos_of_not_isSeparable
#print axioms reliabilityECFaithfulness
#print axioms reliabilityCost_saturated_iff_of_costProperties

end Decoupling.LOCC
