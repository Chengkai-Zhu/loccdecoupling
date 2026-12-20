import Decoupling.LOCC.ReliabilityWinterFree

open scoped ENNReal
open QIT
namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  (ρ : State (a × b))

example : ENNReal.ofReal (reliabilityCost ρ 0) ≤ reliabilityRate ρ 0 := by
  simpa using reliabilityRate_ge_operational ρ (γ := 0) le_rfl

#print axioms reliabilityConverseCost
#print axioms reliabilityRate_ge_operational
#print axioms reliabilityConverse_oneBit_limsup

end Decoupling.LOCC
