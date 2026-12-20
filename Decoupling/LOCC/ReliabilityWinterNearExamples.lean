import Decoupling.LOCC.ReliabilityWinterNear

open scoped ENNReal ComplexOrder
open Filter QIT
namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  (ρ : State (a × b))

example (h : ρ.matrix.PosDef) :
    LowerSemicontinuousAt (fun ξ : State (a × b) ↦ entanglementCost ξ) ρ :=
  (schmittSutterNear_posDef ρ h).lowerSemicontinuousAt

example (h : QIT.IsSeparable.{0,0,0} ρ) :
    LowerSemicontinuousAt (fun ξ : State (a × b) ↦ entanglementCost ξ) ρ :=
  (schmittSutterNear_separable ρ h).lowerSemicontinuousAt

#print axioms MixedRepair.cost_le
#print axioms SchmittSutterNear.lowerSemicontinuousAt
#print axioms reliabilityCost_lsc_singular
#print axioms reliabilityMinimum_of_near
#print axioms reliabilityConverse_liminf_of_near

end Decoupling.LOCC
