import Decoupling.LOCC.ReliabilityDistill

open QIT
open scoped ENNReal
namespace Decoupling.LOCC

example (p : unitInterval) :
    entanglementCost (flaggedQutritState p) = ENNReal.ofReal (p : ℝ) :=
  (distillation_flaggedQutritState_eq p).2

example : entanglementCost (flaggedQutritState 1) = 1 :=
  entanglementCost_flaggedQutritState_one_eq distillableLeEntanglementCost

example : distillableEntanglement (flaggedQutritState 0) = 0 := by
  simpa using (distillation_flaggedQutritState_eq 0).1

example (ρ : State (BellHalf 2 × BellHalf 2)) (h : schmidtNumber ρ ≤ 2) :
    1 ≤ traceNorm (ρ.matrix - (bellResource 2).matrix) := by
  have hgap := traceNorm_sub_bellResource_ge ρ h
  norm_num at hgap
  linarith

#print axioms rayWeightRe_maximallyEntangled_le
#print axioms traceNorm_sub_bellResource_ge
#print axioms preparation_distill_error_lower
#print axioms distill_le_budget_of_error_lt_one
#print axioms achievableDistillRate_le_achievablePrepRate
#print axioms distillableEntanglement_le_entanglementCost
#print axioms distillableLeEntanglementCost
#print axioms distillation_flaggedQutritState_eq

end Decoupling.LOCC
