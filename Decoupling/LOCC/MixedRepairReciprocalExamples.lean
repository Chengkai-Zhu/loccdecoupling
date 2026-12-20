import Decoupling.LOCC.MixedRepairReciprocal

open QIT
namespace Decoupling.LOCC

variable {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
  {σ : State (c × d)}

example (h : MixedRepairBlocks phi2State σ) : MarginalCostCorollaryConclusion σ :=
  h.cost_eq

example (h : MixedRepairBlocks phi2State σ) (hz : entanglementCost σ = 0) :
    conversionRate phi2State σ = ⊤ := by
  rw [h.reciprocal.1, hz, ENNReal.inv_zero]

#print axioms mixedRepair_dense_cost
#print axioms MixedRepairBlocks.rate_le_inv_cost
#print axioms MixedRepairBlocks.reciprocal
#print axioms MixedRepairBlocks.cost_eq

end Decoupling.LOCC
