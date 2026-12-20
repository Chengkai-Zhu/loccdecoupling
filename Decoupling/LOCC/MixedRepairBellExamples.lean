import Decoupling.LOCC.MixedRepairBell

open QIT
namespace Decoupling.LOCC

variable {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
  {σ : State (c × d)}

example (h : marginalPreparationCost σ = 0) : conversionRateMarginal phi2State σ = ⊤ := by
  have hr := inv_marginalPreparationCost_le_rate σ
  rw [h, ENNReal.inv_zero] at hr
  exact top_unique hr

#print axioms ConversionStep.bellPreparation
#print axioms exists_mixedBell_conversion
#print axioms achievable_marginal_of_cost_lt_inv
#print axioms inv_marginalPreparationCost_le_rate

end Decoupling.LOCC
