import Decoupling.LOCC.MixedRepairDiagonal

open QIT
namespace Decoupling.LOCC

variable {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
  {σ : State (c × d)}

example : (conversionRateMarginal phi2State σ)⁻¹ = marginalPreparationCost σ := by
  rw [conversionRateMarginal_phi2_eq_inv, inv_inv]

example (h : conversionRateMarginal phi2State σ = ⊤) : marginalPreparationCost σ = 0 := by
  rw [conversionRateMarginal_phi2_eq_inv] at h
  exact ENNReal.inv_eq_top.mp h

#print axioms achievableMarginalPrepRate_inv_of_lt
#print axioms conversionRateMarginal_phi2_eq_inv

end Decoupling.LOCC
