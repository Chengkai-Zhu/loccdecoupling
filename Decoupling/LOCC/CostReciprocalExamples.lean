import Decoupling.LOCC.CostReciprocal

/-! Bell inputs and the zero-cost endpoint. -/

open QIT Decoupling.LOCC
open scoped ENNReal

variable {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

example (σ : State (c × d)) (h : entanglementCost σ = 0) :
    conversionRateCatalyticMarginal phi2State σ = ⊤ ∧ conversionRate phi2State σ = ⊤ := by
  rw [conversionRateCatalyticMarginal_phi2_eq_inv, conversionRate_phi2_eq_inv, h]
  simp

example (σ : State (c × d)) :
    conversionRateMarginal phi2State σ = (entanglementCost σ)⁻¹ :=
  (mixedConversion_phi2 σ).1.symm.trans (reciprocalRateIdentifications σ).1

#print axioms achievable_joint_of_cost_lt_inv
#print axioms inv_entanglementCost_le_rate
#print axioms conversionRate_phi2_eq_inv
#print axioms reciprocalRateIdentifications
#print axioms mixedConversion_phi2
#print axioms conversionRateCatalytic_phi2_eq_inv
#print axioms conversionRateCatalyticMarginal_phi2_eq_inv
