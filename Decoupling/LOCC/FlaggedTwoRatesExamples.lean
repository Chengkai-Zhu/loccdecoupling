import Decoupling.LOCC.FlaggedTwoRates

/-! Regression checks for both endpoints of the second balanced curve. -/

open QIT Decoupling.Probability
open scoped ENNReal
namespace Decoupling.LOCC

example : reliabilityCost (flaggedQutritState flaggedHalfParameter) 0 = 0 := by
  rw [reliabilityCost_flaggedHalf le_rfl, sub_zero, max_eq_right zero_le_one,
    binaryEntropy2Inv_one, sub_self]

example {γ : ℝ} (h : 1 ≤ γ) :
    reliabilityCost (flaggedQutritState flaggedHalfParameter) γ = 1 / 2 := by
  rw [reliabilityCost_eq_balancedLowerCurve (zero_le_one.trans h), balancedLowerCurve_of_one_le h]

example : reverseRelativeEntropy (flaggedQutritState flaggedHalfParameter) = 1 :=
  reverseRelativeEntropy_flaggedHalf

example : reliabilityRate (flaggedQutritState flaggedHalfParameter)
    (ENNReal.ofReal (2 * Real.log 2)) = 1 := by
  rw [(flagged_two_rates (γ := 2) (by norm_num)).1]
  norm_num [binaryEntropy2Inv_zero]

#print axioms isLeast_flaggedHalf_cost
#print axioms converseCostMin_flaggedHalf
#print axioms reliabilityCost_flaggedHalf
#print axioms reliabilityCost_eq_balancedLowerCurve
#print axioms flagged_two_rates
#print axioms flaggedHalf_reverse_le_iff
#print axioms reverseRelativeEntropy_flaggedHalf

end Decoupling.LOCC
