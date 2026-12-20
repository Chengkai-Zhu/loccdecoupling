import Decoupling.LOCC.FlaggedBalancedRates

open scoped BigOperators NNReal ENNReal ProbabilityTheory unitInterval Topology ComplexOrder MatrixOrder

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.LOCC

open Decoupling.Probability

#check rateFunction2Inv_quarter
#check reliabilityRate_flaggedQutritState_half

example : rateFunction2Inv (1 / 4) 0 = 0 := by
  rw [rateFunction2Inv_quarter le_rfl]
  simp [binaryEntropy2Inv_one]

example : rateFunction2Inv (1 / 4) 2 = 1 := by
  rw [rateFunction2Inv_quarter (by norm_num)]
  simp [binaryEntropy2Inv_zero]

example (p : unitInterval) (hp : (p : ℝ) = 1 / 2) :
    reliabilityRate (flaggedQutritState p)
        (ENNReal.ofReal (Real.log 2) * ENNReal.ofReal (Real.log 2)) =
      ENNReal.ofReal (1 - 2 * binaryEntropy2Inv (max 0 (1 - Real.log 2 / 2))) :=
  reliabilityRate_flaggedQutritState_half p hp (Real.log_pos one_lt_two).le

example (p : unitInterval) (hp : (p : ℝ) = 1 / 2) :
    reliabilityRate (flaggedQutritState p)
        (ENNReal.ofReal 0 * ENNReal.ofReal (Real.log 2)) =
      ENNReal.ofReal (1 - 2 * binaryEntropy2Inv (max 0 (1 - (0 : ℝ) / 2))) := by
  simpa using reliabilityRate_flaggedQutritState_half p hp (le_refl (0 : ℝ))

example (p : unitInterval) (hp : (p : ℝ) = 1 / 2) :
    reliabilityRate (flaggedQutritState p)
        (ENNReal.ofReal 3 * ENNReal.ofReal (Real.log 2)) = 1 := by
  have h := reliabilityRate_flaggedQutritState_half p hp (by norm_num : (0 : ℝ) ≤ 3)
  have hmax : max (0 : ℝ) (1 - (3 : ℝ) / 2) = 0 := by norm_num
  rw [hmax, binaryEntropy2Inv_zero] at h
  simpa using h

#check isLeast_balancedCostFeasible
#check sInf_balancedCostFeasible
#check balancedLowerCurve_eq
#check balancedLowerCurve_zero
#check balancedLowerCurve_of_one_le

example : balancedLowerCurve 0 = 0 := balancedLowerCurve_zero

example : balancedLowerCurve 1 = 1 / 2 := balancedLowerCurve_of_one_le le_rfl

example {γ : ℝ} (hγ : 0 ≤ γ) :
    sInf (balancedCostFeasible γ) = binaryEntropy2Inv (max 0 (1 - γ)) :=
  sInf_balancedCostFeasible hγ

end Decoupling.LOCC
