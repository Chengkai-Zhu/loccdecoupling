import Decoupling.LOCC.FlaggedInverseBudget

open scoped BigOperators NNReal ENNReal ProbabilityTheory unitInterval Topology ComplexOrder MatrixOrder

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.LOCC

#check reliabilityRate_flaggedQutritState_of_lt
#check reliabilityRate_flaggedQutritState_of_ge
#check reliabilityRate_flaggedQutritState_baseTwo

example (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    reliabilityRate (flaggedQutritState p)
      (ENNReal.ofReal (-Real.log ((p : ℝ) * (1 - p)))) = 1 :=
  reliabilityRate_flaggedQutritState_of_ge p hp0 hp1 _ le_rfl

example (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    reliabilityRate (flaggedQutritState p) 0 = 0 := by
  have h := reliabilityRate_flaggedQutritState_of_lt p hp0 hp1 (g := 0) le_rfl
    (by
      have hv0 : 0 < (p : ℝ) * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
      have hv1 : (p : ℝ) * (1 - p) < 1 := by nlinarith
      linarith [Real.log_neg hv0 hv1])
  have hinv : Decoupling.Probability.rateFunctionInv ((p : ℝ) * (1 - p)) 0 = 0 := by
    have hv0 : 0 < (p : ℝ) * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
    have hv2 : (p : ℝ) * (1 - p) < 1 / 2 := by nlinarith [sq_nonneg ((p : ℝ) - 1 / 2)]
    have h' := Decoupling.Probability.rateFunctionInv_rateFunction hv0 hv2
      (β := 0) le_rfl zero_le_one
    rwa [Decoupling.Probability.rateFunction_zero hv0.le] at h'
  rwa [hinv, ENNReal.ofReal_zero] at h

example (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    reliabilityRate (flaggedQutritState p)
        (ENNReal.ofReal (Real.log 2) * ENNReal.ofReal (Real.log 2)) =
      if ENNReal.ofReal (Real.log 2) <
          ENNReal.ofReal (-Real.log ((p : ℝ) * (1 - p)) / Real.log 2) then
        ENNReal.ofReal (Decoupling.Probability.rateFunction2Inv ((p : ℝ) * (1 - p))
          (ENNReal.ofReal (Real.log 2)).toReal)
      else 1 :=
  reliabilityRate_flaggedQutritState_baseTwo p hp0 hp1 (ENNReal.ofReal (Real.log 2))

end Decoupling.LOCC
