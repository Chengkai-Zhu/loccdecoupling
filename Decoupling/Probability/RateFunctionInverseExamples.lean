import Decoupling.Probability.RateFunctionInverse

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

#check exists_rateFunction_eq
#check rateFunctionInv
#check rateFunction_rateFunctionInv
#check rateFunctionInv_rateFunction
#check rateFunctionInv_eq_one
#check rateFunctionInv_eq_zero
#check rateFunctionInv_mem
#check rateFunctionInv_mono
#check continuousOn_rateFunctionInv
#check rateFunction2Inv
#check rateFunction2_rateFunction2Inv
#check rateFunction2Inv_rateFunction2
#check rateFunction2Inv_eq_one
#check existsUnique_rateFunction2_eq

example {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2) :
    rateFunctionInv v 0 = 0 := by
  have h := rateFunctionInv_rateFunction hv0 hv2 (β := 0) le_rfl zero_le_one
  rwa [rateFunction_zero hv0.le] at h

example {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2) :
    rateFunctionInv v (-Real.log v) = 1 := by
  have h := rateFunctionInv_rateFunction hv0 hv2 (β := 1) zero_le_one le_rfl
  rwa [rateFunction_one hv0 hv2 (tendsto_ratePsi_sub hv0)] at h

end Decoupling.Probability
