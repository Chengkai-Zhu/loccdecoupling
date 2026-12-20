import Decoupling.Probability.RateFunctionBaseTwo

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

#check rateFunction2
#check rateFunction2_eq_sSup
#check rateFunction2_zero
#check rateFunction2_pos
#check rateFunction2_one
#check rateFunction2_mono
#check rateFunction2_strictMono
#check continuousOn_rateFunction2
#check rateFunction2_attained
#check rateFunction2_quarter
#check rateFunction2_quarter_attained
#check ratePsiDeriv_quarter_logb

example : rateFunction2 (1 / 4 : ℝ) 0 = 0 :=
  rateFunction2_zero (by norm_num)

example : rateFunction2 (1 / 4 : ℝ) (1 / 2) =
    2 * (1 - binaryEntropy ((1 + (1 / 2 : ℝ)) / 2) / Real.log 2) :=
  rateFunction2_quarter (by norm_num) (by norm_num)

example {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ratePsiDeriv (1 / 4) (Real.log 2 * Real.logb 2 ((1 + β) / (1 - β))) = β :=
  ratePsiDeriv_quarter_logb hβ0 hβ1

end Decoupling.Probability
