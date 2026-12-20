import Decoupling.Probability.RateFunction

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

#check rateFunction
#check tendsto_ratePsi_div
#check tendsto_ratePsiDeriv_div
#check rateFunction_eq_of_ratePsiDeriv_eq
#check rateFunction_zero
#check rateFunction_pos
#check rateFunction_one
#check rateFunction_antitone
#check continuous_rateFunction
#check rateFunction_lt
#check rateFunction_quarter
#check rateFunction_quarter_tilt

example : rateFunction (1 / 4 : ℝ) 0 = 0 :=
  rateFunction_zero (by norm_num)

example : rateFunction (1 / 4 : ℝ) (1 / 2) =
    2 * (Real.log 2 - binaryEntropy ((1 + (1 / 2 : ℝ)) / 2)) :=
  rateFunction_quarter (by norm_num) (by norm_num)

example {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ratePsiDeriv (1 / 4) (Real.log ((1 + β) / (1 - β))) = β :=
  rateFunction_quarter_tilt hβ0 hβ1

end Decoupling.Probability
