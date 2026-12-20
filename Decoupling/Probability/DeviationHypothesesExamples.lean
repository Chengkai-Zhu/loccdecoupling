import Decoupling.Probability.DeviationHypotheses

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

#check flagDeviation_tail_pos
#check flagDeviation_mgf
#check flagDeviation_markov
#check flagDeviation_change
#check flagDeviation_prob_mono
#check flagDeviation_band
#check flagDeviation_ivt
#check flagDeviation_rate_continuous
#check flagDeviation_rate_eq
#check flagDeviation_rate_zero
#check flagDeviation_var_zero
#check flagDeviation_derivative_zero
#check flagDeviation_psi_zero
#check flagDeviation_log_div_eventual_lower
#check flagDeviation_log_div_eventual_upper
#check flagDeviation_log_div_md_eventual_lower
#check flagDeviation_log_div_md_eventual_upper

example {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    rateFunction (p * (1 - p)) 0 = 0 :=
  flagDeviation_rate_zero p hp0 hp1

end Decoupling.Probability
