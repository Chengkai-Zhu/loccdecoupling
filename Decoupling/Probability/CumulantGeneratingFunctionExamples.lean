import Decoupling.Probability.CumulantGeneratingFunction

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

#check rateMGF
#check ratePsi
#check ratePsiDeriv
#check ratePsiSecond
#check rateMGF_pos
#check rateMGF_zero
#check ratePsi_nonneg
#check ratePsiDeriv_zero
#check ratePsiSecond_pos
#check hasDerivAt_ratePsi
#check hasDerivAt_ratePsiDeriv
#check strictMono_ratePsiDeriv
#check ratePsiDeriv_le_one
#check tendsto_ratePsiDeriv
#check tendsto_ratePsi_sub
#check exists_ratePsiDeriv_eq
#check ratePsiSecond_zero
#check continuous_ratePsiSecond

example (v : ℝ) : rateMGF v 0 = 1 := rateMGF_zero v

example (v : ℝ) : ratePsi v 0 = 0 := by
  rw [ratePsi, rateMGF_zero, Real.log_one]

example (v : ℝ) : ratePsiDeriv v 0 = 0 := ratePsiDeriv_zero v

example (v : ℝ) : ratePsiSecond v 0 = 2 * v := ratePsiSecond_zero v

end Decoupling.Probability
