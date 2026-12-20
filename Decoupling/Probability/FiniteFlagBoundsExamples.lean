import Decoupling.Probability.FiniteFlagBounds

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

#check flagSampleWeight_nonneg
#check flagBlockWeight_nonneg
#check flagProb_nonneg
#check flagProb_mono
#check flagProb_le_one
#check flagAllPlusBlock
#check flagBlockSum_allPlus
#check flagBlockWeight_allPlus
#check flagProb_tail_ge_atom
#check flagProb_log_div_eventual_lower
#check flagProb_log_div_eventual_upper
#check flagProb_log_div_md_eventual_lower

example (n : ℕ) : flagBlockSum (flagAllPlusBlock n) = n :=
  flagBlockSum_allPlus n

example (p : ℝ) (n : ℕ) :
    flagBlockWeight p (flagAllPlusBlock n) = (p * (1 - p)) ^ n :=
  flagBlockWeight_allPlus p n

example {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (A : FlagBlock n → Prop) [DecidablePred A] : 0 ≤ flagProb p n A :=
  flagProb_nonneg hp0 hp1 n A

end Decoupling.Probability
