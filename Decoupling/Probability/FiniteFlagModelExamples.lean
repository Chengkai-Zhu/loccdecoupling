import Decoupling.Probability.FiniteFlagModel

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

#check FlagSample
#check FlagBlock
#check flagSampleWeight
#check flagSampleValue
#check flagBlockWeight
#check flagBlockSum
#check flagProb
#check sum_flagSampleWeight
#check sum_flagBlockWeight
#check flagProb_count
#check flagProb_tail_eq_independentTailGE
#check flagProb_tail_pos

example (p : ℝ) (n : ℕ) : ∑ ω : FlagBlock n, flagBlockWeight p ω = 1 :=
  sum_flagBlockWeight p n

example : flagProb (1 / 2 : ℝ) 1 (fun ω =>
    (∑ i, (if ω i 0 then (1 : ℕ) else 0)) = 1 ∧
      (∑ i, (if ω i 1 then (1 : ℕ) else 0)) = 0) = 1 / 4 := by
  rw [flagProb_count]
  norm_num

example (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {n t : ℕ} (ht : t ≤ n) :
    0 < flagProb p n (fun ω => (t : ℝ) ≤ flagBlockSum ω) :=
  flagProb_tail_pos p hp0 hp1 ht

end Decoupling.Probability
