import Decoupling.Probability.TiltRateBridge

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

#check flagSampleMGF_eq_rateMGF
#check flagTiltMean_eq_ratePsiDeriv
#check flagTiltVar_eq_ratePsiSecond
#check flagTiltProb_add_compl
#check one_sub_mul_flagTiltVar_div_sq_le_flagTiltProb
#check one_sub_mul_ratePsiSecond_div_sq_le_flagTiltProb

example (p : ℝ) : flagTiltMean p 0 = ratePsiDeriv (p * (1 - p)) 0 := by
  rw [flagTiltMean_eq_ratePsiDeriv, ratePsiDeriv_zero]

example {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (t : ℝ)
    (A : FlagBlock n → Prop) [DecidablePred A] :
    flagTiltProb p n t A + flagTiltProb p n t (fun ω => ¬A ω) = 1 :=
  flagTiltProb_add_compl hp0 hp1 n t A

end Decoupling.Probability
