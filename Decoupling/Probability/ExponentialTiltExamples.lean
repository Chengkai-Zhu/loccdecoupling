import Decoupling.Probability.ExponentialTilt

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

#check flagSampleMGF
#check flagSampleMGF_eq
#check flagBlockMGF
#check flagProb_le_exp
#check flagTiltWeight_nonneg
#check sum_flagTiltWeight
#check flagProb_eq_tilt
#check flagProb_ge_tilt
#check flagTilt_mean
#check flagTilt_var
#check flagTiltProb_le
#check flagTiltMean_eq
#check flagTiltVar_eq
#check flagTiltVar_pos
#check tendsto_flagTiltVar
#check flagTiltProb_mono

example : flagSampleMGF (1 / 2 : ℝ) 0 = 1 := by
  rw [flagSampleMGF_eq]
  norm_num

example (p : ℝ) : flagTiltMean p 0 = 0 := by
  rw [flagTiltMean_eq]
  norm_num

example {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (t : ℝ) :
    ∑ ω : FlagBlock n, flagTiltWeight p t ω = 1 :=
  sum_flagTiltWeight hp0 hp1 n t

end Decoupling.Probability
