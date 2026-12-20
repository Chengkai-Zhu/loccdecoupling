import Decoupling.Probability.SignedCLT
import Decoupling.Flagged.Asymptotics

open scoped BigOperators ENNReal ProbabilityTheory unitInterval Topology
open MeasureTheory ProbabilityTheory
open Decoupling.Flagged

namespace Decoupling.Probability

#check countMeasure
#check signedIncrement
#check signedCountSum
#check leftCount
#check rightCount
#check iIndepFun_bit
#check indepFun_leftCount_rightCount
#check hasLaw_leftCount
#check hasLaw_rightCount
#check hasLaw_countPair
#check independentTailGE_eq_measure_signedCountSum

#check independentTailGE_eq_measure_signedCountSum
#check integral_signedIncrement
#check variance_signedIncrement
#check tendstoInDistribution_signedCountSum
#check tendsto_independentTailGE_of_tendsto_budget
#check tendsto_flaggedError_clt

private noncomputable def pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

example : Var[signedIncrement pHalf 0; countMeasure pHalf] = 1 / 2 := by
  rw [variance_signedIncrement]
  norm_num [pHalf]

example (n b : ℕ) : flaggedError n (pHalf : ℝ) b ≤
    2 * independentTailGE n (pHalf : ℝ) (b + 1) :=
  flaggedError_le_two_independentTail (by norm_num [pHalf]) (by norm_num [pHalf])

example (n b : ℕ) (hs : 1 ≤ Nat.sqrt (Nat.sqrt n)) :
    2 * (1 - (2 : ℝ) ^ (-(Nat.sqrt (Nat.sqrt n) : ℤ))) *
      independentTailGE n (pHalf : ℝ) (b + Nat.sqrt (Nat.sqrt n)) ≤
        flaggedError n (pHalf : ℝ) b :=
  two_mul_one_sub_zpow_mul_independentTail_le_flaggedError
    (by norm_num [pHalf]) (by norm_num [pHalf]) hs

example (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (u : ℝ) (b : ℕ → ℕ) (hb : Filter.Tendsto (fun n => (b n : ℝ) / √(n : ℝ))
      Filter.atTop (𝓝 u)) :
    Filter.Tendsto (fun n => independentTailGE n (p : ℝ) (b n + 1)) Filter.atTop
      (𝓝 ((gaussianReal 0 (signedVariance p)).real (Set.Ioi u))) :=
  tendsto_independentTailGE_of_tendsto_budget p hp0 hp1 b (fun _ => 1) u hb
    (tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))

example : Filter.Tendsto
    (fun n => (Nat.sqrt (Nat.sqrt n) : ℝ) / √(n : ℝ)) Filter.atTop (𝓝 0) :=
  tendsto_nat_sqrt_sqrt_div_sqrt

example :
    (countMeasure pHalf).real {ω | (1 : ℝ) ≤ signedCountSum pHalf 2 ω} = 5 / 16 := by
  have h := (independentTailGE_eq_measure_signedCountSum pHalf 2 1).symm
  norm_num only [Nat.cast_one] at h
  rw [h]
  norm_num [independentTailGE, Fin.sum_univ_succ, binomialWeight, pHalf]

end Decoupling.Probability
