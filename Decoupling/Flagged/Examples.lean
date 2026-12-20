import Decoupling.Flagged.Basic
import Decoupling.Flagged.Tails
import Decoupling.Flagged.Attainment

open scoped BigOperators

open Decoupling.Flagged

#check binomialWeight
#check gain
#check ProbabilitySimplex
#check conditionalScore
#check conditionalOptimum
#check flaggedError
#check independentTailGE
#check binomialWeight_nonneg
#check sum_binomialWeight
#check gain_pos
#check gain_le_one
#check gain_eq_one_of_le
#check gain_le_zpow_neg
#check pointMass
#check pointMass_mem_simplex
#check scoreSet_nonempty
#check scoreSet_bddAbove
#check conditionalScore_le_one
#check le_conditionalOptimum
#check conditionalOptimum_le
#check conditionalOptimum_le_one
#check flaggedError_nonneg
#check independentTailGE_nonneg
#check freshLaw
#check conditionalTail
#check independentTailGE_eq_sum_conditionalTail
#check flaggedError_le_two_independentTail
#check two_mul_one_sub_zpow_mul_independentTail_le_flaggedError
#check flaggedError_eq_zero_of_budget
#check flaggedError_pos_of_budget_lt
#check flaggedError_eq_zero_iff
#check isCompact_probabilitySimplex
#check continuous_conditionalScore
#check exists_conditionalScore_eq_conditionalOptimum
#check conditionalOptimum_mem_scoreSet
#check isGreatest_conditionalOptimum

example : binomialWeight 0 (1 / 2 : ℝ) 0 = 1 := by
  simp [binomialWeight]

example : gain 0 0 1 = 1 / 2 := by
  norm_num [gain]

example : independentTailGE 1 (1 / 2 : ℝ) 2 = 0 := by
  norm_num [independentTailGE, Fin.sum_univ_succ, binomialWeight]

example : pointMass 0 0 ∈ ProbabilitySimplex 0 := by
  exact pointMass_mem_simplex 0 0

example (n b : ℕ) (p : ℝ) (j : Fin (n + 1)) : conditionalOptimum n p b j ≤ 1 := by
  exact conditionalOptimum_le_one n p b j

example (n b : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ flaggedError n p b := by
  exact flaggedError_nonneg hp0 hp1

example : 0 ≤ flaggedError 3 0 0 := by
  exact flaggedError_nonneg le_rfl (by norm_num)

example : 0 ≤ flaggedError 3 1 0 := by
  exact flaggedError_nonneg (by norm_num) le_rfl

example (n b : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : n ≤ b) :
    flaggedError n p b = 0 := by
  exact flaggedError_eq_zero_of_budget hp0 hp1 h

example (n b : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h : b < n) :
    0 < flaggedError n p b := by
  exact flaggedError_pos_of_budget_lt hp0 hp1 h

example (n b : ℕ) (p : ℝ) (j : Fin (n + 1)) :
    ∃ q ∈ ProbabilitySimplex n, conditionalScore n p b j q = conditionalOptimum n p b j := by
  exact exists_conditionalScore_eq_conditionalOptimum n p b j

theorem tail_two_step_one : independentTailGE 2 (1 / 2 : ℝ) 1 = 5 / 16 := by
  norm_num [independentTailGE, Fin.sum_univ_succ, binomialWeight]

theorem tail_two_step_two : independentTailGE 2 (1 / 2 : ℝ) 2 = 1 / 16 := by
  norm_num [independentTailGE, Fin.sum_univ_succ, binomialWeight]

example : flaggedError 2 (1 / 2 : ℝ) 0 ≤ 5 / 8 := by
  have hupper : flaggedError 2 (1 / 2 : ℝ) 0 ≤
      2 * independentTailGE 2 (1 / 2 : ℝ) 1 := by
    simpa using flaggedError_le_two_independentTail
      (n := 2) (p := 1 / 2) (b := 0) (by norm_num) (by norm_num)
  rw [tail_two_step_one] at hupper
  norm_num at hupper
  exact hupper

example : 5 / 16 ≤ flaggedError 2 (1 / 2 : ℝ) 0 := by
  have hlower : 2 * (1 - (2 : ℝ) ^ (-(1 : ℤ))) *
      independentTailGE 2 (1 / 2 : ℝ) 1 ≤ flaggedError 2 (1 / 2 : ℝ) 0 := by
    simpa using two_mul_one_sub_zpow_mul_independentTail_le_flaggedError
      (n := 2) (p := 1 / 2) (b := 0) (s := 1) (by norm_num) (by norm_num) (le_refl 1)
  rw [tail_two_step_one] at hlower
  norm_num at hlower
  exact hlower

theorem endpoint_upper_p_zero (n b : ℕ) :
    flaggedError n 0 b ≤ 2 * independentTailGE n 0 (b + 1) := by
  exact flaggedError_le_two_independentTail (by norm_num) (by norm_num)

theorem endpoint_lower_p_zero (n b s : ℕ) (hs : 1 ≤ s) :
    2 * (1 - (2 : ℝ) ^ (-(s : ℤ))) * independentTailGE n 0 (b + s) ≤
      flaggedError n 0 b := by
  exact two_mul_one_sub_zpow_mul_independentTail_le_flaggedError
    (by norm_num) (by norm_num) hs

theorem endpoint_upper_p_one (n b : ℕ) :
    flaggedError n 1 b ≤ 2 * independentTailGE n 1 (b + 1) := by
  exact flaggedError_le_two_independentTail (by norm_num) (by norm_num)

theorem endpoint_lower_p_one (n b s : ℕ) (hs : 1 ≤ s) :
    2 * (1 - (2 : ℝ) ^ (-(s : ℤ))) * independentTailGE n 1 (b + s) ≤
      flaggedError n 1 b := by
  exact two_mul_one_sub_zpow_mul_independentTail_le_flaggedError
    (by norm_num) (by norm_num) hs
