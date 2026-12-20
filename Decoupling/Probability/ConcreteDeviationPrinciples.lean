import Decoupling.Probability.DeviationPrinciples
import Decoupling.Probability.ExponentLimits
import Decoupling.Probability.RateFunctionBaseTwo
import Mathlib.Analysis.SpecialFunctions.Log.Base

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

noncomputable section

/-- Concrete Markov half of the flagged large-deviation principle. -/
theorem flagProb_rate_le_liminf_log_concrete (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (b : ℕ → ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hb : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 β)) :
    rateFunction (p * (1 - p)) β ≤
      Filter.liminf (fun n =>
        -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) / (n : ℝ)) atTop := by
  exact flagProb_le_liminf_log p hp0 hp1
    (flagDeviation_tail_pos p hp0 hp1) (flagDeviation_mgf p)
    (flagDeviation_markov p hp0 hp1) b hβ0 hβ1 hb
    (flagDeviation_log_div_eventual_upper p hp0 hp1 b hb hβ1)

/-- Concrete exponential-tilt half of the flagged large-deviation principle. -/
theorem flagProb_limsup_log_le_rate_concrete (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (b : ℕ → ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hb : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 β)) :
    Filter.limsup (fun n =>
      -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) / (n : ℝ)) atTop ≤
        rateFunction (p * (1 - p)) β := by
  exact flagProb_limsup_log_le p hp0 hp1
    (flagDeviation_tail_pos p hp0 hp1) (flagDeviation_mgf p)
    (flagDeviation_change p hp0 hp1) (flagDeviation_prob_mono p hp0 hp1)
    (flagDeviation_band p hp0 hp1) (flagDeviation_ivt p hp0 hp1)
    (flagDeviation_rate_continuous p hp0 hp1) (flagDeviation_rate_eq p hp0 hp1)
    (flagDeviation_rate_zero p hp0 hp1) b hβ0 hβ1 hb
    (flagDeviation_log_div_eventual_lower p hp0 hp1 b)

/-- Concrete Markov half of the flagged moderate-deviation principle. -/
theorem one_le_flagProb_liminf_log_md_concrete (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (b : ℕ → ℕ) (hb0 : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 0))
    (hb2 : Tendsto (fun n => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop) :
    1 ≤ Filter.liminf (fun n =>
      -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) /
        ((b n : ℝ) ^ 2 / (4 * p * (1 - p) * (n : ℝ)))) atTop := by
  exact flagProb_liminf_log_md p hp0 hp1
    (flagDeviation_tail_pos p hp0 hp1) (flagDeviation_markov p hp0 hp1)
    (flagDeviation_mgf p) (flagDeviation_psi_zero p) b hb0 hb2
    (flagDeviation_log_div_md_eventual_upper p hp0 hp1 b hb0 hb2)

/-- Concrete exponential-tilt half of the flagged moderate-deviation principle. -/
theorem flagProb_limsup_log_md_le_one_concrete (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (b : ℕ → ℕ) (hb0 : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 0))
    (hb2 : Tendsto (fun n => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop) :
    Filter.limsup (fun n =>
      -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) /
        ((b n : ℝ) ^ 2 / (4 * p * (1 - p) * (n : ℝ)))) atTop ≤ 1 := by
  exact flagProb_limsup_log_md_le p hp0 hp1
    (flagDeviation_tail_pos p hp0 hp1) (flagDeviation_mgf p)
    (flagDeviation_change p hp0 hp1) (flagDeviation_prob_mono p hp0 hp1)
    (flagDeviation_band p hp0 hp1) (flagDeviation_var_zero p hp0 hp1)
    (flagDeviation_ivt p hp0 hp1) (flagDeviation_derivative_zero p)
    (flagDeviation_psi_zero p) b hb0 hb2
    (flagDeviation_log_div_md_eventual_lower p hp0 hp1 b hb2)

/-- The exact natural-log large-deviation exponent of the flagged signed-sum tail. -/
theorem tendsto_flagProb_neg_log_div_rate (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (b : ℕ → ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hb : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 β)) :
    Tendsto (fun n =>
      -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) / (n : ℝ))
      atTop (𝓝 (rateFunction (p * (1 - p)) β)) := by
  exact tendsto_of_liminf_limsup_of_eventually_bounded
    (flagProb_rate_le_liminf_log_concrete p hp0 hp1 b hβ0 hβ1 hb)
    (flagProb_limsup_log_le_rate_concrete p hp0 hp1 b hβ0 hβ1 hb)
    (flagDeviation_log_div_eventual_lower p hp0 hp1 b)
    (flagDeviation_log_div_eventual_upper p hp0 hp1 b hb hβ1)

/-- The exact moderate-deviation exponent of the flagged signed-sum tail. -/
theorem tendsto_flagProb_neg_log_div_md (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (b : ℕ → ℕ) (hb0 : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 0))
    (hb2 : Tendsto (fun n => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop) :
    Tendsto (fun n =>
      -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) /
        ((b n : ℝ) ^ 2 / (4 * p * (1 - p) * (n : ℝ)))) atTop (𝓝 1) := by
  exact tendsto_of_liminf_limsup_of_eventually_bounded
    (one_le_flagProb_liminf_log_md_concrete p hp0 hp1 b hb0 hb2)
    (flagProb_limsup_log_md_le_one_concrete p hp0 hp1 b hb0 hb2)
    (flagDeviation_log_div_md_eventual_lower p hp0 hp1 b hb2)
    (flagDeviation_log_div_md_eventual_upper p hp0 hp1 b hb0 hb2)

/-- The balanced large-deviation exponent in the paper's binary-entropy form. -/
theorem tendsto_flagProb_neg_log_div_quarter (b : ℕ → ℕ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hb : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 β)) :
    Tendsto (fun n =>
      -Real.log (flagProb (1 / 2 : ℝ) n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) /
        (n : ℝ)) atTop
      (𝓝 (2 * (Real.log 2 - binaryEntropy ((1 + β) / 2)))) := by
  have h := tendsto_flagProb_neg_log_div_rate (1 / 2 : ℝ) (by norm_num) (by norm_num)
    b hβ0 hβ1 hb
  have hv : (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 := by norm_num
  rw [hv, rateFunction_quarter hβ0 hβ1] at h
  exact h

/-- The large-deviation exponent in the independent-count tail notation used by
the operational error sandwich. -/
theorem tendsto_independentTail_neg_log_div_rate (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (b : ℕ → ℕ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hb : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 β)) :
    Tendsto (fun n =>
      -Real.log (Decoupling.Flagged.independentTailGE n (p : ℝ) (b n)) / (n : ℝ))
      atTop (𝓝 (rateFunction ((p : ℝ) * (1 - p)) β)) := by
  simpa only [flagProb_tail_eq_independentTailGE] using
    tendsto_flagProb_neg_log_div_rate (p : ℝ) hp0 hp1 b hβ0 hβ1 hb

/-- The moderate-deviation exponent in independent-count tail notation. -/
theorem tendsto_independentTail_neg_log_div_md (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (b : ℕ → ℕ)
    (hb0 : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 0))
    (hb2 : Tendsto (fun n => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop) :
    Tendsto (fun n =>
      -Real.log (Decoupling.Flagged.independentTailGE n (p : ℝ) (b n)) /
        ((b n : ℝ) ^ 2 / (4 * (p : ℝ) * (1 - p) * (n : ℝ)))) atTop (𝓝 1) := by
  simpa only [flagProb_tail_eq_independentTailGE] using
    tendsto_flagProb_neg_log_div_md (p : ℝ) hp0 hp1 b hb0 hb2

/-- The paper's base-two large-deviation exponent `I_p`, as a limit of
`-logb 2 P / n`. -/
theorem tendsto_flagProb_neg_logb_div_rate (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (b : ℕ → ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hb : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 β)) :
    Tendsto (fun n =>
      -Real.logb 2 (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) / (n : ℝ))
      atTop (𝓝 (rateFunction2 (p * (1 - p)) β)) := by
  have h := (tendsto_flagProb_neg_log_div_rate p hp0 hp1 b hβ0 hβ1 hb).div_const
    (Real.log 2)
  refine h.congr fun n => ?_
  simp only [Real.logb, neg_div]
  ring

/-- The paper's base-two moderate-deviation exponent: the natural-log limit
with denominator `bₙ² / (4 v n log 2)`. -/
theorem tendsto_flagProb_neg_logb_div_md (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (b : ℕ → ℕ) (hb0 : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 0))
    (hb2 : Tendsto (fun n => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop) :
    Tendsto (fun n =>
      -Real.logb 2 (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) /
        ((b n : ℝ) ^ 2 / (4 * p * (1 - p) * (n : ℝ) * Real.log 2))) atTop (𝓝 1) := by
  refine (tendsto_flagProb_neg_log_div_md p hp0 hp1 b hb0 hb2).congr fun n => ?_
  simp only [Real.logb]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hlog]

/-- The balanced base-two large-deviation exponent of the paper. -/
theorem tendsto_flagProb_neg_logb_div_quarter (b : ℕ → ℕ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hb : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 β)) :
    Tendsto (fun n =>
      -Real.logb 2 (flagProb (1 / 2 : ℝ) n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) /
        (n : ℝ)) atTop
      (𝓝 (2 * (1 - binaryEntropy ((1 + β) / 2) / Real.log 2))) := by
  have h := tendsto_flagProb_neg_logb_div_rate (1 / 2 : ℝ) (by norm_num) (by norm_num)
    b hβ0 hβ1 hb
  have hv : (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 := by norm_num
  rw [hv, rateFunction2_quarter hβ0 hβ1] at h
  exact h

end

end Decoupling.Probability
