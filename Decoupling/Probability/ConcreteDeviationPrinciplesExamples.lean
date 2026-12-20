import Decoupling.Probability.ConcreteDeviationPrinciples

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

#check flagProb_rate_le_liminf_log_concrete
#check flagProb_limsup_log_le_rate_concrete
#check one_le_flagProb_liminf_log_md_concrete
#check flagProb_limsup_log_md_le_one_concrete
#check tendsto_flagProb_neg_log_div_rate
#check tendsto_flagProb_neg_log_div_md
#check tendsto_flagProb_neg_log_div_quarter
#check tendsto_independentTail_neg_log_div_rate
#check tendsto_independentTail_neg_log_div_md
#check tendsto_flagProb_neg_logb_div_rate
#check tendsto_flagProb_neg_logb_div_md
#check tendsto_flagProb_neg_logb_div_quarter

example {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n =>
      -Real.log (flagProb p n (fun ω => (0 : ℝ) ≤ flagBlockSum ω)) / (n : ℝ))
      atTop (𝓝 (rateFunction (p * (1 - p)) 0)) := by
  have hb : Tendsto (fun n : ℕ => ((0 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by simp
  simpa using tendsto_flagProb_neg_log_div_rate p hp0 hp1 (fun _ => 0)
    (β := 0) le_rfl (by norm_num) hb

end Decoupling.Probability
