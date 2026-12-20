import Decoupling.LOCC.FlaggedDeviationPrinciples

open scoped BigOperators NNReal ProbabilityTheory unitInterval Topology ComplexOrder MatrixOrder

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.LOCC

#check tendsto_iidOperationalError_flagged_neg_log_div_rate
#check tendsto_iidOperationalError_flagged_neg_log_div_md
#check tendsto_iidOperationalError_flagged_neg_logb_div_rate
#check tendsto_iidOperationalError_flagged_neg_logb_div_md
#check tendsto_iidOperationalError_flagged_neg_logb_div_quarter

example (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (b : ℕ → ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) / (n : ℝ)) atTop (𝓝 β)) :
    Tendsto (fun n =>
      -Real.log (iidOperationalError n (b n) (flaggedQutritState p)) / (n : ℝ))
      atTop (𝓝 (Decoupling.Probability.rateFunction ((p : ℝ) * (1 - p)) β)) :=
  tendsto_iidOperationalError_flagged_neg_log_div_rate p hp0 hp1 b hβ0 hβ1 hb

end Decoupling.LOCC
