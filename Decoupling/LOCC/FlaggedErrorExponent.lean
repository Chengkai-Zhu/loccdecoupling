import Decoupling.LOCC.FlaggedOperational
import Decoupling.Probability.ExponentLimits

open scoped BigOperators NNReal ProbabilityTheory unitInterval Topology ComplexOrder MatrixOrder

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.LOCC

open Decoupling.Probability

noncomputable section

/-- The `s = 1` lower tail bound has constant exactly one. -/
theorem independentTail_succ_le_iidOperationalError (p : unitInterval) (n b : ℕ) :
    Decoupling.Flagged.independentTailGE n (p : ℝ) (b + 1) ≤
      iidOperationalError n b (flaggedQutritState p) := by
  have h := two_mul_one_sub_zpow_mul_independentTail_le_iidOperationalError p n b 1 (le_refl 1)
  norm_num at h
  exact h

/-- Transfer a normalized logarithmic independent-tail limit to the exact
operational multi-round LOCC error. The tail threshold remains `b+1`; this
theorem deliberately does not prove any shifted-budget asymptotics. -/
theorem tendsto_iidOperationalError_flagged_neg_log_div_of_independentTail
    (p : unitInterval) (b : ℕ → ℕ) (d : ℕ → ℝ) {L : ℝ}
    (hd : Tendsto d atTop atTop)
    (ha : ∀ᶠ n in atTop,
      0 < Decoupling.Flagged.independentTailGE n (p : ℝ) (b n + 1))
    (h : Tendsto (fun n =>
      -Real.log (Decoupling.Flagged.independentTailGE n (p : ℝ) (b n + 1)) / d n)
      atTop (𝓝 L)) :
    Tendsto (fun n =>
      -Real.log (iidOperationalError n (b n) (flaggedQutritState p)) / d n)
      atTop (𝓝 L) := by
  apply tendsto_neg_log_div_of_sandwich hd ha
  · filter_upwards [] with n
    exact independentTail_succ_le_iidOperationalError p n (b n)
  · filter_upwards [] with n
    exact iidOperationalError_flagged_le_two_independentTail p n (b n)
  · exact h

end

end Decoupling.LOCC
