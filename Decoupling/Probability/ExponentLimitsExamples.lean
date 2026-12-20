import Decoupling.Probability.ExponentLimits

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

#check tendsto_neg_log_div_of_sandwich
#check tendsto_of_liminf_limsup_of_eventually_bounded

example {u : ℕ → ℝ} {L : ℝ}
    (hinf : L ≤ Filter.liminf u atTop) (hsup : Filter.limsup u atTop ≤ L)
    (hl : ∃ a, ∀ᶠ n in atTop, a ≤ u n)
    (hu : ∃ b, ∀ᶠ n in atTop, u n ≤ b) : Tendsto u atTop (𝓝 L) :=
  tendsto_of_liminf_limsup_of_eventually_bounded hinf hsup hl hu

end Decoupling.Probability
