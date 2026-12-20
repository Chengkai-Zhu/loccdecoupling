import Decoupling.Probability.ModerateExponentBounds

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

#check flagProb_log_div_md_eventual_upper

example (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (b : ℕ → ℤ)
    (hb0 : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hb2 : Tendsto (fun n => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) /
        ((b n : ℝ) ^ 2 / (4 * (p : ℝ) * (1 - (p : ℝ)) * (n : ℝ))) ≤ C :=
  flagProb_log_div_md_eventual_upper p hp0 hp1 b hb0 hb2

end Decoupling.Probability
