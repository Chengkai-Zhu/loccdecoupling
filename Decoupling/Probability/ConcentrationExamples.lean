import Decoupling.Probability.Concentration

open scoped NNReal ProbabilityTheory unitInterval Topology

open Filter MeasureTheory ProbabilityTheory Set

open Decoupling.Probability Decoupling.Flagged

example (p : unitInterval) (n : ℕ) :
    ∫ ω, signedCountSum p n ω ∂countMeasure p = 0 := by
  exact integral_signedCountSum p n

example (p : unitInterval) (n : ℕ) :
    Var[signedCountSum p n; countMeasure p] =
      (n : ℝ) * (2 * (p : ℝ) * (1 - p)) := by
  exact variance_signedCountSum p n

example (p : unitInterval) (n t : ℕ) (ht : 0 < t) :
    independentTailGE n (p : ℝ) t ≤
      (n : ℝ) * (2 * (p : ℝ) * (1 - p)) / (t : ℝ) ^ 2 := by
  exact independentTailGE_le_variance_div_sq p n t ht

example (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (b : ℕ → ℕ)
    (hb : Tendsto (fun n => (b n : ℝ) / √(n : ℝ)) atTop atTop) :
    Tendsto (fun n => flaggedError n (p : ℝ) (b n)) atTop (𝓝 0) := by
  exact tendsto_flaggedError_of_budget_div_sqrt_atTop p hp0 hp1 b hb

example (p : unitInterval) (n s t : ℕ) (hst : s ≤ t) :
    independentTailGE n (p : ℝ) t ≤ independentTailGE n (p : ℝ) s := by
  exact independentTailGE_antitone p n hst

example (M : ℝ) (hM : 0 < M) :
    Tendsto (fun n : ℕ => ((⌊M * √(n : ℝ)⌋₊ : ℕ) : ℝ) / √(n : ℝ)) atTop (𝓝 M) := by
  exact tendsto_natFloor_mul_sqrt_div_sqrt M hM

example (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (b : ℕ → ℕ)
    (he : Tendsto (fun n => flaggedError n (p : ℝ) (b n)) atTop (𝓝 0)) :
    Tendsto (fun n => (b n : ℝ) / √(n : ℝ)) atTop atTop := by
  exact budget_div_sqrt_atTop_of_tendsto_flaggedError p hp0 hp1 b he

example (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (b : ℕ → ℕ) :
    Tendsto (fun n => flaggedError n (p : ℝ) (b n)) atTop (𝓝 0) ↔
      Tendsto (fun n => (b n : ℝ) / √(n : ℝ)) atTop atTop := by
  exact tendsto_flaggedError_zero_iff p hp0 hp1 b
