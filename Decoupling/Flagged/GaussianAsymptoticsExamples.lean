import Decoupling.Flagged.GaussianAsymptotics

open scoped NNReal ProbabilityTheory unitInterval Topology

open Filter MeasureTheory ProbabilityTheory Set

open Decoupling.Flagged Decoupling.Probability

example (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (u : ℝ) (hu : 0 ≤ u) (b : ℕ → ℕ)
    (hb : Tendsto (fun n => (b n : ℝ) / √(n : ℝ)) atTop (𝓝 u)) :
    Tendsto (fun n => flaggedError n (p : ℝ) (b n)) atTop
      (𝓝 (2 * (1 - standardNormalCDF (u / √(2 * (p : ℝ) * (1 - p)))))) := by
  exact tendsto_flaggedError_clt_cdf p hp0 hp1 u hu b hb

example (p : unitInterval) (hp : (p : ℝ) = 1 / 2)
    (u : ℝ) (hu : 0 ≤ u) (b : ℕ → ℕ)
    (hb : Tendsto (fun n => (b n : ℝ) / √(n : ℝ)) atTop (𝓝 u)) :
    Tendsto (fun n => flaggedError n (p : ℝ) (b n)) atTop
      (𝓝 (2 * (1 - standardNormalCDF (√2 * u)))) := by
  exact tendsto_flaggedError_clt_cdf_of_eq_half p hp u hu b hb
