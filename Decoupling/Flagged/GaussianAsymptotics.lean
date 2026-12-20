import Decoupling.Flagged.Asymptotics
import Decoupling.Probability.GaussianTail

open scoped NNReal ProbabilityTheory unitInterval Topology

open Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Flagged

open Decoupling.Probability

noncomputable section

/-- The flagged-error CLT in the standard-normal-CDF normalization used in the paper. -/
theorem tendsto_flaggedError_clt_cdf (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (u : ℝ) (hu : 0 ≤ u) (b : ℕ → ℕ)
    (hb : Tendsto (fun n => (b n : ℝ) / √(n : ℝ)) atTop (𝓝 u)) :
    Tendsto (fun n => flaggedError n (p : ℝ) (b n)) atTop
      (𝓝 (2 * (1 - standardNormalCDF (u / √(2 * (p : ℝ) * (1 - p)))))) := by
  have h := tendsto_flaggedError_clt p hp0 hp1 u hu b hb
  rw [signedGaussian_real_Ioi_eq_one_sub_standardNormalCDF p hp0 hp1 u] at h
  exact h

/-- At the balanced parameter `p = 1/2`, the CDF argument simplifies to `√2 * u`. -/
theorem tendsto_flaggedError_clt_cdf_of_eq_half (p : unitInterval)
    (hp : (p : ℝ) = 1 / 2) (u : ℝ) (hu : 0 ≤ u) (b : ℕ → ℕ)
    (hb : Tendsto (fun n => (b n : ℝ) / √(n : ℝ)) atTop (𝓝 u)) :
    Tendsto (fun n => flaggedError n (p : ℝ) (b n)) atTop
      (𝓝 (2 * (1 - standardNormalCDF (√2 * u)))) := by
  have hp0 : 0 < (p : ℝ) := by rw [hp]; norm_num
  have hp1 : (p : ℝ) < 1 := by rw [hp]; norm_num
  have h := tendsto_flaggedError_clt_cdf p hp0 hp1 u hu b hb
  have hvar : 2 * (p : ℝ) * (1 - p) = 1 / 2 := by rw [hp]; norm_num
  have harg : u / √(1 / 2 : ℝ) = √2 * u := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.sqrt_inv]
    simp [div_eq_mul_inv, mul_comm]
  rw [hvar, harg] at h
  exact h

end

end Decoupling.Flagged
