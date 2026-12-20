import Decoupling.Probability.GaussianTail

open scoped NNReal ProbabilityTheory Topology

open Filter MeasureTheory ProbabilityTheory Set

open Decoupling.Probability

example (u : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    (gaussianReal 0 v).real (Set.Ioi u) =
      1 - standardNormalCDF (u / √(v : ℝ)) := by
  exact gaussianReal_real_Ioi_eq_one_sub_standardNormalCDF u v hv

example (u : ℝ) :
    (gaussianReal 0 1).real (Set.Ioi u) = 1 - standardNormalCDF u := by
  exact gaussianReal_one_real_Ioi u

example : standardNormalCDF 0 = 1 / 2 := by
  exact standardNormalCDF_zero

example (u : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    0 < (gaussianReal 0 v).real (Set.Ioi u) := by
  exact gaussianReal_real_Ioi_pos u v hv

example (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (u : ℝ) :
    (gaussianReal 0 (signedVariance p)).real (Set.Ioi u) =
      1 - standardNormalCDF (u / √(2 * (p : ℝ) * (1 - p))) := by
  exact signedGaussian_real_Ioi_eq_one_sub_standardNormalCDF p hp0 hp1 u
