import Decoupling.LOCC.FlagAchievability
import Decoupling.Flagged.GaussianAsymptotics
import Decoupling.Probability.Concentration

/-!
# Operational consequences for the flagged state

The operational error of the flagged state equals the variational expression
(`FlagAchievability`). Every asymptotic statement proved for the variational
expression is therefore a statement about the operational error of the
adaptive multi-round LOCC protocols with a deterministic Bell-pair cap:
the exact zero-error criterion, the Gaussian limit at the square-root scale
(in both normalizations), and the square-root threshold.
-/

open scoped BigOperators NNReal ProbabilityTheory unitInterval Topology ComplexOrder MatrixOrder

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.LOCC

open Decoupling.Probability

noncomputable section

/-- For `0 < p < 1`, exact decoupling of `n` flagged pairs with a cap of `b`
Bell pairs is possible exactly when `b ≥ n`. -/
theorem iidOperationalError_flagged_eq_zero_iff (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (n b : ℕ) :
    iidOperationalError n b (flaggedQutritState p) = 0 ↔ n ≤ b := by
  rw [iidOperationalError_eq_flaggedError]
  exact Decoupling.Flagged.flaggedError_eq_zero_iff hp0 hp1

/-- Gaussian limit of the operational error at the square-root scale. -/
theorem tendsto_iidOperationalError_flagged_clt (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (u : ℝ) (hu : 0 ≤ u) (b : ℕ → ℕ)
    (hb : Tendsto (fun n => (b n : ℝ) / √(n : ℝ)) atTop (𝓝 u)) :
    Tendsto (fun n => iidOperationalError n (b n) (flaggedQutritState p)) atTop
      (𝓝 (2 * (gaussianReal 0 (signedVariance p)).real (Ioi u))) := by
  simpa only [iidOperationalError_eq_flaggedError] using
    Decoupling.Flagged.tendsto_flaggedError_clt p hp0 hp1 u hu b hb

/-- The same limit in the standard-normal-CDF normalization of the paper. -/
theorem tendsto_iidOperationalError_flagged_clt_cdf (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (u : ℝ) (hu : 0 ≤ u) (b : ℕ → ℕ)
    (hb : Tendsto (fun n => (b n : ℝ) / √(n : ℝ)) atTop (𝓝 u)) :
    Tendsto (fun n => iidOperationalError n (b n) (flaggedQutritState p)) atTop
      (𝓝 (2 * (1 - standardNormalCDF (u / √(2 * (p : ℝ) * (1 - p)))))) := by
  simpa only [iidOperationalError_eq_flaggedError] using
    Decoupling.Flagged.tendsto_flaggedError_clt_cdf p hp0 hp1 u hu b hb

/-- At the balanced parameter `p = 1/2`, the limit is `2 (1 - Φ(√2 u))`. -/
theorem tendsto_iidOperationalError_flagged_clt_cdf_of_eq_half (p : unitInterval)
    (hp : (p : ℝ) = 1 / 2) (u : ℝ) (hu : 0 ≤ u) (b : ℕ → ℕ)
    (hb : Tendsto (fun n => (b n : ℝ) / √(n : ℝ)) atTop (𝓝 u)) :
    Tendsto (fun n => iidOperationalError n (b n) (flaggedQutritState p)) atTop
      (𝓝 (2 * (1 - standardNormalCDF (√2 * u)))) := by
  simpa only [iidOperationalError_eq_flaggedError] using
    Decoupling.Flagged.tendsto_flaggedError_clt_cdf_of_eq_half p hp u hu b hb

/-- The upper tail bound of Lemma `sm:lem:tails`, for the operational error. -/
theorem iidOperationalError_flagged_le_two_independentTail (p : unitInterval) (n b : ℕ) :
    iidOperationalError n b (flaggedQutritState p) ≤
      2 * Decoupling.Flagged.independentTailGE n (p : ℝ) (b + 1) := by
  rw [iidOperationalError_eq_flaggedError]
  exact Decoupling.Flagged.flaggedError_le_two_independentTail (unitInterval.nonneg p)
    (unitInterval.le_one p)

/-- The lower tail bound of Lemma `sm:lem:tails`, for the operational error. -/
theorem two_mul_one_sub_zpow_mul_independentTail_le_iidOperationalError
    (p : unitInterval) (n b s : ℕ) (hs : 1 ≤ s) :
    2 * (1 - (2 : ℝ) ^ (-(s : ℤ))) * Decoupling.Flagged.independentTailGE n (p : ℝ) (b + s) ≤
      iidOperationalError n b (flaggedQutritState p) := by
  rw [iidOperationalError_eq_flaggedError]
  exact Decoupling.Flagged.two_mul_one_sub_zpow_mul_independentTail_le_flaggedError
    (unitInterval.nonneg p) (unitInterval.le_one p) hs

/-- The square-root threshold for the flagged state: for `0 < p < 1`, the
operational error with budgets `b n` tends to zero if and only if
`b n / √n → ∞`. -/
theorem tendsto_iidOperationalError_flagged_zero_iff (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (b : ℕ → ℕ) :
    Tendsto (fun n => iidOperationalError n (b n) (flaggedQutritState p)) atTop (𝓝 0) ↔
      Tendsto (fun n => (b n : ℝ) / √(n : ℝ)) atTop atTop := by
  simpa only [iidOperationalError_eq_flaggedError] using
    Decoupling.Probability.tendsto_flaggedError_zero_iff p hp0 hp1 b

end

end Decoupling.LOCC
