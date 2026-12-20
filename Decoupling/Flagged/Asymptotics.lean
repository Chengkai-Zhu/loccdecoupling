import Decoupling.Flagged.Tails
import Decoupling.Probability.SignedCLT

open scoped BigOperators ENNReal NNReal ProbabilityTheory unitInterval Topology

open Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Flagged

open Decoupling.Probability

noncomputable section

private lemma tendsto_nat_sqrt_sqrt_atTop :
    Tendsto (fun n => Nat.sqrt (Nat.sqrt n)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro m
  apply eventually_atTop.mpr
  refine ⟨(m * m) * (m * m), fun n hn => ?_⟩
  exact Nat.le_sqrt.mpr (Nat.le_sqrt.mpr hn)

private lemma tendsto_two_mul_one_sub_zpow_nat_sqrt_sqrt :
    Tendsto
      (fun n => 2 * (1 - (2 : ℝ) ^ (-(Nat.sqrt (Nat.sqrt n) : ℤ))))
      atTop (𝓝 2) := by
  have hpow : Tendsto (fun n => (2 : ℝ) ^ Nat.sqrt (Nat.sqrt n)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) (by norm_num)).comp
      tendsto_nat_sqrt_sqrt_atTop
  have hinv : Tendsto (fun n => ((2 : ℝ) ^ Nat.sqrt (Nat.sqrt n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpow
  have hz : Tendsto (fun n => (2 : ℝ) ^ (-(Nat.sqrt (Nat.sqrt n) : ℤ))) atTop (𝓝 0) := by
    simpa [zpow_neg, zpow_natCast] using hinv
  have hsub : Tendsto (fun n => (1 : ℝ) - (2 : ℝ) ^ (-(Nat.sqrt (Nat.sqrt n) : ℤ)))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hz
  simpa using hsub.const_mul (2 : ℝ)

/-- The exact finite flagged error has the Gaussian upper-tail limit at the square-root scale. -/
theorem tendsto_flaggedError_clt (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (u : ℝ) (_hu : 0 ≤ u) (b : ℕ → ℕ)
    (hb : Tendsto (fun n => (b n : ℝ) / √(n : ℝ)) atTop (𝓝 u)) :
    Tendsto (fun n => flaggedError n (p : ℝ) (b n)) atTop
      (𝓝 (2 * (gaussianReal 0 (signedVariance p)).real (Ioi u))) := by
  have hroot : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hone : Tendsto (fun n : ℕ => (1 : ℝ) / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hroot
  have htailUpper := tendsto_independentTailGE_of_tendsto_budget
    p hp0 hp1 b (fun _ => 1) u hb (by simpa using hone)
  have htailLower := tendsto_independentTailGE_of_tendsto_budget
    p hp0 hp1 b (fun n => Nat.sqrt (Nat.sqrt n)) u hb
      tendsto_nat_sqrt_sqrt_div_sqrt
  have hupper : Tendsto
      (fun n => 2 * independentTailGE n (p : ℝ) (b n + 1)) atTop
      (𝓝 (2 * (gaussianReal 0 (signedVariance p)).real (Ioi u))) :=
    htailUpper.const_mul (2 : ℝ)
  have hlower : Tendsto
      (fun n => 2 * (1 - (2 : ℝ) ^ (-(Nat.sqrt (Nat.sqrt n) : ℤ))) *
        independentTailGE n (p : ℝ) (b n + Nat.sqrt (Nat.sqrt n))) atTop
      (𝓝 (2 * (gaussianReal 0 (signedVariance p)).real (Ioi u))) := by
    simpa using tendsto_two_mul_one_sub_zpow_nat_sqrt_sqrt.mul htailLower
  apply hlower.squeeze' hupper
  · filter_upwards [tendsto_nat_sqrt_sqrt_atTop.eventually_ge_atTop 1] with n hn
    exact two_mul_one_sub_zpow_mul_independentTail_le_flaggedError hp0.le hp1.le hn
  · filter_upwards with n
    exact flaggedError_le_two_independentTail hp0.le hp1.le

end

end Decoupling.Flagged
