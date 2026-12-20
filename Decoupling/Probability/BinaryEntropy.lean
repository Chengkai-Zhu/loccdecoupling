import Decoupling.LOCC.FlaggedOperational

/-!
# Binary entropy

Natural-log binary entropy and the elementary properties needed by the
flagged-state deviation formulas. The base-two conversion is obtained by
dividing by `Real.log 2`.
-/

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

noncomputable section

/-- The binary entropy with natural logarithms. -/
def binaryEntropy (q : ℝ) : ℝ :=
  -(q * Real.log q + (1 - q) * Real.log (1 - q))

/-- Binary entropy vanishes at the deterministic value zero. -/
theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by
  norm_num [binaryEntropy]

/-- Binary entropy vanishes at the deterministic value one. -/
theorem binaryEntropy_one : binaryEntropy 1 = 0 := by
  norm_num [binaryEntropy]

/-- The balanced bit has natural-log entropy `log 2`. -/
theorem binaryEntropy_half : binaryEntropy (1 / 2) = Real.log 2 := by
  have h : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  norm_num [binaryEntropy, h]
  ring

/-- Binary entropy is continuous on the probability interval, including both
endpoints. -/
theorem continuous_binaryEntropy : ContinuousOn binaryEntropy (Set.Icc 0 1) := by
  unfold binaryEntropy
  exact (Real.continuous_mul_log.add
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).neg.continuousOn

/-- Binary entropy is invariant under exchanging the two outcomes. -/
theorem binaryEntropy_symm {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    binaryEntropy (1 - q) = binaryEntropy q := by
  have _hq : 0 ≤ q := hq
  have _hq1 : q ≤ 1 := hq1
  simp only [binaryEntropy, sub_sub_cancel]
  ring

/-- Binary entropy increases strictly on the lower half of the probability
interval. -/
theorem strictMonoOn_binaryEntropy : StrictMonoOn binaryEntropy (Set.Icc 0 (1 / 2)) := by
  have heq : binaryEntropy = Real.binEntropy := by
    funext q
    simp only [binaryEntropy, Real.binEntropy, Real.log_inv]
    ring
  rw [heq, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
  exact Real.binEntropy_strictMonoOn

end

end Decoupling.Probability
