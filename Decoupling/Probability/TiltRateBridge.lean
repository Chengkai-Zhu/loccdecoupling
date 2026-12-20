import Decoupling.Probability.ExponentialTilt
import Decoupling.Probability.CumulantGeneratingFunction

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

noncomputable section

/-- The finite-model MGF is the rate-function MGF with `v = p(1-p)`. -/
theorem flagSampleMGF_eq_rateMGF (p t : ℝ) :
    flagSampleMGF p t = rateMGF (p * (1 - p)) t := by
  rw [flagSampleMGF_eq]
  rfl

/-- The tilted mean is the derivative of the cumulant generating function. -/
theorem flagTiltMean_eq_ratePsiDeriv (p t : ℝ) :
    flagTiltMean p t = ratePsiDeriv (p * (1 - p)) t := by
  rw [flagTiltMean_eq]
  rfl

/-- The tilted variance is the second derivative of the cumulant generating
function. -/
theorem flagTiltVar_eq_ratePsiSecond (p t : ℝ) :
    flagTiltVar p t = ratePsiSecond (p * (1 - p)) t := by
  rw [flagTiltVar_eq]
  unfold ratePsiSecond rateMGF
  ring

/-- An event and its complement have total tilted probability one. -/
theorem flagTiltProb_add_compl {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (n : ℕ) (t : ℝ) (A : FlagBlock n → Prop) [DecidablePred A] :
    flagTiltProb p n t A + flagTiltProb p n t (fun ω => ¬A ω) = 1 := by
  classical
  unfold flagTiltProb
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ ω : FlagBlock n, flagTiltWeight p t ω := by
      apply Finset.sum_congr rfl
      intro ω _
      by_cases h : A ω <;> simp [h]
    _ = 1 := sum_flagTiltWeight hp0 hp1 n t

/-- Chebyshev's inequality gives a lower bound for the centered band. -/
theorem one_sub_mul_flagTiltVar_div_sq_le_flagTiltProb {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (t : ℝ) {a : ℝ} (ha : 0 < a) :
    1 - (n : ℝ) * flagTiltVar p t / a ^ 2 ≤
      flagTiltProb p n t
        (fun ω => |flagBlockSum ω - n * flagTiltMean p t| < a) := by
  classical
  have hcomp := flagTiltProb_add_compl hp0 hp1 n t
    (fun ω => |flagBlockSum ω - n * flagTiltMean p t| < a)
  have hcheb := flagTiltProb_le hp0 hp1 n t ha
  simp only [not_lt] at hcomp
  linarith

/-- The centered-band lower bound in the rate-function notation. -/
theorem one_sub_mul_ratePsiSecond_div_sq_le_flagTiltProb {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (t : ℝ) {a : ℝ} (ha : 0 < a) :
    1 - (n : ℝ) * ratePsiSecond (p * (1 - p)) t / a ^ 2 ≤
      flagTiltProb p n t (fun ω =>
        |flagBlockSum ω - n * ratePsiDeriv (p * (1 - p)) t| < a) := by
  simpa only [flagTiltMean_eq_ratePsiDeriv, flagTiltVar_eq_ratePsiSecond] using
    one_sub_mul_flagTiltVar_div_sq_le_flagTiltProb hp0 hp1 n t ha

end

end Decoupling.Probability
