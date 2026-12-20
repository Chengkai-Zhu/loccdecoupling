import Decoupling.LOCC.FlaggedErrorExponent
import Decoupling.Probability.ConcreteDeviationPrinciples
import Decoupling.Probability.ShiftedBudgets
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Operational moderate and large deviations for the flagged state

These theorems combine three already-proved ingredients:

* the unshifted tail limits of `ConcreteDeviationPrinciples`;
* the shifted-budget asymptotics of `ShiftedBudgets` (issue #1);
* the operational sandwich transfer of `FlaggedErrorExponent`.

They give the paper's `sm:eq:ld` and `sm:eq:md` for the exact adaptive
multi-round LOCC error `iidOperationalError`, under the paper's original budget
hypotheses on `b n`, in natural-log and base-two normalizations.
-/

open scoped BigOperators NNReal ProbabilityTheory unitInterval Topology ComplexOrder MatrixOrder

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.LOCC

open Decoupling.Probability

noncomputable section

/-- A shifted density converging to a limit below one is eventually at most one,
so the shifted integer threshold stays within the support. -/
private lemma eventually_succ_le_of_tendsto_div_lt_one {b : ℕ → ℕ} {β : ℝ}
    (hb : Tendsto (fun n : ℕ => ((b n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 β))
    (hβ1 : β < 1) : ∀ᶠ n in atTop, b n + 1 ≤ n := by
  have hlt : ∀ᶠ n in atTop, ((b n + 1 : ℕ) : ℝ) / (n : ℝ) < 1 :=
    (tendsto_order.1 hb).2 1 hβ1
  filter_upwards [hlt, eventually_gt_atTop 0] with n hn hnpos
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hlt' : ((b n + 1 : ℕ) : ℝ) < (n : ℝ) := (div_lt_one hnreal).mp hn
  exact_mod_cast hlt'.le

/-- The shifted tail is eventually positive. -/
private lemma eventually_independentTail_succ_pos (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {b : ℕ → ℕ} {β : ℝ}
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) / (n : ℝ)) atTop (𝓝 β)) (hβ1 : β < 1) :
    ∀ᶠ n in atTop,
      0 < Decoupling.Flagged.independentTailGE n (p : ℝ) (b n + 1) := by
  filter_upwards [eventually_succ_le_of_tendsto_div_lt_one (tendsto_succ_div_nat hb) hβ1]
    with n hn
  rw [← flagProb_tail_eq_independentTailGE]
  exact flagProb_tail_pos p hp0 hp1 hn

/-- Large deviations for the exact operational error of the flagged state, in
natural logarithms: for `b n / n → β < 1`,
`-log e_n(b n) / n → rateFunction (p(1-p)) β`. -/
theorem tendsto_iidOperationalError_flagged_neg_log_div_rate
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (b : ℕ → ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) / (n : ℝ)) atTop (𝓝 β)) :
    Tendsto (fun n =>
      -Real.log (iidOperationalError n (b n) (flaggedQutritState p)) / (n : ℝ))
      atTop (𝓝 (rateFunction ((p : ℝ) * (1 - p)) β)) := by
  exact tendsto_iidOperationalError_flagged_neg_log_div_of_independentTail p b
    (fun n : ℕ => (n : ℝ)) tendsto_natCast_atTop_atTop
    (eventually_independentTail_succ_pos p hp0 hp1 hb hβ1)
    (tendsto_independentTail_neg_log_div_rate p hp0 hp1 (fun n => b n + 1)
      hβ0 hβ1 (tendsto_succ_div_nat hb))

/-- Moderate deviations for the exact operational error of the flagged state, in
natural logarithms: for `b n / n → 0` and `(b n)² / n → ∞`,
`-log e_n(b n) / ((b n)² / (4 p(1-p) n)) → 1`. -/
theorem tendsto_iidOperationalError_flagged_neg_log_div_md
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (b : ℕ → ℕ) (hb0 : Tendsto (fun n : ℕ => (b n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hb2 : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop) :
    Tendsto (fun n =>
      -Real.log (iidOperationalError n (b n) (flaggedQutritState p)) /
        ((b n : ℝ) ^ 2 / (4 * (p : ℝ) * (1 - p) * (n : ℝ)))) atTop (𝓝 1) := by
  let v : ℝ := (p : ℝ) * (1 - p)
  have hv : 0 < v := mul_pos hp0 (sub_pos.mpr hp1)
  have hd : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (4 * (p : ℝ) * (1 - p) * (n : ℝ)))
      atTop atTop := by
    have h := tendsto_sq_div_mul_n_atTop (b := b) (c := 4 * v)
      (mul_pos (by norm_num : (0 : ℝ) < 4) hv) hb2
    refine h.congr fun n => ?_
    dsimp [v]
    ring_nf
  have hshift : Tendsto (fun n : ℕ =>
      -Real.log (Decoupling.Flagged.independentTailGE n (p : ℝ) (b n + 1)) /
        (((b n + 1 : ℕ) : ℝ) ^ 2 / (4 * (p : ℝ) * (1 - p) * (n : ℝ)))) atTop (𝓝 1) :=
    tendsto_independentTail_neg_log_div_md p hp0 hp1 (fun n => b n + 1)
      (tendsto_succ_div_nat hb0) (tendsto_succ_sq_div_nat_atTop hb2)
  have hratio : Tendsto (fun n : ℕ =>
      (((b n + 1 : ℕ) : ℝ) ^ 2 / (4 * v * (n : ℝ))) /
        ((b n : ℝ) ^ 2 / (4 * v * (n : ℝ)))) atTop (𝓝 1) :=
    tendsto_succ_sq_div_four_mul_n_div_sq_div_four_mul_n v hv hb2
  have htail : Tendsto (fun n : ℕ =>
      -Real.log (Decoupling.Flagged.independentTailGE n (p : ℝ) (b n + 1)) /
        ((b n : ℝ) ^ 2 / (4 * (p : ℝ) * (1 - p) * (n : ℝ)))) atTop (𝓝 1) := by
    have hmul : Tendsto (fun n : ℕ =>
        (-Real.log (Decoupling.Flagged.independentTailGE n (p : ℝ) (b n + 1)) /
          (((b n + 1 : ℕ) : ℝ) ^ 2 / (4 * (p : ℝ) * (1 - p) * (n : ℝ)))) *
        ((((b n + 1 : ℕ) : ℝ) ^ 2 / (4 * v * (n : ℝ))) /
          ((b n : ℝ) ^ 2 / (4 * v * (n : ℝ))))) atTop (𝓝 1) := by
      simpa only [mul_one] using hshift.mul hratio
    refine hmul.congr' ?_
    have hbpos : ∀ᶠ n : ℕ in atTop, 0 < (b n : ℝ) :=
      (tendsto_atTop_of_sq_div_nat_atTop hb2).eventually_gt_atTop 0
    filter_upwards [eventually_gt_atTop 0, hbpos] with n hn hbn
    have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h4v : (0 : ℝ) < 4 * v := mul_pos (by norm_num) hv
    have hsucc : (0 : ℝ) < ((b n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos (b n)
    have hD1 : (0 : ℝ) < ((b n + 1 : ℕ) : ℝ) ^ 2 / (4 * v * (n : ℝ)) :=
      div_pos (pow_pos hsucc 2) (mul_pos h4v hnreal)
    have hd' : (0 : ℝ) < (b n : ℝ) ^ 2 / (4 * v * (n : ℝ)) :=
      div_pos (pow_pos hbn 2) (mul_pos h4v hnreal)
    have hEq : 4 * (p : ℝ) * (1 - p) * (n : ℝ) = 4 * v * (n : ℝ) := by
      dsimp [v]
      ring
    simp only [hEq]
    field_simp [hD1.ne', hd'.ne']
  exact tendsto_iidOperationalError_flagged_neg_log_div_of_independentTail p b
    (fun n : ℕ => (b n : ℝ) ^ 2 / (4 * (p : ℝ) * (1 - p) * (n : ℝ))) hd
    (eventually_independentTail_succ_pos p hp0 hp1 hb0 (by norm_num)) htail

/-- The paper's `sm:eq:ld` for the operational error, in base two:
`-logb 2 e_n(b n) / n → I_p(β)`, where `rateFunction2 (p(1-p)) β` is the
paper's `I_p(β)` by `rateFunction2_eq_sSup`. -/
theorem tendsto_iidOperationalError_flagged_neg_logb_div_rate
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (b : ℕ → ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) / (n : ℝ)) atTop (𝓝 β)) :
    Tendsto (fun n =>
      -Real.logb 2 (iidOperationalError n (b n) (flaggedQutritState p)) / (n : ℝ))
      atTop (𝓝 (rateFunction2 ((p : ℝ) * (1 - p)) β)) := by
  have h := (tendsto_iidOperationalError_flagged_neg_log_div_rate p hp0 hp1 b
    hβ0 hβ1 hb).div_const (Real.log 2)
  refine h.congr fun n => ?_
  simp only [Real.logb, neg_div]
  ring

/-- The paper's `sm:eq:md` for the operational error, in base two:
`-logb 2 e_n(b n) = ((b n)² / (4 p(1-p) n log 2)) (1 + o(1))`. -/
theorem tendsto_iidOperationalError_flagged_neg_logb_div_md
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (b : ℕ → ℕ) (hb0 : Tendsto (fun n : ℕ => (b n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hb2 : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop) :
    Tendsto (fun n =>
      -Real.logb 2 (iidOperationalError n (b n) (flaggedQutritState p)) /
        ((b n : ℝ) ^ 2 / (4 * (p : ℝ) * (1 - p) * (n : ℝ) * Real.log 2)))
      atTop (𝓝 1) := by
  refine (tendsto_iidOperationalError_flagged_neg_log_div_md p hp0 hp1 b hb0 hb2).congr
    fun n => ?_
  simp only [Real.logb]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hlog]

/-- The balanced form of the paper's `sm:eq:ld` for the operational error. -/
theorem tendsto_iidOperationalError_flagged_neg_logb_div_quarter
    (p : unitInterval) (hp : (p : ℝ) = 1 / 2)
    (b : ℕ → ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) / (n : ℝ)) atTop (𝓝 β)) :
    Tendsto (fun n =>
      -Real.logb 2 (iidOperationalError n (b n) (flaggedQutritState p)) / (n : ℝ))
      atTop (𝓝 (2 * (1 - binaryEntropy ((1 + β) / 2) / Real.log 2))) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hp1 : (p : ℝ) < 1 := by linarith
  have h := tendsto_iidOperationalError_flagged_neg_logb_div_rate p hp0 hp1 b hβ0 hβ1 hb
  have hv : (p : ℝ) * (1 - p) = 1 / 4 := by
    rw [hp]
    norm_num
  rw [hv, rateFunction2_quarter hβ0 hβ1] at h
  exact h

end

end Decoupling.LOCC
