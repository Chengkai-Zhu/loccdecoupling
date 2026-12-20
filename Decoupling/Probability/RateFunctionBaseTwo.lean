import Decoupling.Probability.RateFunction
import Mathlib.Analysis.SpecialFunctions.Log.Base

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

noncomputable section

/-!
# The base-two Legendre rate (collaboration issue #5)

`rateFunction2 v β` is the natural-log rate function of `RateFunction.lean`
divided by `Real.log 2`, i.e. the Legendre transform of the base-two cumulant
generating function. The main result is the base-two variational formula
`rateFunction2_eq_sSup`, obtained from the natural-log supremum by the
rescaling `s = t * Real.log 2`.

`binaryEntropy2` is defined in `Decoupling.Probability.BinaryEntropyInverse`
(collaboration issue #4) as `binaryEntropy q / Real.log 2`, which is exactly
the expression used by the balanced formula below.
-/

/-- The paper's base-two rate. -/
def rateFunction2 (v β : ℝ) : ℝ := rateFunction v β / Real.log 2

/-! ### Private helpers -/

/-- Positivity of the base-two logarithm. -/
private lemma log_two_pos_aux : 0 < Real.log 2 := Real.log_pos one_lt_two

/-- `(2 : ℝ) ^ t` as an exponential. -/
private lemma two_rpow_eq_exp_aux (t : ℝ) :
    (2 : ℝ) ^ t = Real.exp (t * Real.log 2) := by
  rw [Real.rpow_def_of_pos (by norm_num), mul_comm]

/-- `(2 : ℝ) ^ (-t)` as an exponential. -/
private lemma two_rpow_neg_eq_exp_aux (t : ℝ) :
    (2 : ℝ) ^ (-t) = Real.exp (-(t * Real.log 2)) := by
  rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  congr 1
  ring

/-- The base-two MGF argument is the natural-log MGF at the rescaled tilt. -/
private lemma rateMGF_tilt_aux (v t : ℝ) :
    1 + v * ((2 : ℝ) ^ t + (2 : ℝ) ^ (-t) - 2) = rateMGF v (t * Real.log 2) := by
  rw [two_rpow_eq_exp_aux, two_rpow_neg_eq_exp_aux]
  rfl

/-- The base-two cumulant generating function at a tilt. -/
private lemma ratePsi_div_log_aux (v s : ℝ) :
    ratePsi v s / Real.log 2 = Real.logb 2 (rateMGF v s) := by
  rw [ratePsi, Real.log_div_log]

/-- Scaling a nonempty bounded real set scales its supremum. -/
private lemma sSup_image_mul_aux {S : Set ℝ} {c : ℝ} (hc : 0 < c) (hS : S.Nonempty)
    (hB : BddAbove S) : sSup ((fun x => c * x) '' S) = c * sSup S := by
  have hB' : BddAbove ((fun x => c * x) '' S) := by
    refine ⟨c * sSup S, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup hB hx) hc.le
  apply le_antisymm
  · apply csSup_le (hS.image _)
    rintro y ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup hB hx) hc.le
  · have hle : sSup S ≤ sSup ((fun x => c * x) '' S) / c := by
      apply csSup_le hS
      intro x hx
      rw [le_div_iff₀ hc]
      exact le_csSup hB' ⟨x, hx, by ring⟩
    calc
      c * sSup S ≤ c * (sSup ((fun x => c * x) '' S) / c) :=
        mul_le_mul_of_nonneg_left hle hc.le
      _ = sSup ((fun x => c * x) '' S) := mul_div_cancel₀ _ hc.ne'

/-- The linear lower bound on the moment generating function. -/
private lemma rateMGF_ge_exp_aux {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2) (s : ℝ) :
    v * Real.exp s ≤ rateMGF v s := by
  have h := mul_nonneg hv0.le (Real.exp_nonneg (-s))
  unfold rateMGF
  nlinarith

/-- The logarithmic form of the linear lower bound. -/
private lemma log_v_add_le_ratePsi_aux {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2) (s : ℝ) :
    Real.log v + s ≤ ratePsi v s := by
  have h := Real.log_le_log (mul_pos hv0 (Real.exp_pos s)) (rateMGF_ge_exp_aux hv0 hv2 s)
  rw [Real.log_mul hv0.ne' (Real.exp_ne_zero s), Real.log_exp] at h
  exact h

/-- The natural-log objective is bounded above for `β ≤ 1`. -/
private lemma bddAbove_rateObjective2_aux {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2)
    {β : ℝ} (hβ1 : β ≤ 1) :
    BddAbove ((Set.Ici (0 : ℝ)).image (fun s => s * β - ratePsi v s)) := by
  refine ⟨-Real.log v, ?_⟩
  rintro y ⟨s, hs, rfl⟩
  have hlog := log_v_add_le_ratePsi_aux hv0 hv2 s
  have hmul : s * β ≤ s := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hβ1 hs
  linarith

/-- Dividing the natural-log objective by `Real.log 2` gives exactly the
base-two objective, after the change of variable `s = t * Real.log 2`. -/
private lemma image_tilt_eq_aux {v β : ℝ} :
    (fun x => (Real.log 2)⁻¹ * x) ''
        ((Set.Ici (0 : ℝ)).image (fun s => s * β - ratePsi v s)) =
      (Set.Ici (0 : ℝ)).image (fun t =>
        t * β - Real.logb 2 (1 + v * ((2 : ℝ) ^ t + (2 : ℝ) ^ (-t) - 2))) := by
  have hlog2 : 0 < Real.log 2 := log_two_pos_aux
  have hlog2ne : Real.log 2 ≠ 0 := hlog2.ne'
  ext y
  constructor
  · rintro ⟨x, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨s / Real.log 2, div_nonneg hs hlog2.le, ?_⟩
    dsimp only
    rw [rateMGF_tilt_aux, div_mul_cancel₀ s hlog2ne, ← ratePsi_div_log_aux, inv_mul_eq_div]
    ring
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t * Real.log 2 * β - ratePsi v (t * Real.log 2),
      ⟨t * Real.log 2, mul_nonneg ht hlog2.le, rfl⟩, ?_⟩
    dsimp only
    rw [rateMGF_tilt_aux, ← ratePsi_div_log_aux, inv_mul_eq_div]
    field_simp [hlog2ne]

/-! ### The base-two rate -/

/-- A1: the base-two variational expression, with the tilt rescaling
`t ↦ t * Real.log 2` made explicit. -/
theorem rateFunction2_eq_sSup {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    rateFunction2 v β =
      sSup ((Set.Ici (0 : ℝ)).image (fun t =>
        t * β - Real.logb 2 (1 + v * ((2 : ℝ) ^ t + (2 : ℝ) ^ (-t) - 2)))) := by
  have _ := hβ0
  have hlog2 : 0 < Real.log 2 := log_two_pos_aux
  have hne : ((Set.Ici (0 : ℝ)).image (fun s => s * β - ratePsi v s)).Nonempty :=
    (Set.nonempty_Ici).image _
  have hB : BddAbove ((Set.Ici (0 : ℝ)).image (fun s => s * β - ratePsi v s)) :=
    bddAbove_rateObjective2_aux hv0 hv2 hβ1
  unfold rateFunction2 rateFunction
  rw [← inv_mul_eq_div, ← sSup_image_mul_aux (inv_pos.mpr hlog2) hne hB, image_tilt_eq_aux]

/-- A2 -/
theorem rateFunction2_zero {v : ℝ} (hv : 0 ≤ v) : rateFunction2 v 0 = 0 := by
  unfold rateFunction2
  rw [rateFunction_zero hv, zero_div]

/-- A3 -/
theorem rateFunction2_pos {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) : 0 < rateFunction2 v β := by
  unfold rateFunction2
  exact div_pos (rateFunction_pos hv0 hv2 hβ0 hβ1 (rateMGF_pos hv0) (hasDerivAt_ratePsi hv0)
    (strictMono_ratePsiDeriv hv0 hv2) (fun hy0 hy1 => exists_ratePsiDeriv_eq hv0 hv2 hy0 hy1))
    log_two_pos_aux

/-- A4 -/
theorem rateFunction2_one {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2) :
    rateFunction2 v 1 = -Real.log v / Real.log 2 := by
  unfold rateFunction2
  rw [rateFunction_one hv0 hv2 (tendsto_ratePsi_sub hv0)]

/-- A5 -/
theorem rateFunction2_mono {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2)
    {β γ : ℝ} (hβ0 : 0 ≤ β) (h : β ≤ γ) (hγ : γ ≤ 1) :
    rateFunction2 v β ≤ rateFunction2 v γ := by
  unfold rateFunction2
  exact div_le_div_of_nonneg_right (rateFunction_antitone hv0 hv2 hβ0 h hγ) log_two_pos_aux.le

/-- A6 -/
theorem rateFunction2_strictMono {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2)
    {β γ : ℝ} (hβ0 : 0 ≤ β) (h : β < γ) (hγ : γ ≤ 1) :
    rateFunction2 v β < rateFunction2 v γ := by
  unfold rateFunction2
  exact div_lt_div_of_pos_right
    (rateFunction_lt hv0 hv2 hβ0 h hγ (rateMGF_pos hv0) (hasDerivAt_ratePsi hv0)
      (strictMono_ratePsiDeriv hv0 hv2) (tendsto_ratePsi_sub hv0))
    log_two_pos_aux

/-- A7 -/
theorem continuousOn_rateFunction2 {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2) :
    ContinuousOn (rateFunction2 v) (Set.Icc 0 1) := by
  unfold rateFunction2
  exact (continuous_rateFunction hv0 hv2 (rateMGF_pos hv0) (ratePsi_nonneg hv0)
    (hasDerivAt_ratePsi hv0) (strictMono_ratePsiDeriv hv0 hv2) (tendsto_ratePsiDeriv hv0)
    (tendsto_ratePsi_sub hv0)).div_const (Real.log 2)

/-- A8: general attainment of the base-two supremum at a matching tilt. -/
theorem rateFunction2_attained {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2)
    {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t)
    (h : ratePsiDeriv v (t * Real.log 2) = β) :
    rateFunction2 v β =
      t * β - Real.logb 2 (1 + v * ((2 : ℝ) ^ t + (2 : ℝ) ^ (-t) - 2)) := by
  have hlog2 : 0 < Real.log 2 := log_two_pos_aux
  have hrf := rateFunction_eq_of_ratePsiDeriv_eq hv0 hv2 hβ0 hβ1 (mul_pos ht hlog2) h
    (rateMGF_pos hv0) (hasDerivAt_ratePsi hv0) (strictMono_ratePsiDeriv hv0 hv2)
  unfold rateFunction2
  rw [hrf, rateMGF_tilt_aux, ← ratePsi_div_log_aux]
  field_simp [hlog2.ne']

/-- A9: the balanced base-two closed form. -/
theorem rateFunction2_quarter {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    rateFunction2 (1 / 4) β =
      2 * (1 - binaryEntropy ((1 + β) / 2) / Real.log 2) := by
  unfold rateFunction2
  rw [rateFunction_quarter hβ0 hβ1]
  field_simp [log_two_pos_aux.ne']

/-- A10: the balanced maximizing base-two tilt. -/
theorem rateFunction2_quarter_attained {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    rateFunction2 (1 / 4) β =
      Real.logb 2 ((1 + β) / (1 - β)) * β -
        Real.logb 2 (1 + (1 / 4 : ℝ) *
          ((2 : ℝ) ^ Real.logb 2 ((1 + β) / (1 - β)) +
            (2 : ℝ) ^ (-Real.logb 2 ((1 + β) / (1 - β))) - 2)) := by
  have hlog2 : 0 < Real.log 2 := log_two_pos_aux
  have hr : 1 < (1 + β) / (1 - β) := by
    rw [one_lt_div (sub_pos.mpr hβ1)]
    linarith
  have ht : 0 < Real.logb 2 ((1 + β) / (1 - β)) := Real.logb_pos one_lt_two hr
  have htilt : ratePsiDeriv (1 / 4) (Real.logb 2 ((1 + β) / (1 - β)) * Real.log 2) = β := by
    have hmul : Real.logb 2 ((1 + β) / (1 - β)) * Real.log 2 = Real.log ((1 + β) / (1 - β)) := by
      rw [Real.logb, div_mul_cancel₀ _ hlog2.ne']
    rw [hmul]
    exact rateFunction_quarter_tilt hβ0 hβ1
  exact rateFunction2_attained (by norm_num) (by norm_num) hβ0 hβ1 ht htilt

/-- A11: the balanced matching tilt in natural-log coordinates. -/
theorem ratePsiDeriv_quarter_logb {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ratePsiDeriv (1 / 4) (Real.log 2 * Real.logb 2 ((1 + β) / (1 - β))) = β := by
  have hmul : Real.log 2 * Real.logb 2 ((1 + β) / (1 - β)) = Real.log ((1 + β) / (1 - β)) := by
    rw [Real.logb, mul_div_cancel₀ _ log_two_pos_aux.ne']
  rw [hmul]
  exact rateFunction_quarter_tilt hβ0 hβ1

end

end Decoupling.Probability
