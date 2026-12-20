import Decoupling.LOCC.FlaggedInverseBudget
import Decoupling.Probability.BinaryEntropyInverse

/-!
# Balanced rate curves for the flagged state

The first curve of Eq. `sm:eq:two-rates` in closed form: at `p = 1/2` the
operational inverse budget of the flagged state is

  β_{ω_{1/2}}(γ) = 1 - 2 h₂⁻¹(max{0, 1 - γ/2}),

where `h₂⁻¹` is the inverse of the base-two binary entropy on `[0,1/2]`. The
paper's `γ` is a base-two exponent, so it enters `reliabilityRate` as
`γ * Real.log 2`. For the second curve, this module proves the exact
entropy-constrained minimization and its closed form; the identification with
the operational `L_{ω_{1/2}}` still requires the flagged dephasing and
entanglement-cost interfaces.
-/

open scoped BigOperators NNReal ENNReal ProbabilityTheory unitInterval Topology ComplexOrder MatrixOrder

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.LOCC

open Decoupling.Probability

noncomputable section

private lemma log_quarter : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
  rw [show (1 / 4 : ℝ) = (2 : ℝ)⁻¹ ^ 2 by norm_num, Real.log_pow, Real.log_inv]
  ring

/-- The balanced inverse rate in the paper's closed form. -/
theorem rateFunction2Inv_quarter {γ : ℝ} (hγ : 0 ≤ γ) :
    rateFunction2Inv (1 / 4) γ = 1 - 2 * binaryEntropy2Inv (max 0 (1 - γ / 2)) := by
  have hv0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hv2 : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  by_cases h2 : γ < 2
  · have hmax : max (0 : ℝ) (1 - γ / 2) = 1 - γ / 2 := max_eq_right (by linarith)
    rw [hmax]
    let x : ℝ := 1 - γ / 2
    have hx0 : 0 < x := by dsimp [x]; linarith
    have hx1 : x ≤ 1 := by dsimp [x]; linarith
    let y : ℝ := binaryEntropy2Inv x
    have hy : y ∈ Set.Icc (0 : ℝ) (1 / 2) :=
      binaryEntropyInv_mem (mul_nonneg hx0.le hlog2.le)
    have hypos : 0 < y := by
      have hlt := strictMonoOn_binaryEntropy2Inv
        (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1) ⟨hx0.le, hx1⟩ hx0
      rwa [binaryEntropy2Inv_zero] at hlt
    have hby : binaryEntropy2 y = x := binaryEntropy2_binaryEntropy2Inv hx0.le hx1
    have hby' : binaryEntropy y = x * Real.log 2 := by
      unfold binaryEntropy2 at hby
      exact (div_eq_iff (ne_of_gt hlog2)).mp hby
    have hβ0 : 0 ≤ 1 - 2 * y := by linarith [hy.2]
    have hβ1 : 1 - 2 * y < 1 := by linarith [hypos]
    have hrate : rateFunction (1 / 4) (1 - 2 * y) = γ * Real.log 2 := by
      rw [rateFunction_quarter hβ0 hβ1]
      have hq : (1 + (1 - 2 * y)) / 2 = 1 - y := by ring
      rw [hq, binaryEntropy_symm (by linarith [hy.1]) (by linarith [hy.2]), hby']
      dsimp [x]
      ring
    rw [rateFunction2Inv, ← hrate, rateFunctionInv_rateFunction hv0 hv2 hβ0 hβ1.le]
  · have hmax : max (0 : ℝ) (1 - γ / 2) = 0 := max_eq_left (by linarith)
    rw [hmax, binaryEntropy2Inv_zero]
    have hM : -Real.log (1 / 4 : ℝ) ≤ γ * Real.log 2 := by
      rw [log_quarter]
      nlinarith
    rw [rateFunction2Inv, rateFunctionInv_eq_one hv0 hv2 hM]
    norm_num

/-- The first balanced rate curve of Eq. `sm:eq:two-rates`, for the operational
reliability rate of the flagged state at `p = 1/2`. -/
theorem reliabilityRate_flaggedQutritState_half (p : unitInterval) (hp : (p : ℝ) = 1 / 2)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    reliabilityRate (flaggedQutritState p) (ENNReal.ofReal γ * ENNReal.ofReal (Real.log 2)) =
      ENNReal.ofReal (1 - 2 * binaryEntropy2Inv (max 0 (1 - γ / 2))) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hp1 : (p : ℝ) < 1 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [reliabilityRate_flaggedQutritState_baseTwo p hp0 hp1 (ENNReal.ofReal γ)]
  have htr : (ENNReal.ofReal γ).toReal = γ := ENNReal.toReal_ofReal hγ
  have hv : (p : ℝ) * (1 - p) = 1 / 4 := by
    rw [hp]
    norm_num
  rw [htr, hv]
  have hthresh : -Real.log (1 / 4 : ℝ) / Real.log 2 = 2 := by
    rw [log_quarter]
    field_simp [ne_of_gt hlog2]
  rw [hthresh]
  by_cases h2 : γ < 2
  · have hlt : ENNReal.ofReal γ < ENNReal.ofReal 2 :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr h2
    rw [ite_eq_left hlt, rateFunction2Inv_quarter hγ]
  · have hnot : ¬ ENNReal.ofReal γ < ENNReal.ofReal 2 := by
      intro hlt
      have h1 : γ < 2 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hlt
      linarith
    rw [ite_eq_right hnot]
    have hmax : max (0 : ℝ) (1 - γ / 2) = 0 := max_eq_left (by linarith)
    rw [hmax, binaryEntropy2Inv_zero]
    norm_num

/-- Real parameters `q ∈ [0,1]` satisfying `1 - h₂(q) ≤ γ`. -/
def balancedCostFeasible (γ : ℝ) : Set ℝ :=
  {q | q ∈ Set.Icc (0 : ℝ) 1 ∧ 1 - binaryEntropy2 q ≤ γ}

/-- The exact minimizer is attained, including both truncation regimes. -/
theorem isLeast_balancedCostFeasible {γ : ℝ} (hγ : 0 ≤ γ) :
    IsLeast (balancedCostFeasible γ)
      (binaryEntropy2Inv (max 0 (1 - γ))) := by
  let m : ℝ := max 0 (1 - γ)
  let q₀ : ℝ := binaryEntropy2Inv m
  have hm0 : 0 ≤ m := le_max_left _ _
  have hq₀half : q₀ ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    simpa [q₀, binaryEntropy2Inv] using
      (binaryEntropyInv_mem (mul_nonneg hm0 hlog2.le))
  have hq₀unit : q₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hq₀half.1, hq₀half.2.trans (by norm_num)⟩
  have hq₀feasible : 1 - binaryEntropy2 q₀ ≤ γ := by
    by_cases hγ1 : γ ≤ 1
    · have hm1 : m ≤ 1 := by
        dsimp [m]
        rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - γ)]
        linarith
      have hentropy := binaryEntropy2_binaryEntropy2Inv hm0 hm1
      change 1 - binaryEntropy2 (binaryEntropy2Inv m) ≤ γ
      rw [hentropy]
      dsimp [m]
      rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - γ)]
      linarith
    · have hm : m = 0 := by
        dsimp [m]
        exact max_eq_left (by linarith)
      have hq₀ : q₀ = 0 := by
        dsimp [q₀]
        rw [hm, binaryEntropy2Inv_zero]
      rw [hq₀, binaryEntropy2_zero]
      linarith
  refine ⟨⟨hq₀unit, hq₀feasible⟩, ?_⟩
  intro q hq
  rcases hq with ⟨hqunit, hqfeasible⟩
  change q₀ ≤ q
  by_cases hqhalf : q ≤ 1 / 2
  · have hqmem : q ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hqunit.1, hqhalf⟩
    have hentropy0 : 0 ≤ binaryEntropy2 q := by
      have h := strictMonoOn_binaryEntropy2.monotoneOn
        (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc 0 (1 / 2)) hqmem hqunit.1
      simpa only [binaryEntropy2_zero] using h
    have hentropy1 : binaryEntropy2 q ≤ 1 := by
      have h := strictMonoOn_binaryEntropy2.monotoneOn hqmem
        (⟨by norm_num, le_rfl⟩ : (1 / 2 : ℝ) ∈ Set.Icc 0 (1 / 2)) hqhalf
      simpa only [binaryEntropy2_half] using h
    have hm_le : m ≤ binaryEntropy2 q := by
      apply max_le hentropy0
      linarith
    have hm1 : m ≤ 1 := hm_le.trans hentropy1
    have hinv := strictMonoOn_binaryEntropy2Inv.monotoneOn
      (⟨hm0, hm1⟩ : m ∈ Set.Icc 0 1)
      (⟨hentropy0, hentropy1⟩ : binaryEntropy2 q ∈ Set.Icc 0 1) hm_le
    rw [binaryEntropy2Inv_binaryEntropy2 hqunit.1 hqhalf] at hinv
    exact hinv
  · have hqhalf' : 1 / 2 < q := lt_of_not_ge hqhalf
    linarith [hq₀half.2]

/-- The infimum form used by the real-valued reliability lower bound. -/
theorem sInf_balancedCostFeasible {γ : ℝ} (hγ : 0 ≤ γ) :
    sInf (balancedCostFeasible γ) = binaryEntropy2Inv (max 0 (1 - γ)) :=
  (isLeast_balancedCostFeasible hγ).csInf_eq

/-- The analytic balanced lower curve `1/2 - min q`, before the operational
entanglement-cost identification. -/
def balancedLowerCurve (γ : ℝ) : ℝ :=
  1 / 2 - sInf (balancedCostFeasible γ)

theorem balancedLowerCurve_eq {γ : ℝ} (hγ : 0 ≤ γ) :
    balancedLowerCurve γ = 1 / 2 - binaryEntropy2Inv (max 0 (1 - γ)) := by
  rw [balancedLowerCurve, sInf_balancedCostFeasible hγ]

@[simp] theorem balancedLowerCurve_zero : balancedLowerCurve 0 = 0 := by
  rw [balancedLowerCurve_eq le_rfl]
  norm_num [binaryEntropy2Inv_one]

theorem balancedLowerCurve_of_one_le {γ : ℝ} (hγ : 1 ≤ γ) :
    balancedLowerCurve γ = 1 / 2 := by
  rw [balancedLowerCurve_eq (by linarith : 0 ≤ γ)]
  have hmax : max (0 : ℝ) (1 - γ) = 0 := max_eq_left (by linarith)
  rw [hmax, binaryEntropy2Inv_zero]
  ring

end

end Decoupling.LOCC
