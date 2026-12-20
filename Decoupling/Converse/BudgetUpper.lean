import Decoupling.Converse.ThresholdSmoothing

/-!
# From the fixed-state protocol to the budget upper bound

This is the rounding argument after Theorem `th:universal`. Enlarge its
coefficient to a positive integer that also covers the one-copy exact
preparation cost. A uniform exponential prefactor handles budgets below
this coefficient, including zero. No bound on eigenvalue multiplicities
or support is needed.
-/

open Filter QIT Decoupling.LOCC
open scoped Topology

namespace Decoupling.Converse
noncomputable section

private theorem rounding_exponent {n h B L : ℕ} (hn : 1 ≤ n) (hL : 0 < L)
    (hB : B < (h + 1) * L) {c : ℝ} (hc : 0 < c) :
    -c * (h : ℝ) ^ 2 / n ≤ c + Real.log 2 *
      (-(c / (2 * (L : ℝ) ^ 2 * Real.log 2) * (B : ℝ) ^ 2 / n)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB' : (B : ℝ) ≤ (h + (1 : ℝ)) * L := by exact_mod_cast hB.le
  have hs : (B : ℝ) ^ 2 ≤ 2 * ((h : ℝ) ^ 2 + n) * (L : ℝ) ^ 2 := by
    apply (pow_le_pow_left₀ (by positivity) hB' 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((h : ℝ) - 1)])
      (sq_nonneg _)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hs hc.le]

/-- Equation `eq:budget-upper` at every integer budget, assuming only the
protocol bound `eq:free`. Exact preparation above the linear threshold follows
from the Schmidt-number construction. -/
theorem budgetUpper_of_eqFree {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (a × b)) (hf : eqFree ρ) :
    BudgetUpperHypothesis ρ := by
  obtain ⟨K, C, c, hC, hc, hfree⟩ := hf
  obtain ⟨J, hzero⟩ := linearZeroErrorBudget ρ
  let L := K + J + 1
  have hL : 0 < L := by unfold L; omega
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max C 2 * Real.exp c, c / (2 * (L : ℝ) ^ 2 * Real.log 2),
    by positivity, by positivity, fun n B hn ↦ ?_⟩
  by_cases hbig : L * n ≤ B
  · have hj : J * n ≤ B := (Nat.mul_le_mul_right n (show J ≤ L by unfold L; omega)).trans hbig
    apply (iidOperationalError_antitone hj n ρ).trans
    rw [hzero n hn]
    positivity
  let h := B / L
  have hsmall : h < n := (Nat.div_lt_iff_lt_mul hL).mpr (by rw [Nat.mul_comm]; omega)
  have hB : B < (h + 1) * L := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self h)
  have herr : iidOperationalError n B ρ ≤ max C 2 * Real.exp (-c * (h : ℝ) ^ 2 / n) := by
    by_cases hh : h = 0
    · rw [hh]
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_div, Real.exp_zero, mul_one]
      exact (operationalError_le_two B (ρ.tensorPowerBipartite n)).trans (le_max_right _ _)
    obtain ⟨P, hp⟩ := hfree n h (Nat.one_le_iff_ne_zero.mpr hh) hsmall.le
    have hk : K * h ≤ B := by
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_left h (show K ≤ L by unfold L; omega)).trans (Nat.div_mul_le_self B L)
    exact (iidOperationalError_antitone hk n ρ).trans
      ((operationalError_le_protocolError _ P _).trans
        (hp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)))
  apply herr.trans
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc (max C 2), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (rounding_exponent hn hL hB hc))
    (by positivity)

/-- The square-root threshold follows from the smoothing and achievability
estimates, with no independent budget or minimax assumption. -/
theorem threshold_iff_of_gl_eqFree {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (a × b)) (he : ThresholdIsEntangled ρ)
    (hp : ThresholdSupportContainsProductVector ρ) (hGL : GLSmoothingEstimate (dimAB a b))
    (hf : eqFree ρ) (budget : ℕ → ℕ) :
    Tendsto (fun n ↦ iidOperationalError n (budget n) ρ) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ (budget n : ℝ) / Real.sqrt n) atTop atTop :=
  threshold_tendsto_error_zero_iff_of_gl ρ he hp hGL (budgetUpper_of_eqFree ρ hf) budget

end
end Decoupling.Converse
