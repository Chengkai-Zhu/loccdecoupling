import Decoupling.LOCC.ExactReplacement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Physical Bell budget of a phase query -/

open Filter
open scoped Topology
namespace Decoupling.LOCC
noncomputable section

/-- A round trip for the address and one for the address with Bob's register. -/
def repairOracleBudget (b : Type) [Fintype b] (n : ℕ) : ℕ :=
  2 * (ceilLog2 (n+1) + ceilLog2 ((n+1) * Fintype.card b))

theorem repairOracleBudget_le (b : Type) [Fintype b] (n : ℕ) :
    repairOracleBudget b n ≤ 4 * ceilLog2 (n+1) + 2 * ceilLog2 (Fintype.card b) := by
  have h : ceilLog2 ((n+1) * Fintype.card b) ≤
      ceilLog2 (n+1) + ceilLog2 (Fintype.card b) := by
    rw [ceilLog2_le_iff, pow_add]
    exact Nat.mul_le_mul (le_two_pow_ceilLog2 _) (le_two_pow_ceilLog2 _)
  unfold repairOracleBudget
  omega

/-- The address includes the idle value. For positive n the last power of two
strictly below n + 1 is at most n. -/
theorem ceilLog2_succ_le_log (n : ℕ) (hn : 0 < n) :
    (ceilLog2 (n+1) : ℝ) ≤ Real.log n / Real.log 2 + 1 := by
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  cases hk : ceilLog2 (n+1) with
  | zero =>
    have h := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    simp only [Nat.cast_zero]
    positivity
  | succ k =>
    have h : 2 ^ k ≤ n := by
      by_contra! h
      have hb := ceilLog2_le_iff.mpr (show n+1 ≤ 2 ^ k from h)
      omega
    have hm := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ k)
      (show (2 : ℝ) ^ k ≤ n by exact_mod_cast h)
    rw [Real.log_pow] at hm
    rw [Nat.cast_succ]
    exact add_le_add ((le_div_iff₀ ht).mpr hm) le_rfl

theorem tendsto_repairOracleBudget_div_sqrt (b : Type) [Fintype b] :
    Tendsto (fun n : ℕ ↦ (repairOracleBudget b n : ℝ) / Real.sqrt n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n / Real.sqrt n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc : Tendsto (fun n : ℕ ↦ (4 + 2 * (ceilLog2 (Fintype.card b) : ℝ)) / Real.sqrt n)
      atTop (𝓝 0) := (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop _
  have hu := ((hlog.div_const (Real.log 2)).const_mul 4).add hc
  rw [zero_div, mul_zero, add_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hu
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hb : (repairOracleBudget b n : ℝ) ≤
      4 * (ceilLog2 (n+1) : ℝ) + 2 * (ceilLog2 (Fintype.card b) : ℝ) := by
    exact_mod_cast repairOracleBudget_le b n
  have he : (repairOracleBudget b n : ℝ) ≤
      4 * (Real.log n / Real.log 2 + 1) + 2 * (ceilLog2 (Fintype.card b) : ℝ) := by
    linarith [ceilLog2_succ_le_log n hn]
  exact (div_le_div_of_nonneg_right he (Real.sqrt_nonneg _)).trans_eq (by ring)

theorem tendsto_repairOracleBudget_mul_sqrt_div (b : Type) [Fintype b] :
    Tendsto (fun n : ℕ ↦ (repairOracleBudget b n : ℝ) * Real.sqrt n / n) atTop (𝓝 0) := by
  refine (tendsto_repairOracleBudget_div_sqrt b).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_eq_div_iff (Real.sqrt_pos.mpr hn').ne' hn'.ne', mul_assoc, Real.mul_self_sqrt hn'.le]

/-- Each query has a fresh supply. A square-root upper bound on the number
of queries implies vanishing total price per input copy. -/
theorem tendsto_repairOracleBudget_queries (b : Type) [Fintype b]
    {q : ℕ → ℕ} {C : ℝ} (h : ∀ᶠ n in atTop, (q n : ℝ) ≤ C * Real.sqrt n) :
    Tendsto (fun n : ℕ ↦ ((q n * repairOracleBudget b n : ℕ) : ℝ) / n) atTop (𝓝 0) := by
  have hu := (tendsto_repairOracleBudget_mul_sqrt_div b).const_mul C
  rw [mul_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hu
  filter_upwards [h] with n hn
  rw [Nat.cast_mul]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (repairOracleBudget b n)))
    (Nat.cast_nonneg n)).trans_eq (by ring)

end
end Decoupling.LOCC
