import Decoupling.Converse.FixedTolerances

/-!
# Exponential cost of a polynomial localization filter

The multiplicative prefactor and the per-degree cost are absorbed by one
constant, uniform in the block length and in the chosen degree.
-/

namespace Decoupling.Converse

/-- A degree bound of order `√j` suffices for the exponent in the blurring estimate. -/
theorem localization_cost (d : ℕ) (R C : ℝ) (hR : 1 ≤ R) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j : ℕ, 1 ≤ j → ∀ k : ℕ, (k : ℝ) ≤ C * Real.sqrt j →
      (2 / etaOf d) * (10 * R) ^ k ≤
        (2 : ℝ) ^ (K * Real.sqrt ((j : ℝ) * Real.logb 2 (1 / etaOf d))) := by
  have hη := etaOf_pos d
  have hη1 : etaOf d ≤ 1 := by
    unfold etaOf
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hL : 1 ≤ Real.logb 2 (1 / etaOf d) := by
    rw [logb_one_div_etaOf]
    exact_mod_cast (show 1 ≤ (d ^ 2 + 2) ^ 2 by nlinarith)
  have hbase : 1 ≤ 10 * R := by linarith
  let A := Real.logb 2 (2 / etaOf d)
  let B := Real.logb 2 (10 * R)
  have hA : 0 ≤ A := Real.logb_nonneg (by norm_num)
    ((le_div_iff₀ hη).mpr (by linarith))
  have hB : 0 ≤ B := Real.logb_nonneg (by norm_num) hbase
  refine ⟨A + C * B, by positivity, fun j hj k hk ↦ ?_⟩
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hs := Real.one_le_sqrt.mpr hj'
  have hs' : Real.sqrt j ≤ Real.sqrt ((j : ℝ) * Real.logb 2 (1 / etaOf d)) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg j) hL)
  calc
    _ = (2 : ℝ) ^ (A + B * k) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
        show (2 : ℝ) ^ A = 2 / etaOf d from
          Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
        show (2 : ℝ) ^ B = 10 * R from
          Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
    _ ≤ (2 : ℝ) ^ ((A + C * B) * Real.sqrt j) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [add_mul, mul_comm C B, mul_assoc B]
      exact add_le_add (le_mul_of_one_le_right hA hs) (mul_le_mul_of_nonneg_left hk hB)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left hs' (by positivity))

end Decoupling.Converse
