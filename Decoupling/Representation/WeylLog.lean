/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Logarithmic cost of a block label and two multiplicity indices
-/

namespace Decoupling.Representation

/-- Combine the count and dimension estimates, in bits, with the exact exponent. -/
theorem weyl_log_bound (r n d m : ℕ) (hr : 0 < r) (hm : 0 < m) (hd : 0 < d)
    (hm' : m ≤ (n + 1) ^ (r - 1)) (hd' : d ≤ (n + 1) ^ (r * (r - 1) / 2)) :
    Real.logb 2 (m : ℝ) + 2 * Real.logb 2 (d : ℝ) ≤
      ((r : ℝ) ^ 2 - 1) * Real.logb 2 ((n : ℝ) + 1) := by
  have hlog (x k : ℕ) (hx : 0 < x) (h : x ≤ (n + 1) ^ k) :
      Real.logb 2 (x : ℝ) ≤ (k : ℝ) * Real.logb 2 ((n : ℝ) + 1) := by
    rw [← Real.logb_pow]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast h)
  have he : 2 * ((r * (r - 1) / 2 : ℕ) : ℝ) = (r : ℝ) * ((r - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd
  refine (add_le_add (hlog m _ hm hm') (mul_le_mul_of_nonneg_left (hlog d _ hd hd')
    (by norm_num : (0 : ℝ) ≤ 2))).trans ?_
  rw [← mul_assoc, he, Nat.cast_sub hr, Nat.cast_one]
  exact le_of_eq (by ring)

end Decoupling.Representation
