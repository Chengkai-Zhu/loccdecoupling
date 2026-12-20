import Decoupling.Converse.LocalizationPolynomial

/-!
# A polynomial test for zero failures

For any fixed error tolerance, a squared Chebyshev polynomial accepts zero
failures with certainty. Its response lies between zero and the tolerance
on the whole interval from one failure to the block length.
-/

open Polynomial Decoupling.Converse.LocalizationPolynomial

namespace Decoupling.LOCC

noncomputable section

private def filterArgument (B : ℕ) : Polynomial ℝ :=
  C (1 + 1 / (B:ℝ)) - X * C (1 / (B:ℝ))

private def failurePolynomial (k B : ℕ) : Polynomial ℝ :=
  ((Chebyshev.T ℝ (k:ℤ)).comp (filterArgument B) * C (f k (1 + 1 / (B:ℝ)))⁻¹)^2

private theorem failurePolynomial_eval (k B : ℕ) (t : ℝ) :
    (failurePolynomial k B).eval t =
      (f k ((1 - t / (B:ℝ)) + 1 / (B:ℝ)) / f k (1 + 1 / (B:ℝ)))^2 := by
  simp only [failurePolynomial, eval_pow, eval_mul, eval_comp, filterArgument, eval_sub,
    eval_C, eval_X, f, div_eq_mul_inv]
  ring_nf

private theorem failurePolynomial_degree (k B : ℕ) :
    (failurePolynomial k B).natDegree ≤ 2 * k := by
  have hd : (filterArgument B).natDegree ≤ 1 := by
    unfold filterArgument
    exact (natDegree_sub_le _ _).trans
      (max_le (by simp) ((natDegree_mul_le).trans (by simp)))
  rw [failurePolynomial, natDegree_pow]
  apply Nat.mul_le_mul_left
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, Nat.add_zero, natDegree_comp, Chebyshev.natDegree_T, Int.natAbs_natCast]
  exact (Nat.mul_le_mul_left k hd).trans_eq (Nat.mul_one _)

/-- A single polynomial for the whole spectral interval of every nonempty block. -/
theorem exists_repairFilter_polynomial {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B : ℕ, 1 ≤ B → ∃ p : Polynomial ℝ,
      (p.natDegree : ℝ) ≤ K * Real.sqrt B ∧ p.eval 0 = 1 ∧
      ∀ t : ℝ, 1 ≤ t → t ≤ B → 0 ≤ p.eval t ∧ p.eval t ≤ min δ 1 := by
  let ε := Real.sqrt (min δ 1)
  have hmin : 0 < min δ 1 := lt_min hδ zero_lt_one
  have hε : 0 < ε := Real.sqrt_pos.mpr hmin
  obtain ⟨K, hK, h⟩ := exists_degree hε
  refine ⟨2*K, by positivity, fun B hB => ?_⟩
  obtain ⟨k, hk, _, hnorm⟩ := h B hB
  refine ⟨failurePolynomial k B, ?_, ?_, fun t ht htb => ?_⟩
  · have hd : ((failurePolynomial k B).natDegree:ℝ) ≤ 2 * (k:ℝ) := by
      exact_mod_cast failurePolynomial_degree k B
    exact hd.trans ((mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (mul_assoc _ _ _).symm)
  · rw [failurePolynomial_eval, zero_div, sub_zero, normalized_at_one, one_pow]
  · have hb : 0 < (B:ℝ) := by positivity
    have hlo : 0 ≤ 1 - t / (B:ℝ) := sub_nonneg.mpr ((div_le_iff₀ hb).mpr (by simpa))
    have hhi : 1 - t / (B:ℝ) ≤ 1 - 1 / (B:ℝ) :=
      sub_le_sub_left (div_le_div_of_nonneg_right ht hb.le) _
    rw [failurePolynomial_eval]
    exact ⟨sq_nonneg _, (sq_le_sq.mpr ((abs_normalized_le hlo hhi hnorm).trans_eq
      (abs_of_pos hε).symm)).trans_eq (Real.sq_sqrt hmin.le)⟩

end
end Decoupling.LOCC
