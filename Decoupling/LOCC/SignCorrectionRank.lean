import Decoupling.LOCC.SignCorrectionStock

/-! Rényi entropy and the rank bound before rounding the number of physical Bell pairs. -/

open QIT Matrix

namespace Decoupling.LOCC.WeakStock

/-- Base-two Rényi entropy of the order-3/4 Schmidt distribution of the weak stock. -/
theorem renyi_three_quarters_le {M : ℝ} (hM : m0 ≤ M) (H : ℕ) :
    4 * Real.logb 2 (∑ s, prob (groups M H) s ^ (3 / 4 : ℝ)) ≤ 6800 * M := by
  have hp : 0 ≤ ∑ s, prob (groups M H) s ^ (3 / 4 : ℝ) := Finset.sum_nonneg
    fun s _ ↦ Real.rpow_nonneg (prob_nonneg _ s) _
  rcases hp.eq_or_lt with hz | hpos
  · rw [← hz, Real.logb_zero, mul_zero]
    unfold m0 at hM
    linarith
  have hl := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hpos).mpr
    (power_sum_le hM H)
  linarith

/-- The unrounded cutoff already controls rank. Equality at the threshold is retained. -/
theorem truncated_rank_real_le (l : List ℕ) (B : ℝ) (hd : discarded (prob l) B < 1) :
    ((truncated l B hd).amplitudeMatrix.rank : ℝ) ≤ (2 : ℝ) ^ B := by
  classical
  have he : (truncated l B hd).amplitudeMatrix = Matrix.diagonal (cutCoeff l B) := by
    ext i j
    change (if j = i then cutCoeff l B j else 0) = _
    rw [Matrix.diagonal_apply]
    by_cases h : j = i
    · subst j
      simp
    · simp [h, Ne.symm h]
  have hc : (truncated l B hd).amplitudeMatrix.rank ≤ (kept (prob l) B).card := by
    rw [he, Matrix.rank_diagonal, Fintype.card_subtype]
    apply Finset.card_le_card
    intro s hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra h
    exact (Finset.mem_filter.mp hs).2 (ite_eq_right h)
  have hsum : ((kept (prob l) B).card : ℝ) * 2 ^ (-B) ≤ 1 := by
    calc
      _ = ∑ _i ∈ kept (prob l) B, (2 : ℝ) ^ (-B) := by simp
      _ ≤ ∑ i ∈ kept (prob l) B, prob l i :=
        Finset.sum_le_sum fun _ hi ↦ (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i, prob l i := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun i _ _ ↦ prob_nonneg l i
      _ = 1 := sum_prob l
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv,
    div_le_iff₀ (by positivity), one_mul] at hsum
  exact (Nat.cast_le.mpr hc).trans hsum

end Decoupling.LOCC.WeakStock
