import Decoupling.Converse.LocalizationCost

/-! Regression checks for uniform absorption, including dimension zero and zero degree. -/

namespace Decoupling.Converse

example (d : ℕ) (R C : ℝ) (hR : 1 ≤ R) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j : ℕ, 1 ≤ j → ∀ k : ℕ, (k : ℝ) ≤ C * Real.sqrt j →
      (2 / etaOf d) * (10 * R) ^ k ≤
        (2 : ℝ) ^ (K * Real.sqrt ((j : ℝ) * Real.logb 2 (1 / etaOf d))) :=
  localization_cost d R C hR hC

example : ∃ K : ℝ, 0 ≤ K ∧ 2 / etaOf 0 ≤
    (2 : ℝ) ^ (K * Real.sqrt (Real.logb 2 (1 / etaOf 0))) := by
  obtain ⟨K, hK, h⟩ := localization_cost 0 1 0 le_rfl le_rfl
  refine ⟨K, hK, ?_⟩
  simpa only [Nat.cast_one, one_mul, pow_zero, mul_one] using h 1 le_rfl 0 (by simp)

#print axioms localization_cost

end Decoupling.Converse
