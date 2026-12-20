import Decoupling.Converse.LocalizationPolynomial

/-! Endpoint and uniformity checks for the scalar localization filter. -/

open Decoupling.Converse.LocalizationPolynomial

example (t : ℝ) : f 2 t = 2 * t ^ 2 - 1 := by
  rw [f_add_two 0, f_zero, f_one]
  ring

example (k : ℕ) : f k 1 = 1 := by
  have h := quadratic_lower k (le_refl (0 : ℝ))
  have h' := abs_f_le_one k (by norm_num : (-1 : ℝ) ≤ 1) le_rfl
  exact le_antisymm (abs_le.mp h').2 (by simpa using h : 1 ≤ f k 1)

example (k : ℕ) : f k (1 + 1 / (1 : ℝ)) / f k (1 + 1 / (1 : ℝ)) = 1 :=
  by simpa using normalized_at_one k 1

example {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ,
      (k : ℝ) ≤ C * Real.sqrt n ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 - 1 / (n : ℝ) →
        |f k (t + 1 / (n : ℝ)) / f k (1 + 1 / (n : ℝ))| ≤ ε := by
  obtain ⟨C, hC, h⟩ := exists_degree hε
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  obtain ⟨k, hc, _, hk⟩ := h n hn
  exact ⟨k, hc, fun _ ht ht' ↦ abs_normalized_le ht ht' hk⟩

#print axioms Decoupling.Converse.LocalizationPolynomial.f_zero
#print axioms Decoupling.Converse.LocalizationPolynomial.f_one
#print axioms Decoupling.Converse.LocalizationPolynomial.f_add_two
#print axioms Decoupling.Converse.LocalizationPolynomial.abs_f_le_one
#print axioms Decoupling.Converse.LocalizationPolynomial.difference_ge
#print axioms Decoupling.Converse.LocalizationPolynomial.quadratic_lower
#print axioms Decoupling.Converse.LocalizationPolynomial.degree_bounds
#print axioms Decoupling.Converse.LocalizationPolynomial.exists_degree
#print axioms Decoupling.Converse.LocalizationPolynomial.normalized_at_one
#print axioms Decoupling.Converse.LocalizationPolynomial.abs_normalized_le
