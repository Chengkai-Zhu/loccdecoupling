import Decoupling.Converse.SmoothingTesting

/-! Regression checks for the testing-to-smoothing inequality and the S33 field. -/

open QIT

namespace Decoupling.Converse

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  (ρ : State (Prod a b))

example (j : ℕ) :
    smoothingExponent a b ρ j (Real.sqrt (1 - 1 / 4)) ≤ testingExponent a b ρ j (1 / 4) :=
  smoothingExponent_le_testingExponent ρ j (by norm_num) (by norm_num)

/-- The uniform estimate applies even at zero copies. -/
example (d : ℕ) :
    smoothingExponent a b ρ 0 (Real.sqrt (1 - etaOf d)) ≤
      -Real.logb 2 (dualTestingValue a b ρ 0 (etaOf d)) :=
  smoothingEstimate_S33 d a b ρ 0

/-- Instantiate the full input with its original dimension and length quantifiers. -/
example (d : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hS34 : ∀ (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      (ρ : State (Prod a b)), dimAB a b = d → ∀ j : ℕ, smoothingThreshold d ≤ j →
        smoothingExponent a b ρ j (Real.sqrt (2 * etaOf d)) ≤
          smoothingExponent a b ρ j (Real.sqrt (1 - etaOf d)) +
            K * Real.sqrt ((j : ℝ) * Real.logb 2 (1 / etaOf d)) +
            Real.logb 2 (1 / (1 - 2 * etaOf d))) :
    (glSmoothingEstimate_of_S34 (d := d) K hK hS34).Cd = 0 :=
  rfl

#print axioms exists_smoothing_for_test
#print axioms exists_smoothing_of_testing_bound
#print axioms smoothingExponent_le_testingExponent
#print axioms smoothingEstimate_S33
#print axioms glSmoothingEstimate_of_S34

end Decoupling.Converse
