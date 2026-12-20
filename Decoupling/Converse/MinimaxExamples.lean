import Decoupling.Converse.Minimax

/-! Regression checks for the minimax step of Lemma `sm:lem:centre`. -/

open QIT

namespace Decoupling.Converse

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  (ρ : State (Prod a b))

example : MinimaxIdentification a b ρ := minimaxIdentification ρ

example (j : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ τ ∈ separableSet a b j, ∀ T ∈ feasibleEffects (ρ.tensorPowerBipartite j) ε,
      testingValue a b ρ j ε ≤ payoff τ T :=
  exists_leastFavorableSeparable ρ j hε

example (j : ℕ) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    testingValue a b ρ j ε = dualTestingValue a b ρ j ε :=
  (minimaxIdentification ρ).eq j ε hε hε'

/-- No positivity assumption on the number of copies or the tolerance is needed. -/
example : testingValue a b ρ 0 0 = dualTestingValue a b ρ 0 0 :=
  testingValue_eq_dualTestingValue ρ 0 le_rfl

/-- The endpoint with an inactive acceptance constraint is also covered. -/
example (j : ℕ) : testingValue a b ρ j 1 = dualTestingValue a b ρ j 1 :=
  testingValue_eq_dualTestingValue ρ j zero_le_one

example (hGL : GLSmoothingEstimate (dimAB a b)) :
    ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j →
      testingExponent a b ρ j (1 / 2) - testingExponent a b ρ j (1 / 4) ≤
        C * Real.sqrt (j : ℝ) :=
  fixedTolerances_of_gl ρ hGL

#print axioms convex_feasibleEffects
#print axioms exists_testing_saddle
#print axioms exists_leastFavorableSeparable
#print axioms testingValue_eq_dualTestingValue
#print axioms minimaxIdentification
#print axioms fixedTolerances_of_gl

end Decoupling.Converse
