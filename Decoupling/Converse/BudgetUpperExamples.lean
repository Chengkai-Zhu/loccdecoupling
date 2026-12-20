import Decoupling.Converse.BudgetUpper

/-! The rounding argument includes small budgets and arbitrary integer sequences. -/

open QIT Filter Decoupling.LOCC Decoupling.Converse
open scoped Topology

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  (ρ : State (a × b))

example (hf : eqFree ρ) : BudgetUpperHypothesis ρ := budgetUpper_of_eqFree ρ hf

example (hf : eqFree ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → iidOperationalError n 0 ρ ≤ C := by
  obtain ⟨C, c, hC, _, h⟩ := budgetUpper_of_eqFree ρ hf
  exact ⟨C, hC, fun n hn ↦ by simpa using h n 0 hn⟩

example (he : ThresholdIsEntangled ρ) (hp : ThresholdSupportContainsProductVector ρ)
    (hGL : GLSmoothingEstimate (dimAB a b)) (hf : eqFree ρ) (budget : ℕ → ℕ) :
    Tendsto (fun n ↦ iidOperationalError n (budget n) ρ) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ (budget n : ℝ) / Real.sqrt n) atTop atTop :=
  threshold_iff_of_gl_eqFree ρ he hp hGL hf budget

#print axioms budgetUpper_of_eqFree
#print axioms threshold_iff_of_gl_eqFree
