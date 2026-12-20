import Decoupling.Converse.Blurring

/-! Regression checks for the blurring-to-converse interface. -/

open QIT

namespace Decoupling.Converse

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (ρ : State (Prod a b)) (K : ℝ) (hK : 0 ≤ K)
    (hblur : BlurringBound (dimAB a b) K) :
    ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j →
      testingExponent a b ρ j (1 / 2) - testingExponent a b ρ j (1 / 4) ≤
        C * Real.sqrt (j : ℝ) :=
  fixedTolerances_of_gl ρ (glSmoothingEstimate_of_blurring K hK hblur)

example (d : ℕ) (K : ℝ) (hK : 0 ≤ K) (hblur : BlurringBound d K) :
    (glSmoothingEstimate_of_blurring K hK hblur).K = K ∧
      (glSmoothingEstimate_of_blurring K hK hblur).Cd = 0 :=
  ⟨rfl, rfl⟩

#print axioms channel_positive_defect_of_majorant
#print axioms BlurringBound
#print axioms smoothingEstimate_S34_of_blurring
#print axioms glSmoothingEstimate_of_blurring

end Decoupling.Converse
