import Decoupling.Achievability.CutGenerator

open QIT
open scoped Matrix.Norms.L2Operator Real
namespace Decoupling.Achievability

example (x : Fin 11 → Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ (z : Fin 11 → ℂ) (B : Fin 11 → Mat 2), (∀ l, ‖z l‖ = 1) ∧
      (∀ l, (B l).IsHermitian) ∧ (∀ l, ‖B l‖ ≤ π / 2 * (3 / (5 : ℝ))) ∧
      (∀ l, (cutControl 5 3 x l : Mat 2) = z l • NormedSpace.exp (Complex.I • B l)) := by
  simpa using cut_generators (n := 5) (h := 3) x (by decide) (by decide)

#print axioms cut_generators
#print axioms finiteControlEstimate_of_generator
end Decoupling.Achievability
