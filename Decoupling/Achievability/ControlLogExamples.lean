import Decoupling.Achievability.ControlLog

open scoped Matrix.Norms.L2Operator Real
namespace Decoupling.Achievability

example (X : Matrix.unitaryGroup (Fin 3) ℂ) (hx : phaseDistance (X : Mat 3) ≤ 1) :
    ∃ (z : ℂ) (B : Mat 3), ‖z‖ = 1 ∧ B.IsHermitian ∧ ‖B‖ ≤ π / 2 ∧
      (X : Mat 3) = z • NormedSpace.exp (Complex.I • B) := by
  obtain ⟨z,B,hz,hB,hn,he⟩ := exists_small_generator X (hx.trans_lt (by norm_num))
  exact ⟨z,B,hz,hB,hn.trans (mul_le_of_le_one_right (by positivity) hx),he⟩

#print axioms exists_small_generator

end Decoupling.Achievability
