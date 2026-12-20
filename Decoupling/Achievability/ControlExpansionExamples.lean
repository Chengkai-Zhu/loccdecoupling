import Decoupling.Achievability.ControlExpansion

open QIT
open scoped Matrix.Norms.L2Operator
namespace Decoupling.Achievability

example (M s : ℕ) (H : Fin M → CMatrix (Fin 2 × Fin 2)) (hn : ∀ l, ‖H l‖ ≤ 1) :
    ∃ (D : ℕ) (U : Fin D → CMatrix (Fin M × (Fin s → Fin 2)))
      (V : Fin D → CMatrix (Fin s → Fin 2)) (w : Fin D → ℂ),
      (∀ j, U j ∈ Matrix.unitaryGroup _ ℂ) ∧ (∀ j, V j ∈ Matrix.unitaryGroup _ ℂ) ∧
      controlHamiltonian s H = ∑ j, w j • Matrix.kronecker (U j) (V j) ∧
      (∑ j, ‖w j‖) ≤ 128 * s := by
  have he := control_unitary_expansion s H (δ := 1) (by norm_num) hn
  norm_num at he
  simpa using he

#print axioms productUnitaryExpansion
#print axioms control_unitary_expansion

end Decoupling.Achievability
