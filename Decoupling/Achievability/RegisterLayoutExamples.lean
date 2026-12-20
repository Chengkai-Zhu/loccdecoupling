import Decoupling.Achievability.RegisterLayout

open QIT Matrix
namespace Decoupling.Achievability

example (Y : CMatrix (Fin 3 × Fin 2)) (i j : Fin 2 × Fin 3) :
    present (1 : CMatrix (Fin 3)) Y i j = Y (i.2,i.1) (j.2,j.1) := by
  rw [present_apply, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  rfl

#print axioms present_apply

end Decoupling.Achievability
