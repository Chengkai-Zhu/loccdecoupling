import Decoupling.Achievability.NegativeProjection

/-! Checks for phase-compatible transitivity and a negative Fourier index. -/

open scoped MatrixOrder ComplexOrder Matrix

namespace Decoupling.Achievability

example {r : ℕ} (x y : UnitVec r) :
    ∃ U : Matrix.unitaryGroup (Fin r) ℂ, projMat (unitVecMul U x).1 = projMat y.1 := by
  obtain ⟨U,hU⟩ := exists_unitVecMul_eq x y
  exact ⟨U, by rw [hU]⟩

example {r : ℕ} (D : Mat r) (C : PolarControl r) (x : UnitVec r) :
    let E := genProjE r 2 1 D C x (-1)
    Eᴴ * E = E := by
  dsimp only
  rw [(genProjE_pos D C x (-1)).isHermitian.eq]
  exact genProjE_idempotent 1 1 D C x (-1)

#print axioms exists_unitVecMul_eq
#print axioms genProjE_equivariant
#print axioms genProjE_eq_of_projMat_eq
#print axioms genProjE_commute
#print axioms genProjE_idempotent

end Decoupling.Achievability
