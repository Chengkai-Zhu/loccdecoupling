import Decoupling.Achievability.DirectionMarginals

/-! Retained probabilities and cancellation at the identity. -/

open scoped MatrixOrder ComplexOrder Matrix
open QIT QIT.TensorPower Decoupling.Representation

namespace Decoupling.Achievability

example {r : ℕ} (v : UnitVec r) (ρ : State (Fin r)) :
    (tensorPowMatrixPi ρ.matrix 0 * bidegMatHS r 0 (projMat v.1) 0).trace = 1 := by
  rw [trace_bidegMatHS _ v _ ρ.pos ρ.trace_eq_one]
  simp [Flagged.binomialWeight]

example {r s h : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (D : Mat r) (hD : D.PosSemidef) (htr : (D * D).trace = 1) (C : PolarControl r)
    {R : Type} [Fintype R] [DecidableEq R] (ω : State (Word r s × R))
    (hω : ω.marginalA.matrix = tensorPowMatrixPi (D * D) s)
    (v : UnitVec r) :
    let U := Matrix.kronecker (shiftMatE r (s+h) s D C (expUnitary v 0))
      (diagUnitaryMatrix r s (expUnitary v 0))
    (Matrix.kronecker U (1 : CMatrix R) * omegaMat r s h D C ω).trace = 1 := by
  simpa using total_characteristic hr hh hs D hD htr C ω hω v 0

#print axioms trace_wordProjHS
#print axioms trace_bidegMatHS
#print axioms total_characteristic
#print axioms retained_marginal

end Decoupling.Achievability
