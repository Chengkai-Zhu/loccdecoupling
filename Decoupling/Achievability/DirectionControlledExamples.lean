import Decoupling.Achievability.DirectionControlled

/-! The one-direction estimate for the canonical polar control. -/

open QIT QIT.TensorPower Decoupling.Representation

namespace Decoupling.Achievability

example {r s h : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (hr : 2 ≤ r) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (ρ : State (Fin r)) (hp : 0 < stateLeastEigenvalue ρ (by omega))
    (ω : State (Word r s × R)) (hω : ω.marginalA.matrix = tensorPowMatrixPi ρ.matrix s)
    (v : UnitVec r) :
    let p := stateLeastEigenvalue ρ (by omega)
    let D := psdSqrt ρ.matrix
    let C := sphereControl_polarControl r
    (omegaRegister h D C ω * genProjE_le r (s+h) s D C v (p/2*h)).trace.re ≤
      (1 + 2^(r*r - 1)) * Real.exp (-(p^3 * h^2 / (4096 * (↑(s+h:ℕ):ℝ)))) :=
  direction_controlled hr hh hs ρ hp (sphereControl_polarControl r) ω hω v

#print axioms omegaRegister_pos
#print axioms omegaRegister_trace
#print axioms directionLaw_spec
#print axioms direction_controlled

end Decoupling.Achievability
