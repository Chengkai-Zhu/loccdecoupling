import Decoupling.Achievability.TailControlled

/-! Specialization of the occupied-decoder bound to the canonical rotation. -/

open QIT QIT.TensorPower Decoupling.Representation

namespace Decoupling.Achievability

example {r s h : ℕ} {R ι : Type} [Fintype R] [DecidableEq R] [Fintype ι]
    (hr : 2 ≤ r) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (ρ : State (Fin r)) (hp : 0 < stateLeastEigenvalue ρ (by omega))
    (ω : State (Word r s × R)) (hω : ω.marginalA.matrix = tensorPowMatrixPi ρ.matrix s)
    (B : OccupiedTailBlocks hr s h (psdSqrt ρ.matrix) (sphereControl_polarControl r)
      (stateLeastEigenvalue ρ (by omega)/2) ι) :
    let p := stateLeastEigenvalue ρ (by omega)
    occupiedFailure h (psdSqrt ρ.matrix) (sphereControl_polarControl r) ω ≤
      tailPrefactor r p * directionRate p h (s+h) :=
  tail_controlled hr hh hs ρ hp (sphereControl_polarControl r) ω hω B

#print axioms tail_controlled_of_detect
#print axioms tail_controlled_of_schur
#print axioms tailPrefactor_pos
#print axioms tail_controlled

end Decoupling.Achievability
