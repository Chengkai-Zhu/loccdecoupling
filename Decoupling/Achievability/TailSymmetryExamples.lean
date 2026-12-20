import Decoupling.Achievability.TailSymmetry

/-! The failure projection reduces the averaged effect. The only remaining
operator premise for the exponential bound is the detection inequality. -/

open scoped MatrixOrder ComplexOrder Matrix
open QIT QIT.TensorPower Decoupling.Representation

namespace Decoupling.Achievability

example {r : ℕ} (hr : 0 < r) (s h : ℕ) (D : Mat r) (C : PolarControl r) (a : ℝ) :
    Commute (1 - occupiedProjection s h D C) (tailAverage s h D C a) := by
  apply tailAverage_commute hr
  exact fun U => (Commute.one_left _).sub_left (decoderProjection_commute _ _ U)

example {r s h : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (hr : 2 ≤ r) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (ρ : State (Fin r)) (hp : 0 < stateLeastEigenvalue ρ (by omega))
    (C : PolarControl r) (ω : State (Word r s × R))
    (hω : ω.marginalA.matrix = tensorPowMatrixPi ρ.matrix s)
    (hdet : let p := stateLeastEigenvalue ρ (by omega)
            let D := psdSqrt ρ.matrix
            ((1/2)*(p/4)^(r-1)) • (1 - occupiedProjection s h D C) ≤
              tailAverage s h D C (p/2)) :
    let p := stateLeastEigenvalue ρ (by omega)
    occupiedFailure h (psdSqrt ρ.matrix) C ω ≤
      tailPrefactor r p * directionRate p h (s+h) :=
  tail_controlled_of_detect hr hh hs ρ hp C ω hω _ hdet

#print axioms measurable_shiftMatE
#print axioms measurable_genProjE
#print axioms measurable_genProjE_le
#print axioms genProjE_le_bounds
#print axioms integrable_genProjE_le
#print axioms genProjE_le_equivariant
#print axioms tailAverage_commute_shift
#print axioms tailAverage_commute
#print axioms tailAverage_nonneg

end Decoupling.Achievability
