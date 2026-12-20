import Decoupling.Achievability.AxisMoment
import Decoupling.Achievability.AxisPolynomial
import Decoupling.Achievability.MomentLinear
import Decoupling.Achievability.MomentPolynomial
import Decoupling.Achievability.NegativeJoint
import Decoupling.Achievability.WeightCriterion
import Decoupling.Representation.CoefficientDecoderBridge
import Decoupling.Representation.CoefficientHomogeneous
import Decoupling.Representation.RegularQuotient

/-!
# Universal distributed decoupling

A nonzero invariant part of the decoder failure space has a negative
rank-one frequency. Otherwise its coefficients are polynomial on the
unitary group, and scalar covariance puts them in the decoder's coefficient
space. Joint refinement and the directional moment identity then supply
the weights needed for the spherical cap estimate.
-/

open QIT Decoupling.Representation Decoupling.LOCC
open scoped ComplexOrder MatrixOrder Matrix

namespace Decoupling.Achievability
noncomputable section

variable {r s h : ℕ} {D : Mat r} {C : PolarControl r}

/-- No irreducibility assumption is needed to force a negative frequency. -/
theorem failure_negative_frequency (P : CMatrix (EIndex r (s+h) s D C))
    (hP : 0 ≤ P) (hne : P ≠ 0) (hf : (1 - occupiedProjection s h D C) * P = P)
    (hc : ∀ U, Commute P (occupiedShift s h D C U).1) :
    ∃ v : UnitVec r, ∃ k ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ),
      k < 0 ∧ P * genProjE r (s+h) s D C v k ≠ 0 := by
  by_contra! hn
  obtain ⟨i,j,hij⟩ := occupied_exists_coefficient_notMem_of_failure s h D C P hP hne hf
  obtain ⟨p,hp⟩ := exists_occupiedShift_polynomial s h D C P i j
  obtain ⟨q,hq⟩ := exists_regular_quotient s p (occupied_axis_polynomial P hc hn i j p hp)
  apply hij
  refine coefficient_mem_of_scaling _ q ?_ (occupied_scaling P i j)
  intro U
  apply mul_left_cancel₀ (pow_ne_zero s (Matrix.UnitaryGroup.det_isUnit U).ne_zero)
  exact (hq U.1).symm.trans (hp U)

/-- Each failure summand carries an integral weight state with negative
last coordinate and no mass below that coordinate in any direction. -/
theorem badBlockWeights (hr : 2 ≤ r) (s h : ℕ) (D : Mat r) (C : PolarControl r) :
    BadBlockWeights hr s h D C := by
  intro P hP hid hne hf hc _
  let i : Fin r := ⟨r-1, by omega⟩
  have hn := failure_negative_frequency P hP hne hf hc
  obtain ⟨σ,hσ,m,_,hm,hs,⟨ν,hi,hmin,hν⟩,hstab⟩ :=
    exists_joint_negative_state D C P hP hid hc axis axis_orthogonal i hn
  obtain ⟨L,hL,hv⟩ := exists_momentMap s h D C
  obtain ⟨hsum,hmean⟩ := weight_moments σ ν hν
    (fun j => hstab _ (axisFlip_preserves j)) L hL hv
  exact ⟨σ,hσ,⟨⟨ν,hsum,fun j => hi.le.trans (hmin j),hi.trans_lt hm,
    fun v k hk hk' => hs v k hk (hk'.trans_eq hi),fun v => hmean v _⟩⟩⟩

/-- A single physical protocol for every block length and 1 ≤ h ≤ n,
with a linear Bell cap and exponentially small worst-case extension error. -/
theorem eqFree_general {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (a × b)) : eqFree ρ := by
  apply eqFree_of_badBlockWeights ρ
  intro r hr σ _
  exact ⟨sphereControl_polarControl r, fun s h _ _ _ => badBlockWeights hr s h _ _⟩

end
end Decoupling.Achievability
