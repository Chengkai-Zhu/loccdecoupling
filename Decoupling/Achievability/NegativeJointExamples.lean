import Decoupling.Achievability.NegativeJoint

/-! From one negative frequency to a least coordinate and simultaneous
integer expectations. -/

open scoped MatrixOrder ComplexOrder Matrix
open QIT Decoupling.Representation

namespace Decoupling.Achievability

example {r s h : ℕ} (D : Mat r) (C : PolarControl r)
    (P : CMatrix (EIndex r (s+h) s D C)) (hP : 0 ≤ P) (hid : P * P = P)
    (hc : ∀ U, Commute P (occupiedShift s h D C U).1)
    (e : Fin r → UnitVec r) (he : ∀ j k, j ≠ k → star (e j).1.ofLp ⬝ᵥ (e k).1.ofLp = 0)
    (i : Fin r) (hneg : ∃ v : UnitVec r, ∃ k ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ),
      k < 0 ∧ P * genProjE r (s+h) s D C v k ≠ 0) :
    ∃ σ : State (EIndex r (s+h) s D C), P * σ.matrix = σ.matrix ∧
    ∃ ν : Fin r → ℤ, ν i < 0 ∧ (∀ j, ν i ≤ ν j) ∧
      ∀ j, (σ.matrix * JvMat r (s+h) s D C (e j)).trace.re = ν j := by
  obtain ⟨σ,hσ,m,_,hm,_,⟨ν,hν,hmin,hweights⟩,_⟩ :=
    exists_joint_negative_state D C P hP hid hc e he i hneg
  exact ⟨σ,hσ,ν,hν.trans_lt hm,fun j => hν.trans_le (hmin j),hweights⟩

#print axioms expUnitary_preserves_lines
#print axioms genProjE_coordinate_commute
#print axioms exists_joint_negative_state

end Decoupling.Achievability
