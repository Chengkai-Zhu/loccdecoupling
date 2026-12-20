import Decoupling.Achievability.NegativeState

/-! The hypothesis can be given at any one prescribed direction. -/

open scoped MatrixOrder ComplexOrder Matrix
open QIT Decoupling.Representation

namespace Decoupling.Achievability

example {r s h : ℕ} (D : Mat r) (C : PolarControl r)
    (P : CMatrix (EIndex r (s+h) s D C)) (hP : 0 ≤ P) (hid : P * P = P)
    (hc : ∀ U, Commute P (occupiedShift s h D C U).1) (e v : UnitVec r)
    (k : ℤ) (hk : k ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ)) (hk0 : k < 0)
    (hne : P * genProjE r (s+h) s D C v k ≠ 0) :
    ∃ σ : State (EIndex r (s+h) s D C), P * σ.matrix = σ.matrix ∧
      (σ.matrix * JvMat r (s+h) s D C e).trace.re < 0 := by
  obtain ⟨σ,hσ,m,_,hm,_,he,_⟩ :=
    exists_negative_state D C P hP hid hc e ⟨v,k,hk,hk0,hne⟩
  exact ⟨σ,hσ,by rw [he]; exact_mod_cast hm⟩

#print axioms genProjE_nonzero_direction
#print axioms exists_minimal_frequency
#print axioms JvMat_trace_of_frequency
#print axioms exists_negative_state

end Decoupling.Achievability
