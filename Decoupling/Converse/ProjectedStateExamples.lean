import Decoupling.Converse.ProjectedState

open scoped ComplexOrder MatrixOrder
open QIT Decoupling.Converse

example {X : Type} [Fintype X] [DecidableEq X] (α : State X) (P : CMatrix X)
    (hP : 0 ≤ P) (hPP : P * P = P) {η : ℝ} (hη : 0 < η) (h : η ≤ payoff α P) :
    ∃ ξ : State X, P * ξ.matrix * P = ξ.matrix ∧ ξ.purifiedDistance α ≤ Real.sqrt (1 - η) := by
  obtain ⟨ξ, hs, hd⟩ := exists_projected_state α P hP hPP (hη.trans_le h)
  exact ⟨ξ, hs, hd.trans (Real.sqrt_le_sqrt (sub_le_sub_left h _))⟩

#print axioms Decoupling.Converse.exists_projected_state_exact
#print axioms Decoupling.Converse.exists_projected_state
