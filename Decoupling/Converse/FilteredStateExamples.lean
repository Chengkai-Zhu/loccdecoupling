import Decoupling.Converse.FilteredState

open QIT Decoupling.Converse
open scoped MatrixOrder ComplexOrder

example {X : Type} [Fintype X] [DecidableEq X] (α : State X) (G : CMatrix X)
    (hG : 0 ≤ G) (hG1 : G ≤ 1) {δ : ℝ} (hδ : δ < 1) (h : 1 - δ ≤ payoff α (G * G)) :
    ∃ ξ : State X, ξ.matrix = (payoff α (G * G))⁻¹ • (G * α.matrix * G) ∧
      ξ.purifiedDistance α ≤ Real.sqrt δ := by
  obtain ⟨ξ, hx, hd⟩ := exists_filtered_state α G hG hG1 ((sub_pos.mpr hδ).trans_le h)
  exact ⟨ξ, hx, hd.trans (Real.sqrt_le_sqrt (by linarith))⟩

#print axioms Decoupling.Converse.exists_filtered_state_exact
#print axioms Decoupling.Converse.exists_filtered_state
