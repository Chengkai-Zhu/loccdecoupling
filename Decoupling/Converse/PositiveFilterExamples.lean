import Decoupling.Converse.PositiveFilter

/-! Regression checks for singular upper bounds and zero additive defect. -/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open QIT Matrix

namespace Decoupling.Converse

variable {X : Type} [Fintype X] [DecidableEq X]

example : ∃ G : CMatrix X, 0 ≤ G ∧ G ≤ 1 ∧ G * 0 * G = 0 :=
  exists_positive_filter (A := (0 : CMatrix X)) le_rfl le_rfl

example (α : State X) (B : CMatrix X) (hB : 0 ≤ B) (hz : ((α.matrix - B)⁺).trace.re = 0) :
    ∃ G : CMatrix X, 0 ≤ G ∧ G ≤ 1 ∧ G * α.matrix * G ≤ B ∧ 1 ≤ payoff α (G * G) := by
  simpa only [hz, sub_zero] using exists_filter_of_positive_defect α B hB

#print axioms exists_positive_filter
#print axioms exists_filter_of_positive_defect

end Decoupling.Converse
