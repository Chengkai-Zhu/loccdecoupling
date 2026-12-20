import Decoupling.Converse.AdditiveDefect

/-! Regression checks for the normalization factor and purified radius. -/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open QIT Matrix

namespace Decoupling.Converse

example {X : Type} [Fintype X] [DecidableEq X] (α : State X) (B : CMatrix X)
    (hB : 0 ≤ B) (hdef : ((α.matrix - B)⁺).trace.re ≤ 1 / 2) :
    ∃ ξ : State X, ξ.purifiedDistance α ≤ Real.sqrt (1 / 2) ∧ ξ.matrix ≤ (2 : ℝ) • B := by
  have h := exists_substate_of_positive_defect α B hB (by norm_num : (1 / 2 : ℝ) < 1) hdef
  rw [show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num] at h
  exact h

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (j : ℕ) (σ : State (Prod (TensorPower a j) (TensorPower b j)))
    (hσ : IsSeparable σ) {l : ℝ}
    (hdef : (((ρ.tensorPowerBipartite j).matrix - (2 ^ l : ℝ) • σ.matrix)⁺).trace.re ≤ 0) :
    smoothingExponent a b ρ j 0 ≤ l := by
  simpa using smoothingExponent_le_of_positive_defect ρ j σ hσ zero_lt_one hdef

#print axioms exists_substate_of_positive_defect
#print axioms trace_posPart_mono
#print axioms smoothingExponent_le_of_positive_defect

end Decoupling.Converse
