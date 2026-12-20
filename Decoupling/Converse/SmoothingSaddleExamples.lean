import Decoupling.Converse.SmoothingSaddle

/-! Regression checks for exchanging the state and effect choices inside a closed ball. -/

open scoped MatrixOrder ComplexOrder
open QIT Matrix

namespace Decoupling.Converse

variable {X : Type} [Fintype X] [DecidableEq X]

example (α : State X) :
    Convex ℝ ((fun ξ : State X ↦ ξ.matrix) '' {ξ | α.purifiedBall 0 ξ}) :=
  convex_purifiedBall_matrices α 0

example (α τ : State X) {q : ℝ} (hq : 0 ≤ q) (c : ℝ)
    (h : ∀ Q : CMatrix X, 0 ≤ Q → Q ≤ 1 → ∃ ξ : State X,
      ξ.purifiedDistance α ≤ q ∧ payoff ξ Q ≤ c * payoff τ Q) :
    ∃ ξ : State X, ξ.purifiedDistance α ≤ q ∧ ξ.matrix ≤ c • τ.matrix := by
  refine exists_dominated_in_purifiedBall α hq _
    (τ.pos.isHermitian.smul (star_trivial c)) ?_
  intro Q hQ hQ1
  rw [Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  exact h Q hQ hQ1

#print axioms convex_purifiedBall_matrices
#print axioms exists_dominated_in_purifiedBall

end Decoupling.Converse
