import QIT.States.Purification.Canonical
import QIT.Information.Entropy.Entropy

/-!
# The square-root purification for the shuffle bound

Put the physical register before the reference. After regrouping the two
copies by subsystem, the reduced state is the Gram matrix of the reshaped
square root. Transposing the reference marginal preserves its entropy by
pure-state duality applied to a second square-root purification.
-/

open scoped ComplexOrder MatrixOrder
open QIT Matrix

namespace Decoupling.Representation

noncomputable section

variable {A X R : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
  [Fintype R] [DecidableEq R]

/-- Vectorize the positive square root in physical-register-first order. -/
def shufflePurification (ρ : State A) : PureVector (A × A) :=
  ρ.canonicalPurification.reindex (Equiv.prodComm A A)

theorem shufflePurification_amp (ρ : State A) (i j : A) :
    (shufflePurification ρ).amp (i,j) = ρ.sqrtMatrix i j := rfl

theorem shufflePurification_marginalA (ρ : State A) :
    (shufflePurification ρ).state.marginalA = ρ := by
  apply State.ext
  exact ρ.canonicalPurification_purifies

theorem shufflePurification_marginalB_matrix (ρ : State A) :
    (shufflePurification ρ).state.marginalB.matrix = ρ.matrixᵀ := by
  ext i j
  rw [State.marginalB_matrix, PureVector.state_matrix, Matrix.transpose_apply,
    ← ρ.sqrtMatrix_mul_self, Matrix.mul_apply]
  simp only [partialTraceA, rankOneMatrix_apply, shufflePurification_amp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ρ.sqrtMatrix_isHermitian.apply, mul_comm]

variable (ρ : State (X × R))

/-- On the two copies the reference-side marginal is the transpose of the
physical one, even after tracing out the first subsystem. -/
theorem shufflePurification_marginalBB_matrix :
    (shufflePurification ρ).state.marginalB.marginalB.matrix = ρ.marginalB.matrixᵀ := by
  rw [State.marginalB_matrix, shufflePurification_marginalB_matrix, State.marginalB_matrix]
  rfl

theorem shufflePurification_entropy :
    (shufflePurification ρ).state.marginalA.marginalB.vonNeumann =
      (shufflePurification ρ).state.marginalB.marginalB.vonNeumann := by
  have he : (shufflePurification ρ).state.marginalB.marginalB =
      (shufflePurification ρ.marginalB).state.marginalB := by
    apply State.ext
    rw [shufflePurification_marginalBB_matrix, shufflePurification_marginalB_matrix]
  rw [shufflePurification_marginalA, he, ← State.pureVector_marginalA_vonNeumann_eq_marginalB,
    shufflePurification_marginalA]

/-- Reshape the square root according to the `XX' | RR'` cut. -/
def crossMatrix : Matrix (X × X) (R × R) ℂ :=
  Matrix.of fun ij kl ↦ (CFC.sqrt ρ.matrix) (ij.1, kl.1) (ij.2, kl.2)

/-- The state on both copies of the first subsystem. -/
def crossState : State (X × X) :=
  ((shufflePurification ρ).state.reindex (Equiv.prodProdProdComm X R X R)).marginalA

theorem crossState_matrix : (crossState ρ).matrix = crossMatrix ρ * (crossMatrix ρ)ᴴ := by
  ext i j
  rw [crossState, State.marginalA_matrix, ← PureVector.reindex_state, PureVector.state_matrix,
    Matrix.mul_apply]
  rfl

end

end Decoupling.Representation
