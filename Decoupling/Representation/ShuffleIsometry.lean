import QIT.Information.Renyi.AlphaEntropyContinuity

/-!
# Mutual information under a local isometric embedding

The occupied support can be embedded into the physical register while the
reference remains untouched. Trace pairings determine both output marginals.
-/

open QIT
open scoped Matrix

namespace Decoupling.Representation

variable {X Z R : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype R] [DecidableEq R]

omit [DecidableEq X] [DecidableEq Z] in
private theorem shuffle_trace_pair (E : Matrix Z X ℂ) (A : CMatrix X) (T : CMatrix Z) :
    (E * A * Eᴴ * T).trace = (A * (Eᴴ * T * E)).trace := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm E, Matrix.mul_assoc]

/-- The marginal on the embedded subsystem is conjugated by the same isometry. -/
theorem shuffle_isometry_marginalA (E : Matrix Z X ℂ) (ρ : State (X × R)) (ω : State (Z × R))
    (hω : ω.matrix = Matrix.kronecker E (1 : CMatrix R) * ρ.matrix *
      (Matrix.kronecker E (1 : CMatrix R))ᴴ) :
    ω.marginalA.matrix = E * ρ.marginalA.matrix * Eᴴ := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro T
  rw [State.marginalA_matrix, State.marginalA_matrix,
    ← trace_mul_kronecker_one_right_eq_partialTraceB, hω, shuffle_trace_pair,
    shuffle_trace_pair, ← trace_mul_kronecker_one_right_eq_partialTraceB]
  simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- An isometry acting only on the first subsystem preserves the reference state. -/
theorem shuffle_isometry_marginalB (E : Matrix Z X ℂ) (hE : Eᴴ * E = 1)
    (ρ : State (X × R)) (ω : State (Z × R))
    (hω : ω.matrix = Matrix.kronecker E (1 : CMatrix R) * ρ.matrix *
      (Matrix.kronecker E (1 : CMatrix R))ᴴ) :
    ω.marginalB = ρ.marginalB := by
  apply State.ext
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro T
  rw [State.marginalB_matrix, State.marginalB_matrix,
    partialTraceA_mul_trace_eq_trace_mul_kronecker_one_right,
    partialTraceA_mul_trace_eq_trace_mul_kronecker_one_right, hω, shuffle_trace_pair]
  simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hE]

/-- Embedding the first register by a rectangular isometry preserves mutual information. -/
theorem shuffle_mutual_isometry (E : Matrix Z X ℂ) (hE : Eᴴ * E = 1)
    (ρ : State (X × R)) (ω : State (Z × R))
    (hω : ω.matrix = Matrix.kronecker E (1 : CMatrix R) * ρ.matrix *
      (Matrix.kronecker E (1 : CMatrix R))ᴴ) :
    mutualInformation ω = mutualInformation ρ := by
  have hER : (Matrix.kronecker E (1 : CMatrix R))ᴴ * Matrix.kronecker E (1 : CMatrix R) = 1 := by
    unfold Matrix.kronecker
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hE, Matrix.one_mul, Matrix.one_kronecker_one]
  unfold mutualInformation
  rw [shuffle_isometry_marginalB E hE ρ ω hω,
    State.vonNeumann_eq_of_matrix_eq_isometry_conj ρ.marginalA ω.marginalA E hE
      (shuffle_isometry_marginalA E ρ ω hω),
    State.vonNeumann_eq_of_matrix_eq_isometry_conj ρ ω _ hER hω]

end Decoupling.Representation
