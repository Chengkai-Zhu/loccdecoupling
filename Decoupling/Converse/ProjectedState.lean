import Decoupling.Converse.FixedTolerances

/-!
# Exact fidelity after conditioning on a projection

For a projection of positive acceptance probability, the normalized compression
is supported on the projection and has squared fidelity equal to its acceptance
probability. The state need not commute with the projection.
-/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open QIT Matrix

namespace Decoupling.Converse

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Exact fidelity after a positive single-Kraus filter. -/
theorem exists_filtered_state_exact (α : State X) (P : CMatrix X) (hP : 0 ≤ P)
    (hp : 0 < payoff α (P * P)) :
    ∃ ξ : State X, ξ.matrix = (payoff α (P * P))⁻¹ • (P * α.matrix * P) ∧
      ξ.squaredFidelity α = (payoff α P)^2 / payoff α (P * P) := by
  let A := P * α.matrix * P
  have hpsd := Matrix.nonneg_iff_posSemidef.mp hP
  have hA : A.PosSemidef := by
    simpa only [A, hpsd.isHermitian.eq] using α.pos.mul_mul_conjTranspose_same P
  have ht : A.trace.re = payoff α (P * P) := by
    unfold A payoff
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm P, Matrix.mul_assoc]
  let ξ := State.normalizePSD A hA (ht.symm ▸ hp.ne' : A.trace.re ≠ 0)
  have hξ : ξ.matrix = (payoff α (P * P))⁻¹ • A := by
    change A.trace.re⁻¹ • A = _
    rw [ht]
  refine ⟨ξ, hξ, ?_⟩
  let B := α.sqrtMatrix * P * α.sqrtMatrix
  have hB : B.PosSemidef := by
    simpa only [B, α.sqrtMatrix_isHermitian.eq] using
      hpsd.mul_mul_conjTranspose_same α.sqrtMatrix
  have hBt : B.trace.re = payoff α P := by
    unfold B payoff
    rw [Matrix.trace_mul_comm _ α.sqrtMatrix, ← Matrix.mul_assoc, α.sqrtMatrix_mul_self]
  have hgram : (ξ.sqrtMatrix * α.sqrtMatrix)ᴴ * (ξ.sqrtMatrix * α.sqrtMatrix) =
      (payoff α (P * P))⁻¹ • (B * B) := by
    rw [Matrix.conjTranspose_mul, α.sqrtMatrix_isHermitian.eq, ξ.sqrtMatrix_isHermitian.eq,
      ← Matrix.mul_assoc, Matrix.mul_assoc α.sqrtMatrix, ξ.sqrtMatrix_mul_self, hξ,
      Matrix.mul_smul, Matrix.smul_mul]
    simp only [A, B, Matrix.mul_assoc, ← α.sqrtMatrix_mul_self]
  have hs : psdSqrt ((payoff α (P * P))⁻¹ • (B * B)) = (Real.sqrt (payoff α (P * P)))⁻¹ • B := by
    apply CFC.sqrt_unique
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt hp.le]
    · exact (hB.smul (inv_nonneg.mpr (Real.sqrt_nonneg _))).nonneg
  rw [State.squaredFidelity_eq_traceNorm_sqrtMatrix_mul_sqrtMatrix_sq,
    traceNorm, hgram, hs, Matrix.trace_smul, Complex.smul_re, smul_eq_mul,
    hBt, mul_pow, inv_pow, Real.sq_sqrt hp.le, div_eq_inv_mul]

/-- Condition on a successful projective measurement, retaining its exact overlap. -/
theorem exists_projected_state_exact (α : State X) (P : CMatrix X) (hP : 0 ≤ P)
    (hPP : P * P = P) (hp : 0 < payoff α P) :
    ∃ ξ : State X, P * ξ.matrix * P = ξ.matrix ∧ ξ.squaredFidelity α = payoff α P := by
  obtain ⟨ξ, hξ, hf⟩ := exists_filtered_state_exact α P hP (by rwa [hPP])
  rw [hPP] at hξ hf
  refine ⟨ξ, ?_, hf.trans (by field_simp)⟩
  rw [hξ, Matrix.mul_smul, Matrix.smul_mul]
  simp only [← Matrix.mul_assoc, hPP]
  rw [Matrix.mul_assoc, hPP]

/-- The normalized compression lies in the closed purified-distance ball. -/
theorem exists_projected_state (α : State X) (P : CMatrix X) (hP : 0 ≤ P)
    (hPP : P * P = P) (hp : 0 < payoff α P) :
    ∃ ξ : State X, P * ξ.matrix * P = ξ.matrix ∧
      ξ.purifiedDistance α ≤ Real.sqrt (1 - payoff α P) := by
  obtain ⟨ξ, hξ, hf⟩ := exists_projected_state_exact α P hP hPP hp
  exact ⟨ξ, hξ, le_of_eq (by rw [State.purifiedDistance_eq, hf])⟩

end Decoupling.Converse
