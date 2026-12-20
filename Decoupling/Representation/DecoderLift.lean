import Decoupling.Representation.DecoderExpansion
import Decoupling.Representation.MaximalDecoder

/-!
# Decoding into vacant sites with an untouched reference

A register decoder acts only on the occupied register. The retained sites
come first in the output word. The multiplicity label moves to the last
position for the partial trace. These permutations preserve the Gram matrix
and intertwine collective rotations with arbitrary reference coefficients.
-/

open scoped ComplexOrder MatrixOrder
open QIT Matrix Decoupling.Achievability

namespace Decoupling.Representation

noncomputable section

variable {r h s : ℕ} {X K R : Type} [Fintype X] [DecidableEq X]
  [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]

private def decoderOrder (r s h : ℕ) (K R : Type) :
    ((Fin (s + h) → Fin r) × R) × K ≃
      ((((Fin h → Fin r) × K) × (Fin s → Fin r)) × R) where
  toFun x := (((((Fin.appendEquiv s h).symm x.1.1).2, x.2),
    ((Fin.appendEquiv s h).symm x.1.1).1), x.1.2)
  invFun y := (((Fin.appendEquiv s h) (y.1.2, y.1.1.1), y.2), y.1.1.2)
  left_inv x := by
    change (((Fin.appendEquiv s h) ((Fin.appendEquiv s h).symm x.1.1), x.1.2), x.2) = x
    rw [Equiv.apply_symm_apply]
  right_inv y := by simp

/-- Apply a decoder to the occupied register and leave the retained sites
and the reference alone. Reorder the output for the final shuffle and trace. -/
def liftDecoder (s : ℕ) (R : Type) [DecidableEq R]
    (J : Matrix ((Fin h → Fin r) × K) X ℂ) :
    Matrix (((Fin (s + h) → Fin r) × R) × K) ((X × (Fin s → Fin r)) × R) ℂ :=
  (Matrix.kronecker (Matrix.kronecker J (1 : CMatrix (Fin s → Fin r))) (1 : CMatrix R)).submatrix
    (decoderOrder r s h K R) id

omit [Fintype X] [DecidableEq X] [DecidableEq K] in
theorem liftDecoder_gram (s : ℕ) (R : Type) [Fintype R] [DecidableEq R]
    (J : Matrix ((Fin h → Fin r) × K) X ℂ) :
    (liftDecoder s R J)ᴴ * liftDecoder s R J =
      Matrix.kronecker (Matrix.kronecker (Jᴴ * J) (1 : CMatrix (Fin s → Fin r)))
        (1 : CMatrix R) := by
  unfold liftDecoder Matrix.kronecker
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]

omit [Fintype X] in
private theorem tensor_compl (Y : Type) [DecidableEq Y] (P : CMatrix X) :
    1 - Matrix.kronecker P (1 : CMatrix Y) = Matrix.kronecker (1 - P) (1 : CMatrix Y) := by
  rw [← show Matrix.kronecker (1 : CMatrix X) (1 : CMatrix Y) = 1 from Matrix.one_kronecker_one]
  ext x y
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.sub_apply, sub_mul]

omit [Fintype X] [DecidableEq K] in
theorem liftDecoder_compl (s : ℕ) (R : Type) [Fintype R] [DecidableEq R]
    (J : Matrix ((Fin h → Fin r) × K) X ℂ) :
    1 - (liftDecoder s R J)ᴴ * liftDecoder s R J =
      Matrix.kronecker (Matrix.kronecker (1 - Jᴴ * J) (1 : CMatrix (Fin s → Fin r)))
        (1 : CMatrix R) := by
  rw [liftDecoder_gram, tensor_compl, tensor_compl]

omit [DecidableEq K] in
theorem liftDecoder_contraction (s : ℕ) (R : Type) [Fintype R] [DecidableEq R]
    (J : Matrix ((Fin h → Fin r) × K) X ℂ) (hJ : Jᴴ * J ≤ 1) :
    (liftDecoder s R J)ᴴ * liftDecoder s R J ≤ 1 := by
  rw [Matrix.le_iff, liftDecoder_compl]
  exact ((Matrix.le_iff.mp hJ).kronecker Matrix.PosSemidef.one).kronecker Matrix.PosSemidef.one

omit [DecidableEq K] in
theorem liftDecoder_failure_trace (J : Matrix ((Fin h → Fin r) × K) X ℂ)
    (Ω : CMatrix ((X × (Fin s → Fin r)) × R)) :
    (Ω * (1 - (liftDecoder s R J)ᴴ * liftDecoder s R J)).trace =
      (partialTraceB (partialTraceB Ω) * (1 - Jᴴ * J)).trace := by
  rw [liftDecoder_compl, trace_mul_kronecker_one_right_eq_partialTraceB,
    trace_mul_kronecker_one_right_eq_partialTraceB]

omit [Fintype K] [Fintype R] [DecidableEq R] in
private theorem ordered_collective (s h : ℕ) (V : Matrix.unitaryGroup (Fin r) ℂ) (C : CMatrix R) :
    Matrix.kronecker (Matrix.kronecker (diagUnitaryMatrix r (s+h) V) C) (1 : CMatrix K) =
      (Matrix.kronecker
        (Matrix.kronecker (Matrix.kronecker (diagUnitaryMatrix r h V) (1 : CMatrix K))
          (diagUnitaryMatrix r s V)) C).submatrix
            (decoderOrder r s h K R) (decoderOrder r s h K R) := by
  ext ⟨⟨x,i⟩,k⟩ ⟨⟨y,j⟩,l⟩
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
    decoderOrder, Equiv.coe_fn_mk, diagUnitaryMatrix_apply, Fin.appendEquiv_symm_apply,
    Fin.prod_univ_add]
  ring

omit [DecidableEq X] in
theorem liftDecoder_intertwines (s : ℕ) (J : Matrix ((Fin h → Fin r) × K) X ℂ)
    (V : Matrix.unitaryGroup (Fin r) ℂ) (C : CMatrix R) (B : CMatrix X)
    (hint : Matrix.kronecker (diagUnitaryMatrix r h V) (1 : CMatrix K) * J = J * B) :
    Matrix.kronecker (Matrix.kronecker (diagUnitaryMatrix r (s+h) V) C) (1 : CMatrix K) *
      liftDecoder s R J =
    liftDecoder s R J * Matrix.kronecker (Matrix.kronecker B (diagUnitaryMatrix r s V)) C := by
  rw [ordered_collective, liftDecoder, Matrix.submatrix_mul_equiv]
  conv_rhs =>
    rhs
    rw [← Matrix.submatrix_id_id (Matrix.kronecker _ _)]
  rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
  unfold Matrix.kronecker at *
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hint,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]

end

end Decoupling.Representation
