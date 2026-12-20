import Decoupling.Representation.OccupiedDecoder
import Decoupling.Representation.DecoderChannel

/-!
# The occupied-register decoder as a quantum channel

The single channel is defined before the reference and input. Only the
occupied register is decoded. The retained sites are placed first in the
output word. Failure discards the input and produces a fixed ambient state.
-/

open scoped MatrixOrder ComplexOrder
open Matrix QIT QIT.TensorPower Decoupling.Achievability

namespace Decoupling.Representation

noncomputable section

variable {r s h : ℕ} {X K R Z : Type} [Fintype X] [DecidableEq X]
  [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R] [Fintype Z] [DecidableEq Z]

private def vacancyOrder (r s h : ℕ) (K : Type) :
    (Word r (s + h) × K) ≃ ((Word r h × K) × Word r s) where
  toFun x := ((((Fin.appendEquiv s h).symm x.1).2, x.2), ((Fin.appendEquiv s h).symm x.1).1)
  invFun y := ((Fin.appendEquiv s h) (y.2, y.1.1), y.1.2)
  left_inv x := by
    change ((Fin.appendEquiv s h) ((Fin.appendEquiv s h).symm x.1), x.2) = x
    rw [Equiv.apply_symm_apply]
  right_inv y := by simp

/-- Apply the register decoder and place its output after the retained sites. -/
def vacancyDecoder (s : ℕ) (J : Matrix (Word r h × K) X ℂ) :
    Matrix (Word r (s+h) × K) (X × Word r s) ℂ :=
  (Matrix.kronecker J (1 : CMatrix (Word r s))).submatrix (vacancyOrder r s h K) id

omit [Fintype X] [DecidableEq X] [DecidableEq K] in
theorem vacancyDecoder_gram (s : ℕ) (J : Matrix (Word r h × K) X ℂ) :
    (vacancyDecoder s J)ᴴ * vacancyDecoder s J =
      Matrix.kronecker (Jᴴ * J) (1 : CMatrix (Word r s)) := by
  unfold vacancyDecoder Matrix.kronecker
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

omit [DecidableEq K] in
theorem vacancyDecoder_contraction (s : ℕ) (J : Matrix (Word r h × K) X ℂ) (hJ : Jᴴ * J ≤ 1) :
    (vacancyDecoder s J)ᴴ * vacancyDecoder s J ≤ 1 := by
  rw [vacancyDecoder_gram, Matrix.le_iff]
  have he : 1 - Matrix.kronecker (Jᴴ * J) (1 : CMatrix (Word r s)) =
      Matrix.kronecker (1 - Jᴴ * J) (1 : CMatrix (Word r s)) := by
    rw [← show Matrix.kronecker (1 : CMatrix X) (1 : CMatrix (Word r s)) = 1 from
      Matrix.one_kronecker_one]
    ext x y
    simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.sub_apply, sub_mul]
  rw [he]
  exact (Matrix.le_iff.mp hJ).kronecker Matrix.PosSemidef.one

/-- A decoder with a physical embedding and a fixed fallback. Neither depends
on the reference. An arbitrary fallback is permitted by the analytic bound. -/
def occupiedChannel (s h : ℕ) (D : Mat r) (C : PolarControl r)
    (E : Matrix Z (Word r (s+h)) ℂ) (hE : Eᴴ * E = 1) (τ : State Z) :
    Channel (EIndex r (s+h) s D C × Word r s) Z :=
  decoderChannel (permUnitaryGroupHom (Fin r) (s+h))
    (vacancyDecoder s (occupiedDecoder s h D C))
    (vacancyDecoder_contraction s _
      (decoderProjection_le_one (occupiedShift s h D C) (diagUnitaryGroupHom r h)))
    E hE τ

omit [Fintype X] [DecidableEq Z] in
private theorem isometry_ref (E : Matrix Z X ℂ) (hE : Eᴴ * E = 1) (R : Type)
    [Fintype R] [DecidableEq R] :
    (Matrix.kronecker E (1 : CMatrix R))ᴴ * Matrix.kronecker E (1 : CMatrix R) = 1 := by
  unfold Matrix.kronecker
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, hE, Matrix.one_mul, Matrix.one_kronecker_one]

omit [DecidableEq K] [DecidableEq Z] in
private theorem failure_mass {Y : Type} [Fintype Y] [DecidableEq Y]
    (Ω : State X) (J : Matrix (Y × K) X ℂ)
    {S : CMatrix Y → CMatrix Y} (hS : ∀ A, (S A).trace = A.trace)
    (E : Matrix Z Y ℂ) (hE : Eᴴ * E = 1) (F : CMatrix Z)
    (ht : (E * decodedSuccess S J Ω.matrix * Eᴴ + F).trace = Ω.matrix.trace) :
    F.trace = (Ω.matrix * (1 - Jᴴ * J)).trace := by
  rw [Matrix.trace_add, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hE,
    Matrix.mul_one, decodedSuccess_trace hS] at ht
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, ← ht]
  abel

/-- Full trace-norm estimate with no hypotheses on success or failure.
The fallback state may have support outside the support of the target. -/
theorem occupiedChannel_error_le (hr : 2 ≤ r) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (D : Mat r) (hD : D.PosSemidef) (ht : (D * D).trace = 1)
    (C : PolarControl r) (E : Matrix Z (Word r (s+h)) ℂ) (hE : Eᴴ * E = 1)
    (τ : State Z) (ω : State (Word r s × R))
    (hω : ω.marginalA.matrix = tensorPowMatrixPi (D * D) s) :
    traceNorm (((occupiedChannel s h D C E hE τ).prod (Channel.idChannel R)).map
        (omegaMat r s h D C ω) -
      Matrix.kronecker (E * tensorPowMatrixPi (D * D) (s+h) * Eᴴ) ω.marginalB.matrix) ≤
      2 * occupiedFailure h D C ω := by
  let J := occupiedDecoder s h D C
  let A := vacancyDecoder s J
  let V := permUnitaryWithReference r (s+h) R
  let L := Matrix.kronecker E (1 : CMatrix R)
  let Ω := occupiedInput hr hh hs D hD ht C ω hω
  let B := MatrixMap.kron (decoderFallback A τ) (Channel.idChannel R).map
  have hL := isometry_ref E hE R
  have hJ : Jᴴ * J ≤ 1 :=
    decoderProjection_le_one (occupiedShift s h D C) (diagUnitaryGroupHom r h)
  have he : ((occupiedChannel s h D C E hE τ).prod (Channel.idChannel R)).map
      (omegaMat r s h D C ω) =
      L * occupiedSuccess h D C ω * Lᴴ + B Ω.matrix :=
    decoderChannel_reference (permUnitaryGroupHom (Fin r) (s+h)) A
      (vacancyDecoder_contraction s J hJ) E hE τ V (fun _ ↦ rfl)
      (liftDecoder s R J) (fun _ _ _ _ _ ↦ rfl) Ω.matrix
  have hf : (B Ω.matrix).PosSemidef := MatrixMap.isCompletelyPositive_mapsPositive B
    (MatrixMap.isCompletelyPositive_kron _ _ (decoderFallback_cp A τ)
      (Channel.idChannel R).completelyPositive) _ Ω.pos
  have hm : (B Ω.matrix).trace.re = occupiedFailure h D C ω := by
    have ht' := ((occupiedChannel s h D C E hE τ).prod (Channel.idChannel R)).tracePreserving
      (omegaMat r s h D C ω)
    rw [he] at ht'
    have hm' := failure_mass Ω (liftDecoder s R J) (decoderShuffle_trace V) L hL _ ht'
    rw [liftDecoder_failure_trace] at hm'
    exact congrArg Complex.re hm'
  have hmain := (occupiedDecoder_error_le hr hh hs D hD ht C ω hω L hL _ hf hm).2.2
  have he' : L * Matrix.kronecker (tensorPowMatrixPi (D * D) (s+h)) ω.marginalB.matrix * Lᴴ =
      Matrix.kronecker (E * tensorPowMatrixPi (D * D) (s+h) * Eᴴ) ω.marginalB.matrix := by
    unfold L Matrix.kronecker
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [he, ← he']
  exact hmain

end

end Decoupling.Representation
