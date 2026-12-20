import Decoupling.Representation.FiniteDecoder

/-! Regression checks for the full register decoder and its finite realization. -/

open scoped MatrixOrder ComplexOrder
open Matrix QIT QIT.TensorPower Decoupling.Achievability

namespace Decoupling.Representation

-- If the occupied representation already fits, nothing is rejected.
example {G X : Type} [Group G] [Fintype X] [DecidableEq X]
    (L : G →* Matrix.unitaryGroup X ℂ) : decoderProjection L L = 1 := by
  simpa using intertwiner_fixes_decoderProjection L L 1 (fun _ ↦ by simp)

-- Zero successful compression leaves exactly the fallback channel.
example {G X Y Z K : Type} [Group G] [Fintype G] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K] [Fintype Z] [DecidableEq Z]
    (W : G →* Matrix.unitaryGroup Y ℂ)
    (E : Matrix Z Y ℂ) (he : Eᴴ * E = 1) (τ : State Z) (σ : State X) :
    (decoderChannel W (0 : Matrix (Y × K) X ℂ) (by simp) E he τ).applyState σ = τ := by
  apply State.ext
  change (decoderChannel W (0 : Matrix (Y × K) X ℂ) (by simp) E he τ).map σ.matrix = τ.matrix
  rw [decoderChannel_apply]
  simp [decodedSuccess, decoderShuffle, σ.trace_eq_one, show partialTraceB (0 : CMatrix (Y × K)) = 0 by ext; simp [partialTraceB]]

variable {r s h : ℕ} {D : Mat r} {C : PolarControl r} {p : ℝ}
  {R : Type} [Fintype R] [DecidableEq R]

-- Realize the support-space target without a larger ambient space.
example (hr : 2 ≤ r) (hh : 1 ≤ h) (hs : 1 ≤ s) (hD : D.PosSemidef)
    (ht : (D * D).trace = 1) (F : FiniteControl r (s+h) s D C p)
    (τ : State (Word r (s+h))) (ω : State (Word r s × R))
    (hω : ω.marginalA.matrix = tensorPowMatrixPi (D * D) s) :
    traceNorm (((finiteDecoder F 1 (by simp) τ).prod (Channel.idChannel R)).map
        (finiteOutput (cutControl (s+h) h F.x) F.g ω) -
      Matrix.kronecker (tensorPowMatrixPi (D * D) (s+h)) ω.marginalB.matrix) ≤
      2 * occupiedFailure h D C ω + 4 * Real.sqrt (F.cutMass h) := by
  simpa only [Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one] using
    finiteDecoder_cut_error_le hr hh hs hD ht F 1 (by simp) τ ω hω

#print axioms decoderMaps
#print axioms DecoderLabel
#print axioms maximalDecoder
#print axioms decoderProjection
#print axioms decoderProjection_le_one
#print axioms decoderProjection_idempotent
#print axioms intertwiner_fixes_decoderProjection
#print axioms maximalDecoder_intertwines
#print axioms decoderProjection_commute
#print axioms amplified_intertwiner_fixes_decoderProjection
#print axioms liftDecoder
#print axioms liftDecoder_gram
#print axioms liftDecoder_compl
#print axioms liftDecoder_contraction
#print axioms liftDecoder_failure_trace
#print axioms liftDecoder_intertwines
#print axioms decoderFallback
#print axioms decoderFallback_cp
#print axioms decoderFallback_apply
#print axioms decoderChannel
#print axioms decoderChannel_reference
#print axioms decoderChannel_apply
#print axioms decoderExtension_contraction
#print axioms decoderChannel_isometry
#print axioms decoderTarget
#print axioms occupiedShift
#print axioms occupiedJoint
#print axioms omegaMat_pos
#print axioms occupiedInput
#print axioms OccupiedLabel
#print axioms occupiedDecoder
#print axioms occupiedProjection
#print axioms occupiedFailure
#print axioms occupiedSuccess
#print axioms occupiedDecoder_error_le
#print axioms vacancyDecoder
#print axioms vacancyDecoder_gram
#print axioms vacancyDecoder_contraction
#print axioms occupiedChannel
#print axioms occupiedChannel_error_le
#print axioms finiteOutput_eq_embedded
#print axioms finiteDecoder
#print axioms finiteDecoder_agreement
#print axioms finiteDecoder_cut_error_le

end Decoupling.Representation
