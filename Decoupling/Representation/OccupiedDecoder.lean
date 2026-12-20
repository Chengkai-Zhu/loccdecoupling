import Decoupling.Representation.DecoderLift
import Decoupling.Achievability.Cancellation

/-!
# The maximal decoder on the occupied register

This specializes the representation decoder and the collective test expansion
to the actual finite matrices of the controlled rotation. The only state
constraint on the retained sites is their prescribed marginal. No assumption
on the reference or on its correlation with failure is needed.
-/

open scoped ComplexOrder MatrixOrder
open QIT QIT.TensorPower Matrix Decoupling.Achievability

namespace Decoupling.Representation

noncomputable section

variable {r s h : ℕ} {R : Type} [Fintype R] [DecidableEq R]

private theorem tensorPow_trace (M : CMatrix (Fin r)) (n : ℕ) :
    (tensorPowMatrixPi M n).trace = M.trace ^ n := by
  simp only [Matrix.trace, Matrix.diag, tensorPowMatrixPi_apply]
  conv_rhs => rw [← Fintype.card_fin n, ← Finset.card_univ, ← Finset.prod_const, Fintype.prod_sum]

/-- The retained-plus-vacant IID state on the support word basis. -/
def decoderTarget (n : ℕ) (D : Mat r) (hD : D.PosSemidef) (ht : (D * D).trace = 1) :
    State (Word r n) where
  matrix := tensorPowMatrixPi (D * D) n
  pos := by
    rw [← matReindex_tensorPowerEquiv_tensorPowMatrix]
    have hh : (D * D).PosSemidef := by
      simpa only [hD.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self D
    exact WireFam.matReindex_posSemidef _ (tensorPowMatrix_posSemidef hh n)
  trace_eq_one := by rw [tensorPow_trace, ht, one_pow]

/-- The representation on the occupied register, before adjoining the retained sites. -/
def occupiedShift (s h : ℕ) (D : Mat r) (C : PolarControl r) :
    Matrix.unitaryGroup (Fin r) ℂ →* Matrix.unitaryGroup (EIndex r (s+h) s D C) ℂ :=
  let L := fun V ↦ (⟨_, shiftMatE_mem_unitaryGroup r (s+h) s D C V⟩ :
    Matrix.unitaryGroup (EIndex r (s+h) s D C) ℂ)
  have hm : ∀ V W, L (V * W) = L V * L W :=
    fun V W ↦ Subtype.ext (shiftMatE_mul r (s+h) s D C V W)
  { toFun := L
    map_mul' := hm
    map_one' := by
      apply mul_left_cancel (a := L 1)
      rw [← hm, one_mul, mul_one] }

/-- The joint representation appearing in the cancellation identity. -/
def occupiedJoint (s h : ℕ) (D : Mat r) (C : PolarControl r) :
    Matrix.unitaryGroup (Fin r) ℂ →*
      Matrix.unitaryGroup (EIndex r (s+h) s D C × Word r s) ℂ where
  toFun V := ⟨_, Matrix.kronecker_mem_unitary (occupiedShift s h D C V).2
    (diagUnitaryMatrix_mem_unitaryGroup r s V)⟩
  map_one' := by
    apply Subtype.ext
    change Matrix.kronecker (occupiedShift s h D C 1).1 (diagUnitaryMatrix r s 1) = 1
    rw [map_one, diagUnitaryMatrix_one]
    exact Matrix.one_kronecker_one
  map_mul' V W := by
    apply Subtype.ext
    change Matrix.kronecker (occupiedShift s h D C (V * W)).1 (diagUnitaryMatrix r s (V * W)) =
      Matrix.kronecker (occupiedShift s h D C V).1 (diagUnitaryMatrix r s V) *
        Matrix.kronecker (occupiedShift s h D C W).1 (diagUnitaryMatrix r s W)
    unfold Matrix.kronecker
    rw [← Matrix.mul_kronecker_mul, map_mul, diagUnitaryMatrix_mul]
    rfl

/-- The control and rotation produce a positive operator for every input. -/
theorem omegaMat_pos (h : ℕ) (D : Mat r) (C : PolarControl r) (ω : State (Word r s × R)) :
    (omegaMat r s h D C ω).PosSemidef := by
  unfold omegaMat
  dsimp only
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  exact ((Matrix.posSemidef_vecMulVec_self_star (fCoeff r (s+h) D)).kronecker ω.pos).submatrix
    (Equiv.prodAssoc (FIndex r (s+h) D) (Word r s) R)

/-- The concrete normalized state after the controlled rotation. -/
def occupiedInput (hr : 2 ≤ r) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (D : Mat r) (hD : D.PosSemidef) (ht : (D * D).trace = 1)
    (C : PolarControl r) (ω : State (Word r s × R))
    (hω : ω.marginalA.matrix = tensorPowMatrixPi (D * D) s) :
    State ((EIndex r (s+h) s D C × Word r s) × R) where
  matrix := omegaMat r s h D C ω
  pos := omegaMat_pos h D C ω
  trace_eq_one := by
    rw [← partialTraceA_trace, traceEXs_eq_omegaR hr hh hs D hD ht C ω hω,
      State.trace_eq_one]

/-- Multiplicity register discarded after a successful decode. -/
abbrev OccupiedLabel (s h : ℕ) (D : Mat r) (C : PolarControl r) :=
  DecoderLabel (occupiedShift s h D C) (diagUnitaryGroupHom r h)

/-- The local register decoder into `h` vacant sites. -/
def occupiedDecoder (s h : ℕ) (D : Mat r) (C : PolarControl r) :
    Matrix (Word r h × OccupiedLabel s h D C) (EIndex r (s+h) s D C) ℂ :=
  maximalDecoder (occupiedShift s h D C) (diagUnitaryGroupHom r h)

/-- Orthogonal projection on the decodable register subspace. -/
def occupiedProjection (s h : ℕ) (D : Mat r) (C : PolarControl r) :=
  decoderProjection (occupiedShift s h D C) (diagUnitaryGroupHom r h)

/-- Failure probability computed on the occupied register alone. -/
def occupiedFailure (h : ℕ) (D : Mat r) (C : PolarControl r) (ω : State (Word r s × R)) : ℝ :=
  (partialTraceB (partialTraceB (omegaMat r s h D C ω)) *
    (1 - occupiedProjection s h D C)).trace.re

/-- The successful output after discarding the multiplicity register and shuffling. -/
def occupiedSuccess (h : ℕ) (D : Mat r) (C : PolarControl r) (ω : State (Word r s × R)) :
    CMatrix (Word r (s+h) × R) :=
  decodedSuccess (decoderShuffle (permUnitaryWithReference r (s+h) R))
    (liftDecoder s R (occupiedDecoder s h D C)) (omegaMat r s h D C ω)

/-- Domination of the subnormalized successful branch and the full error
estimate in any ambient space, even if failure leaves the target support. -/
theorem occupiedDecoder_error_le (hr : 2 ≤ r) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (D : Mat r) (hD : D.PosSemidef) (ht : (D * D).trace = 1)
    (C : PolarControl r) (ω : State (Word r s × R))
    (hω : ω.marginalA.matrix = tensorPowMatrixPi (D * D) s)
    {Z : Type} [Fintype Z] [DecidableEq Z]
    (E : Matrix Z (Word r (s+h) × R) ℂ) (hE : Eᴴ * E = 1)
    (F : CMatrix Z) (hF : F.PosSemidef) (hf : F.trace.re = occupiedFailure h D C ω) :
    let Θ := Matrix.kronecker (tensorPowMatrixPi (D * D) (s + h)) ω.marginalB.matrix
    let σ := occupiedSuccess h D C ω
    0 ≤ σ ∧ σ ≤ Θ ∧
      traceNorm (E * σ * Eᴴ + F - E * Θ * Eᴴ) ≤ 2 * occupiedFailure h D C ω := by
  have hj : (occupiedDecoder s h D C)ᴴ * occupiedDecoder s h D C ≤ 1 :=
    decoderProjection_le_one (occupiedShift s h D C) (diagUnitaryGroupHom r h)
  refine ⟨(decodedSuccess_pos (decoderShuffle_pos _) _ (omegaMat_pos h D C ω)).nonneg, ?_⟩
  refine collective_decoding_error_le (D * D) (decoderTarget (s+h) D hD ht) rfl
    ω.marginalB (occupiedInput hr hh hs D hD ht C ω hω) (occupiedJoint s h D C)
    _ (liftDecoder_contraction s R _ hj) ?_ ?_ E hE F hF ?_ hf
  · intro V B
    exact liftDecoder_intertwines s _ V B (occupiedShift s h D C V).1
      (maximalDecoder_intertwines (occupiedShift s h D C) (diagUnitaryGroupHom r h) V)
  · intro V
    change _ = (tensorPowMatrixPi (D * D) (s+h) * tensorPowMatrixPi V.1 (s+h)).trace • _
    rw [← tensorPowMatrixPi_mul, tensorPow_trace]
    exact cancellation hr hh hs D hD ht C ω hω V
  · rw [liftDecoder_failure_trace]
    rfl

end

end Decoupling.Representation
