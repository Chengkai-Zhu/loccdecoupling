import Decoupling.Representation.OccupiedChannel
import Decoupling.Achievability.FiniteCutError

/-!
# The finite control and decoder

The sampled control reproduces the full rotated state after embedding the
occupied register by `TE`. The decoder is extended by zero off that range and
uses the same fixed fallback on its full failure space. This gives a channel
on all finite inputs and permits the cutoff estimate by contractivity.
-/

open scoped MatrixOrder ComplexOrder
open QIT QIT.TensorPower Matrix Decoupling.Achievability

namespace Decoupling.Representation

noncomputable section

variable {X Y S R Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R] [Fintype Z] [DecidableEq Z]

private def spectator (S R : Type) [DecidableEq S] [DecidableEq R] (T : Matrix Y X ℂ) :=
  Matrix.kronecker (Matrix.kronecker T (1 : CMatrix S)) (1 : CMatrix R)

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
private theorem spectator_assoc (S R : Type) [DecidableEq S] [DecidableEq R] (T : Matrix Y X ℂ) :
    spectator S R T = (Matrix.kronecker T (1 : CMatrix (S × R))).submatrix
      (Equiv.prodAssoc Y S R) (Equiv.prodAssoc X S R) := by
  rw [← show Matrix.kronecker (1 : CMatrix S) (1 : CMatrix R) = 1 from
    Matrix.one_kronecker_one]
  ext ⟨⟨i,j⟩,k⟩ ⟨⟨l,m⟩,n⟩
  simp only [spectator, Matrix.kronecker, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Equiv.prodAssoc_apply, mul_assoc]

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] in
private theorem packet_transport (T : Matrix Y X ℂ) (A : CMatrix X) (M : CMatrix (S × R)) :
    Matrix.reindex (Equiv.prodAssoc Y S R).symm (Equiv.prodAssoc Y S R).symm
      (Matrix.kronecker (T * A * Tᴴ) M) =
    spectator S R T *
      Matrix.reindex (Equiv.prodAssoc X S R).symm (Equiv.prodAssoc X S R).symm
        (Matrix.kronecker A M) * (spectator S R T)ᴴ := by
  rw [spectator_assoc, Matrix.reindex_apply, Matrix.reindex_apply, Equiv.symm_symm,
    Equiv.symm_symm, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]
  unfold Matrix.kronecker
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

variable {r s h : ℕ} {D : Mat r} {C : PolarControl r} {p : ℝ}

/-- Exact identity of the full reference-valued outputs of the ideal and
sampled controls. Only the rectangular intertwining relation is needed. -/
theorem finiteOutput_eq_embedded (F : FiniteControl r (s+h) s D C p)
    (ω : State (Word r s × R)) :
    let T := Matrix.kronecker (Matrix.kronecker F.TE (1 : CMatrix (Word r s))) (1 : CMatrix R)
    finiteOutput F.x F.g ω = T * omegaMat r s h D C ω * Tᴴ := by
  let A := rankOneMatrix (fCoeff r (s+h) D)
  let U := Matrix.kronecker (finiteGate s F.x) (1 : CMatrix R)
  let W := Matrix.kronecker (Wmat r (s+h) s D C) (1 : CMatrix R)
  let T := spectator (Word r s) R F.TE
  let B := spectator (Word r s) R F.TF
  let M := Matrix.reindex (Equiv.prodAssoc (FIndex r (s+h) D) (Word r s) R).symm
    (Equiv.prodAssoc (FIndex r (s+h) D) (Word r s) R).symm (Matrix.kronecker A ω.matrix)
  have hp : F.g.state.matrix = F.TF * A * F.TFᴴ := by
    rw [PureVector.state_matrix, F.packet, rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose]
  have he : U * B = T * W := by
    have hi := F.intertwine
    unfold U B T W spectator
    unfold Matrix.kronecker at *
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hi]
  unfold finiteOutput
  dsimp only
  rw [hp, packet_transport]
  change U * (B * M * Bᴴ) * Uᴴ = T * (W * M * Wᴴ) * Tᴴ
  calc
    _ = (U * B) * M * (U * B)ᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [he, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

private theorem sampled_isometry (F : FiniteControl r (s+h) s D C p) :
    (Matrix.kronecker F.TE (1 : CMatrix (Word r s)))ᴴ *
      Matrix.kronecker F.TE (1 : CMatrix (Word r s)) = 1 := by
  unfold Matrix.kronecker
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    F.isometryE, Matrix.one_mul, Matrix.one_kronecker_one]

/-- The sampled decoder is trace preserving on the full control space. -/
def finiteDecoder (F : FiniteControl r (s+h) s D C p)
    (E : Matrix Z (Word r (s+h)) ℂ) (hE : Eᴴ * E = 1) (τ : State Z) :
    Channel (Fin F.M × Word r s) Z :=
  let J := vacancyDecoder s (occupiedDecoder s h D C)
  let T := Matrix.kronecker F.TE (1 : CMatrix (Word r s))
  decoderChannel (permUnitaryGroupHom (Fin r) (s+h)) (J * Tᴴ)
    (decoderExtension_contraction J (vacancyDecoder_contraction s _
      (decoderProjection_le_one (occupiedShift s h D C) (diagUnitaryGroupHom r h)))
        T (sampled_isometry F)) E hE τ

/-- Exact decoding agreement on the finite control, before truncation. -/
theorem finiteDecoder_agreement (F : FiniteControl r (s+h) s D C p)
    (E : Matrix Z (Word r (s+h)) ℂ) (hE : Eᴴ * E = 1) (τ : State Z)
    (ω : State (Word r s × R)) :
    ((finiteDecoder F E hE τ).prod (Channel.idChannel R)).map (finiteOutput F.x F.g ω) =
      ((occupiedChannel s h D C E hE τ).prod (Channel.idChannel R)).map
        (omegaMat r s h D C ω) := by
  rw [finiteOutput_eq_embedded]
  exact decoderChannel_isometry (permUnitaryGroupHom (Fin r) (s+h))
    (vacancyDecoder s (occupiedDecoder s h D C))
    (vacancyDecoder_contraction s _
      (decoderProjection_le_one (occupiedShift s h D C) (diagUnitaryGroupHom r h))) E hE τ
    (Matrix.kronecker F.TE (1 : CMatrix (Word r s))) (sampled_isometry F) _

/-- Decoding and truncation contributions to Eq. `sm:eq:power`. The channel
is independent of the reference and of the input extension. -/
theorem finiteDecoder_cut_error_le (hr : 2 ≤ r) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (hD : D.PosSemidef) (ht : (D * D).trace = 1)
    (F : FiniteControl r (s+h) s D C p)
    (E : Matrix Z (Word r (s+h)) ℂ) (hE : Eᴴ * E = 1) (τ : State Z)
    (ω : State (Word r s × R)) (hω : ω.marginalA.matrix = tensorPowMatrixPi (D * D) s) :
    traceNorm (((finiteDecoder F E hE τ).prod (Channel.idChannel R)).map
        (finiteOutput (cutControl (s+h) h F.x) F.g ω) -
      Matrix.kronecker (E * tensorPowMatrixPi (D * D) (s+h) * Eᴴ) ω.marginalB.matrix) ≤
      2 * occupiedFailure h D C ω + 4 * Real.sqrt (F.cutMass h) := by
  let Φ := (finiteDecoder F E hE τ).prod (Channel.idChannel R)
  have hcut := F.decoded_cut_error h ω Φ
  have hid := occupiedChannel_error_le hr hh hs D hD ht C E hE τ ω hω
  rw [← finiteDecoder_agreement F] at hid
  rw [← sub_add_sub_cancel _ (Φ.map (finiteOutput F.x F.g ω)), add_comm (2 * _)]
  exact (traceNorm_add_le _ _).trans (add_le_add hcut hid)

end

end Decoupling.Representation
