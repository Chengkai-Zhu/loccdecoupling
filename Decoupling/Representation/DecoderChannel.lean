import Decoupling.Representation.DecoderExpansion
import QIT.Channels.Diamond

/-!
# A trace-preserving finite decoder

On success the decoder traces out a multiplicity register, shuffles the
retained and decoded sites, and embeds the result in the ambient space.
On failure it prepares a fixed state. Complete positivity and normalization
hold on every input, including perturbations outside the ideal subspace.
-/

open scoped MatrixOrder ComplexOrder
open Matrix QIT Decoupling.Achievability

namespace Decoupling.Representation

noncomputable section

variable {X Y K Z G R : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype K] [DecidableEq K] [Fintype Z] [DecidableEq Z] [Group G] [Fintype G]
  [Fintype R] [DecidableEq R]

private def conjugationMap (J : Matrix Y X ℂ) : MatrixMap X Y :=
  MatrixMap.ofKraus (fun _ : Unit ↦ J)

private theorem conjugationMap_apply (J : Matrix Y X ℂ) (M : CMatrix X) :
    conjugationMap J M = J * M * Jᴴ := by
  simp [conjugationMap, MatrixMap.ofKraus]

private theorem conjugationMap_cp (J : Matrix Y X ℂ) :
    MatrixMap.IsCompletelyPositive (conjugationMap J) :=
  MatrixMap.ofKraus_completelyPositive _

private def shuffleMap (W : G →* Matrix.unitaryGroup Y ℂ) : MatrixMap Y Y :=
  (Fintype.card G : ℝ)⁻¹ • MatrixMap.ofKraus (fun g ↦ (W g).1)

private theorem shuffleMap_cp (W : G →* Matrix.unitaryGroup Y ℂ) :
    MatrixMap.IsCompletelyPositive (shuffleMap W) := by
  have h := MatrixMap.ofKraus_completelyPositive (fun g ↦ (W g).1)
  exact Matrix.PosSemidef.smul h
    (by positivity : 0 ≤ (Fintype.card G : ℝ)⁻¹)

private def successBranch (W : G →* Matrix.unitaryGroup Y ℂ) (J : Matrix (Y × K) X ℂ)
    (E : Matrix Z Y ℂ) : MatrixMap X Z :=
  (conjugationMap E).comp ((shuffleMap W).comp
    ((Channel.traceOutRight Y K).map.comp (conjugationMap J)))

private theorem successBranch_cp (W : G →* Matrix.unitaryGroup Y ℂ) (J : Matrix (Y × K) X ℂ)
    (E : Matrix Z Y ℂ) : MatrixMap.IsCompletelyPositive (successBranch W J E) :=
  MatrixMap.isCompletelyPositive_comp _ _ (conjugationMap_cp E)
    (MatrixMap.isCompletelyPositive_comp _ _ (shuffleMap_cp W)
      (MatrixMap.isCompletelyPositive_comp _ _ (Channel.traceOutRight Y K).completelyPositive
        (conjugationMap_cp J)))

private theorem successBranch_apply (W : G →* Matrix.unitaryGroup Y ℂ) (J : Matrix (Y × K) X ℂ)
    (E : Matrix Z Y ℂ) (M : CMatrix X) :
    successBranch W J E M = E * decodedSuccess (decoderShuffle W) J M * Eᴴ := by
  rw [successBranch, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    conjugationMap_apply, conjugationMap_apply]
  rfl

/-- The failed branch measures the complementary effect, then discards the
local input and prepares a fixed ambient state. -/
def decoderFallback (J : Matrix (Y × K) X ℂ) (τ : State Z) : MatrixMap X Z :=
  (Channel.replacer τ).map.comp (conjugationMap (psdSqrt (1 - Jᴴ * J)))

omit [DecidableEq Y] [DecidableEq K] in
theorem decoderFallback_cp (J : Matrix (Y × K) X ℂ) (τ : State Z) :
    MatrixMap.IsCompletelyPositive (decoderFallback J τ) :=
  MatrixMap.isCompletelyPositive_comp _ _ (Channel.replacer τ).completelyPositive
    (conjugationMap_cp _)

omit [DecidableEq Y] [DecidableEq K] in
theorem decoderFallback_apply (J : Matrix (Y × K) X ℂ) (hJ : Jᴴ * J ≤ 1)
    (τ : State Z) (M : CMatrix X) :
    decoderFallback J τ M = (M * (1 - Jᴴ * J)).trace • τ.matrix := by
  rw [decoderFallback, LinearMap.comp_apply, Channel.replacer_map, conjugationMap_apply,
    Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, (psdSqrt_isHermitian _).eq,
    psdSqrt_mul_self_of_posSemidef (Matrix.le_iff.mp hJ)]

/-- A finite quantum channel implementing both branches before the reference
is chosen. The fixed output on failure can be an arbitrary product state. -/
def decoderChannel (W : G →* Matrix.unitaryGroup Y ℂ) (J : Matrix (Y × K) X ℂ)
    (hJ : Jᴴ * J ≤ 1) (E : Matrix Z Y ℂ) (hE : Eᴴ * E = 1) (τ : State Z) : Channel X Z :=
  let M := successBranch W J E + decoderFallback J τ
  have hcp : MatrixMap.IsCompletelyPositive M := by
    exact Matrix.PosSemidef.add (successBranch_cp W J E) (decoderFallback_cp J τ)
  { map := M
    completelyPositive := hcp
    mapsPositive := MatrixMap.isCompletelyPositive_mapsPositive M hcp
    tracePreserving := by
      intro A
      rw [show M A = successBranch W J E A + decoderFallback J τ A from rfl,
        successBranch_apply, decoderFallback_apply _ hJ, Matrix.trace_add, Matrix.mul_assoc,
        Matrix.trace_mul_comm, Matrix.mul_assoc, hE, Matrix.mul_one,
        decodedSuccess_trace (decoderShuffle_trace W), Matrix.trace_smul, smul_eq_mul,
        τ.trace_eq_one, mul_one, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
      abel }

private def refBlock (i j : R) (M : CMatrix (X × R)) : CMatrix X :=
  Matrix.of fun x y ↦ M (x,i) (y,j)

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] in
private theorem block_conjugate (E : Matrix Y X ℂ) (M : CMatrix (X × R)) (i j : R) :
    refBlock i j (Matrix.kronecker E (1 : CMatrix R) * M *
      (Matrix.kronecker E (1 : CMatrix R))ᴴ) = E * refBlock i j M * Eᴴ := by
  ext x y
  simp [refBlock, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, apply_ite]

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] [DecidableEq K] in
private theorem block_decoded (J : Matrix (Y × K) X ℂ)
    (A : Matrix ((Y × R) × K) (X × R) ℂ)
    (ha : ∀ y k x i j, A ((y,i),k) (x,j) = J (y,k) x * (1 : CMatrix R) i j)
    (M : CMatrix (X × R)) (i j : R) :
    refBlock i j (partialTraceB (A * M * Aᴴ)) =
      partialTraceB (J * refBlock i j M * Jᴴ) := by
  ext x y
  simp [refBlock, partialTraceB, Matrix.mul_apply, ha, Matrix.one_apply,
    Fintype.sum_prod_type, apply_ite]

private theorem block_shuffle (W : G →* Matrix.unitaryGroup Y ℂ)
    (V : G →* Matrix.unitaryGroup (Y × R) ℂ)
    (hv : ∀ g, (V g).1 = Matrix.kronecker (W g).1 (1 : CMatrix R))
    (M : CMatrix (Y × R)) (i j : R) :
    refBlock i j (decoderShuffle V M) = decoderShuffle W (refBlock i j M) := by
  ext x y
  simp only [decoderShuffle, refBlock, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, hv]
  congr 1
  exact Finset.sum_congr rfl fun g _ ↦
    congrArg (fun N : CMatrix Y ↦ N x y) (block_conjugate (W g).1 M i j)

/-- Evaluation with the identity on an arbitrary reference. The second term
retains the actual reference conditional on failure. -/
theorem decoderChannel_reference (W : G →* Matrix.unitaryGroup Y ℂ)
    (J : Matrix (Y × K) X ℂ) (hJ : Jᴴ * J ≤ 1) (E : Matrix Z Y ℂ) (hE : Eᴴ * E = 1)
    (τ : State Z) (V : G →* Matrix.unitaryGroup (Y × R) ℂ)
    (hv : ∀ g, (V g).1 = Matrix.kronecker (W g).1 (1 : CMatrix R))
    (A : Matrix ((Y × R) × K) (X × R) ℂ)
    (ha : ∀ y k x i j, A ((y,i),k) (x,j) = J (y,k) x * (1 : CMatrix R) i j)
    (M : CMatrix (X × R)) :
    ((decoderChannel W J hJ E hE τ).prod (Channel.idChannel R)).map M =
      Matrix.kronecker E (1 : CMatrix R) * decodedSuccess (decoderShuffle V) A M *
        (Matrix.kronecker E (1 : CMatrix R))ᴴ +
      MatrixMap.kron (decoderFallback J τ) (Channel.idChannel R).map M := by
  ext ⟨x,i⟩ ⟨y,j⟩
  rw [Matrix.add_apply, MatrixMap.kron_idChannel_apply_slice]
  change MatrixMap.kron (successBranch W J E + decoderFallback J τ)
    (Channel.idChannel R).map M (x,i) (y,j) = _
  rw [MatrixMap.kron_idChannel_apply_slice]
  change successBranch W J E (refBlock i j M) x y + decoderFallback J τ (refBlock i j M) x y = _
  rw [successBranch_apply]
  apply congrArg (· + decoderFallback J τ (refBlock i j M) x y)
  have hb := block_conjugate E (decodedSuccess (decoderShuffle V) A M) i j
  rw [decodedSuccess, block_shuffle W V hv, block_decoded J A ha] at hb
  exact congrArg (fun N : CMatrix Z ↦ N x y) hb.symm

theorem decoderChannel_apply (W : G →* Matrix.unitaryGroup Y ℂ)
    (J : Matrix (Y × K) X ℂ) (hJ : Jᴴ * J ≤ 1) (E : Matrix Z Y ℂ) (hE : Eᴴ * E = 1)
    (τ : State Z) (M : CMatrix X) :
    (decoderChannel W J hJ E hE τ).map M =
      E * decodedSuccess (decoderShuffle W) J M * Eᴴ +
        (M * (1 - Jᴴ * J)).trace • τ.matrix := by
  change successBranch W J E M + decoderFallback J τ M = _
  rw [successBranch_apply, decoderFallback_apply J hJ]

variable {B : Type} [Fintype B] [DecidableEq B]

omit [DecidableEq Y] [DecidableEq K] in
/-- The extension by zero from the range of an isometry is contractive. -/
theorem decoderExtension_contraction (J : Matrix (Y × K) X ℂ) (hJ : Jᴴ * J ≤ 1)
    (T : Matrix B X ℂ) (ht : Tᴴ * T = 1) : (J * Tᴴ)ᴴ * (J * Tᴴ) ≤ 1 := by
  have he : T * Tᴴ ≤ 1 := by
    have hp := Matrix.posSemidef_conjTranspose_mul_self (1 - T * Tᴴ)
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, Matrix.mul_assoc T Tᴴ, ← Matrix.mul_assoc Tᴴ, ht, Matrix.one_mul,
      sub_self, sub_zero] at hp
    exact Matrix.le_iff.mpr hp
  have h := (Matrix.le_iff.mp hJ).mul_mul_conjTranspose_same T
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul] at h
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    Matrix.mul_assoc T Jᴴ]
  exact (Matrix.le_iff.mpr h).trans he

private theorem compressed_channel (W : G →* Matrix.unitaryGroup Y ℂ)
    (J : Matrix (Y × K) X ℂ) (hJ : Jᴴ * J ≤ 1) (E : Matrix Z Y ℂ) (hE : Eᴴ * E = 1)
    (τ : State Z) (T : Matrix B X ℂ) (ht : Tᴴ * T = 1) (M : CMatrix X) :
    (decoderChannel W (J * Tᴴ) (decoderExtension_contraction J hJ T ht) E hE τ).map
      (T * M * Tᴴ) = (decoderChannel W J hJ E hE τ).map M := by
  have h₁ : J * Tᴴ * (T * M * Tᴴ) * (J * Tᴴ)ᴴ = J * M * Jᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ T, ht, Matrix.one_mul]
  have h₂ : (T * M * Tᴴ * (1 - (J * Tᴴ)ᴴ * (J * Tᴴ))).trace =
      (M * (1 - Jᴴ * J)).trace := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Matrix.mul_sub M, Matrix.mul_one,
      Matrix.trace_sub, ← Matrix.mul_assoc _ (J * Tᴴ)ᴴ, Matrix.trace_mul_comm _ (J * Tᴴ),
      ← Matrix.mul_assoc, h₁, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ht,
      Matrix.mul_one, Matrix.mul_assoc, Matrix.trace_mul_comm J, Matrix.mul_assoc]
  rw [decoderChannel_apply, decoderChannel_apply, h₂, decodedSuccess, h₁, decodedSuccess]

/-- A decoder extended to a sampled control coincides exactly with the original
decoder on the isometric image, jointly with any reference. -/
theorem decoderChannel_isometry (W : G →* Matrix.unitaryGroup Y ℂ)
    (J : Matrix (Y × K) X ℂ) (hJ : Jᴴ * J ≤ 1) (E : Matrix Z Y ℂ) (hE : Eᴴ * E = 1)
    (τ : State Z) (T : Matrix B X ℂ) (ht : Tᴴ * T = 1) (M : CMatrix (X × R)) :
    ((decoderChannel W (J * Tᴴ) (decoderExtension_contraction J hJ T ht) E hE τ).prod
      (Channel.idChannel R)).map (Matrix.kronecker T (1 : CMatrix R) * M *
        (Matrix.kronecker T (1 : CMatrix R))ᴴ) =
    ((decoderChannel W J hJ E hE τ).prod (Channel.idChannel R)).map M := by
  ext ⟨x,i⟩ ⟨y,j⟩
  unfold Channel.prod
  dsimp only
  rw [MatrixMap.kron_idChannel_apply_slice, MatrixMap.kron_idChannel_apply_slice]
  have h := compressed_channel W J hJ E hE τ T ht (refBlock i j M)
  rw [← block_conjugate] at h
  exact congrArg (fun N : CMatrix Z ↦ N x y) h

end

end Decoupling.Representation
