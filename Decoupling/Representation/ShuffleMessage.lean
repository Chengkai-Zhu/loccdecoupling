import Decoupling.Representation.DecoderChannel
import Decoupling.Representation.ShuffleLOCC

/-!
# Message passing for the local decoder

Alice's failed branch sends a reserved message outside the coherent data
subspace. Bob unpacks the data isometrically and replaces his output on
the orthogonal complement. Both local maps are channels on their entire
input space. No measurement of the sampled control label is used.
-/

open scoped MatrixOrder ComplexOrder
open QIT Matrix Decoupling.LOCC Decoupling.Achievability

namespace Decoupling.Representation

noncomputable section

variable {X A B Y K L : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y]
  [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

/-- Local success operation with a completely specified fallback. -/
def localDecode (J : Matrix (A × K) X ℂ) (hJ : Jᴴ * J ≤ 1) (τ : State A) : Channel X A :=
  decoderChannel (1 : Unit →* Matrix.unitaryGroup A ℂ) J hJ 1 (by simp) τ

theorem localDecode_apply (J : Matrix (A × K) X ℂ) (hJ : Jᴴ * J ≤ 1)
    (τ : State A) (M : CMatrix X) :
    (localDecode J hJ τ).map M = partialTraceB (J * M * Jᴴ) +
      (M * (1 - Jᴴ * J)).trace • τ.matrix := by
  rw [localDecode, decoderChannel_apply]
  simp [decodedSuccess, decoderShuffle]

private def unpackMatrix (T : Matrix Y B ℂ) : Matrix (B × Unit) Y ℂ :=
  Tᴴ.submatrix Prod.fst id

omit [Fintype Y] [DecidableEq B] [DecidableEq Y] in
private theorem unpack_gram (T : Matrix Y B ℂ) :
    (unpackMatrix T)ᴴ * unpackMatrix T = T * Tᴴ := by
  ext i j
  simp [unpackMatrix, Matrix.mul_apply, Fintype.sum_prod_type]

private theorem unpack_le (T : Matrix Y B ℂ) (ht : Tᴴ * T = 1) :
    (unpackMatrix T)ᴴ * unpackMatrix T ≤ 1 := by
  rw [unpack_gram]
  have hp := Matrix.posSemidef_conjTranspose_mul_self (1 - T * Tᴴ)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one, Matrix.mul_assoc T Tᴴ, ← Matrix.mul_assoc Tᴴ, ht, Matrix.one_mul,
    sub_self, sub_zero] at hp
  exact Matrix.le_iff.mpr hp

/-- Decode the transmitted subspace and discard any leakage. -/
def unpackMessage (T : Matrix Y B ℂ) (ht : Tᴴ * T = 1) (β : State B) : Channel Y B :=
  localDecode _ (unpack_le T ht) β

theorem unpackMessage_apply (T : Matrix Y B ℂ) (ht : Tᴴ * T = 1)
    (β : State B) (M : CMatrix Y) :
    (unpackMessage T ht β).map M =
      Tᴴ * M * T + (M.trace - (Tᴴ * M * T).trace) • β.matrix := by
  rw [unpackMessage, localDecode_apply, unpack_gram, Matrix.mul_sub, Matrix.mul_one,
    Matrix.trace_sub, ← Matrix.mul_assoc M, Matrix.trace_mul_comm _ Tᴴ,
    ← Matrix.mul_assoc Tᴴ]
  congr 1
  ext i j
  simp [partialTraceB, unpackMatrix, Matrix.mul_apply]

theorem unpackMessage_recovers (T : Matrix Y B ℂ) (ht : Tᴴ * T = 1)
    (β : State B) (M : CMatrix B) :
    (unpackMessage T ht β).map (T * M * Tᴴ) = M := by
  have he : Tᴴ * (T * M * Tᴴ) * T = M := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ T, ht, Matrix.one_mul, Matrix.mul_one]
  rw [unpackMessage_apply, he, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    ht, Matrix.mul_one, sub_self, zero_smul, add_zero]

/-- Density matrix of the classical failure letter. -/
def flagState (f : L) : State L where
  matrix := rankOneMatrix (Pi.single f 1)
  pos := rankOneMatrix_pos _
  trace_eq_one := by simp [dotProduct, Pi.single_apply]

theorem unpackMessage_discards (T : Matrix (L × Y) B ℂ) (ht : Tᴴ * T = 1)
    (β : State B) (f : L) (hf : ∀ y b, T (f,y) b = 0) (M : CMatrix Y) :
    (unpackMessage T ht β).map (Matrix.kronecker (flagState f).matrix M) =
      M.trace • β.matrix := by
  have hz : Matrix.kronecker (flagState f).matrix M * T = 0 := by
    ext ⟨i,j⟩ b
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker, flagState,
      Pi.single_apply, apply_ite, ite_mul, hf]
  rw [unpackMessage_apply, Matrix.mul_assoc, hz, Matrix.mul_zero, Matrix.trace_zero,
    sub_zero, zero_add]
  unfold Matrix.kronecker
  rw [Matrix.trace_kronecker, State.trace_eq_one, one_mul]

/-- The success operator after transferring the message and regrouping Bob's wires. -/
def movedDecoder (Y : Type) [DecidableEq Y] (J : Matrix ((L × A) × K) X ℂ) :
    Matrix ((A × (L × Y)) × K) (X × Y) ℂ :=
  Matrix.of fun i j ↦ J ((i.1.2.1,i.1.1),i.2) j.1 * (1 : CMatrix Y) i.1.2.2 j.2

omit [Fintype A] [Fintype L] [DecidableEq A] [DecidableEq L] [DecidableEq X] [DecidableEq K] in
private theorem moved_block (J : Matrix ((L × A) × K) X ℂ)
    (M : CMatrix (X × Y)) (a a' : A) (l l' : L) (y y' : Y) :
    partialTraceB (movedDecoder Y J * M * (movedDecoder Y J)ᴴ) (a,l,y) (a',l',y') =
    partialTraceB (J * (Matrix.of fun x x' ↦ M (x,y) (x',y')) * Jᴴ) (l,a) (l',a') := by
  simp [partialTraceB, movedDecoder, Matrix.mul_apply, Matrix.one_apply,
    Fintype.sum_prod_type, apply_ite]

/-- After the move, the two branches consist of the coherent success operation
and a factorized Alice output with an orthogonal failure letter on Bob's side. -/
theorem move_decode_branches (J : Matrix ((L × A) × K) X ℂ) (hj : Jᴴ * J ≤ 1)
    (α : State A) (f : L) (M : CMatrix (X × Y)) :
    ∃ N : CMatrix Y,
    (Channel.reindex (moveMessage L A Y)).map
      (((localDecode J hj ((flagState f).prod α)).prod (Channel.idChannel Y)).map M) =
      partialTraceB (movedDecoder Y J * M * (movedDecoder Y J)ᴴ) +
        Matrix.kronecker α.matrix (Matrix.kronecker (flagState f).matrix N) := by
  let block (y y' : Y) : CMatrix X := Matrix.of fun i j ↦ M (i,y) (j,y')
  refine ⟨Matrix.of fun y y' ↦ (block y y' * (1 - Jᴴ * J)).trace, ?_⟩
  ext ⟨a,l,y⟩ ⟨a',l',y'⟩
  rw [reindex_map_apply]
  change MatrixMap.kron (localDecode J hj ((flagState f).prod α)).map
    (Channel.idChannel Y).map M ((l,a),y) ((l',a'),y') = _
  rw [MatrixMap.kron_idChannel_apply_slice]
  change (localDecode J hj ((flagState f).prod α)).map (block y y') (l,a) (l',a') = _
  rw [localDecode_apply, Matrix.add_apply, Matrix.add_apply, moved_block]
  apply congrArg (partialTraceB (J * block y y' * Jᴴ) (l,a) (l',a') + ·)
  simp only [State.prod, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply]
  ring

end

end Decoupling.Representation
