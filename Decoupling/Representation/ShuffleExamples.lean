import Decoupling.Representation.ShuffleTransfer
import Decoupling.Representation.ShuffleSupport

/-! Checks for shared randomness, the support embedding, and message transfer. -/

open scoped MatrixOrder ComplexOrder
open QIT Matrix Decoupling.LOCC Decoupling.Achievability

namespace Decoupling.Representation

-- One branch of joint classical randomness implements the identity.
example {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (M : CMatrix (A × B)) :
    (sharedShuffle (fun _ : Unit ↦ (1 : Matrix.unitaryGroup A ℂ))
      (fun _ : Unit ↦ (1 : Matrix.unitaryGroup B ℂ))).map M = M := by
  rw [sharedShuffle_apply]
  simp [Matrix.kronecker]

-- Failure discards even an off-diagonal input block on Bob's side.
example {Y B : Type} [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y]
    (T : Matrix (Fin 2 × Y) B ℂ) (ht : Tᴴ * T = 1)
    (β : State B) (hf : ∀ y b, T (1,y) b = 0) (M : CMatrix Y) (hm : M.trace = 0) :
    (unpackMessage T ht β).map (Matrix.kronecker (flagState (1 : Fin 2)).matrix M) = 0 := by
  rw [unpackMessage_discards T ht β 1 hf, hm, zero_smul]

-- If the success contraction vanishes, the full transfer is exactly a
-- replacement on all matrices, including off-diagonal reference blocks.
example (t : ℕ) (α : State (Fin 2)) (β : State (BellHalf t × Fin 2)) :
    ∃ Q : Channel (Fin 2 × Fin 2) (Fin 2 × (BellHalf t × Fin 2)), BellRealizable t Q ∧
      ∀ M, Q.map M = M.trace • (α.prod β).matrix := by
  let J : Matrix ((BellHalf t × Fin 2) × Unit) (Fin 2) ℂ := 0
  have hz : movedDecoder (Fin 2) J = 0 := by
    ext i j
    simp [J, movedDecoder]
  obtain ⟨Q,hq,hQ⟩ := exists_classicalTransfer (Y := Fin 2) (t := t) 1 (by simp) J
    (by simp [J]) α β (1 : CMatrix (Fin 2 × Fin 2)) (by simp)
    (1 : CMatrix (Fin 2 × (BellHalf t × Fin 2))) (by simp) 0 (by simp [hz])
  refine ⟨Q,hq,fun M ↦ ?_⟩
  have hp : partialTraceB (0 : CMatrix ((Fin 2 × (BellHalf t × Fin 2)) × Unit)) = 0 := by
    ext i j
    simp [partialTraceB]
  simpa [hp] using hQ M

#print axioms sharedChoice
#print axioms sharedChoice_cost
#print axioms sharedChoice_apply
#print axioms sharedShuffle
#print axioms sharedShuffle_free
#print axioms sharedShuffle_apply
#print axioms sharedShuffle_reference
#print axioms decodeTransfer_shuffle
#print axioms physicalSupport
#print axioms physicalSupport_apply
#print axioms physicalSupport_isometry
#print axioms physicalSupport_target
#print axioms physicalPermutation
#print axioms physicalSupport_intertwines
#print axioms physicalShuffle_free
#print axioms physicalShuffle_supported
#print axioms localDecode
#print axioms localDecode_apply
#print axioms unpackMessage
#print axioms unpackMessage_apply
#print axioms unpackMessage_recovers
#print axioms flagState
#print axioms unpackMessage_discards
#print axioms movedDecoder
#print axioms move_decode_branches
#print axioms transferChannel
#print axioms transferChannel_cost
#print axioms transferChannel_apply
#print axioms unpack_moved_success
#print axioms exists_decodeInstrument
#print axioms decoderFailure_realizable
#print axioms move_decode_success
#print axioms exists_classicalTransfer
#print axioms decoder_present

end Decoupling.Representation

/-! A classical bit selects one of two continuations with the same Bell cap. -/

namespace Decoupling.LOCC

variable {X Y Z A B : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

example (t : ℕ) (M : FiniteInstrument X Z Bool)
    (Φ : Bool → Channel (Z × Y) (A × B)) (hΦ : ∀ i, BellRealizable t (Φ i)) :
    ∃ Ψ : Channel (X × Y) (A × B), BellRealizable t Ψ ∧ ∀ N : CMatrix (X × Y),
      Ψ.map N =
        (Φ true).map (MatrixMap.kron (M.branch true) (Channel.idChannel Y).map N) +
        (Φ false).map (MatrixMap.kron (M.branch false) (Channel.idChannel Y).map N) := by
  simpa only [Fintype.sum_bool] using BellRealizable.aliceInstrument M Φ hΦ

example (M : FiniteInstrument X Z Bool) (U : Bool → Channel Z A)
    (V : Bool → Channel Y B) :
    ∃ Ψ : Channel (X × Y) (A × B), BellRealizable 0 Ψ ∧ ∀ N : CMatrix (X × Y),
      Ψ.map N = ∑ i, ((U i).prod (V i)).map
        (MatrixMap.kron (M.branch i) (Channel.idChannel Y).map N) :=
  BellRealizable.aliceInstrument M _ fun i ↦ BellRealizable.localChannels (U i) (V i)

#print axioms BellRealizable.aliceInstrument

end Decoupling.LOCC
