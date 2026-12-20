import Decoupling.Representation.ShuffleWiring
import Decoupling.Representation.FiniteDecoder

/-!
# A Bell-realizable decoder for finite controls

After the controlled rotation, the only quantum transfer is the missing
part of Bob's output. Alice announces failure classically. Both the decoding channel
and its fallback state are chosen before the reference and its input.
-/

open scoped MatrixOrder ComplexOrder
open QIT QIT.TensorPower Matrix Decoupling.LOCC Decoupling.Achievability

namespace Decoupling.Representation
noncomputable section

variable {a b K X : Type} {r s h M : ℕ} [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype X] [Fintype K] [DecidableEq K]

omit [Fintype K] [DecidableEq K] in
theorem vacancyDecoder_extend (s : ℕ) (J : Matrix (Word r h × K) X ℂ)
    (T : Matrix (Fin M) X ℂ) :
    vacancyDecoder s (J * Tᴴ) =
      vacancyDecoder s J * (Matrix.kronecker T (1 : CMatrix (Word r s)))ᴴ := by
  have he : Matrix.kronecker (J * Tᴴ) (1 : CMatrix (Word r s)) =
      Matrix.kronecker J (1 : CMatrix (Word r s)) *
        (Matrix.kronecker T (1 : CMatrix (Word r s)))ᴴ := by
    unfold Matrix.kronecker
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
  rw [vacancyDecoder, he, Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.submatrix_id_id]
  rfl

/-- The teleportation register needs space only for Bob's missing sites.
The failure bit is a classical instrument outcome. -/
theorem exists_dataPayload (b : Type) [Fintype b] [DecidableEq b] (h : ℕ) :
    Nonempty (TensorPower b h ↪ BellHalf (h * ceilLog2 (Fintype.card b))) := by
  apply Function.Embedding.nonempty_of_card_le
  unfold BellHalf
  rw [tensorPower_card, tensorPower_card, Fintype.card_fin, Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (le_two_pow_ceilLog2 _) _

/-- Any contraction on the control register, sending its output into the
missing support sites, has a physical implementation at the stated cost. -/
theorem exists_vacancy_post (s : ℕ) (_hh : 1 ≤ h)
    (E : Matrix (a × b) (Fin r) ℂ) (he : Eᴴ * E = 1)
    (J : Matrix (Word r h × K) (Fin M) ℂ) (hj : Jᴴ * J ≤ 1)
    (α : State (TensorPower a (s+h))) (β : State (TensorPower b (s+h))) :
    ∃ (τ : State (TensorPower a (s+h) × TensorPower b (s+h)))
      (post : Channel ((Fin M × (Fin s → a)) × (Fin s → b))
        (TensorPower a (s+h) × TensorPower b (s+h))),
      BellRealizable (h * ceilLog2 (Fintype.card b)) post ∧
      ∀ Y : CMatrix (Fin M × Word r s),
        post.map (controlEmbedding E s M * Y * (controlEmbedding E s M)ᴴ) =
          physicalSupport (s+h) E * decodedSuccess
            (decoderShuffle (permUnitaryGroupHom (Fin r) (s+h))) (vacancyDecoder s J) Y *
            (physicalSupport (s+h) E)ᴴ +
          (Y * (1 - (vacancyDecoder s J)ᴴ * vacancyDecoder s J)).trace • τ.matrix := by
  obtain ⟨m⟩ := exists_dataPayload b h
  obtain ⟨Q,hq,hQ⟩ := exists_classicalTransfer (bobPacking s m) (bobPacking_isometry s m)
    (alicePacking s m E J) (alicePacking_contraction s m E he J hj) α β
    (controlEmbedding E s M) (controlEmbedding_isometry E he s M)
    (physicalSupport (s+h) E) (physicalSupport_isometry _ E he) (vacancyDecoder s J)
    (packing_intertwines s m E J)
  let P := sharedShuffle (physicalPermutation a (s+h)) (physicalPermutation b (s+h))
  refine ⟨P.applyState (α.prod β), P.comp Q, hq.thenChannel (physicalShuffle_free a b (s+h)), ?_⟩
  intro Y
  rw [Channel.comp, LinearMap.comp_apply]
  unfold P
  rw [hQ, map_add, map_smul, physicalShuffle_supported]
  rfl

variable {D : Mat r} {C : PolarControl r} {p : ℝ}

/-- Reference-uniform realization of the finite decoder, with a Bell budget
independent of the number of control samples and of the retained length. -/
theorem exists_finiteDecoder_post (F : FiniteControl r (s+h) s D C p) (hh : 1 ≤ h)
    (E : Matrix (a × b) (Fin r) ℂ) (he : Eᴴ * E = 1)
    (α : State (TensorPower a (s+h))) (β : State (TensorPower b (s+h))) :
    ∃ (τ : State (TensorPower a (s+h) × TensorPower b (s+h)))
      (post : Channel ((Fin F.M × (Fin s → a)) × (Fin s → b))
        (TensorPower a (s+h) × TensorPower b (s+h))),
      BellRealizable (h * ceilLog2 (Fintype.card b)) post ∧
      ∀ {R : Type} [Fintype R] [DecidableEq R] (Y : CMatrix ((Fin F.M × Word r s) × R)),
        ((Channel.idChannel R).prod post).map (present (controlEmbedding E s F.M) Y) =
          (Channel.reindex (Equiv.prodComm _ R)).map
            (((finiteDecoder F (physicalSupport (s+h) E) (physicalSupport_isometry _ E he) τ).prod
              (Channel.idChannel R)).map Y) := by
  let J := occupiedDecoder s h D C
  have hj : Jᴴ * J ≤ 1 :=
    decoderProjection_le_one (occupiedShift s h D C) (diagUnitaryGroupHom r h)
  obtain ⟨τ,post,hcost,happly⟩ := exists_vacancy_post s hh E he (J * F.TEᴴ)
    (decoderExtension_contraction J hj F.TE F.isometryE) α β
  refine ⟨τ,post,hcost, fun Y ↦ decoder_present _ _ _ ?_ Y⟩
  intro Z
  rw [happly, vacancyDecoder_extend]
  simp only [finiteDecoder, decoderChannel_apply, J]

end
end Decoupling.Representation
