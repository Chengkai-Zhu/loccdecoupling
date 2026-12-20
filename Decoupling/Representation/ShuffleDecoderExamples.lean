import Decoupling.Representation.ShuffleDecoder

/-! Checks for the physical decoder and the classical failure announcement. -/

open QIT QIT.TensorPower Matrix Decoupling.LOCC Decoupling.Achievability

namespace Decoupling.Representation

-- A missing qubit takes one Bell pair, even with a failure branch.
example : Nonempty (TensorPower (Fin 2) 1 ↪ BellHalf 1) := by
  simpa [ceilLog2_two] using exists_dataPayload (Fin 2) 1

-- A trivial Bob register takes no Bell pairs.
example (h : ℕ) : Nonempty (TensorPower (Fin 1) h ↪ BellHalf 0) := by
  simpa [ceilLog2_one] using exists_dataPayload (Fin 1) h

-- The older in-band flag is still available for comparison.
example : ∃ (m : TensorPower (Fin 2) 1 ↪ BellHalf 2) (f : BellHalf 2), ∀ x, f ≠ m x := by
  have h := exists_payload (Fin 2) (h := 1) le_rfl
  rw [Fintype.card_fin, ceilLog2_two] at h
  exact h

-- The decoder and fallback can be selected before the reference is fixed.
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {r s h : ℕ} {D : Mat r} {C : PolarControl r} {p : ℝ}
    (F : FiniteControl r (s+h) s D C p) (hh : 1 ≤ h)
    (E : Matrix (a × b) (Fin r) ℂ) (he : Eᴴ * E = 1)
    (α : State (TensorPower a (s+h))) (β : State (TensorPower b (s+h))) :
    ∃ (τ : State (TensorPower a (s+h) × TensorPower b (s+h)))
      (post : Channel ((Fin F.M × (Fin s → a)) × (Fin s → b))
        (TensorPower a (s+h) × TensorPower b (s+h))),
      BellRealizable (h * ceilLog2 (Fintype.card b)) post ∧
      ∀ (R : Type) [Fintype R] [DecidableEq R] (Y : State ((Fin F.M × Word r s) × R)),
        ((Channel.idChannel R).prod post).map (present (controlEmbedding E s F.M) Y.matrix) =
          (Channel.reindex (Equiv.prodComm _ R)).map
            (((finiteDecoder F (physicalSupport (s+h) E) (physicalSupport_isometry _ E he) τ).prod
              (Channel.idChannel R)).map Y.matrix) := by
  obtain ⟨τ,post,hp,hm⟩ := exists_finiteDecoder_post F hh E he α β
  exact ⟨τ,post,hp,fun _ _ _ Y ↦ hm Y.matrix⟩

#print axioms exists_dataPayload
#print axioms exists_payload
#print axioms splitSites
#print axioms bobPacking
#print axioms bobPacking_isometry
#print axioms bobPacking_flag
#print axioms alicePacking
#print axioms alicePacking_contraction
#print axioms bobPacking_data
#print axioms alicePacking_data
#print axioms alicePacking_flag
#print axioms physicalSupport_split
#print axioms packing_intertwines
#print axioms vacancyDecoder_extend
#print axioms exists_vacancy_post
#print axioms exists_finiteDecoder_post

end Decoupling.Representation
