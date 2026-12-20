/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QIT.States.Schatten

/-!
# An isometry on exactly the rank of a state

The positive eigenvalues of a positive semidefinite matrix are exactly its
nonzero eigenvalues. Reindexing the spectral support by this rank gives the
register size used by the physical shuffle.
-/

open QIT Matrix
open scoped ComplexOrder MatrixOrder

namespace Decoupling.Representation

variable {X A B : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem psdSupportIndex_card_eq_rank (ω : State X) :
    Fintype.card (psdSupportIndex ω.matrix ω.pos) = ω.matrix.rank := by
  rw [ω.pos.isHermitian.rank_eq_card_non_zero_eigs]
  unfold psdSupportIndex
  apply Fintype.card_congr
  exact (Equiv.refl X).subtypeEquiv fun i ↦
    ⟨fun h ↦ ne_of_gt h, fun h ↦ lt_of_le_of_ne (ω.pos.eigenvalues_nonneg i) (Ne.symm h)⟩

/-- The compressed state on the rank-sized register is positive definite. -/
theorem exists_rank_state_isometry (ω : State X) :
    ∃ (E : Matrix X (Fin ω.matrix.rank) ℂ) (σ : State (Fin ω.matrix.rank)),
      Eᴴ * E = 1 ∧ E * σ.matrix * Eᴴ = ω.matrix ∧ σ.matrix.PosDef := by
  let e := (Fintype.equivFinOfCardEq (psdSupportIndex_card_eq_rank ω)).symm
  let U := psdSupportIsometry ω.matrix ω.pos
  let τ := psdSupportCompressedState ω ω.pos (Matrix.Supports.refl _)
  have hu : Uᴴ * U = 1 := psdSupportIsometry_isometry ω.matrix ω.pos
  have he : U * τ.matrix * Uᴴ = ω.matrix := psdSupportCompress_reconstruct_self _ ω.pos
  have ht : τ.matrix.PosDef := psdSupportCompress_self_posDef _ ω.pos
  refine ⟨U.submatrix id e, τ.reindex e.symm, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_submatrix,
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hu, Matrix.submatrix_one_equiv]
  · rw [State.reindex_matrix, Equiv.symm_symm, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, he]
  · rw [State.reindex_matrix]
    exact ht.submatrix e.symm.symm.injective

/-- A rank-sized support embedding for any bipartite input, including rank one. -/
theorem exists_rank_isometry (ω : State (A × B)) :
    ∃ (E : Matrix (A × B) (Fin ω.matrix.rank) ℂ) (M : CMatrix (Fin ω.matrix.rank)),
      Eᴴ * E = 1 ∧ E * M * Eᴴ = ω.matrix := by
  obtain ⟨E, σ, hE, he, _⟩ := exists_rank_state_isometry ω
  exact ⟨E, σ.matrix, hE, he⟩

end Decoupling.Representation
