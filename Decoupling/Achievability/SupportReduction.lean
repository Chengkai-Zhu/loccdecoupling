import Decoupling.Achievability.ConcentrationPolarPair
import QIT.States.Schatten

/-!
# Reduction to the positive spectral support

A state with one positive eigenvalue is pure. Every other state can be
written as an isometric embedding of a state on a finite register of
dimension at least two with strictly positive least eigenvalue.
-/

open scoped ComplexOrder MatrixOrder
open QIT Matrix

namespace Decoupling.Achievability

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

private theorem finite_support (ρ : State X) (τ : State Y) (U : Matrix X Y ℂ)
    (hu : Uᴴ * U = 1) (he : U * τ.matrix * Uᴴ = ρ.matrix) (ht : τ.matrix.PosDef)
    {r : ℕ} (e : Fin r ≃ Y) :
    ∃ (σ : State (Fin r)) (E : Matrix X (Fin r) ℂ), Eᴴ * E = 1 ∧
      E * σ.matrix * Eᴴ = ρ.matrix ∧ σ.matrix.PosDef := by
  refine ⟨τ.reindex e.symm, U.submatrix id e, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_submatrix,
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hu, Matrix.submatrix_one_equiv]
  · rw [State.reindex_matrix, Equiv.symm_symm, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, he]
  · rw [State.reindex_matrix]
    exact ht.submatrix e.symm.symm.injective

private theorem one_dimensional_support (ρ : State X) (σ : State (Fin 1))
    (E : Matrix X (Fin 1) ℂ) (he : E * σ.matrix * Eᴴ = ρ.matrix) :
    ∃ ψ : PureVector X, ψ.state = ρ := by
  have hσ : σ.matrix 0 0 = 1 := by
    simpa only [Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply] using σ.trace_eq_one
  let v := fun i ↦ E i 0
  have hv : rankOneMatrix v = ρ.matrix := by
    rw [← he]
    ext i j
    simp [v, Matrix.mul_apply, hσ]
  exact ⟨⟨v, hv ▸ ρ.trace_eq_one⟩, State.ext hv⟩

/-- The physical input is pure or supported on an isometric image of a
full-rank register of dimension at least two. -/
theorem support_reduction {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (a × b)) :
    (∃ ψ : PureVector (a × b), ψ.state = ρ) ∨
      ∃ (r : ℕ) (hr : 2 ≤ r) (σ : State (Fin r)) (E : Matrix (a × b) (Fin r) ℂ),
        Eᴴ * E = 1 ∧ E * σ.matrix * Eᴴ = ρ.matrix ∧ 0 < stateLeastEigenvalue σ (by omega) := by
  let I := psdSupportIndex ρ.matrix ρ.pos
  let τ : State I := psdSupportCompressedState ρ ρ.pos (Matrix.Supports.refl _)
  let U : Matrix (a × b) I ℂ := psdSupportIsometry ρ.matrix ρ.pos
  have hu : Uᴴ * U = 1 := psdSupportIsometry_isometry ρ.matrix ρ.pos
  have he : U * τ.matrix * Uᴴ = ρ.matrix := psdSupportCompress_reconstruct_self _ ρ.pos
  have ht : τ.matrix.PosDef := psdSupportCompress_self_posDef _ ρ.pos
  have hc : 0 < Fintype.card I := Fintype.card_pos_iff.mpr τ.nonempty
  by_cases h : 2 ≤ Fintype.card I
  · obtain ⟨σ,E,hE,hρ,hσ⟩ := finite_support ρ τ U hu he ht (Fintype.equivFin I).symm
    refine Or.inr ⟨_, h, σ, E, hE, hρ, ?_⟩
    obtain ⟨i,hi⟩ := exists_eigenvalue_eq_leastEigenvalue σ.pos.isHermitian hc
    exact (hσ.eigenvalues_pos i).trans_eq hi
  · have h1 : 1 = Fintype.card I := by omega
    obtain ⟨σ,E,_,hρ,_⟩ := finite_support ρ τ U hu he ht (Fintype.equivFinOfCardEq h1.symm).symm
    exact Or.inl (one_dimensional_support ρ σ E hρ)

end Decoupling.Achievability
