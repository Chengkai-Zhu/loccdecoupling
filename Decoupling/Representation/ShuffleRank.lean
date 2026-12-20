import Decoupling.Representation.DecoderExpansion
import Decoupling.Representation.ShufflePurification

/-!
# Rank of the regrouped purification after shuffling

Each reference slice of the positive square root belongs to the permutation
commutant. Vectorizing these slices puts all columns in one fixed subspace,
independently of the size of the reference.
-/

open scoped ComplexOrder MatrixOrder
open QIT Matrix Decoupling.Achievability

namespace Decoupling.Representation

noncomputable section

variable {r n : ℕ} {R : Type} [Fintype R] [DecidableEq R]

/-- Forget the site permutation, leaving the reference alone. -/
def shuffledState (ρ : State ((Fin n → Fin r) × R)) : State ((Fin n → Fin r) × R) where
  matrix := decoderShuffle (permUnitaryWithReference r n R) ρ.matrix
  pos := decoderShuffle_pos _ _ ρ.pos
  trace_eq_one := (decoderShuffle_trace _ _).trans ρ.trace_eq_one

private def flattenMatrix (X : Type) : CMatrix X →ₗ[ℂ] (X × X → ℂ) where
  toFun A ij := A ij.1 ij.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The entropy register of the canonical purification has rank at most
the dimension of the permutation commutant. -/
theorem shuffled_cross_rank_le (ρ : State ((Fin n → Fin r) × R)) :
    (crossState (shuffledState ρ)).matrix.rank ≤
      Module.finrank ℂ (permutationCommutant (Fin r) n).toSubmodule := by
  let S := (permutationCommutant (Fin r) n).toSubmodule
  let F := flattenMatrix (Fin n → Fin r)
  rw [crossState_matrix]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  rw [Matrix.rank_eq_finrank_span_cols]
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le F S)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  let B := psdSqrt (decoderShuffle (permUnitaryWithReference r n R) ρ.matrix)
  let A : CMatrix (Fin n → Fin r) := Matrix.of fun x y ↦ B (x, k.1) (y, k.2)
  refine ⟨A, ?_, rfl⟩
  apply (mem_permutationCommutant_iff n).mpr
  intro σ
  ext x y
  have hc : Commute B (Matrix.kronecker (permMatrix n σ) (1 : CMatrix R)) :=
    decoderShuffle_psdSqrt_commute (permUnitaryWithReference r n R) ρ.matrix σ
  have he := congrArg (fun M : CMatrix ((Fin n → Fin r) × R) ↦ M (x, k.1) (y, k.2)) hc.eq.symm
  simpa [A, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker,
    Matrix.kroneckerMap_apply, Matrix.one_apply] using he

end

end Decoupling.Representation
