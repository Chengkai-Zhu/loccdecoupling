import Decoupling.Representation.SpechtResolution
import Mathlib.Algebra.DirectSum.Module

/-!
# Direct sum of the Specht isotypic subspaces

The canonical map adds the components. Each coordinate of its inverse is
the projection belonging to the same diagram.
-/

open scoped Classical DirectSum Matrix

namespace Decoupling.Representation
noncomputable section

variable {r n : ℕ}

/-- The full isotypic subspace of the word representation labelled by `Y`. -/
abbrev spechtBlockSpace (Y : BoundedYoungDiagram r n) : Submodule ℂ (WordSpace r n) :=
  LinearMap.range (spechtProjection Y).mulVecLin

private theorem spechtProjection_coeLinearMap
    (x : ⨁ Y : BoundedYoungDiagram r n, spechtBlockSpace Y) (Y : BoundedYoungDiagram r n) :
    spechtProjection Y *ᵥ DirectSum.coeLinearMap spechtBlockSpace x = (x Y).val := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Matrix.mulVec_add, hx, hy, DirectSum.add_apply,
      Submodule.coe_add]
  | of Z v =>
    rw [DirectSum.coeLinearMap_of]
    by_cases h : Y = Z
    · subst Z
      rw [DirectSum.of_eq_same]
      obtain ⟨w, hw⟩ := v.property
      rw [← hw, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, (spechtProjection_isotypic Y).idem]
    · rw [DirectSum.of_eq_of_ne _ _ _ h]
      obtain ⟨w, hw⟩ := v.property
      rw [← hw, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, spechtProjection_orthogonal r n h,
        Matrix.zero_mulVec, Submodule.coe_zero]

/-- The projection ranges form an internal direct sum, also in degree or rank zero. -/
theorem spechtBlock_isInternal (r n : ℕ) :
    DirectSum.IsInternal (fun Y : BoundedYoungDiagram r n ↦ spechtBlockSpace Y) := by
  change Function.Bijective (DirectSum.coeLinearMap (spechtBlockSpace (r := r) (n := n)))
  constructor
  · intro x y h
    apply DirectSum.ext
    intro Y
    apply Subtype.ext
    rw [← spechtProjection_coeLinearMap x Y, ← spechtProjection_coeLinearMap y Y, h]
  · intro v
    refine ⟨∑ Y : BoundedYoungDiagram r n, DirectSum.lof ℂ _ (fun Z ↦ spechtBlockSpace Z) Y
      ⟨spechtProjection Y *ᵥ v, v, rfl⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeLinearMap_lof]
    rw [← Matrix.sum_mulVec, sum_spechtProjection, Matrix.one_mulVec]

/-- Sum of the inclusions of all labelled isotypic subspaces. -/
def spechtBlockEquiv (r n : ℕ) :
    (⨁ Y : BoundedYoungDiagram r n, LinearMap.range (spechtProjection Y).mulVecLin) ≃ₗ[ℂ]
      WordSpace r n :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap spechtBlockSpace) (spechtBlock_isInternal r n)

@[simp]
theorem spechtBlockEquiv_lof (Y : BoundedYoungDiagram r n) (v : spechtBlockSpace Y) :
    spechtBlockEquiv r n (DirectSum.lof ℂ _ (fun Z ↦ spechtBlockSpace Z) Y v) = v.val :=
  DirectSum.coeLinearMap_lof spechtBlockSpace Y v

@[simp]
theorem spechtBlockEquiv_symm_apply (v : WordSpace r n) (Y : BoundedYoungDiagram r n) :
    ((spechtBlockEquiv r n).symm v Y).val = spechtProjection Y *ᵥ v := by
  rw [← spechtProjection_coeLinearMap]
  exact congrArg (spechtProjection Y *ᵥ ·) ((spechtBlockEquiv r n).apply_symm_apply v)

/-- Reconstruct a word vector by adding the components, viewed in the ambient space. -/
theorem spechtBlockEquiv_apply (x : ⨁ Y : BoundedYoungDiagram r n, spechtBlockSpace Y) :
    spechtBlockEquiv r n x = ∑ Y, (x Y).val := by
  have hx (Y : BoundedYoungDiagram r n) :
      (x Y).val = spechtProjection Y *ᵥ spechtBlockEquiv r n x := by
    rw [← spechtBlockEquiv_symm_apply, LinearEquiv.symm_apply_apply]
  simp_rw [hx]
  rw [← Matrix.sum_mulVec, sum_spechtProjection, Matrix.one_mulVec]

/-- The dimensions of the labelled blocks sum to the number of words. -/
theorem sum_finrank_spechtBlockSpace (r n : ℕ) :
    ∑ Y : BoundedYoungDiagram r n, Module.finrank ℂ (spechtBlockSpace Y) = r ^ n := by
  simpa [WordSpace, spechtBlockSpace] using (spechtBlockEquiv r n).finrank_eq

end
end Decoupling.Representation
