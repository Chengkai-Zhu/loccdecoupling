/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Decoupling.Representation.WeylShuffle

/-!
# Dimension of the permutation commutant

Postcomposition acts on the multiplicity space of each Young diagram. These
actions together detect every operator in the commutant, since the images of
the intertwiners span the corresponding isotypic block and the blocks resolve
the identity.
-/

open QIT Matrix
open _root_.Representation

namespace Decoupling.Representation
noncomputable section

private def commutantIntertwiner (r n : ℕ) :
    (permutationCommutant (Fin r) n).toSubmodule →ₗ[ℂ]
      (permRepresentation (Fin r) n).IntertwiningMap (permRepresentation (Fin r) n) where
  toFun A := {
    toLinearMap := A.val.mulVecLin
    isIntertwining' := by
      intro σ
      apply LinearMap.ext
      intro x
      rw [← permMatrix_mulVecLin, LinearMap.comp_apply, LinearMap.comp_apply,
        Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        (mem_permutationCommutant_iff n).mp A.property σ] }
  map_add' A B := by
    apply IntertwiningMap.ext
    exact LinearMap.ext fun x ↦ Matrix.add_mulVec A.val B.val x
  map_smul' c A := by
    apply IntertwiningMap.ext
    exact LinearMap.ext fun x ↦ Matrix.smul_mulVec c A.val x

/-- The action of the permutation commutant on all diagram multiplicities. -/
def shuffleCommutantAction (r n : ℕ) :
    (permutationCommutant (Fin r) n).toSubmodule →ₗ[ℂ]
      ∀ Y : BoundedYoungDiagram r n, Module.End ℂ (DiagramMultiplicity Y) :=
  LinearMap.pi fun Y ↦
    (IntertwiningMap.llcomp (diagramSpecht (n := n) ⟨Y.val, Y.property.1⟩)
      (permRepresentation (Fin r) n) (permRepresentation (Fin r) n)).comp
      (commutantIntertwiner r n)

@[simp]
theorem shuffleCommutantAction_apply {r n : ℕ}
    (A : (permutationCommutant (Fin r) n).toSubmodule)
    (Y : BoundedYoungDiagram r n) (F : DiagramMultiplicity Y) (x) :
    shuffleCommutantAction r n A Y F x = A.val *ᵥ F x := rfl

/-- An operator that acts trivially on every multiplicity space vanishes. -/
theorem shuffleCommutantAction_injective (r n : ℕ) :
    Function.Injective (shuffleCommutantAction r n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro A hA
  have hblock (Y : BoundedYoungDiagram r n) :
      LinearMap.range (spechtProjection Y).mulVecLin ≤ LinearMap.ker A.val.mulVecLin := by
    rw [range_spechtProjection]
    apply iSup_le
    intro F
    rintro _ ⟨x, rfl⟩
    change shuffleCommutantAction r n A Y F x = 0
    rw [hA]
    rfl
  apply Subtype.ext
  apply Matrix.mulVec_injective
  funext x
  change A.val *ᵥ x = (0 : CMatrix (Fin n → Fin r)) *ᵥ x
  have hz (Y : BoundedYoungDiagram r n) : A.val *ᵥ (spechtProjection Y *ᵥ x) = 0 :=
    hblock Y (LinearMap.mem_range_self _ x)
  rw [Matrix.zero_mulVec, ← Matrix.one_mulVec x, ← sum_spechtProjection,
    Matrix.sum_mulVec, Matrix.mulVec_sum]
  exact Finset.sum_eq_zero fun Y _ ↦ hz Y

/-- The commutant dimension is bounded by the sum of squared multiplicities. -/
theorem permutationCommutant_finrank_le (r n : ℕ) :
    Module.finrank ℂ (permutationCommutant (Fin r) n).toSubmodule ≤
      ∑ Y : BoundedYoungDiagram r n, (Module.finrank ℂ (DiagramMultiplicity Y)) ^ 2 := by
  have hfree : ∀ Y : BoundedYoungDiagram r n,
      Module.Free ℂ (Module.End ℂ (DiagramMultiplicity Y)) :=
    fun _ ↦ inferInstance
  have hfin : ∀ Y : BoundedYoungDiagram r n,
      Module.Finite ℂ (Module.End ℂ (DiagramMultiplicity Y)) :=
    fun _ ↦ inferInstance
  refine (LinearMap.finrank_le_finrank_of_injective
    (shuffleCommutantAction_injective r n)).trans_eq ?_
  refine (Module.finrank_pi_fintype ℂ (M := fun Y : BoundedYoungDiagram r n ↦
    Module.End ℂ (DiagramMultiplicity Y))).trans ?_
  refine Finset.sum_congr rfl fun Y _ ↦ ?_
  change Module.finrank ℂ (DiagramMultiplicity Y →ₗ[ℂ] DiagramMultiplicity Y) = _
  rw [Module.finrank_linearMap, sq]

end
end Decoupling.Representation
