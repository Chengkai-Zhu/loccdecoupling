import Decoupling.Representation.SpechtIsotypic

/-!
# The labelled isotypic resolution on the tensor power

Each projection has range exactly the sum of the images of intertwiners from
the associated Specht representation. The sum of these pairwise orthogonal
projections is the identity, also for degree zero.
-/

open QIT Matrix

namespace Decoupling.Representation
noncomputable section

variable {r n : ℕ}

instance boundedYoungDiagramFintype (r n : ℕ) : Fintype (BoundedYoungDiagram r n) :=
  Fintype.ofEquiv _ (youngDiagramEquiv r n).symm

/-- The isotypic projection attached to the Young diagram. -/
def spechtProjection (Y : BoundedYoungDiagram r n) : CMatrix (Fin n → Fin r) :=
  (youngDiagramBlockEquiv r n Y).val

theorem spechtProjection_isotypic (Y : BoundedYoungDiagram r n) :
    IsotypicBlock r n (spechtProjection Y) :=
  (youngDiagramBlockEquiv r n Y).property

theorem spechtProjection_orthogonal (r n : ℕ) :
    Pairwise fun Y Z : BoundedYoungDiagram r n ↦ spechtProjection Y * spechtProjection Z = 0 :=
  fun Y Z h ↦ (spechtProjection_isotypic Y).mul_eq_zero_of_ne
    (spechtProjection_isotypic Z) fun he ↦ h ((youngDiagramBlockEquiv r n).injective
      (Subtype.ext he))

theorem sum_spechtProjection (r n : ℕ) :
    ∑ Y : BoundedYoungDiagram r n, spechtProjection Y = 1 := by
  obtain ⟨m,B,hs,ho,hb⟩ := exists_isotypic_decomposition r n
  let f : Fin m → IsotypicProjection r n := fun i ↦ ⟨B i,hb i⟩
  have hi : Function.Injective f := by
    intro i j he
    by_contra hn
    have hz : B i * B j = 0 := ho hn
    rw [show B j = B i from congrArg Subtype.val he.symm, (hb i).idem] at hz
    exact (hb i).ne_zero hz
  have hu : Function.Surjective f := by
    intro P
    obtain ⟨i,h⟩ := P.property.mem_resolution B hs hb
    exact ⟨i, Subtype.ext h⟩
  let e := (youngDiagramBlockEquiv r n).trans (Equiv.ofBijective f ⟨hi,hu⟩).symm
  refine (Fintype.sum_equiv e _ B fun Y ↦ ?_).trans hs
  exact congrArg Subtype.val ((Equiv.ofBijective f ⟨hi,hu⟩).apply_symm_apply
    (youngDiagramBlockEquiv r n Y)).symm

/-- Every vector in a labelled block is a linear combination of vectors in
copies of the corresponding Specht module, and every such copy lies in that block. -/
theorem range_spechtProjection (Y : BoundedYoungDiagram r n) :
    LinearMap.range (spechtProjection Y).mulVecLin =
      ⨆ F : (diagramSpecht (n := n) ⟨Y.val,Y.property.1⟩).IntertwiningMap
          (permRepresentation (Fin r) n), LinearMap.range F.toLinearMap := by
  let p := youngDiagramEquiv r n Y
  let e := (diagramSpecht_equiv Y).some
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    have hp := spechtProjection_isotypic Y
    have hm := hp.irreducible (youngPolytabloid p) (youngPolytabloid_ne_zero p)
      (youngBlock_fix p) (spechtProjection Y *ᵥ v) (by rw [Matrix.mulVec_mulVec, hp.idem])
    refine Submodule.span_le.mpr ?_ hm
    rintro _ ⟨⟨U,σ⟩,rfl⟩
    let F := (rotatedSpechtMap p
      (_root_.Representation.IntertwiningMap.id (permRepresentation (Fin r) n)) U).comp
        e.toIntertwiningMap
    apply Submodule.mem_iSup_of_mem F
    let x := spechtRepresentation p σ (spechtGenerator p)
    refine ⟨e.symm x, ?_⟩
    change diagUnitaryMatrix r n U *ᵥ (e (e.symm x)).val =
      (diagUnitaryMatrix r n U * permMatrix n σ) *ᵥ youngPolytabloid p
    rw [e.apply_symm_apply, ← Matrix.mulVec_mulVec, permMatrix_mulVec]
    rfl
  · refine iSup_le fun F ↦ ?_
    rintro _ ⟨v,rfl⟩
    exact ⟨F v, youngDiagramBlock_fixes Y rfl F v⟩

end
end Decoupling.Representation
