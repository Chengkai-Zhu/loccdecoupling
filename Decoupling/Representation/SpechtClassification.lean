import Decoupling.Representation.YoungIsotypic
import Decoupling.Representation.SpechtIrreducible
import Decoupling.Representation.SpechtRegular

/-!
# Classification of complex irreducible representations of the symmetric group

A nonzero intertwiner out of the word space is nonzero on some joint block.
The joint orbit of the block's polytabloid spans that block. Thus after one
collective rotation the map is already nonzero on the Specht module.
At alphabet size n the free orbit of the identity word detects every irreducible.
-/

open QIT Matrix

namespace Decoupling.Representation
noncomputable section

variable {r n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : _root_.Representation ℂ (Equiv.Perm (Fin n)) V}

/-- Rotate a copy of a Specht module before applying a permutation intertwiner. -/
def rotatedSpechtMap (p : DominantWeight r n)
    (F : (permRepresentation (Fin r) n).IntertwiningMap ρ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) : (spechtRepresentation p).IntertwiningMap ρ where
  toLinearMap := F.toLinearMap.comp ((diagUnitaryMatrix r n U).mulVecLin.comp
    (spechtModule p).toSubmodule.subtype)
  isIntertwining' σ := by
    apply LinearMap.ext
    intro x
    change F (diagUnitaryMatrix r n U *ᵥ (permRepresentation (Fin r) n σ x.val)) =
      ρ σ (F (diagUnitaryMatrix r n U *ᵥ x.val))
    rw [← F.isIntertwining, ← permMatrix_mulVecLin, Matrix.mulVecLin_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      diagUnitaryMatrix_commute_permMatrix]

theorem specht_equiv_of_nonzero_on_block [ρ.IsIrreducible] (p : DominantWeight r n)
    (F : (permRepresentation (Fin r) n).IntertwiningMap ρ)
    (v : WordSpace r n) (hv : (youngBlock p).val *ᵥ v = v) (hne : F v ≠ 0) :
    Nonempty ((spechtRepresentation p).Equiv ρ) := by
  have hir := specht_irreducible p
  obtain ⟨U,hU⟩ : ∃ U, F (diagUnitaryMatrix r n U *ᵥ youngPolytabloid p) ≠ 0 := by
    by_contra! hz
    apply hne
    have hm := (youngBlock p).property.irreducible (youngPolytabloid p)
      (youngPolytabloid_ne_zero p) (youngBlock_fix p) v hv
    refine Submodule.span_induction (p := fun z _ ↦ F z = 0) ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨⟨U,σ⟩,rfl⟩
      change F ((diagUnitaryMatrix r n U * permMatrix n σ) *ᵥ youngPolytabloid p) = 0
      rw [diagUnitaryMatrix_commute_permMatrix,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVecLin_apply, permMatrix_mulVecLin,
        F.isIntertwining, hz, map_zero]
    · exact map_zero _
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [map_smul, hx, smul_zero]
  let T := rotatedSpechtMap p F U
  have ht : T ≠ 0 := by
    intro he
    apply hU
    change T (spechtGenerator p) = 0
    rw [he]
    rfl
  have hbij := _root_.Representation.IsIrreducible.bijective_or_eq_zero T
  exact ⟨T.ofBijective (hbij.resolve_right ht)⟩

/-- An irreducible quotient of the tensor power is a Specht module with at most r rows. -/
theorem exists_specht_of_word_intertwiner [ρ.IsIrreducible]
    (F : (permRepresentation (Fin r) n).IntertwiningMap ρ) (hf : F ≠ 0) :
    ∃ p : DominantWeight r n, Nonempty ((spechtRepresentation p).Equiv ρ) := by
  obtain ⟨m,B,hs,_,hb⟩ := exists_isotypic_decomposition r n
  obtain ⟨x,hx⟩ : ∃ x, F x ≠ 0 := by
    by_contra! hz
    exact hf (_root_.Representation.IntertwiningMap.ext (LinearMap.ext hz))
  obtain ⟨i,hi⟩ : ∃ i, F (B i *ᵥ x) ≠ 0 := by
    by_contra! hz
    apply hx
    calc
      F x = F ((∑ i, B i) *ᵥ x) := by rw [hs, Matrix.one_mulVec]
      _ = 0 := by rw [Matrix.sum_mulVec, map_sum]; simp only [hz, Finset.sum_const_zero]
  obtain ⟨p,hp⟩ := (youngBlock_bijective r n).surjective ⟨B i,hb i⟩
  exact ⟨p, specht_equiv_of_nonzero_on_block p F _ (by
    rw [hp, Matrix.mulVec_mulVec, (hb i).idem]) hi⟩

/-- The complex Specht representation of a Young diagram, using n row labels. -/
abbrev diagramSpecht (Y : {Y : YoungDiagram // Y.card = n}) :=
  spechtRepresentation (allYoungDiagramEquiv n Y)

theorem diagramSpecht_irreducible (Y : {Y : YoungDiagram // Y.card = n}) :
    (diagramSpecht Y).IsIrreducible :=
  specht_irreducible _

/-- Every irreducible complex representation of the symmetric group is
equivalent to the Specht module of exactly one Young diagram of size n. -/
theorem specht_classification (ρ : _root_.Representation ℂ (Equiv.Perm (Fin n)) V)
    [ρ.IsIrreducible] :
    ∃! Y : {Y : YoungDiagram // Y.card = n}, Nonempty ((diagramSpecht Y).Equiv ρ) := by
  obtain ⟨F,hf⟩ := exists_word_intertwiner ρ
  obtain ⟨p,he⟩ := exists_specht_of_word_intertwiner F hf
  obtain ⟨Y,rfl⟩ := (allYoungDiagramEquiv n).surjective p
  refine ⟨Y, he, fun Z hz ↦ (allYoungDiagramEquiv n).injective ?_⟩
  exact specht_eq_of_equiv (hz.some.trans he.some.symm)

end
end Decoupling.Representation
