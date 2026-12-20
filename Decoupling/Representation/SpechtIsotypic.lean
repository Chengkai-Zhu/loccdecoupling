import Decoupling.Representation.SpechtClassification
import Decoupling.Representation.SpechtShape

/-!
# Which Specht modules occur in a tensor power?

The number of letters bounds the number of rows. For a diagram within this
bound its central projection fixes every copy of its Specht module, and all
other blocks annihilate that copy.
-/

open QIT Matrix
open _root_.Representation

namespace Decoupling.Representation

noncomputable section
variable {r s n : ℕ}

/-- Padding a diagram by empty rows leaves its Specht representation unchanged. -/
theorem diagramSpecht_equiv (Y : BoundedYoungDiagram r n) :
    Nonempty ((diagramSpecht (n := n) ⟨Y.val,Y.property.1⟩).Equiv
      (spechtRepresentation (youngDiagramEquiv r n Y))) := by
  have hir := specht_irreducible (youngDiagramEquiv r n Y)
  obtain ⟨Z,he,_⟩ := specht_classification (spechtRepresentation (youngDiagramEquiv r n Y))
  have hz := youngDiagram_eq_of_specht_equiv (Y := boundYoungDiagramEquiv le_rfl Z)
    (Z := Y) he.some
  rwa [← show Z = ⟨Y.val,Y.property.1⟩ from Subtype.ext hz]

/-- Two Specht modules over different alphabets are equivalent exactly for
the same diagram. -/
theorem specht_equiv_iff_shape (Y : BoundedYoungDiagram r n) (Z : BoundedYoungDiagram s n) :
    Nonempty ((spechtRepresentation (youngDiagramEquiv r n Y)).Equiv
      (spechtRepresentation (youngDiagramEquiv s n Z))) ↔ Y.val = Z.val := by
  refine ⟨fun e ↦ youngDiagram_eq_of_specht_equiv e.some, fun he ↦ ?_⟩
  have hY := diagramSpecht_equiv Y
  have hZ := diagramSpecht_equiv Z
  have eq : (⟨Y.val,Y.property.1⟩ : {D : YoungDiagram // D.card = n}) =
      ⟨Z.val,Z.property.1⟩ := Subtype.ext he
  rw [eq] at hY
  exact ⟨hY.some.symm.trans hZ.some⟩

/-- A nonzero map out of an irreducible symmetric-group representation splits. -/
theorem specht_split_intertwiner {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℂ V] [Module ℂ W]
    {ρ : _root_.Representation ℂ (Equiv.Perm (Fin n)) V}
    {τ : _root_.Representation ℂ (Equiv.Perm (Fin n)) W}
    [ρ.IsIrreducible] (F : ρ.IntertwiningMap τ) (hf : F ≠ 0) :
    ∃ G : τ.IntertwiningMap ρ, ∀ v, G (F v) = v := by
  have hi := (IsIrreducible.injective_or_eq_zero F).resolve_right hf
  obtain ⟨G,hG⟩ := MonoidAlgebra.exists_leftInverse_of_injective
    (IntertwiningMap.equivLinearMapAsModule ρ τ F) (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨(IntertwiningMap.equivLinearMapAsModule τ ρ).symm G, fun v ↦ LinearMap.congr_fun hG v⟩

variable {Y : {Y : YoungDiagram // Y.card = n}}

private theorem shape_of_quotient {p : DominantWeight r n}
    (he : Nonempty ((spechtRepresentation p).Equiv (diagramSpecht Y))) :
    ((youngDiagramEquiv r n).symm p).val = Y.val := by
  apply youngDiagram_eq_of_specht_equiv (Z := boundYoungDiagramEquiv le_rfl Y)
  rw [Equiv.apply_symm_apply]
  exact he.some

/-- The row bound is both necessary and sufficient for a Specht embedding. -/
theorem diagramSpecht_embeds_iff (r : ℕ) (Y : {Y : YoungDiagram // Y.card = n}) :
    (∃ F : (diagramSpecht Y).IntertwiningMap (permRepresentation (Fin r) n),
      Function.Injective F) ↔ Y.val.colLen 0 ≤ r := by
  have hir := diagramSpecht_irreducible Y
  constructor
  · rintro ⟨F,hf⟩
    let v := spechtGenerator (allYoungDiagramEquiv n Y)
    have hv : v ≠ 0 := spechtGenerator_ne_zero _
    have hne : F ≠ 0 := fun h ↦ hv (hf (by rw [h]; rfl))
    obtain ⟨G,hg⟩ := specht_split_intertwiner F hne
    have hn : G ≠ 0 := fun h ↦ hv ((hg v).symm.trans (by rw [h]; rfl))
    obtain ⟨p,hp⟩ := exists_specht_of_word_intertwiner G hn
    rw [← shape_of_quotient hp]
    exact ((youngDiagramEquiv r n).symm p).property.2
  · intro hy
    let Z : BoundedYoungDiagram r n := ⟨Y.val,Y.property,hy⟩
    let p := youngDiagramEquiv r n Z
    let e : (diagramSpecht Y).Equiv (spechtRepresentation p) := (diagramSpecht_equiv Z).some
    let J : (spechtRepresentation p).IntertwiningMap (permRepresentation (Fin r) n) :=
      ⟨(spechtModule p).toSubmodule.subtype, fun _ ↦ rfl⟩
    exact ⟨J.comp e.toIntertwiningMap, fun _ _ h ↦ e.toLinearEquiv.injective (Subtype.ext h)⟩

/-- A nonmatching central projector kills every intertwiner from the given Specht module. -/
theorem youngDiagramBlock_kills (Z : BoundedYoungDiagram r n)
    (hne : Z.val ≠ Y.val)
    (F : (diagramSpecht Y).IntertwiningMap (permRepresentation (Fin r) n)) (v) :
    (youngDiagramBlockEquiv r n Z).val *ᵥ F v = 0 := by
  have hir := diagramSpecht_irreducible Y
  let P := (youngDiagramBlockEquiv r n Z).val
  have hp := (youngDiagramBlockEquiv r n Z).property
  let T : (diagramSpecht Y).IntertwiningMap (permRepresentation (Fin r) n) :=
    { toLinearMap := P.mulVecLin.comp F.toLinearMap
      isIntertwining' := by
        intro σ
        apply LinearMap.ext
        intro x
        change P *ᵥ F (diagramSpecht Y σ x) = permRepresentation (Fin r) n σ (P *ᵥ F x)
        rw [F.isIntertwining, ← permMatrix_mulVecLin, Matrix.mulVecLin_apply,
          Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          (mem_permutationCommutant_iff n).mp hp.permComm] }
  by_contra hn
  have hT : T ≠ 0 := fun he ↦ hn (show T v = 0 by rw [he]; rfl)
  obtain ⟨G,hG⟩ := specht_split_intertwiner T hT
  have hv : v ≠ 0 := by
    intro hz
    apply hn
    rw [hz, map_zero, Matrix.mulVec_zero]
  have hv' : G (T v) ≠ 0 := (hG v).symm ▸ hv
  have hfix : P *ᵥ T v = T v := by
    change P *ᵥ (P *ᵥ F v) = P *ᵥ F v
    rw [Matrix.mulVec_mulVec, show P * P = P from hp.idem]
  have he := specht_equiv_of_nonzero_on_block (youngDiagramEquiv r n Z) G _ hfix hv'
  have eq := shape_of_quotient he
  rw [Equiv.symm_apply_apply] at eq
  exact hne eq

/-- The matching block fixes the whole image, regardless of the chosen copy. -/
theorem youngDiagramBlock_fixes (Z : BoundedYoungDiagram r n) (he : Z.val = Y.val)
    (F : (diagramSpecht Y).IntertwiningMap (permRepresentation (Fin r) n)) (v) :
    (youngDiagramBlockEquiv r n Z).val *ᵥ F v = F v := by
  let P := (youngDiagramBlockEquiv r n Z).val
  obtain ⟨m,B,hs,_,hb⟩ := exists_isotypic_decomposition r n
  have hfix (i : Fin m) : P *ᵥ (B i *ᵥ F v) = B i *ᵥ F v := by
    obtain ⟨W,hW⟩ := (youngDiagramBlockEquiv r n).surjective ⟨B i,hb i⟩
    by_cases hw : W.val = Y.val
    · have heq : P = B i := by
        unfold P
        rw [show Z = W from Subtype.ext (he.trans hw.symm), hW]
      rw [heq, Matrix.mulVec_mulVec, (hb i).idem]
    · have hz := youngDiagramBlock_kills W hw F v
      rw [hW] at hz
      change B i *ᵥ F v = 0 at hz
      rw [hz, Matrix.mulVec_zero]
  have hsum : ∑ i, B i *ᵥ F v = F v := by rw [← Matrix.sum_mulVec, hs, Matrix.one_mulVec]
  change P *ᵥ F v = F v
  calc
    _ = P.mulVecLin (∑ i, B i *ᵥ F v) := by rw [hsum]; rfl
    _ = F v := by rw [map_sum]; simp only [Matrix.mulVecLin_apply, hfix, hsum]

end
end Decoupling.Representation
