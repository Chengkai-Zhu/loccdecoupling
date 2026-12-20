import Decoupling.Representation.SpechtResolution

/-! Tests of the diagram labelling, classification, and boundary cases. -/

open QIT Matrix

namespace Decoupling.Representation
variable {r n : ℕ}

-- For an empty alphabet of positive tensor degree there are no blocks.
example (hn : 0 < n) : IsEmpty (IsotypicProjection 0 n) := by
  refine ⟨fun P ↦ ?_⟩
  let p := (dominantWeightBlockEquiv 0 n).symm P
  have hz := p.property.2
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hz
  exact hn.ne' hz.symm

-- In degree zero the unique label is the empty shape, even for zero letters.
example (r : ℕ) : Nat.card (IsotypicProjection r 0) = 1 := by
  rw [← Nat.card_congr (dominantWeightBlockEquiv r 0)]
  let p : DominantWeight r 0 := ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl, by simp⟩
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b ↦ ?_⟩, ⟨p⟩⟩
  exact Subtype.ext (funext fun i ↦ Fin.ext (by have := (a.val i).isLt; omega))

-- When there are at least as many letters as boxes, every diagram occurs.
example (hr : n ≤ r) (Y : {Y : YoungDiagram // Y.card = n}) :
    ∃ F : (diagramSpecht Y).IntertwiningMap (permRepresentation (Fin r) n),
      Function.Injective F :=
  (diagramSpecht_embeds_iff r Y).mpr (boundYoungDiagramEquiv hr Y).property.2

-- No irreducibility or dimension assumption on the ambient word representation.
example (Y Z : BoundedYoungDiagram r n) (hne : Y ≠ Z)
    (F : (diagramSpecht (n := n) ⟨Y.val,Y.property.1⟩).IntertwiningMap
      (permRepresentation (Fin r) n)) (v) :
    spechtProjection Y *ᵥ F v = F v ∧ spechtProjection Z *ᵥ F v = 0 :=
  ⟨youngDiagramBlock_fixes Y rfl F v,
    youngDiagramBlock_kills Z (fun he ↦ hne (Subtype.ext he.symm)) F v⟩

-- Classification does not require a separate finite-dimensionality hypothesis.
example {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : _root_.Representation ℂ (Equiv.Perm (Fin n)) V) [ρ.IsIrreducible] :
    ∃! Y : {Y : YoungDiagram // Y.card = n}, Nonempty (ρ.Equiv (diagramSpecht Y)) := by
  obtain ⟨Y,h,hu⟩ := specht_classification ρ
  exact ⟨Y, ⟨h.some.symm⟩, fun Z hz ↦ hu Z ⟨hz.some.symm⟩⟩

#print axioms youngDiagramBlockEquiv
#print axioms specht_irreducible
#print axioms specht_classification
#print axioms specht_equiv_iff_shape
#print axioms diagramSpecht_embeds_iff
#print axioms youngDiagramBlock_fixes
#print axioms youngDiagramBlock_kills
#print axioms spechtProjection_orthogonal
#print axioms sum_spechtProjection
#print axioms range_spechtProjection

end Decoupling.Representation
