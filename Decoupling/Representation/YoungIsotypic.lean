import Decoupling.Representation.SpechtSupport
import Decoupling.Representation.YoungShapes

/-!
# Young diagrams label the joint isotypic blocks

A central projection preserves the row profile and the column-sign line.
Exactly one block therefore fixes a given polytabloid. Dominance separates
the resulting blocks, and the diagonal sampling bound exhausts them.
-/

open QIT Matrix

namespace Decoupling.Representation
noncomputable section

/-- The actual joint isotypic projections on the tensor power. -/
abbrev IsotypicProjection (r n : ℕ) :=
  {P : CMatrix (Fin n → Fin r) // IsotypicBlock r n P}

variable {r n : ℕ} (p : DominantWeight r n)

theorem IsotypicBlock.fix_of_polytabloid_ne_zero {P : CMatrix (Fin n → Fin r)}
    (h : IsotypicBlock r n P) (hne : P *ᵥ youngPolytabloid p ≠ 0) :
    P *ᵥ youngPolytabloid p = youngPolytabloid p := by
  have he := alternating_eq_smul_polytabloid p
    ((youngPolytabloid_alternating p).mulVec h.permComm)
    (unitaryCommutant_mulVec_mem_wordProfileSubmodule r n h.unitaryComm
      (youngPolytabloid_profile p))
  let c := (P *ᵥ youngPolytabloid p) (youngRow p)
  have hc : c ≠ 0 := by
    intro hz
    change P *ᵥ youngPolytabloid p = c • youngPolytabloid p at he
    exact hne (he.trans (by rw [hz, zero_smul]))
  apply smul_right_injective (M := WordSpace r n) hc
  change c • (P *ᵥ youngPolytabloid p) = c • youngPolytabloid p
  rw [← Matrix.mulVec_smul, show c • youngPolytabloid p = _ from he.symm,
    Matrix.mulVec_mulVec, h.idem]

theorem existsUnique_polytabloid_block :
    ∃! P : IsotypicProjection r n, P.val *ᵥ youngPolytabloid p = youngPolytabloid p := by
  obtain ⟨m,B,hs,_,hb⟩ := exists_isotypic_decomposition r n
  obtain ⟨i,hi⟩ : ∃ i, B i *ᵥ youngPolytabloid p ≠ 0 := by
    by_contra! hz
    apply youngPolytabloid_ne_zero p
    calc
      _ = (∑ i, B i) *ᵥ youngPolytabloid p := by rw [hs, Matrix.one_mulVec]
      _ = 0 := by rw [Matrix.sum_mulVec]; simp only [hz, Finset.sum_const_zero]
  have he := IsotypicBlock.fix_of_polytabloid_ne_zero p (hb i) hi
  refine ⟨⟨B i,hb i⟩, he, fun Q hQ ↦ Subtype.ext ?_⟩
  by_contra hne
  have hz := Q.property.mul_eq_zero_of_ne (hb i) hne
  apply youngPolytabloid_ne_zero p
  calc
    _ = Q.val *ᵥ (B i *ᵥ youngPolytabloid p) := by rw [he,hQ]
    _ = 0 := by rw [Matrix.mulVec_mulVec, hz, Matrix.zero_mulVec]

/-- The block labelled by the given shape. -/
def youngBlock : IsotypicProjection r n := (existsUnique_polytabloid_block p).choose

@[simp] theorem youngBlock_fix :
    (youngBlock p).val *ᵥ youngPolytabloid p = youngPolytabloid p :=
  (existsUnique_polytabloid_block p).choose_spec.1

theorem youngBlock_injective (r n : ℕ) : Function.Injective (youngBlock (r := r) (n := n)) := by
  intro p q he
  have hp := youngBlock_fix p
  rw [he] at hp
  exact ((youngBlock q).property.dominates_of_fix hp (youngBlock_fix q)).antisymm
    ((youngBlock q).property.dominates_of_fix (youngBlock_fix q) hp)

/-- Every joint block is obtained, with no excess labels even for an empty alphabet. -/
theorem youngBlock_bijective (r n : ℕ) : Function.Bijective (youngBlock (r := r) (n := n)) := by
  obtain ⟨hf,hc⟩ := isotypic_blocks_finite_card_le r n
  let : Fintype (IsotypicProjection r n) := hf.fintype
  have hinj := youngBlock_injective r n
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, le_antisymm (Fintype.card_le_of_injective _ hinj) ?_⟩
  simpa only [Nat.card_eq_fintype_card] using hc

def dominantWeightBlockEquiv (r n : ℕ) : DominantWeight r n ≃ IsotypicProjection r n :=
  Equiv.ofBijective youngBlock (youngBlock_bijective r n)

/-- The Schur–Weyl labels are precisely the diagrams of size n with at most r rows. -/
def youngDiagramBlockEquiv (r n : ℕ) : BoundedYoungDiagram r n ≃ IsotypicProjection r n :=
  (youngDiagramEquiv r n).trans (dominantWeightBlockEquiv r n)

theorem youngDiagramBlockEquiv_apply (Y : BoundedYoungDiagram r n) :
    youngDiagramBlockEquiv r n Y = youngBlock (youngDiagramEquiv r n Y) := rfl

end
end Decoupling.Representation
