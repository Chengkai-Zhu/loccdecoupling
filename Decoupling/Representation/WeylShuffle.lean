import Decoupling.Representation.WeylDimension
import Decoupling.Representation.WeylLog
import Decoupling.Representation.SpechtResolution

/-!
# Diagram and multiplicity counts in the shuffle bound

These results provide the dimension side of Eq. `sm:eq:shuffleinfo`, with
a maximum over the actual Specht labels. They use no entropy assumptions.
-/

open QIT

namespace Decoupling.Representation
noncomputable section

variable {r n : ℕ}

/-- Multiplicity of the diagram in the tensor power, using the same domain
representation as the isotypic range theorem. -/
abbrev DiagramMultiplicity (Y : BoundedYoungDiagram r n) :=
  (diagramSpecht (n := n) ⟨Y.val,Y.property.1⟩).IntertwiningMap (permRepresentation (Fin r) n)

/-- Changing between the padded and unpadded Specht models by precomposition. -/
def diagramMultiplicityEquiv (Y : BoundedYoungDiagram r n) :
    DiagramMultiplicity Y ≃ₗ[ℂ] WeylSpace (youngDiagramEquiv r n Y) :=
  let e := (diagramSpecht_equiv Y).some
  { toFun := fun F ↦ F.comp e.symm.toIntertwiningMap
    invFun := fun G ↦ G.comp e.toIntertwiningMap
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    left_inv := fun F ↦ by
      apply _root_.Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro x
      change F (e.symm (e x)) = F x
      rw [e.symm_apply_apply]
    right_inv := fun G ↦ by
      apply _root_.Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro x
      change G (e (e.symm x)) = G x
      rw [e.apply_symm_apply] }

theorem diagramMultiplicity_bounds (Y : BoundedYoungDiagram r n) :
    0 < Module.finrank ℂ (DiagramMultiplicity Y) ∧
      Module.finrank ℂ (DiagramMultiplicity Y) ≤ (n + 1) ^ (r * (r - 1) / 2) := by
  rw [(diagramMultiplicityEquiv Y).finrank_eq]
  exact ⟨weyl_dimension_pos _, weyl_dimension_le _⟩

theorem diagramCard_bounds (r n : ℕ) (hr : 0 < r) :
    0 < Fintype.card (BoundedYoungDiagram r n) ∧
      Fintype.card (BoundedYoungDiagram r n) ≤ (n + 1) ^ (r - 1) := by
  rw [Fintype.card_congr (youngDiagramEquiv r n)]
  refine ⟨Fintype.card_pos_iff.mpr ?_, dominantWeight_card_le_pow r n hr⟩
  let z : Fin r := ⟨0,hr⟩
  refine ⟨fun i ↦ if i = z then Fin.last n else 0, ?_, ?_⟩
  · intro i j hij
    by_cases he : j = z
    · have hi : i = z := Fin.ext (by subst j; exact Nat.eq_zero_of_le_zero hij)
      rw [hi, he]
    · simp [he]
  · simp [apply_ite Fin.val]

/-- The logarithm of the number of diagrams plus twice the maximum logarithmic
multiplicity is at most (r² − 1) log₂(n + 1). -/
theorem shuffle_dimension_log_le (r n : ℕ) (hr : 0 < r) :
    Real.logb 2 (Fintype.card (BoundedYoungDiagram r n) : ℝ) +
      2 * (⨆ Y : BoundedYoungDiagram r n,
        Real.logb 2 (Module.finrank ℂ (DiagramMultiplicity Y) : ℝ)) ≤
      ((r : ℝ) ^ 2 - 1) * Real.logb 2 ((n : ℝ) + 1) := by
  obtain ⟨hm,hm'⟩ := diagramCard_bounds r n hr
  have : Nonempty (BoundedYoungDiagram r n) := Fintype.card_pos_iff.mp hm
  let f := fun Y : BoundedYoungDiagram r n ↦
    Real.logb 2 (Module.finrank ℂ (DiagramMultiplicity Y) : ℝ)
  obtain ⟨Y,_,hY⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have he : (⨆ Z, f Z) = f Y := le_antisymm
    (ciSup_le fun Z ↦ hY Z (Finset.mem_univ _))
    (le_ciSup (Set.finite_range f).bddAbove Y)
  rw [he]
  obtain ⟨hd,hd'⟩ := diagramMultiplicity_bounds Y
  exact weyl_log_bound r n _ _ hr hm hd hm' hd'

end
end Decoupling.Representation
