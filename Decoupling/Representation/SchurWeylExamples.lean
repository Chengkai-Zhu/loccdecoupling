import Decoupling.Representation.SchurWeyl

/-! Regression tests for the two factors and the labelled decomposition. -/

open scoped Classical DirectSum TensorProduct
open Matrix

namespace Decoupling.Representation

variable {r n : ℕ} (Y : BoundedYoungDiagram r n)

example : (spechtRepresentation (youngDiagramEquiv r n Y)).IsIrreducible ∧
    (weylRepresentation (youngDiagramEquiv r n Y)).IsIrreducible :=
  ⟨specht_irreducible _, weyl_irreducible _⟩

example (Z : BoundedYoungDiagram r n) (hne : Y ≠ Z) :
    IsEmpty ((weylRepresentation (youngDiagramEquiv r n Y)).Equiv
      (weylRepresentation (youngDiagramEquiv r n Z))) :=
  ⟨fun e ↦ hne (weyl_shape_eq_of_equiv Y Z e)⟩

-- The label of a pure tensor is detected by the corresponding projector.
example (x : SpechtFactor Y) (F : WeylFactor Y) :
    spechtProjection Y *ᵥ
      schurWeylEquiv r n (DirectSum.lof ℂ _ SchurWeylSummand Y (x ⊗ₜ[ℂ] F)) = F x := by
  rw [schurWeylEquiv_lof_tmul]
  obtain ⟨v,hv⟩ := (schurWeylBlockEquiv Y (x ⊗ₜ[ℂ] F)).property
  change spechtProjection Y *ᵥ v = F x at hv
  rw [← hv, Matrix.mulVec_mulVec, (spechtProjection_isotypic Y).idem]

example (x : SpechtFactor Y) (F : WeylFactor Y) (U : Matrix.unitaryGroup (Fin r) ℂ)
    (σ : Equiv.Perm (Fin n)) :
    (diagUnitaryMatrix r n U * permMatrix n σ) *ᵥ F x =
      weylRepresentation (youngDiagramEquiv r n Y) U F
        (spechtRepresentation (youngDiagramEquiv r n Y) σ x) := by
  simpa only [jointWordAction_apply, schurWeylEquiv_lof_tmul] using
    schurWeylEquiv_joint Y x F U σ

example :
    ∑ Z : BoundedYoungDiagram 2 3,
      Module.finrank ℂ (SpechtFactor Z) * Module.finrank ℂ (WeylFactor Z) = 8 :=
  sum_specht_weyl_finrank 2 3

#print axioms spechtTensorEval_injective
#print axioms spechtBlock_isInternal
#print axioms schurWeylBlockEquiv
#print axioms schurWeylEquiv
#print axioms schurWeylEquiv_joint
#print axioms sum_specht_weyl_finrank
#print axioms weyl_shape_eq_of_equiv

end Decoupling.Representation
