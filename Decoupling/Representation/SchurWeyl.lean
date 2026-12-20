import Decoupling.Representation.SpechtDirectSum
import Decoupling.Representation.SpechtTensor
import Decoupling.Representation.WeylShuffle

/-!
# Schur–Weyl decomposition on the word basis

A pure tensor in a diagram summand consists of a Specht vector and a
multiplicity intertwiner. The decomposition evaluates the intertwiner on
that vector. Thus the permutation and collective actions act on separate
factors, as seen on the spanning pure tensors.
-/

open scoped Classical DirectSum TensorProduct
open QIT Matrix

namespace Decoupling.Representation
noncomputable section

variable {r n : ℕ} (Y : BoundedYoungDiagram r n)

/-- The permutation factor for a bounded diagram. -/
abbrev SpechtFactor := (spechtModule (youngDiagramEquiv r n Y)).toSubmodule

/-- The collective factor for the same diagram. -/
abbrev WeylFactor := WeylSpace (youngDiagramEquiv r n Y)

/-- A labelled tensor summand. -/
abbrev SchurWeylSummand := SpechtFactor Y ⊗[ℂ] WeylFactor Y

theorem range_spechtTensorEval :
    LinearMap.range (spechtTensorEval (spechtRepresentation (youngDiagramEquiv r n Y))
      (permRepresentation (Fin r) n)) = spechtBlockSpace Y := by
  let p := youngDiagramEquiv r n Y
  let e := (diagramSpecht_equiv Y).some
  let T := spechtTensorEval (spechtRepresentation p) (permRepresentation (Fin r) n)
  change LinearMap.range T = LinearMap.range (spechtProjection Y).mulVecLin
  rw [range_spechtProjection]
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul x F =>
      apply Submodule.mem_iSup_of_mem (F.comp e.toIntertwiningMap)
      refine ⟨e.symm x, ?_⟩
      change F (e (e.symm x)) = F x
      rw [e.apply_symm_apply]
  · apply iSup_le
    intro F
    rintro _ ⟨x,rfl⟩
    refine ⟨(e x) ⊗ₜ[ℂ] (F.comp e.symm.toIntertwiningMap), ?_⟩
    change F (e.symm (e x)) = F x
    rw [e.symm_apply_apply]

/-- Evaluation identifies the tensor product with the projected subspace. -/
def schurWeylBlockEquiv : SchurWeylSummand Y ≃ₗ[ℂ] spechtBlockSpace Y :=
  have _hir := specht_irreducible (youngDiagramEquiv r n Y)
  (LinearEquiv.ofInjective _ (spechtTensorEval_injective
    (spechtRepresentation (youngDiagramEquiv r n Y)) (permRepresentation (Fin r) n))).trans
      (LinearEquiv.ofEq _ _ (range_spechtTensorEval Y))

@[simp] theorem schurWeylBlockEquiv_tmul (x : SpechtFactor Y) (F : WeylFactor Y) :
    (schurWeylBlockEquiv Y (x ⊗ₜ[ℂ] F)).val = F x := rfl

/-- The tensor power is the direct sum of the Specht and Weyl tensor products. -/
def schurWeylEquiv (r n : ℕ) :
    (⨁ Y : BoundedYoungDiagram r n, SchurWeylSummand Y) ≃ₗ[ℂ] WordSpace r n :=
  (DirectSum.congrLinearEquiv schurWeylBlockEquiv).trans (spechtBlockEquiv r n)

@[simp] theorem schurWeylEquiv_lof_tmul (x : SpechtFactor Y) (F : WeylFactor Y) :
    schurWeylEquiv r n (DirectSum.lof ℂ _ SchurWeylSummand Y (x ⊗ₜ[ℂ] F)) = F x := by
  rw [schurWeylEquiv, LinearEquiv.trans_apply, DirectSum.coe_congrLinearEquiv,
    DirectSum.lmap_lof, spechtBlockEquiv_lof]
  rfl

/-- On every summand, the two commuting actions transform the two factors separately. -/
theorem schurWeylEquiv_joint (x : SpechtFactor Y) (F : WeylFactor Y)
    (U : Matrix.unitaryGroup (Fin r) ℂ) (σ : Equiv.Perm (Fin n)) :
    (jointWordAction r n (U,σ)).val *ᵥ
        schurWeylEquiv r n (DirectSum.lof ℂ _ SchurWeylSummand Y (x ⊗ₜ[ℂ] F)) =
      schurWeylEquiv r n (DirectSum.lof ℂ _ SchurWeylSummand Y
        (spechtRepresentation (youngDiagramEquiv r n Y) σ x ⊗ₜ[ℂ]
          weylRepresentation (youngDiagramEquiv r n Y) U F)) := by
  rw [schurWeylEquiv_lof_tmul, schurWeylEquiv_lof_tmul, weylRepresentation_apply,
    jointWordAction_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVecLin_apply (permMatrix n σ),
    permMatrix_mulVecLin]
  exact congrArg (diagUnitaryMatrix r n U *ᵥ ·) (LinearMap.congr_fun (F.isIntertwining' σ) x).symm

/-- Counting dimensions of the tensor summands. -/
theorem sum_specht_weyl_finrank (r n : ℕ) :
    ∑ Y : BoundedYoungDiagram r n,
      Module.finrank ℂ (SpechtFactor Y) * Module.finrank ℂ (WeylFactor Y) = r ^ n := by
  rw [← sum_finrank_spechtBlockSpace]
  refine Finset.sum_congr rfl fun Z _ ↦ ?_
  rw [← (schurWeylBlockEquiv Z).finrank_eq]
  change _ = Module.finrank ℂ (SpechtFactor Z ⊗[ℂ] WeylFactor Z)
  rw [Module.finrank_tensorProduct]

private theorem fixes_evaluation (F : WeylFactor Y) :
    spechtProjection Y *ᵥ weylEvaluation (youngDiagramEquiv r n Y) F =
      weylEvaluation (youngDiagramEquiv r n Y) F := by
  have h := (schurWeylBlockEquiv Y
    (spechtGenerator (youngDiagramEquiv r n Y) ⊗ₜ[ℂ] F)).property
  change weylEvaluation (youngDiagramEquiv r n Y) F ∈
    LinearMap.range (spechtProjection Y).mulVecLin at h
  obtain ⟨x,hx⟩ := h
  rw [← hx, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, (spechtProjection_isotypic Y).idem]

/-- Distinct diagrams also have inequivalent collective factors. The central
projection is in the span of collective operators, so every intertwiner
respects its action. -/
theorem weyl_shape_eq_of_equiv (Z : BoundedYoungDiagram r n)
    (e : (weylRepresentation (youngDiagramEquiv r n Y)).Equiv
      (weylRepresentation (youngDiagramEquiv r n Z))) : Y = Z := by
  let p := youngDiagramEquiv r n Y
  let q := youngDiagramEquiv r n Z
  let F := spechtInclusion p
  let f := weylEvaluation p
  let g := weylEvaluation q
  have h : ∃ T : WeylSpace p, spechtProjection Y *ᵥ f F = f T ∧
      spechtProjection Y *ᵥ g (e F) = g (e T) := by
    refine Submodule.span_induction (p := fun A _ ↦
      ∃ T : WeylSpace p, A *ᵥ f F = f T ∧ A *ᵥ g (e F) = g (e T))
      ?_ ?_ ?_ ?_ (spechtProjection_isotypic Y).collective
    · rintro _ ⟨U,rfl⟩
      refine ⟨weylRepresentation p U F, rfl, ?_⟩
      have he : e (weylRepresentation p U F) = weylRepresentation q U (e F) :=
        LinearMap.congr_fun (e.isIntertwining' U) F
      rw [he]
      rfl
    · exact ⟨0, by rw [Matrix.zero_mulVec, map_zero],
        by rw [Matrix.zero_mulVec, map_zero, map_zero]⟩
    · rintro A B _ _ ⟨T,hT,hT'⟩ ⟨S,hS,hS'⟩
      exact ⟨T+S, by rw [Matrix.add_mulVec, hT, hS, map_add],
        by rw [Matrix.add_mulVec, hT', hS', map_add, map_add]⟩
    · rintro c A _ ⟨T,hT,hT'⟩
      exact ⟨c • T, by rw [Matrix.smul_mulVec, hT, map_smul],
        by rw [Matrix.smul_mulVec, hT', map_smul, map_smul]⟩
  obtain ⟨T,hT,hT'⟩ := h
  have ht : T = F := weylEvaluation_injective p (hT.symm.trans (fixes_evaluation Y F))
  rw [ht] at hT'
  by_contra hn
  have hz : g (e F) = 0 := by
    calc
      _ = spechtProjection Y *ᵥ (spechtProjection Z *ᵥ g (e F)) := by
        rw [show spechtProjection Z *ᵥ g (e F) = _ from fixes_evaluation Z (e F), hT']
      _ = 0 := by rw [Matrix.mulVec_mulVec, spechtProjection_orthogonal r n hn, Matrix.zero_mulVec]
  have he0 : e F = 0 := weylEvaluation_injective q (hz.trans (map_zero g).symm)
  apply spechtInclusion_ne_zero p
  exact e.toLinearEquiv.injective (he0.trans (map_zero e).symm)

end
end Decoupling.Representation
