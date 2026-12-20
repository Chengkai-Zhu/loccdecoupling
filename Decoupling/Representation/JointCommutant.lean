import Decoupling.Representation.SpechtDirectSum
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Operators commuting with both Schur–Weyl actions

Restriction to a nonzero irreducible joint block supplies an eigenvector
over ℂ. Its joint orbit then forces scalar action on that entire block.
No normality or positivity hypothesis is imposed on the operator.
-/

open QIT Matrix

namespace Decoupling.Representation

variable {r n : ℕ} {A : CMatrix (Fin n → Fin r)}

/-- A simultaneous intertwiner acts by a scalar on each labelled summand. -/
theorem spechtProjection_scalar (hu : A ∈ unitaryCommutant r n)
    (hp : A ∈ permutationCommutant (Fin r) n) (Y : BoundedYoungDiagram r n) :
    ∃ c : ℂ, A * spechtProjection Y = c • spechtProjection Y := by
  let P := spechtProjection Y
  have H : IsotypicBlock r n P := spechtProjection_isotypic Y
  have he : ∃ v, P *ᵥ v ≠ 0 := by
    by_contra! h
    exact H.ne_zero (Matrix.mulVec_injective (funext fun v ↦ (h v).trans
      (Matrix.zero_mulVec _).symm))
  obtain ⟨v,hv⟩ := he
  let _ : Nontrivial (spechtBlockSpace Y) :=
    ⟨⟨⟨P *ᵥ v, v, rfl⟩, 0, fun h ↦ hv (congrArg Subtype.val h)⟩⟩
  have ha : ∀ z ∈ spechtBlockSpace Y, A.mulVecLin z ∈ spechtBlockSpace Y := by
    rintro _ ⟨w, rfl⟩
    refine ⟨A *ᵥ w, ?_⟩
    change P *ᵥ A *ᵥ w = A *ᵥ P *ᵥ w
    rw [Matrix.mulVec_mulVec, H.central (.inl hu), Matrix.mulVec_mulVec]
  let T : Module.End ℂ (spechtBlockSpace Y) := A.mulVecLin.restrict ha
  obtain ⟨c,hc⟩ := T.exists_eigenvalue
  obtain ⟨x,hx⟩ := hc.exists_hasEigenvector
  have hx0 : x.val ≠ 0 := fun h ↦ hx.2 (Subtype.ext h)
  have hAx : A *ᵥ x.val = c • x.val := congrArg Subtype.val hx.apply_eq_smul
  have hPx : P *ᵥ x.val = x.val := by
    obtain ⟨w,hw⟩ := x.property
    change P *ᵥ w = x.val at hw
    rw [← hw, Matrix.mulVec_mulVec, H.idem]
  refine ⟨c, Matrix.mulVec_injective (funext fun y ↦ ?_)⟩
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
  have hy := H.irreducible x.val hx0 hPx (P *ᵥ y) (by rw [Matrix.mulVec_mulVec, H.idem])
  refine Submodule.span_induction (p := fun z _ ↦ A *ᵥ z = c • z) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨g, rfl⟩
    have hg : (jointWordAction r n g).1 * A = A * (jointWordAction r n g).1 := by
      rw [jointWordAction_apply, Matrix.mul_assoc, (mem_permutationCommutant_iff n).mp hp,
        ← Matrix.mul_assoc, (mem_unitaryCommutant_iff r n).mp hu, Matrix.mul_assoc]
    rw [Matrix.mulVec_mulVec, ← hg, ← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_smul]
  · simp
  · intro u w _ _ h₁ h₂
    rw [Matrix.mulVec_add, h₁, h₂, smul_add]
  · intro d u _ h
    rw [Matrix.mulVec_smul, h, smul_comm]

private theorem select_block (c : BoundedYoungDiagram r n → ℂ) (Y : BoundedYoungDiagram r n) :
    (∑ Z, c Z • spechtProjection Z) * spechtProjection Y = c Y • spechtProjection Y := by
  rw [Finset.sum_mul, Fintype.sum_eq_single Y]
  · rw [Matrix.smul_mul, (spechtProjection_isotypic Y).idem]
  intro Z h
  rw [Matrix.smul_mul, spechtProjection_orthogonal r n h, smul_zero]

/-- The joint commutant consists exactly of unique linear combinations
of the labelled orthogonal projections. -/
theorem jointCommutant_iff :
    A ∈ unitaryCommutant r n ∧ A ∈ permutationCommutant (Fin r) n ↔
      ∃! c : BoundedYoungDiagram r n → ℂ, A = ∑ Y, c Y • spechtProjection Y := by
  constructor
  · rintro ⟨hu, hp⟩
    choose c hc using spechtProjection_scalar hu hp
    refine ⟨c, ?_, ?_⟩
    · simp_rw [← hc, ← Finset.mul_sum, sum_spechtProjection, Matrix.mul_one]
    intro d hd
    funext Y
    apply smul_left_injective ℂ (spechtProjection_isotypic Y).ne_zero
    change d Y • spechtProjection Y = c Y • spechtProjection Y
    rw [← hc, hd, select_block]
  rintro ⟨c, rfl, _⟩
  exact ⟨Subalgebra.sum_mem _ (fun Y _ ↦ Subalgebra.smul_mem _ (spechtProjection_isotypic Y).unitaryComm _),
    Subalgebra.sum_mem _ (fun Y _ ↦ Subalgebra.smul_mem _ (spechtProjection_isotypic Y).permComm _)⟩

end Decoupling.Representation
