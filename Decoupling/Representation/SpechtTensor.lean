import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Injectivity of evaluation on the multiplicity space

Expand a tensor in a basis of the irreducible factor. By Schur's lemma and
Jacobson density, a group algebra element can send one basis vector to any
chosen vector and kill all the others. Applying this element to an evaluation
relation separates its intertwining maps. No finiteness of the target is needed.
-/

open scoped MonoidAlgebra TensorProduct

namespace Decoupling.Representation

noncomputable section

variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : _root_.Representation ℂ G V) (τ : _root_.Representation ℂ G W)

/-- Evaluation of a vector against an intertwiner into the ambient representation. -/
def spechtTensorEval : V ⊗[ℂ] (ρ.IntertwiningMap τ) →ₗ[ℂ] W :=
  TensorProduct.lift (_root_.Representation.IntertwiningMap.toLinearMapl ρ τ).flip

@[simp]
theorem spechtTensorEval_tmul (x : V) (F : ρ.IntertwiningMap τ) :
    spechtTensorEval ρ τ (x ⊗ₜ[ℂ] F) = F x := rfl

private theorem tensor_expansion {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ V)
    (z : V ⊗[ℂ] (ρ.IntertwiningMap τ)) :
    ∃ F : ι → ρ.IntertwiningMap τ, z = ∑ i, b i ⊗ₜ[ℂ] F i := by
  induction z with
  | tmul x f =>
    refine ⟨fun i ↦ b.repr x i • f, ?_⟩
    simp only [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, b.sum_repr]
  | add x y hx hy =>
    obtain ⟨f, rfl⟩ := hx
    obtain ⟨g, rfl⟩ := hy
    exact ⟨fun i ↦ f i + g i, by simp only [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩

private theorem intertwines_algebra (F : ρ.IntertwiningMap τ) (a : ℂ[G]) (x : V) :
    τ.asAlgebraHom a (F x) = F (ρ.asAlgebraHom a x) := by
  let f := _root_.Representation.IntertwiningMap.equivLinearMapAsModule ρ τ F
  exact (map_smul f a (ρ.asModuleEquiv.symm x)).symm

variable [FiniteDimensional ℂ V] [ρ.IsIrreducible]

private theorem realizes_on_basis {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ V)
    (f : V →ₗ[ℂ] V) : ∃ a : ℂ[G], ∀ i, ρ.asAlgebraHom a (b i) = f (b i) := by
  classical
  let T : Module.End (Module.End ℂ[G] ρ.asModule) ρ.asModule :=
    { toFun := fun v ↦ ρ.asModuleEquiv.symm (f (ρ.asModuleEquiv v))
      map_add' := by intros; simp
      map_smul' := by
        intro A x
        obtain ⟨z, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed ℂ).2 A
        exact map_smul f z (ρ.asModuleEquiv x) }
  let u : ι → ρ.asModule := fun i ↦ ρ.asModuleEquiv.symm (b i)
  obtain ⟨a, ha⟩ := jacobson_density T (Finset.univ.image u)
  exact ⟨a, fun i ↦ (ha (u i) (Finset.mem_image_of_mem u (Finset.mem_univ i))).symm⟩

/-- An irreducible complex representation tensored with its multiplicity space
embeds in the ambient representation by evaluation. -/
theorem spechtTensorEval_injective : Function.Injective (spechtTensorEval ρ τ) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  let b := Module.finBasis ℂ V
  obtain ⟨F, rfl⟩ := tensor_expansion ρ τ b z
  rw [map_sum] at hz
  simp only [spechtTensorEval_tmul] at hz
  have hF (i) : F i = 0 := by
    apply _root_.Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    obtain ⟨a, ha⟩ := realizes_on_basis ρ b ((b.coord i).smulRight x)
    have he := congrArg (τ.asAlgebraHom a) hz
    rw [map_sum, map_zero] at he
    simp only [intertwines_algebra, ha, LinearMap.smulRight_apply] at he
    rw [Finset.sum_eq_single i] at he
    · simpa [Module.Basis.coord_apply] using he
    · intro j _ hj
      simp [Module.Basis.coord_apply, hj.symm]
    · simp
  simp [hF]

end

end Decoupling.Representation
