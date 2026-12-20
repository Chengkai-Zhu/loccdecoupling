import Decoupling.Representation.SpechtIsotypic

/-!
# The collective representation on the Specht multiplicity space

A nonzero intertwiner from a Specht module is a split injection. Postcomposition
with the permutation commutant thus generates the entire multiplicity space.
By Schur–Weyl duality the orbit under collective unitaries already spans it.
-/

open QIT Matrix
open _root_.Representation

namespace Decoupling.Representation
noncomputable section

variable {r n : ℕ} (p : DominantWeight r n)

/-- The multiplicity space of the Specht representation in the tensor power. -/
abbrev WeylSpace := (spechtRepresentation p).IntertwiningMap (permRepresentation (Fin r) n)

/-- The distinguished inclusion of the row-tabloid model. -/
def spechtInclusion : WeylSpace p :=
  ⟨(spechtModule p).toSubmodule.subtype, fun _ ↦ rfl⟩

theorem spechtInclusion_ne_zero : spechtInclusion p ≠ 0 := by
  intro h
  exact youngPolytabloid_ne_zero p (show spechtInclusion p (spechtGenerator p) = 0 by
    rw [h]; rfl)

/-- The collective unitary acts by postcomposition. -/
def weylRepresentation :
    _root_.Representation ℂ (Matrix.unitaryGroup (Fin r) ℂ) (WeylSpace p) where
  toFun U := {
    toFun := fun F ↦ {
      toLinearMap := (diagUnitaryMatrix r n U).mulVecLin.comp F.toLinearMap
      isIntertwining' := by
        intro σ
        apply LinearMap.ext
        intro x
        change diagUnitaryMatrix r n U *ᵥ F (spechtRepresentation p σ x) =
          permRepresentation (Fin r) n σ (diagUnitaryMatrix r n U *ᵥ F x)
        rw [F.isIntertwining, ← permMatrix_mulVecLin, Matrix.mulVecLin_apply,
          Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          diagUnitaryMatrix_commute_permMatrix] }
    map_add' := by
      intro F G
      apply IntertwiningMap.ext
      apply LinearMap.ext
      intro x
      exact Matrix.mulVec_add _ (F x) (G x)
    map_smul' := by
      intro c F
      apply IntertwiningMap.ext
      apply LinearMap.ext
      intro x
      exact Matrix.mulVec_smul _ c (F x) }
  map_one' := by
    apply LinearMap.ext
    intro F
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change diagUnitaryMatrix r n 1 *ᵥ F x = F x
    rw [diagUnitaryMatrix_one, Matrix.one_mulVec]
  map_mul' := by
    intro U V
    apply LinearMap.ext
    intro F
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change diagUnitaryMatrix r n (U * V) *ᵥ F x =
      diagUnitaryMatrix r n U *ᵥ (diagUnitaryMatrix r n V *ᵥ F x)
    rw [diagUnitaryMatrix_mul, Matrix.mulVec_mulVec]

theorem weylRepresentation_apply (U : Matrix.unitaryGroup (Fin r) ℂ) (F : WeylSpace p) (x) :
    weylRepresentation p U F x = diagUnitaryMatrix r n U *ᵥ F x := rfl

/-- Evaluation on the polytabloid generator embeds the multiplicity space into words. -/
def weylEvaluation : WeylSpace p →ₗ[ℂ] WordSpace r n where
  toFun F := F (spechtGenerator p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem weylEvaluation_injective : Function.Injective (weylEvaluation p) := by
  have hir := specht_irreducible p
  apply (injective_iff_map_eq_zero _).mpr
  intro F hf
  exact (IsIrreducible.injective_or_eq_zero F).resolve_left fun h ↦
    spechtGenerator_ne_zero p (h (hf.trans (map_zero F).symm))

private theorem exists_collective_map (F H : WeylSpace p) (hf : F ≠ 0) :
    ∃ A ∈ collectiveUnitarySpan r n, ∀ x, A *ᵥ F x = H x := by
  have hir := specht_irreducible p
  obtain ⟨G,hg⟩ := specht_split_intertwiner F hf
  let T := H.comp G
  refine ⟨LinearMap.toMatrix' T.toLinearMap, permutationCommutant_le_collectiveUnitarySpan r n
    ((mem_permutationCommutant_iff n).mpr ?_), ?_⟩
  · intro σ
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec, ← Matrix.mulVecLin_apply, permMatrix_mulVecLin,
      ← Matrix.mulVecLin_apply, permMatrix_mulVecLin]
    exact (LinearMap.congr_fun (T.isIntertwining' σ) x).symm
  · intro x
    rw [LinearMap.toMatrix'_mulVec]
    change H (G (F x)) = H x
    exact congrArg H (hg x)

theorem weyl_orbit_spans (F : WeylSpace p) (hf : F ≠ 0) (H : WeylSpace p) :
    H ∈ Submodule.span ℂ (Set.range fun U ↦ weylRepresentation p U F) := by
  let S := Submodule.span ℂ (Set.range fun U ↦ weylRepresentation p U F)
  obtain ⟨A,hA,h⟩ := exists_collective_map p F H hf
  have ha : ∃ T ∈ S, ∀ x, A *ᵥ F x = T x := by
    refine Submodule.span_induction (p := fun B _ ↦ ∃ T ∈ S, ∀ x, B *ᵥ F x = T x)
      ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨U,rfl⟩
      exact ⟨_, Submodule.subset_span ⟨U,rfl⟩, fun _ ↦ rfl⟩
    · exact ⟨0, S.zero_mem, fun x ↦ Matrix.zero_mulVec _⟩
    · rintro B C _ _ ⟨T,ht,he⟩ ⟨U,hu,hf'⟩
      exact ⟨T+U, S.add_mem ht hu, fun x ↦ by rw [Matrix.add_mulVec, he, hf']; rfl⟩
    · rintro c B _ ⟨T,ht,he⟩
      exact ⟨c • T, S.smul_mem c ht, fun x ↦ by rw [Matrix.smul_mulVec, he]; rfl⟩
  obtain ⟨T,ht,he⟩ := ha
  have ht' : H = T := IntertwiningMap.ext (LinearMap.ext fun x ↦ (h x).symm.trans (he x))
  exact ht'.symm ▸ ht

/-- The collective action on the multiplicity space is irreducible. -/
theorem weyl_irreducible : (weylRepresentation p).IsIrreducible := by
  have hnt : Nontrivial (Subrepresentation (weylRepresentation p)) := by
    refine ⟨⊤, ⊥, fun he ↦ spechtInclusion_ne_zero p ?_⟩
    have h : spechtInclusion p ∈ (⊤ : Subrepresentation (weylRepresentation p)) := trivial
    rw [he] at h
    exact h
  apply IsSimpleOrder.of_forall_eq_top
  intro S hs
  obtain ⟨F,hf,hne⟩ : ∃ F ∈ S, F ≠ 0 := by
    by_contra! h
    exact hs (bot_unique fun x hx ↦ h x hx)
  apply top_unique
  intro H _
  have h : Submodule.span ℂ (Set.range fun U ↦ weylRepresentation p U F) ≤ S.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨U,rfl⟩
    exact S.apply_mem_toSubmodule U hf
  exact h (weyl_orbit_spans p F hne H)

end
end Decoupling.Representation
