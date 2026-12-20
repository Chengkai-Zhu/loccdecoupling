import Decoupling.Representation.TensorPowerAction
import Mathlib.RepresentationTheory.Irreducible

/-!
# The regular orbit in the word representation

The orbit of the identity word under permutations of positions is free.
Evaluating on this orbit gives a map to any representation with a chosen vector.
-/

namespace Decoupling.Representation

noncomputable section

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : _root_.Representation ℂ (Equiv.Perm (Fin n)) V)

/-- Send the identity word's delta to `v` and extend equivariantly on its orbit.
All other orbits map to zero. -/
def wordOrbitIntertwiner (v : V) : (permRepresentation (Fin n) n).IntertwiningMap ρ where
  toLinearMap :=
    { toFun := fun x ↦ ∑ σ : Equiv.Perm (Fin n), x (permuteWord n σ id) • ρ σ v
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, smul_smul] }
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    change (∑ σ : Equiv.Perm (Fin n),
        x ((permuteWord n g).symm (permuteWord n σ id)) • ρ σ v) =
      ρ g (∑ σ : Equiv.Perm (Fin n), x (permuteWord n σ id) • ρ σ v)
    rw [map_sum]
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ ?_
    intro σ
    simp [Equiv.Perm.mul_apply, map_mul]

@[simp]
theorem wordOrbitIntertwiner_single_id (v : V) :
    wordOrbitIntertwiner ρ v (Pi.single id 1) = v := by
  change (∑ σ : Equiv.Perm (Fin n),
    (Pi.single id (1 : ℂ) : WordSpace n n) (permuteWord n σ id) • ρ σ v) = v
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · change (Pi.single id (1 : ℂ) : WordSpace n n) id • ρ 1 v = v
    simp
  intro σ _ hσ
  have hne : permuteWord n σ (id : Fin n → Fin n) ≠ id := by
    intro h
    apply hσ
    apply Equiv.ext
    intro i
    simpa using (congrFun h (σ i)).symm
  rw [Pi.single_eq_of_ne hne, zero_smul]

/-- Every irreducible representation of the symmetric group is a quotient of the
rank-`n` permutation representation on words of length `n`. -/
theorem exists_word_intertwiner [ρ.IsIrreducible] :
    ∃ F : (permRepresentation (Fin n) n).IntertwiningMap ρ, F ≠ 0 := by
  have : Nontrivial ρ.asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) ρ.asModule
  have : Nontrivial V := ρ.asModuleEquiv.toEquiv.symm.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨wordOrbitIntertwiner ρ v, fun h ↦ hv ?_⟩
  rw [← wordOrbitIntertwiner_single_id ρ v, h]
  rfl

end
end Decoupling.Representation
