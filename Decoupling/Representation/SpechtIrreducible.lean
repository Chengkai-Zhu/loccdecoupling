/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Decoupling.Representation.SpechtModule

/-!
# Irreducibility and separation of the Specht modules

The simultaneous sign space for the column group is the line spanned by the
cyclic polytabloid. Under an equivalence the polytabloid remains alternating
for its original columns, so the shape must dominate the target profile.
-/

namespace Decoupling.Representation

variable {r n : ℕ} {p q : DominantWeight r n}

theorem spechtGenerator_ne_zero (p : DominantWeight r n) : spechtGenerator p ≠ 0 :=
  fun he ↦ youngPolytabloid_ne_zero p (congrArg Subtype.val he)

theorem spechtGenerator_sign (p : DominantWeight r n) (σ : Equiv.Perm (Fin n))
    (hσ : σ ∈ columnSubgroup (youngCol p)) :
    spechtRepresentation p σ (spechtGenerator p) = permSign n σ • spechtGenerator p := by
  apply Subtype.ext
  have he := (youngPolytabloid_alternating p).permMatrix_mulVec_eq σ hσ
  rw [permMatrix_mulVec] at he
  exact he

private theorem alternating_of_sign {v : (spechtModule q).toSubmodule}
    (hv : ∀ σ ∈ columnSubgroup (youngCol p),
      spechtRepresentation q σ v = permSign n σ • v) :
    ColumnAlternating (youngCol p) v.val := by
  intro σ hσ y
  have he := congrArg Subtype.val (hv σ⁻¹ ((columnSubgroup (youngCol p)).inv_mem hσ))
  change permActionLinearMap n σ⁻¹ v.val = permSign n σ⁻¹ • v.val at he
  have he' := congrFun he y
  rw [permActionLinearMap_apply, permuteWord_inv, perm_symm_inv, Pi.smul_apply,
    smul_eq_mul, permSign_inv] at he'
  exact he'

/-- Over the complex numbers the cyclic polytabloid affords an irreducible
representation of the symmetric group. -/
theorem specht_irreducible (p : DominantWeight r n) :
    (spechtRepresentation p).IsIrreducible := by
  refine irreducible_of_cyclic_eigenline (spechtRepresentation p) (spechtGenerator p)
    (spechtGenerator_ne_zero p)
    (cyclicGenerator_generates (permRepresentation (Fin r) n) (youngPolytabloid p))
    (fun σ ↦ σ ∈ columnSubgroup (youngCol p)) (permSign n) (spechtGenerator_sign p) ?_
  intro v hv
  exact ⟨v.val (youngRow p), Subtype.ext (alternating_eq_smul_polytabloid p
    (alternating_of_sign hv) (spechtModule_le_profile p v.property))⟩

/-- The nonzero image of a polytabloid contains a word of the target profile,
with no repeated letter in a column of the source tableau. -/
theorem specht_dominates_of_equiv
    (e : (spechtRepresentation p).Equiv (spechtRepresentation q)) : YoungDominates p q := by
  let v := e (spechtGenerator p)
  have hne : v ≠ 0 := by
    intro he
    apply spechtGenerator_ne_zero p
    apply e.toLinearEquiv.injective
    rw [map_zero]
    exact he
  have hv : ColumnAlternating (youngCol p) v.val := by
    apply alternating_of_sign
    intro σ hσ
    have he := LinearMap.congr_fun (e.isIntertwining' σ) (spechtGenerator p)
    change e (spechtRepresentation p σ (spechtGenerator p)) = spechtRepresentation q σ v at he
    rwa [spechtGenerator_sign p σ hσ, map_smul, eq_comm] at he
  obtain ⟨y, hy⟩ : ∃ y, v.val y ≠ 0 := by
    by_contra! hz
    exact hne (Subtype.ext (funext hz))
  have hd : ColumnDistinct p y := hv.injective hy
  exact hd.dominates (Classical.byContradiction fun hn ↦
    hy (spechtModule_le_profile q v.property y hn))

/-- Distinct dominant shapes give inequivalent Specht representations. -/
theorem specht_eq_of_equiv
    (e : (spechtRepresentation p).Equiv (spechtRepresentation q)) : p = q :=
  (specht_dominates_of_equiv e).antisymm (specht_dominates_of_equiv e.symm)

end Decoupling.Representation
