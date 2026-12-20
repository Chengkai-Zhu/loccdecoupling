/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Decoupling.Representation.SpechtModule

/-!
# Highest-weight line of a polytabloid

An upper triangular matrix can only decrease row indices. A column-distinct
output word obtained this way still indexes cells of the same diagram. Since
the diagram has exactly as many cells as positions, both indexings are
bijections. Equality of the sums of row indices then forces equality at every
position, leaving only the diagonal term.
-/

open QIT QIT.TensorPower Matrix

namespace Decoupling.Representation

variable {r n : ℕ} {p : DominantWeight r n} {x y : Fin n → Fin r}

private theorem reindex_cells (hd : ColumnDistinct p y)
    (hc : ∀ i, youngCol p i < (p.val (y i)).val) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i, youngRow p (τ i) = y i := by
  choose f hf hg using fun i ↦ youngCell_exists p (y i) (youngCol p i) (hc i)
  have hinj : Function.Injective f := by
    intro i j he
    apply hd
    exact Prod.ext (by change y i = y j; rw [← hf i, ← hf j, he])
      (by change youngCol p i = youngCol p j; rw [← hg i, ← hg j, he])
  exact ⟨Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩, hf⟩

private theorem reindex_support (hx : youngPolytabloid p x ≠ 0) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i, youngRow p (τ i) = x i := by
  have hd : ColumnDistinct p x := (youngPolytabloid_alternating p).injective hx
  exact reindex_cells hd (hd.col_lt
    (Classical.byContradiction fun hn ↦ hx (youngPolytabloid_profile p x hn)))

/-- Among column-distinct fillings, no word strictly below a term of the
polytabloid in the coordinatewise order can occur. -/
theorem ColumnDistinct.eq_of_le_polytabloid (hd : ColumnDistinct p y)
    (hx : youngPolytabloid p x ≠ 0) (hle : ∀ i, y i ≤ x i) : y = x := by
  have hdx : ColumnDistinct p x := (youngPolytabloid_alternating p).injective hx
  have hc := hdx.col_lt (Classical.byContradiction fun hn ↦ hx (youngPolytabloid_profile p x hn))
  obtain ⟨τ, hτ⟩ := reindex_cells hd fun i ↦
    lt_of_lt_of_le (hc i) (p.property.1 _ _ (hle i))
  obtain ⟨σ, hσ⟩ := reindex_support hx
  have he : ∑ i, (y i).val = ∑ i, (x i).val := by
    simp_rw [← hτ, ← hσ]
    exact (Equiv.sum_comp τ (fun j ↦ (youngRow p j).val)).trans
      (Equiv.sum_comp σ (fun j ↦ (youngRow p j).val)).symm
  funext i
  by_contra hn
  have hi : (y i).val < (x i).val := lt_of_le_of_ne (hle i) (fun h ↦ hn (Fin.ext h))
  exact he.not_lt (Finset.sum_lt_sum (fun j _ ↦ (hle j : (y j).val ≤ (x j).val))
    ⟨i, Finset.mem_univ i, hi⟩)

/-- The highest weight acts by the product of the diagonal entries, each
repeated once per cell in its row. No invertibility assumption is needed. -/
theorem upper_mulVec_polytabloid_eq (p : DominantWeight r n) (B : CMatrix (Fin r))
    (hb : ∀ i j, j < i → B i j = 0) :
    tensorPowMatrixPi B n *ᵥ youngPolytabloid p =
      (∏ i, B (youngRow p i) (youngRow p i)) • youngPolytabloid p := by
  have hc : tensorPowMatrixPi B n ∈ permutationCommutant (Fin r) n :=
    collectiveUnitarySpan_le_permutationCommutant r n
      (tensorPowMatrixPi_mem_collectiveUnitarySpan n B)
  have ha := youngPolytabloid_alternating p
  funext y
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hd : ColumnDistinct p y
  · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single y]
    · by_cases hy : youngPolytabloid p y = 0
      · rw [hy, mul_zero, mul_zero]
      obtain ⟨τ, hτ⟩ := reindex_support hy
      rw [tensorPowMatrixPi_apply]
      congr 1
      simp_rw [← hτ]
      exact Equiv.prod_comp τ (fun i ↦ B (youngRow p i) (youngRow p i))
    · intro x _ hxy
      by_contra hn
      have hx := right_ne_zero_of_mul hn
      apply hxy
      symm
      apply hd.eq_of_le_polytabloid hx
      intro i
      by_contra! hi
      apply left_ne_zero_of_mul hn
      rw [tensorPowMatrixPi_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hb _ _ hi)
    · simp
  · have hy : youngPolytabloid p y = 0 := by
      by_contra hn
      exact hd (ha.injective hn)
    rw [hy, mul_zero]
    by_contra hn
    exact hd ((ha.mulVec hc).injective hn)

/-- Upper triangular matrices preserve the polytabloid line in every tensor degree. -/
theorem upper_mulVec_polytabloid (p : DominantWeight r n) (B : CMatrix (Fin r))
    (hb : ∀ i j, j < i → B i j = 0) :
    ∃ c : ℂ, tensorPowMatrixPi B n *ᵥ youngPolytabloid p = c • youngPolytabloid p :=
  ⟨_, upper_mulVec_polytabloid_eq p B hb⟩

/-- In row-length coordinates the eigenvalue is the monomial of weight p. -/
theorem upper_mulVec_polytabloid_weight (p : DominantWeight r n) (B : CMatrix (Fin r))
    (hb : ∀ i j, j < i → B i j = 0) :
    tensorPowMatrixPi B n *ᵥ youngPolytabloid p =
      (∏ i, B i i ^ (p.val i).val) • youngPolytabloid p := by
  rw [upper_mulVec_polytabloid_eq p B hb]
  have h := fin_prod_phase_eq_wordProfileCharacter r n (fun i ↦ B i i) (youngRow p)
  rw [youngRow_profile] at h
  exact congrArg (fun c : ℂ ↦ c • youngPolytabloid p) h

end Decoupling.Representation
