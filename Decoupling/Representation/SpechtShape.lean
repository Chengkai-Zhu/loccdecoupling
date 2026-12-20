/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Decoupling.Representation.SpechtIrreducible
import Decoupling.Representation.YoungShapes

/-!
# Shape uniqueness for Specht representations over different alphabets

Comparing column contents as natural numbers allows the two row words to have
different alphabet sizes. Taking first differences of the prefix inequalities
in both directions recovers all the row lengths, including the zero padding.
-/

open Finset

namespace Decoupling.Representation

variable {r s n : ℕ} {p : DominantWeight r n} {q : DominantWeight s n}

private def prefixLetters (y : Fin n → Fin r) (k : ℕ) :=
  univ.filter fun i ↦ (y i).val < k

private theorem prefixLetters_card {y : Fin n → Fin s}
    (hy : wordProfile s n y = fun i ↦ (q.val i).val) (k : ℕ) :
    (prefixLetters y k).card = youngPrefix q k := by
  have he := sum_card_fiberwise_eq_card_filter univ
    (univ.filter fun a : Fin s ↦ a.val < k) y
  have h (a : Fin s) : (univ.filter fun i ↦ y i = a).card = (q.val a).val := by
    simpa only [wordProfile, Fintype.card_subtype] using congrFun hy a
  simpa only [prefixLetters, youngPrefix, h, mem_filter, mem_univ, true_and] using he.symm

/-- Distinct column entries imply the dominance inequalities even when the
alphabet of the filling differs from that used to encode the shape. -/
theorem youngPrefix_le_of_column_distinct {y : Fin n → Fin s}
    (hd : Function.Injective (fun i ↦ (y i, youngCol p i)))
    (hy : wordProfile s n y = fun i ↦ (q.val i).val) (k : ℕ) :
    youngPrefix q k ≤ youngPrefix p k := by
  rw [← prefixLetters_card hy, ← prefixLetters_card (youngRow_profile p)]
  by_cases hk : k < r
  · let a : Fin r := ⟨k, hk⟩
    let left := fun i ↦ youngCol p i < (p.val a).val
    rw [← card_filter_add_card_filter_not left, ← card_filter_add_card_filter_not
      (s := prefixLetters (youngRow p) k) left]
    refine Nat.add_le_add ?_ ?_
    · have hinj : Function.Injective (fun i ↦ ((y i).val, youngCol p i)) :=
        fun _ _ h ↦ hd (Prod.ext (Fin.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2)
      rw [← card_image_of_injective _ hinj]
      apply le_trans _ (card_image_le (f := fun i ↦ ((youngRow p i).val, youngCol p i)))
      apply card_le_card
      intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      obtain ⟨ha, hc⟩ := mem_filter.mp hi
      have hi' : (y i).val < k := (mem_filter.mp ha).2
      let b : Fin r := ⟨(y i).val, hi'.trans hk⟩
      obtain ⟨j, hj, hj'⟩ := youngCell_exists p b (youngCol p i)
        (lt_of_lt_of_le hc (p.property.1 b a hi'.le))
      refine mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩, ?_⟩
      · rw [hj]
        exact hi'
      · unfold left
        rw [hj']
        exact hc
      · exact Prod.ext (congrArg Fin.val hj) hj'
    · apply card_le_card
      intro i hi
      have hn := (mem_filter.mp hi).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hn⟩
      by_contra h
      exact hn (lt_of_lt_of_le (youngCol_lt p i)
        (p.property.1 a (youngRow p i) (Nat.le_of_not_lt h)))
  · apply card_le_card
    intro i _
    exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (youngRow p i).isLt (not_lt.mp hk)⟩

/-- A representation equivalence transports the alternating generator across
alphabets, so its nonzero coefficients still witness dominance. -/
theorem youngPrefix_le_of_specht_equiv
    (e : (spechtRepresentation p).Equiv (spechtRepresentation q)) (k : ℕ) :
    youngPrefix q k ≤ youngPrefix p k := by
  let v := e (spechtGenerator p)
  have hne : v ≠ 0 := by
    intro he
    apply spechtGenerator_ne_zero p
    apply e.toLinearEquiv.injective
    rw [map_zero]
    exact he
  have hv : ColumnAlternating (youngCol p) v.val := by
    intro σ hσ y
    have hi := (columnSubgroup (youngCol p)).inv_mem hσ
    have he := LinearMap.congr_fun (e.isIntertwining' σ⁻¹) (spechtGenerator p)
    change e (spechtRepresentation p σ⁻¹ (spechtGenerator p)) =
      spechtRepresentation q σ⁻¹ v at he
    rw [spechtGenerator_sign p σ⁻¹ hi, map_smul] at he
    have ht := congrArg Subtype.val he.symm
    change permActionLinearMap n σ⁻¹ v.val = permSign n σ⁻¹ • v.val at ht
    have hy := congrFun ht y
    rw [permActionLinearMap_apply, permuteWord_inv, perm_symm_inv, Pi.smul_apply,
      smul_eq_mul, permSign_inv] at hy
    exact hy
  obtain ⟨y, hy⟩ : ∃ y, v.val y ≠ 0 := by
    by_contra! hz
    exact hne (Subtype.ext (funext hz))
  exact youngPrefix_le_of_column_distinct (hv.injective hy) (Classical.byContradiction fun hn ↦
    hy (spechtModule_le_profile q v.property y hn)) k

/-- The prefix of the padded weight is the sum of the diagram's row lengths
over the same range, even past the last coordinate of the weight. -/
theorem youngPrefix_eq_sum_rowLen (Y : BoundedYoungDiagram r n) (k : ℕ) :
    youngPrefix (youngDiagramEquiv r n Y) k = ∑ i ∈ range k, Y.val.rowLen i := by
  induction k with
  | zero => simp [youngPrefix]
  | succ k ih =>
    rw [sum_range_succ, ← ih]
    by_cases hk : k < r
    · rw [youngPrefix_succ _ (⟨k, hk⟩ : Fin r), youngDiagramEquiv_apply_val, add_comm]
    · have hz : Y.val.rowLen k = 0 := by
        by_contra! hn
        exact hk (youngDiagram_row_lt Y.property.2
          (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hn)))
      have he : (univ.filter fun i : Fin r ↦ i.val < k + 1) =
          univ.filter fun i : Fin r ↦ i.val < k := by
        ext i
        simp only [mem_filter, mem_univ, true_and]
        omega
      rw [hz, add_zero, youngPrefix, youngPrefix, he]

/-- An equivalence of Specht representations determines the underlying
Young diagram independently of either alphabet bound. -/
theorem youngDiagram_eq_of_specht_equiv
    {Y : BoundedYoungDiagram r n} {Z : BoundedYoungDiagram s n}
    (e : (spechtRepresentation (youngDiagramEquiv r n Y)).Equiv
      (spechtRepresentation (youngDiagramEquiv s n Z))) : Y.val = Z.val := by
  have he (k : ℕ) : ∑ i ∈ range k, Y.val.rowLen i = ∑ i ∈ range k, Z.val.rowLen i := by
    rw [← youngPrefix_eq_sum_rowLen Y, ← youngPrefix_eq_sum_rowLen Z]
    exact Nat.le_antisymm (youngPrefix_le_of_specht_equiv e.symm k)
      (youngPrefix_le_of_specht_equiv e k)
  apply SetLike.ext
  rintro ⟨i, j⟩
  have h := he (i + 1)
  rw [sum_range_succ, sum_range_succ, he i] at h
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, Nat.add_left_cancel h]

end Decoupling.Representation
