/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Decoupling.Representation.YoungColumns

/-!
# Column-distinct fillings and dominance

For a prefix of length k split the diagram at the width of row k (zero-based).
In the columns to the left, distinctness allows at most one of each of the k
letters. To the right, every cell already lies in one of the first k rows.
Equality at all prefixes forces every letter to fit its own row.
-/

open Finset

namespace Decoupling.Representation

noncomputable section

variable {r n : ℕ} {p q : DominantWeight r n} {y : Fin n → Fin r}

/-- Sum of the first k row lengths. -/
def youngPrefix (p : DominantWeight r n) (k : ℕ) : ℕ :=
  ∑ a : Fin r with a.val < k, (p.val a).val

/-- Dominance of diagrams of the same size. -/
def YoungDominates (p q : DominantWeight r n) : Prop :=
  ∀ k : ℕ, youngPrefix q k ≤ youngPrefix p k

theorem youngPrefix_succ (p : DominantWeight r n) (a : Fin r) :
    youngPrefix p (a.val + 1) = (p.val a).val + youngPrefix p a.val := by
  have he : (univ.filter fun b : Fin r ↦ b.val < a.val + 1) =
      insert a (univ.filter fun b : Fin r ↦ b.val < a.val) := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  unfold youngPrefix
  rw [he, sum_insert (by simp)]

theorem YoungDominates.refl (p : DominantWeight r n) : YoungDominates p p :=
  fun _ ↦ le_rfl

theorem YoungDominates.trans {s : DominantWeight r n} (hp : YoungDominates p q)
    (hq : YoungDominates q s) : YoungDominates p s :=
  fun k ↦ (hq k).trans (hp k)

theorem YoungDominates.antisymm (hp : YoungDominates p q) (hq : YoungDominates q p) :
    p = q := by
  have he (k) := Nat.le_antisymm (hq k) (hp k)
  apply Subtype.ext
  funext a
  have h := he (a.val + 1)
  rw [youngPrefix_succ, youngPrefix_succ, he a.val] at h
  exact Fin.ext (Nat.add_right_cancel h)

private def letters (y : Fin n → Fin r) (k : ℕ) : Finset (Fin n) :=
  univ.filter fun i ↦ (y i).val < k

private theorem letters_card (hy : wordProfile r n y = fun i ↦ (q.val i).val) (k : ℕ) :
    (letters y k).card = youngPrefix q k := by
  have he := sum_card_fiberwise_eq_card_filter univ
    (univ.filter fun a : Fin r ↦ a.val < k) y
  have h (a : Fin r) : (univ.filter fun i ↦ y i = a).card = (q.val a).val := by
    simpa only [wordProfile, Fintype.card_subtype] using congrFun hy a
  simpa only [letters, youngPrefix, h, mem_filter, mem_univ, true_and] using he.symm

private def leftPart (p : DominantWeight r n) (y : Fin n → Fin r) (k : Fin r) :=
  (letters y k.val).filter fun i ↦ youngCol p i < (p.val k).val

private def rightPart (p : DominantWeight r n) (y : Fin n → Fin r) (k : Fin r) :=
  (letters y k.val).filter fun i ↦ ¬ youngCol p i < (p.val k).val

private theorem split_card (p : DominantWeight r n) (y : Fin n → Fin r) (k : Fin r) :
    (leftPart p y k).card + (rightPart p y k).card = (letters y k.val).card :=
  card_filter_add_card_filter_not _

private theorem left_card_le (hd : ColumnDistinct p y) (k : Fin r) :
    (leftPart p y k).card ≤ (leftPart p (youngRow p) k).card := by
  rw [← card_image_of_injective _ hd, ← card_image_of_injective _ (youngCell_injective p)]
  apply card_le_card
  intro z hz
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
  obtain ⟨ha, hc⟩ := mem_filter.mp hi
  have hi' : y i < k := (mem_filter.mp ha).2
  obtain ⟨j, hj, hj'⟩ := youngCell_exists p (y i) (youngCol p i)
    (lt_of_lt_of_le hc (p.property.1 _ _ hi'.le))
  refine mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩, ?_⟩
  · rw [hj]
    exact hi'
  · rw [hj']
    exact hc
  · exact Prod.ext hj hj'

private theorem right_row (p : DominantWeight r n) (k : Fin r) (i : Fin n)
    (hi : ¬ youngCol p i < (p.val k).val) : i ∈ rightPart p (youngRow p) k := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hi⟩
  by_contra hn
  have hk : k ≤ youngRow p i := Nat.le_of_not_lt hn
  exact hi (lt_of_lt_of_le (youngCol_lt p i) (p.property.1 _ _ hk))

private theorem right_subset (p : DominantWeight r n) (y : Fin n → Fin r) (k : Fin r) :
    rightPart p y k ⊆ rightPart p (youngRow p) k :=
  fun i hi ↦ right_row p k i (mem_filter.mp hi).2

/-- Distinct entries in each column force dominance of the shape over the content. -/
theorem ColumnDistinct.dominates (hd : ColumnDistinct p y)
    (hy : wordProfile r n y = fun i ↦ (q.val i).val) : YoungDominates p q := by
  intro k
  rw [← letters_card hy, ← letters_card (youngRow_profile p)]
  by_cases hk : k < r
  · let a : Fin r := ⟨k, hk⟩
    rw [← split_card p y a, ← split_card p (youngRow p) a]
    exact Nat.add_le_add (left_card_le hd a) (card_le_card (right_subset p y a))
  · apply card_le_card
    intro i _
    exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (youngRow p i).isLt (not_lt.mp hk)⟩

/-- At equality in every prefix, all entries can be placed in their own row
without changing their column. -/
theorem ColumnDistinct.col_lt (hd : ColumnDistinct p y)
    (hy : wordProfile r n y = fun i ↦ (p.val i).val) (i : Fin n) :
    youngCol p i < (p.val (y i)).val := by
  let k := y i
  have he : rightPart p y k = rightPart p (youngRow p) k := by
    apply eq_of_subset_of_card_le (right_subset p y k)
    have h₁ := split_card p y k
    have h₂ := split_card p (youngRow p) k
    rw [letters_card hy] at h₁
    rw [letters_card (youngRow_profile p)] at h₂
    have hl := left_card_le hd k
    omega
  by_contra hn
  have hi := right_row p k i hn
  rw [← he] at hi
  exact lt_irrefl (y i).val (mem_filter.mp (mem_filter.mp hi).1).2

/-- A column-distinct filling of content equal to the shape is obtained from
the row word by a column permutation. -/
theorem ColumnDistinct.exists_perm (hd : ColumnDistinct p y)
    (hy : wordProfile r n y = fun i ↦ (p.val i).val) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i, youngCol p (σ i) = youngCol p i) ∧
      permuteWord n σ (youngRow p) = y := by
  choose f hf hg using fun i ↦ youngCell_exists p (y i) (youngCol p i) (hd.col_lt hy i)
  have hinj : Function.Injective f := by
    intro i j he
    apply hd
    exact Prod.ext (by change y i = y j; rw [← hf i, ← hf j, he])
      (by change youngCol p i = youngCol p j; rw [← hg i, ← hg j, he])
  let τ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  refine ⟨τ.symm, fun i ↦ ?_, funext hf⟩
  have h : youngCol p (τ (τ.symm i)) = youngCol p (τ.symm i) := hg _
  rw [τ.apply_symm_apply] at h
  exact h.symm

end

end Decoupling.Representation
