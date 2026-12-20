/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Decoupling.Representation.HighestWeight

/-!
# Rows and columns of a Young diagram

Choose a numbering of the cells once and for all. The construction only needs the
bijection with cells, so none of the arguments depend on this numbering.
-/

namespace Decoupling.Representation

noncomputable section

variable {r n : ℕ} (p : DominantWeight r n)

/-- A numbering of the cells of the diagram. -/
def youngTableau : Fin n ≃ Σ i : Fin r, Fin (p.val i).val :=
  Fintype.equivOfCardEq (by simp [Fintype.card_sigma, p.property.2])

/-- Row of a numbered cell. -/
def youngRow (i : Fin n) : Fin r := (youngTableau p i).1

/-- Column of a numbered cell, indexed from zero. -/
def youngCol (i : Fin n) : ℕ := (youngTableau p i).2.val

theorem youngCol_lt (i : Fin n) : youngCol p i < (p.val (youngRow p i)).val :=
  (youngTableau p i).2.isLt

theorem youngCell_exists (a : Fin r) (j : ℕ) (hj : j < (p.val a).val) :
    ∃ i, youngRow p i = a ∧ youngCol p i = j := by
  obtain ⟨i, hi⟩ := (youngTableau p).surjective ⟨a, ⟨j, hj⟩⟩
  exact ⟨i, congrArg Sigma.fst hi, congrArg (fun z ↦ z.2.val) hi⟩

theorem youngCell_injective : Function.Injective (fun i ↦ (youngRow p i, youngCol p i)) := by
  intro i j he
  apply (youngTableau p).injective
  generalize h : youngTableau p i = x
  generalize k : youngTableau p j = y
  dsimp only [youngRow, youngCol] at he
  rw [h, k] at he
  obtain ⟨x, a⟩ := x
  obtain ⟨y, b⟩ := y
  obtain ⟨rfl, hab⟩ := Prod.mk.inj he
  exact congrArg (fun z : Fin (p.val x).val ↦ Sigma.mk (β := fun t ↦ Fin (p.val t).val) x z)
    (Fin.ext hab)

theorem youngRow_profile : wordProfile r n (youngRow p) = fun i ↦ (p.val i).val := by
  funext a
  let e : Fin (p.val a).val → {i // youngRow p i = a} :=
    fun j ↦ ⟨(youngTableau p).symm ⟨a, j⟩, by simp [youngRow]⟩
  have hinj : Function.Injective e := by
    intro i j hij
    have he := (youngTableau p).symm.injective (congrArg Subtype.val hij)
    exact Fin.ext (congrArg (fun z ↦ z.2.val) he)
  have hsur : Function.Surjective e := by
    rintro ⟨i, hi⟩
    subst a
    refine ⟨(youngTableau p i).2, Subtype.ext ?_⟩
    exact (youngTableau p).symm_apply_apply i
  exact (Fintype.card_congr (Equiv.ofBijective e ⟨hinj, hsur⟩).symm).trans (Fintype.card_fin _)

/-- A filling has no repeated letter in any column. -/
def ColumnDistinct (y : Fin n → Fin r) : Prop :=
  Function.Injective (fun i ↦ (y i, youngCol p i))

theorem youngRow_columnDistinct : ColumnDistinct p (youngRow p) := youngCell_injective p

end

end Decoupling.Representation
