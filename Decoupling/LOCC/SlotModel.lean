import QIT.Core.Pure

/-!
# Slot-wise products on function labels

`slotProd A` is the operator on `Fin n → α` whose entries are the product over
slots of the entries of the slot operators `A i`. It is the function-label
version of an iterated tensor product, and every identity used by the
achievability construction is an entrywise product identity.
-/

open scoped BigOperators ComplexOrder MatrixOrder

open QIT

namespace Decoupling.LOCC

noncomputable section

/-- Slot-wise product of matrices on function labels. -/
def slotProd {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (A : Fin n → CMatrix α) : CMatrix (Fin n → α) :=
  Matrix.of fun s t => ∏ i, A i (s i) (t i)

theorem slotProd_apply {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (A : Fin n → CMatrix α) (s t : Fin n → α) :
    slotProd A s t = ∏ i, A i (s i) (t i) := rfl

/-- The empty slot-wise product is the identity. -/
theorem slotProd_zero {α : Type} [Fintype α] [DecidableEq α]
    (A : Fin 0 → CMatrix α) : slotProd A = 1 := by
  ext s t
  simp only [slotProd_apply, Finset.univ_eq_empty, Finset.prod_empty, Matrix.one_apply]
  rw [ite_eq_left (Subsingleton.elim s t)]

/-- Slot-wise products multiply slot-wise. -/
theorem slotProd_mul {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (A B : Fin n → CMatrix α) :
    slotProd A * slotProd B = slotProd (fun i => A i * B i) := by
  ext s t
  simp only [Matrix.mul_apply, slotProd_apply]
  calc
    (∑ u : Fin n → α, (∏ i, A i (s i) (u i)) * (∏ i, B i (u i) (t i))) =
        ∑ u : Fin n → α, ∏ i, (A i (s i) (u i) * B i (u i) (t i)) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.prod_mul_distrib]
    _ = ∏ i, ∑ x : α, A i (s i) x * B i x (t i) :=
      (Fintype.prod_sum (fun (i : Fin n) (x : α) => A i (s i) x * B i x (t i))).symm

/-- The slot-wise product of identities is the identity. -/
theorem slotProd_one {α : Type} [Fintype α] [DecidableEq α] (n : ℕ) :
    slotProd (fun _ : Fin n => (1 : CMatrix α)) = 1 := by
  ext s t
  simp only [slotProd_apply, Matrix.one_apply]
  by_cases h : s = t
  · subst h
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Slot-wise products commute with the conjugate transpose. -/
theorem slotProd_conjTranspose {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (A : Fin n → CMatrix α) :
    (slotProd A).conjTranspose = slotProd (fun i => (A i).conjTranspose) := by
  ext s t
  simp only [Matrix.conjTranspose_apply, slotProd_apply, star_prod]

/-- The trace of a slot-wise product is the product of the slot traces. -/
theorem trace_slotProd {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (A : Fin n → CMatrix α) :
    (slotProd A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, slotProd_apply]
  exact (Fintype.prod_sum (fun (i : Fin n) (x : α) => A i x x)).symm

/-- A slot-wise product of rank-one matrices is rank one. -/
theorem slotProd_rankOne {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (v : Fin n → α → ℂ) :
    slotProd (fun i => rankOneMatrix (v i)) = rankOneMatrix (fun s => ∏ i, v i (s i)) := by
  ext s t
  simp only [slotProd_apply, rankOneMatrix_apply, star_prod, Finset.prod_mul_distrib]

/-- Permuting the slots of a slot-wise product permutes its factors. -/
theorem slotProd_perm {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (A : Fin n → CMatrix α) :
    (slotProd A).submatrix (fun s i => s (σ.symm i)) (fun t i => t (σ.symm i)) =
      slotProd (fun i => A (σ i)) := by
  ext s t
  simp only [Matrix.submatrix_apply, slotProd_apply]
  have h := Equiv.prod_comp σ.symm (fun i => A (σ i) (s i) (t i))
  simpa using h

end

end Decoupling.LOCC
