import Decoupling.LOCC.SlotModel

open scoped BigOperators ComplexOrder MatrixOrder

open QIT

namespace Decoupling.LOCC

noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}

/-- Slot-wise product of matrices on function labels. -/
example (A : Fin n → CMatrix α) (s t : Fin n → α) :
    slotProd A s t = ∏ i, A i (s i) (t i) := rfl

example (A : Fin 0 → CMatrix α) : slotProd A = 1 := slotProd_zero A

example (A B : Fin n → CMatrix α) :
    slotProd A * slotProd B = slotProd (fun i => A i * B i) := slotProd_mul A B

example : slotProd (fun _ : Fin n => (1 : CMatrix α)) = 1 := slotProd_one n

example (A : Fin n → CMatrix α) :
    (slotProd A).conjTranspose = slotProd (fun i => (A i).conjTranspose) :=
  slotProd_conjTranspose A

example (A : Fin n → CMatrix α) :
    (slotProd A).trace = ∏ i, (A i).trace := trace_slotProd A

example (v : Fin n → α → ℂ) :
    slotProd (fun i => rankOneMatrix (v i)) = rankOneMatrix (fun s => ∏ i, v i (s i)) :=
  slotProd_rankOne v

/-- A slot-wise product of rank-one matrices is positive semidefinite. -/
example (v : Fin n → α → ℂ) :
    (slotProd (fun i => rankOneMatrix (v i))).PosSemidef := by
  rw [slotProd_rankOne]
  exact rankOneMatrix_pos _

/-- Permuting the slots of a slot-wise product permutes its factors. -/
example (σ : Equiv.Perm (Fin n)) (A : Fin n → CMatrix α) :
    (slotProd A).submatrix (fun s i => s (σ.symm i)) (fun t i => t (σ.symm i)) =
      slotProd (fun i => A (σ i)) := slotProd_perm σ A

end

end Decoupling.LOCC
