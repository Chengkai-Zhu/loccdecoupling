import Decoupling.LOCC.AppendMatrix

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

/-- Conjugation fixes the two-point indicator. -/
example (c : Prop) [Decidable c] :
    star (if c then (1 : ℂ) else 0) = if c then (1 : ℂ) else 0 :=
  star_ite_one c

/-- A relabelling channel acts entrywise by pulling back along the inverse
relabeling. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (e : a ≃ b) (Y : CMatrix a) (i j : b) :
    (Channel.reindex e).map Y i j = Y (e.symm i) (e.symm j) :=
  reindex_map_apply e Y i j

/-- The cross matrix of two amplitudes. -/
example {α : Type} [Fintype α] [DecidableEq α] (ψ χ : α → ℂ) :
    crossMatrix ψ χ = Matrix.of fun p p' => ψ p * star (χ p') := rfl

example {α : Type} [Fintype α] [DecidableEq α] (ψ χ : α → ℂ) (p p' : α) :
    crossMatrix ψ χ p p' = ψ p * star (χ p') :=
  crossMatrix_apply ψ χ p p'

/-- A rank-one matrix is the cross matrix of the amplitude with itself. -/
example {α : Type} [Fintype α] [DecidableEq α] (ψ : α → ℂ) :
    rankOneMatrix ψ = crossMatrix ψ ψ :=
  rankOneMatrix_eq_crossMatrix ψ

/-- A vanishing left amplitude gives the zero cross matrix. -/
example {α : Type} [Fintype α] [DecidableEq α] (χ : α → ℂ) :
    crossMatrix 0 χ = 0 :=
  crossMatrix_zero_left χ

/-- The Bell-resource append on an arbitrary (not necessarily positive) matrix
is the product with the Bell resource. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (X : CMatrix (Prod a b))
    (p p' : Prod (Prod a (BellHalf budget)) (Prod b (BellHalf budget))) :
    (appendBellResource (a := a) (b := b) budget).map X p p' =
      X (p.1.1, p.2.1) (p'.1.1, p'.2.1) *
        (bellResource budget).matrix (p.1.2, p.2.2) (p'.1.2, p'.2.2) :=
  appendBellResource_apply budget X p p'

/-- Regression: on two levels, the cross matrix of the two basis amplitudes is
the matrix unit `|0⟩⟨1|`. -/
example :
    crossMatrix (![1, 0] : Fin 2 → ℂ) (![0, 1] : Fin 2 → ℂ) =
      Matrix.single 0 1 (1 : ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMatrix]

/-- Regression: the rank-one matrix of a basis amplitude is `|0⟩⟨0|`. -/
example : rankOneMatrix (![1, 0] : Fin 2 → ℂ) = Matrix.single 0 0 (1 : ℂ) := by
  rw [rankOneMatrix_eq_crossMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMatrix]

/-- Regression: a cross matrix with vanishing right amplitude is zero (the
left-handed version is `crossMatrix_zero_left`). -/
example : crossMatrix (![1, 0] : Fin 2 → ℂ) 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMatrix]

/-- Regression: relabelling by the identity changes nothing, entrywise. -/
example (Y : CMatrix (Fin 2)) (i j : Fin 2) :
    (Channel.reindex (Equiv.refl (Fin 2))).map Y i j = Y i j := by
  rw [reindex_map_apply]
  rfl

/-- Regression: relabelling by a symmetry pulls the entries along it. -/
example (Y : CMatrix (Fin 2)) (i j : Fin 2) :
    (Channel.reindex (Equiv.swap 0 1 : Fin 2 ≃ Fin 2)).map Y i j =
      Y (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) := by
  rw [reindex_map_apply, Equiv.symm_swap]

/-- Regression: conjugating a concrete two-point indicator. -/
example : star (if (0 : Fin 2) = 1 then (1 : ℂ) else 0) = 0 := by
  rw [star_ite_one]
  simp

end

end Decoupling.LOCC
