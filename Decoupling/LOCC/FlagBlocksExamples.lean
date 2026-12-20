import Decoupling.LOCC.FlagBlocks

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

/-- Every matrix is the sum of its entries times the matrix units. -/
example {α : Type} [Fintype α] [DecidableEq α] (M : CMatrix α) :
    M = ∑ s, ∑ s', M s s' • Matrix.single s s' (1 : ℂ) :=
  matrix_eq_sum_single M

/-- The block of `id ⊗ R` at reference labels `x, y` is `R` applied to the
corresponding block of the input. -/
example {r d d' : Type} [Fintype r] [DecidableEq r] [Fintype d] [DecidableEq d]
    [Fintype d'] [DecidableEq d'] (R : MatrixMap d d') (ρ : CMatrix (Prod r d))
    (x y : r) (i i' : d') :
    MatrixMap.kron (Channel.idChannel r).map R ρ (x, i) (y, i') =
      (R (Matrix.of fun s s' => ρ (x, s) (y, s'))) i i' :=
  kron_idChannel_apply_block R ρ x y i i'

/-- Entries of the flagged purification. -/
example (p : unitInterval) (n : ℕ)
    (q q' : (Fin n → Fin 2) × (QutritString n × QutritString n)) :
    (flaggedPurification p n).state.matrix q q' =
      ((flagRootWeight p q.1 : ℝ) : ℂ) * flaggedPureAmp n q.1 q.2 *
        star (((flagRootWeight p q'.1 : ℝ) : ℂ) * flaggedPureAmp n q'.1 q'.2) :=
  flaggedPurification_state_matrix_apply p n q q'

/-- Cross matrix between two flagged strings. -/
example (n : ℕ) (x y : Fin n → Fin 2) :
    flagCrossMatrix n x y = crossMatrix (flaggedPureAmp n x) (flaggedPureAmp n y) := rfl

example (n : ℕ) (x y : Fin n → Fin 2) (s s' : Prod (QutritString n) (QutritString n)) :
    flagCrossMatrix n x y s s' =
      flaggedPureAmp n x s * star (flaggedPureAmp n y s') :=
  crossMatrix_apply _ _ _ _

/-- The `(x, y)` block of `id ⊗ R` on the flagged purification is the root
weights times `R` applied to the cross matrix of the flagged strings. -/
example {n : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (R : MatrixMap (Prod (QutritString n) (QutritString n)) d) (p : unitInterval)
    (x y : Fin n → Fin 2) (i i' : d) :
    MatrixMap.kron (Channel.idChannel (Fin n → Fin 2)).map R
        (flaggedPurification p n).state.matrix (x, i) (y, i') =
      (((flagRootWeight p x : ℝ) : ℂ) * star ((flagRootWeight p y : ℝ) : ℂ)) •
        (R (flagCrossMatrix n x y)) i i' :=
  kron_idChannel_apply_block_flagged R p x y i i'

/-- Appending the Bell resource to a cross matrix of flagged strings gives the
cross matrix of the flagged inputs. -/
example (n b : ℕ) (x y : Fin n → Fin 2) :
    (appendBellResource (a := QutritString n) (b := QutritString n) b).map
        (flagCrossMatrix n x y) =
      crossMatrix (flaggedBellAmp n x b) (flaggedBellAmp n y b) :=
  appendBellResource_flagCrossMatrix n b x y

/-- Regression: on two levels, the matrix-unit expansion of `|0⟩⟨1|` from
`matrix_eq_sum_single` evaluates back to `|0⟩⟨1|`. -/
example :
    (∑ s : Fin 2, ∑ s' : Fin 2,
        (Matrix.single 0 1 (1 : ℂ) : CMatrix (Fin 2)) s s' • Matrix.single s s' (1 : ℂ)) =
      Matrix.single 0 1 (1 : ℂ) := by
  rw [← matrix_eq_sum_single]

/-- Regression: the cross matrix of two flagged strings at `n = 0` is the
one-by-one matrix with entry one (both flagged amplitudes are the empty
product). -/
example (x y : Fin 0 → Fin 2) (s s' : Prod (QutritString 0) (QutritString 0)) :
    flagCrossMatrix 0 x y s s' = 1 := by
  simp [flagCrossMatrix, crossMatrix_apply, flaggedPureAmp]

/-- Regression: the same cross matrix is the one-by-one identity matrix (the
index type is definitionally `PUnit × PUnit`, hence a subsingleton). -/
example (x y : Fin 0 → Fin 2) : flagCrossMatrix 0 x y = 1 := by
  ext s s'
  have hs : s = s' := Subsingleton.elim (α := PUnit × PUnit) s s'
  subst hs
  simp [flagCrossMatrix, crossMatrix_apply, flaggedPureAmp]

end

end Decoupling.LOCC
