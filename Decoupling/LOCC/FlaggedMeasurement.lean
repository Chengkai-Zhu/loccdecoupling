import Decoupling.LOCC.FlaggedState
import QIT.Core.POVMProbability

/-!
# Local flag measurements on the physical qutrit state

Each qutrit is measured in the computational basis and the nine outcomes are
coarse-grained into two flags.  Flag `1` means that the outcome lies in the Bell
support (levels zero or one), and flag `0` means level two.  The joint POVM is
the product of Alice's and Bob's local POVMs.  Its Born-rule law on `ω_p` has
only the two aligned sectors: `(1,1)` with probability `p` and `(0,0)` with
probability `1-p`.
-/

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

/-- The local flag: `1` on Bell-support levels and `0` on level two. -/
def qutritFlag (i : Fin 3) : Fin 2 := if i = 2 then 0 else 1

@[simp] theorem qutritFlag_zero : qutritFlag 0 = 1 := rfl

@[simp] theorem qutritFlag_one : qutritFlag 1 = 1 := rfl

@[simp] theorem qutritFlag_two : qutritFlag 2 = 0 := rfl

/-- The diagonal effect for one local flag outcome. -/
def qutritFlagEffect (b : Fin 2) : CMatrix (Fin 3) :=
  Matrix.diagonal fun i => if qutritFlag i = b then 1 else 0

/-- The two-outcome local computational-basis flag measurement. -/
def qutritFlagPOVM : POVM (Fin 2) (Fin 3) where
  effects := qutritFlagEffect
  pos b := Matrix.PosSemidef.diagonal (by
    intro i
    by_cases h : qutritFlag i = b <;> simp [h])
  sum_eq_one := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qutritFlagEffect, qutritFlag, Matrix.sum_apply]

/-- The product of the two local flag POVMs. -/
def jointFlagPOVM : POVM (Fin 2 × Fin 2) (Fin 3 × Fin 3) where
  effects y := (qutritFlagPOVM.effects y.1).kronecker (qutritFlagPOVM.effects y.2)
  pos y := (qutritFlagPOVM.pos y.1).kronecker (qutritFlagPOVM.pos y.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    ext x y
    simp only [Matrix.sum_apply, Matrix.kronecker, Matrix.kroneckerMap_apply]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hA := congrFun (congrFun qutritFlagPOVM.sum_eq_one x.1) y.1
    have hB := congrFun (congrFun qutritFlagPOVM.sum_eq_one x.2) y.2
    simp only [Matrix.sum_apply, Matrix.one_apply] at hA hB
    rw [hA, hB]
    by_cases h₁ : x.1 = y.1 <;> by_cases h₂ : x.2 = y.2 <;>
      simp [Matrix.one_apply, Prod.ext_iff, h₁, h₂]

@[simp] theorem jointFlagPOVM_effects (y : Fin 2 × Fin 2) :
    jointFlagPOVM.effects y =
      (qutritFlagPOVM.effects y.1).kronecker (qutritFlagPOVM.effects y.2) :=
  rfl

private theorem jointFlagPOVM_effects_diagonal (y : Fin 2 × Fin 2) :
    jointFlagPOVM.effects y = Matrix.diagonal fun x =>
      (if qutritFlag x.1 = y.1 then 1 else 0) *
        (if qutritFlag x.2 = y.2 then 1 else 0) := by
  exact Matrix.diagonal_kronecker_diagonal _ _

private theorem jointFlagPOVM_prob_diagonal (p : unitInterval) (y : Fin 2 × Fin 2) :
    (jointFlagPOVM.prob (flaggedQutritState p) y : ℝ) =
      ∑ x : Fin 3 × Fin 3,
        (((flaggedQutritState p).matrix x x) * (jointFlagPOVM.effects y) x x).re := by
  rw [POVM.prob_eq_trace_re, jointFlagPOVM_effects_diagonal]
  simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal, Complex.re_sum]

/-- Alice and Bob both obtain the Bell-sector flag with probability `p`. -/
theorem jointFlagPOVM_prob_bell_bell (p : unitInterval) :
    (jointFlagPOVM.prob (flaggedQutritState p) (1, 1) : ℝ) = (p : ℝ) := by
  rw [jointFlagPOVM_prob_diagonal]
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, jointFlagPOVM, qutritFlagPOVM,
    qutritFlagEffect, qutritFlag, Matrix.diagonal]

/-- Alice and Bob both obtain the level-two flag with probability `1-p`. -/
theorem jointFlagPOVM_prob_levelTwo_levelTwo (p : unitInterval) :
    (jointFlagPOVM.prob (flaggedQutritState p) (0, 0) : ℝ) = 1 - (p : ℝ) := by
  rw [jointFlagPOVM_prob_diagonal]
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, jointFlagPOVM, qutritFlagPOVM,
    qutritFlagEffect, qutritFlag, Matrix.diagonal]

/-- The Bell/level-two mismatch has zero probability. -/
theorem jointFlagPOVM_prob_bell_levelTwo (p : unitInterval) :
    (jointFlagPOVM.prob (flaggedQutritState p) (1, 0) : ℝ) = 0 := by
  rw [jointFlagPOVM_prob_diagonal]
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, jointFlagPOVM, qutritFlagPOVM,
    qutritFlagEffect, qutritFlag, Matrix.diagonal]

/-- The level-two/Bell mismatch has zero probability. -/
theorem jointFlagPOVM_prob_levelTwo_bell (p : unitInterval) :
    (jointFlagPOVM.prob (flaggedQutritState p) (0, 1) : ℝ) = 0 := by
  rw [jointFlagPOVM_prob_diagonal]
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, jointFlagPOVM, qutritFlagPOVM,
    qutritFlagEffect, qutritFlag, Matrix.diagonal]

end

end Decoupling.LOCC
