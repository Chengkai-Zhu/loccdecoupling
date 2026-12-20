import Decoupling.LOCC.FlaggedState

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

example (p : unitInterval) :
    (flaggedQutritState p).matrix (0, 0) (0, 0) = (((p : ℝ) / 2 : ℝ) : ℂ) := by
  exact flaggedQutritState_matrix_00_00 p

example (p : unitInterval) :
    (flaggedQutritState p).matrix (0, 0) (1, 1) = (((p : ℝ) / 2 : ℝ) : ℂ) := by
  exact flaggedQutritState_matrix_00_11 p

example (p : unitInterval) :
    (flaggedQutritState p).matrix (2, 2) (2, 2) = ((1 - (p : ℝ) : ℝ) : ℂ) := by
  exact flaggedQutritState_matrix_22_22 p

example (p : unitInterval) :
    (flaggedQutritState p).matrix (1, 1) (1, 1) = (((p : ℝ) / 2 : ℝ) : ℂ) := by
  rw [flaggedQutritState_matrix_diagonal]
  norm_num

example (p : unitInterval) :
    (flaggedQutritState p).matrix (0, 2) (0, 2) = 0 := by
  rw [flaggedQutritState_matrix_diagonal]
  norm_num

example : flaggedQutritState 0 = (computationalBasisVector (2, 2)).state := by
  exact flaggedQutritState_zero

example : flaggedQutritState 1 = qutritBellVector.state := by
  exact flaggedQutritState_one

end

end Decoupling.LOCC
