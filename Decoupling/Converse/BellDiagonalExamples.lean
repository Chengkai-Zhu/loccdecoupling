import Decoupling.Converse.BellDiagonal

open scoped BigOperators ComplexOrder MatrixOrder NNReal

open QIT
open Decoupling.LOCC

namespace Decoupling.Converse

#check diagonalState_isSeparable
#check maximallyEntangled_le_card_smul_diagonalState
#check bellDiagonalState_isSeparable
#check bellResource_le_two_pow_smul_bellDiagonalState

example (a : Type) [Fintype a] [DecidableEq a] [Nonempty a] :
    QIT.IsSeparable.{0, 0, 0} (diagonalState a) :=
  diagonalState_isSeparable a

example (a : Type) [Fintype a] [DecidableEq a] [Nonempty a] :
    (State.maximallyEntangled (Equiv.refl a)).matrix ≤
      (Fintype.card a : ℝ) • (diagonalState a).matrix :=
  maximallyEntangled_le_card_smul_diagonalState a

example (budget : ℕ) :
    (bellResource budget).matrix ≤
      (2 ^ budget : ℝ) • (bellDiagonalState budget).matrix :=
  bellResource_le_two_pow_smul_bellDiagonalState budget

example : QIT.IsSeparable.{0, 0, 0} (bellDiagonalState 0) :=
  bellDiagonalState_isSeparable 0

example : (bellResource 0).matrix ≤ (1 : ℝ) • (bellDiagonalState 0).matrix := by
  simpa using bellResource_le_two_pow_smul_bellDiagonalState 0

example : (bellResource 1).matrix ≤ (2 : ℝ) • (bellDiagonalState 1).matrix := by
  simpa using bellResource_le_two_pow_smul_bellDiagonalState 1

end Decoupling.Converse
