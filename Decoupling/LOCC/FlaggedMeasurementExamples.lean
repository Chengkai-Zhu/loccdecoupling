import Decoupling.LOCC.FlaggedMeasurement

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

example : qutritFlag 0 = 1 := by
  exact qutritFlag_zero

example : qutritFlag 1 = 1 := by
  exact qutritFlag_one

example : qutritFlag 2 = 0 := by
  exact qutritFlag_two

example (y : Fin 2 × Fin 2) :
    jointFlagPOVM.effects y =
      (qutritFlagPOVM.effects y.1).kronecker (qutritFlagPOVM.effects y.2) := by
  exact jointFlagPOVM_effects y

example (p : unitInterval) :
    (jointFlagPOVM.prob (flaggedQutritState p) (1, 1) : ℝ) = (p : ℝ) := by
  exact jointFlagPOVM_prob_bell_bell p

example (p : unitInterval) :
    (jointFlagPOVM.prob (flaggedQutritState p) (0, 0) : ℝ) = 1 - (p : ℝ) := by
  exact jointFlagPOVM_prob_levelTwo_levelTwo p

example (p : unitInterval) :
    (jointFlagPOVM.prob (flaggedQutritState p) (1, 0) : ℝ) = 0 := by
  exact jointFlagPOVM_prob_bell_levelTwo p

example (p : unitInterval) :
    (jointFlagPOVM.prob (flaggedQutritState p) (0, 1) : ℝ) = 0 := by
  exact jointFlagPOVM_prob_levelTwo_bell p

end

end Decoupling.LOCC
