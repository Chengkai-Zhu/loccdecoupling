import Decoupling.LOCC.FlaggedRelativeEntropy

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

open Decoupling.Probability

#check flaggedHalfParameter
#check relativeEntropy_flaggedQutritState_half
#check relativeEntropy_flaggedQutritState_flaggedHalfParameter

example (p q : unitInterval) (hq : (q : ℝ) = 1 / 2) :
    (flaggedQutritState p).relativeEntropy (flaggedQutritState q) =
      ((1 - binaryEntropy2 (p : ℝ) : ℝ) : EReal) :=
  relativeEntropy_flaggedQutritState_half p q hq

example :
    (flaggedQutritState 0).relativeEntropy
        (flaggedQutritState flaggedHalfParameter) = (1 : EReal) := by
  rw [relativeEntropy_flaggedQutritState_flaggedHalfParameter]
  simp [binaryEntropy2_zero]

example :
    (flaggedQutritState 1).relativeEntropy
        (flaggedQutritState flaggedHalfParameter) = (1 : EReal) := by
  rw [relativeEntropy_flaggedQutritState_flaggedHalfParameter]
  simp [binaryEntropy2_one]

end Decoupling.LOCC
