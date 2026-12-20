import Decoupling.Probability.BinaryEntropyInverse

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

#check exists_binaryEntropy_eq
#check binaryEntropyInv
#check binaryEntropy_binaryEntropyInv
#check binaryEntropyInv_binaryEntropy
#check binaryEntropyInv_mem
#check binaryEntropyInv_zero
#check binaryEntropyInv_log_two
#check binaryEntropyInv_of_neg
#check binaryEntropyInv_of_gt
#check strictMonoOn_binaryEntropyInv
#check continuousOn_binaryEntropyInv
#check binaryEntropy2
#check binaryEntropy2_zero
#check binaryEntropy2_one
#check binaryEntropy2_half
#check continuous_binaryEntropy2
#check binaryEntropy2_symm
#check strictMonoOn_binaryEntropy2
#check binaryEntropy2Inv
#check binaryEntropy2_binaryEntropy2Inv
#check binaryEntropy2Inv_binaryEntropy2
#check binaryEntropy2Inv_zero
#check binaryEntropy2Inv_one
#check binaryEntropy2Inv_of_neg
#check binaryEntropy2Inv_of_gt
#check strictMonoOn_binaryEntropy2Inv
#check continuousOn_binaryEntropy2Inv

-- Regressions at the entropy values `0` and `log 2`.

example : binaryEntropyInv 0 = 0 := binaryEntropyInv_zero

example : binaryEntropyInv (Real.log 2) = 1 / 2 := binaryEntropyInv_log_two

example : binaryEntropyInv (binaryEntropy 0) = 0 :=
  binaryEntropyInv_binaryEntropy le_rfl (by norm_num)

example : binaryEntropyInv (binaryEntropy (1 / 2)) = 1 / 2 :=
  binaryEntropyInv_binaryEntropy (by norm_num) le_rfl

example : binaryEntropy (binaryEntropyInv (Real.log 2 / 2)) = Real.log 2 / 2 :=
  binaryEntropy_binaryEntropyInv (by linarith [Real.log_pos one_lt_two])
    (by linarith [Real.log_pos one_lt_two])

-- Regressions at `q = 0` and `q = 1/2`, and at the base-two values `0` and `1`.

example : binaryEntropy2 0 = 0 := binaryEntropy2_zero

example : binaryEntropy2 (1 / 2) = 1 := binaryEntropy2_half

example : binaryEntropy2Inv 0 = 0 := binaryEntropy2Inv_zero

example : binaryEntropy2Inv 1 = 1 / 2 := binaryEntropy2Inv_one

example : binaryEntropy2Inv (binaryEntropy2 0) = 0 :=
  binaryEntropy2Inv_binaryEntropy2 le_rfl (by norm_num)

example : binaryEntropy2Inv (binaryEntropy2 (1 / 2)) = 1 / 2 :=
  binaryEntropy2Inv_binaryEntropy2 (by norm_num) le_rfl

-- The totalizing branches.

example : binaryEntropyInv (-1) = 0 := binaryEntropyInv_of_neg (by norm_num)

example : binaryEntropy2Inv (-1) = 0 := binaryEntropy2Inv_of_neg (by norm_num)

example : binaryEntropy2Inv 2 = 1 / 2 := binaryEntropy2Inv_of_gt (by norm_num)

end Decoupling.Probability
