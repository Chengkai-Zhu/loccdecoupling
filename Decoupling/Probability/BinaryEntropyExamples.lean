import Decoupling.Probability.BinaryEntropy

open scoped Topology

open Set

open Decoupling.Probability

#check binaryEntropy
#check binaryEntropy_zero
#check binaryEntropy_one
#check binaryEntropy_half
#check continuous_binaryEntropy
#check binaryEntropy_symm
#check strictMonoOn_binaryEntropy

example : binaryEntropy 0 = 0 := binaryEntropy_zero

example : binaryEntropy 1 = 0 := binaryEntropy_one

example : binaryEntropy (1 / 2) = Real.log 2 := binaryEntropy_half

example : binaryEntropy (1 - (1 / 2 : ℝ)) = Real.log 2 := by
  rw [binaryEntropy_symm (by norm_num) (by norm_num)]
  exact binaryEntropy_half

example (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    binaryEntropy (1 - q) = binaryEntropy q := binaryEntropy_symm hq hq1

example : StrictMonoOn binaryEntropy (Set.Icc 0 (1 / 2)) :=
  strictMonoOn_binaryEntropy
