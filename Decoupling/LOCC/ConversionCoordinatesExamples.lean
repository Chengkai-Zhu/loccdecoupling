import Decoupling.LOCC.ConversionCoordinates

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example (z : TensorPower a 1 × TensorPower b 1) (v : a × b) :
    pairCoord 0 (pairWrite 0 z v) = v := by simp [pairCoord_write]
#print axioms pairCoord_write
#print axioms pairCoord_ext
#print axioms pairMarginal_coordinate
end
end Decoupling.LOCC
