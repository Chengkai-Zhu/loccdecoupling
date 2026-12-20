import Decoupling.LOCC.ConversionRow

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example (ω : State (TensorPower a 2 × TensorPower b 2)) :
    pairMarginal a b 0 (rowParts ω).marginalA = pairMarginal a b 1 ω := rowParts_tail ω 0
#print axioms rowParts_head
#print axioms rowParts_tail
end
end Decoupling.LOCC
