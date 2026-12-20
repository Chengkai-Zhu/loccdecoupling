import Decoupling.LOCC.ConversionColumnLayout

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example (ω : State (TensorPower a 2 × TensorPower b 2)) (N : ℕ) :
    (groupedRows ω N).marginalB = (pairMarginal a b 0 ω).tensorPowerBipartite N :=
  groupedRows_head ω N
#print axioms groupedRows_layout
#print axioms groupedRows_head
#print axioms groupedRows_tail
end
end Decoupling.LOCC
