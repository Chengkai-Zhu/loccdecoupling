import Decoupling.LOCC.ConversionPhysical

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example (P : MultiRoundLOCC (a × BellHalf 0) (b × BellHalf 0) c d) :
    BellRealizable 0 (protocolEffectiveChannel 0 P) := protocolEffectiveChannel_realizable P

#print axioms MultiRoundLOCC.exists_zeroLabel_realization
#print axioms protocolEffectiveChannel_realizable
end
end Decoupling.LOCC
