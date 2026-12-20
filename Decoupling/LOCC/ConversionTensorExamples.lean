import Decoupling.LOCC.ConversionTensor

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example (ρ : State (a × b)) (σ : State (c × d)) (h : ConversionStep 0 0 ρ σ) :
    ConversionStep 0 0 (ρ.tensorPowerBipartite 2) (σ.tensorPowerBipartite 2) := h.copies 2
#print axioms bipartiteProd_join
#print axioms ConversionStep.tensor
#print axioms ConversionStep.copies
end
end Decoupling.LOCC
