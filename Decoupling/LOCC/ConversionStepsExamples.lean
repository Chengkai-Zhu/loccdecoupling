import Decoupling.LOCC.ConversionSteps

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example (ρ : State (a × b)) (σ : State (c × d)) (τ : State (x × y)) (ε : ℝ)
    (h : ConversionStep k ε ρ σ) :
    ConversionStep k ε (bipartiteProd ρ τ) (bipartiteProd σ τ) := h.idle τ

#print axioms ConversionStep.trans
#print axioms ConversionStep.before
#print axioms ConversionStep.after
#print axioms ConversionStep.idle
#print axioms ConversionStep.separate
end
end Decoupling.LOCC
