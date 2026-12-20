import Decoupling.LOCC.ConversionCatalystLayout

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example (P : MultiRoundLOCC a b c d) (Ω : State ((a × x) × (b × y))) :
    (((P.withIdle x y).realization.applyState Ω).reindex
      (swapFactorsEquiv c d x y).symm).marginalB =
    (Ω.reindex (swapFactorsEquiv a b x y).symm).marginalB :=
  (CatalystLayout.idle_marginals P Ω).2
#print axioms CatalystLayout.idle_marginals
#print axioms CatalystLayout.fresh_marginals
end
end Decoupling.LOCC
