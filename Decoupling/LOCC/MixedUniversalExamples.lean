import Decoupling.LOCC.MixedUniversal

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

open scoped ComplexOrder
example (σ : State (a × b)) (h : σ.matrix.PosDef) :
    marginalPreparationCost σ = entanglementCost σ :=
  marginalPreparationCost_eq_fullRank σ h
#print axioms mixedConversion_of_schmittSutter
#print axioms reciprocalRateIdentifications_of_schmittSutter
#print axioms marginalPreparationCost_eq_of_schmittSutter
#print axioms mixedConversion_fullRank
#print axioms reciprocalRateIdentifications_fullRank
#print axioms marginalPreparationCost_eq_fullRank
end
end Decoupling.LOCC
