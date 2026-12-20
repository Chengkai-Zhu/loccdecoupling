import Decoupling.LOCC.MixedSmallRates

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example (ρ : State (a × b)) (σ : State (c × d)) (h : QIT.IsSeparable.{0,0,0} σ) :
    ConversionTheoremConclusion ρ σ :=
  mixedConversion_separable ρ σ h
#print axioms mixedConversion_posDef
#print axioms marginalPreparationCost_eq_posDef
#print axioms conversionRate_top_separable
#print axioms mixedConversion_separable
#print axioms marginalPreparationCost_eq_separable
end
end Decoupling.LOCC
