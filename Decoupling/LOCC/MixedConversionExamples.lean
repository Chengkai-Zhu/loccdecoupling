import Decoupling.LOCC.MixedConversion

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example (σ : State (c × d)) (hf : ∀ μ : State (c × d), eqFree μ)
    (hs : SchmittSutterNear σ) :
    ConversionTheoremConclusion phi2State σ ∧ MarginalCostCorollaryConclusion σ :=
  ⟨mixedConversion_of_eqFree phi2State σ distillableEntanglement_phi2_pos hf hs,
    marginalPreparationCost_eq_of_eqFree σ hf hs⟩
#print axioms mixedConversion_of_eqFree
#print axioms reciprocalRateIdentifications_of_eqFree
#print axioms marginalPreparationCost_eq_of_eqFree
end
end Decoupling.LOCC
