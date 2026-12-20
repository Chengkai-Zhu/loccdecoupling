import Decoupling.LOCC.ConversionMarginal

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example (σ : State (c × d)) (hf : ∀ μ : State (c × d), eqFree μ)
    (hs : SchmittSutterNear σ) : MarginalConversionHypothesis phi2State σ :=
  conversionRateMarginal_le_of_eqFree phi2State σ distillableEntanglement_phi2_pos hf hs
#print axioms mixedRepairBlocks_of_eqFree
#print axioms conversionRateMarginal_le_of_eqFree
end
end Decoupling.LOCC
