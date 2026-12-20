import Decoupling.LOCC.ConversionCatalystReuse

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example (σ : State (c × d)) : GKSAmortizationHypothesis phi2State σ :=
  conversionRateCatalyticMarginal_le_of_distillable phi2State σ distillableEntanglement_phi2_pos
#print axioms CatalystLayout.feed_state
#print axioms CatalystLayout.prepend
#print axioms mixedCatalystReuse
#print axioms conversionRateCatalyticMarginal_le_of_distillable
end
end Decoupling.LOCC
