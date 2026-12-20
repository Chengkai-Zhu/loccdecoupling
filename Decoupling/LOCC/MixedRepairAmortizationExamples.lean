import Decoupling.LOCC.MixedRepairAmortization
import Decoupling.LOCC.MixedRepairLimit

open QIT
namespace Decoupling.LOCC

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
  {ρ : State (a × b)} {σ : State (c × d)}

example (hED : 0 < distillableEntanglement ρ)
    (h : MixedRepairBlocks ρ σ) (g : MixedCatalystReuse ρ σ) :
    ConversionTheoremConclusion ρ σ :=
  conversionTheoremConclusion_of_hypotheses ρ σ (h.rate_le hED) (g.rate_le hED)

example (h : MixedCatalystReuse ρ σ) (hED : 0 < distillableEntanglement ρ) :
    GKSAmortizationHypothesis ρ σ :=
  h.rate_le hED

#print axioms mixedRepair_marginal_le
#print axioms exists_mixedRepair_repetitions
#print axioms MixedCatalystReuse.exists_block
#print axioms MixedCatalystReuse.achievable_of_lt
#print axioms MixedCatalystReuse.rate_le

end Decoupling.LOCC
