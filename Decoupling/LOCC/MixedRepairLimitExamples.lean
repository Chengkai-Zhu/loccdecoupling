import Decoupling.LOCC.MixedRepairLimit

open scoped ENNReal
open QIT
namespace Decoupling.LOCC

example : (1 : ℝ) < (4 : ℕ) / (((2 : ℕ) : ℝ) + (4 : ℕ) * (1/8 : ℝ) / 1) := by
  apply mixedRepair_rate_slack (t := 2) <;> norm_num

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
  {ρ : State (a × b)} {σ : State (c × d)}

example (h : MixedRepairBlocks ρ σ) (hED : 0 < distillableEntanglement ρ) :
    conversionRateMarginal ρ σ = conversionRate ρ σ :=
  le_antisymm (h.rate_le hED) (conversionRate_le_conversionRateMarginal ρ σ)

#print axioms mixedRepair_rate_slack
#print axioms exists_marginal_block_of_lt
#print axioms MixedRepairBlocks.achievable_of_lt
#print axioms MixedRepairBlocks.rate_le

end Decoupling.LOCC
