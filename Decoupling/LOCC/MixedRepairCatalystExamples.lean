import Decoupling.LOCC.MixedRepairCatalyst

open QIT
namespace Decoupling.LOCC

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

example (ρ : State (a × b)) (hED : 0 < distillableEntanglement ρ) (τ : State (c × d)) :
    ∃ l : ℕ, ConversionStep 0 (1/100) (ρ.tensorPowerBipartite l) τ :=
  exists_mixedCatalyst_preparation ρ hED τ (by norm_num)

#print axioms exists_mixedBell_preparation
#print axioms exists_mixedCatalyst_preparation
#print axioms exists_mixedCatalyst_substitution

end Decoupling.LOCC
