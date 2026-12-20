import Decoupling.LOCC.ConversionCatalystReuse
import Decoupling.LOCC.ConversionMarginal
import Decoupling.LOCC.MixedRepairReciprocal

/-! The mixed-target conversion theorem and preparation corollary.
The only external conversion input is the small-distance SS lemma.
The Bell-source result also covers zero cost and infinite rate. -/
open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

/-- Exact marginal return permits correlated outputs. The distillability
assumption is on the source alone. -/
theorem mixedConversion_of_eqFree (ρ : State (a × b)) (σ : State (c × d))
    (hED : 0 < distillableEntanglement ρ)
    (hf : ∀ μ : State (c × d), eqFree μ) (hs : SchmittSutterNear σ) :
    ConversionTheoremConclusion ρ σ :=
  conversionRates_eq_of_main_inequalities ρ σ (conversionRateMarginal_le_of_eqFree ρ σ hED hf hs)
    (conversionRateCatalyticMarginal_le_of_distillable ρ σ hED)

/-- Dense output lengths come from repeating a fixed marginal block.
No regularity of the input lengths of a conversion sequence is required. -/
theorem reciprocalRateIdentifications_of_eqFree (σ : State (c × d))
    (hf : ∀ μ : State (c × d), eqFree μ) (hs : SchmittSutterNear σ) :
    ReciprocalRateIdentifications σ :=
  (mixedRepairBlocks_of_eqFree phi2State σ hf hs).reciprocal

theorem marginalPreparationCost_eq_of_eqFree (σ : State (c × d))
    (hf : ∀ μ : State (c × d), eqFree μ) (hs : SchmittSutterNear σ) :
    marginalPreparationCost σ = entanglementCost σ :=
  (mixedRepairBlocks_of_eqFree phi2State σ hf hs).cost_eq

end
end Decoupling.LOCC
