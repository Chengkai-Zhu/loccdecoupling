import Decoupling.Achievability.Universal
import Decoupling.LOCC.MixedSmallRates

/-! Mixed conversion after the unconditional extension-error theorem. -/
open scoped ComplexOrder
open Decoupling.Achievability
open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

theorem mixedConversion_of_schmittSutter (ρ : State (a × b)) (σ : State (c × d))
    (hED : 0 < distillableEntanglement ρ) (hs : SchmittSutterNear σ) :
    ConversionTheoremConclusion ρ σ :=
  mixedConversion_of_eqFree ρ σ hED eqFree_general hs

theorem reciprocalRateIdentifications_of_schmittSutter (σ : State (c × d))
    (hs : SchmittSutterNear σ) : ReciprocalRateIdentifications σ :=
  reciprocalRateIdentifications_of_eqFree σ eqFree_general hs

theorem marginalPreparationCost_eq_of_schmittSutter (σ : State (c × d))
    (hs : SchmittSutterNear σ) : marginalPreparationCost σ = entanglementCost σ :=
  marginalPreparationCost_eq_of_eqFree σ eqFree_general hs

theorem mixedConversion_fullRank (ρ : State (a × b)) (σ : State (c × d))
    (hED : 0 < distillableEntanglement ρ) (hσ : σ.matrix.PosDef) :
    ConversionTheoremConclusion ρ σ :=
  mixedConversion_posDef ρ σ hED eqFree_general hσ

theorem reciprocalRateIdentifications_fullRank (σ : State (c × d)) (hσ : σ.matrix.PosDef) :
    ReciprocalRateIdentifications σ :=
  reciprocalRateIdentifications_of_schmittSutter σ (schmittSutterNear_posDef σ hσ)

theorem marginalPreparationCost_eq_fullRank (σ : State (c × d)) (hσ : σ.matrix.PosDef) :
    marginalPreparationCost σ = entanglementCost σ :=
  marginalPreparationCost_eq_posDef σ eqFree_general hσ

end
end Decoupling.LOCC
