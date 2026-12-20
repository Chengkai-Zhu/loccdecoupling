import Decoupling.LOCC.CostContinuity

/-! Tests for the pointwise equality criterion and feasible cost minimizers. -/

open QIT Decoupling.LOCC
open scoped ComplexOrder
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (σ : State (a × b)) (hp : σ.matrix.PosDef) :
    ContinuousAt entanglementCost σ :=
  ((mixedRepairNear_iff_schmittSutterNear σ).mpr (schmittSutterNear_posDef σ hp)).continuousAt

example (σ : State (a × b)) (hs : QIT.IsSeparable.{0,0,0} σ) :
    ContinuousAt (fun ξ : State (a × b) ↦ (entanglementCost ξ).toReal) σ :=
  ((mixedRepairNear_iff_schmittSutterNear σ).mpr (schmittSutterNear_separable σ hs)).continuousAt_toReal

example (ρ : State (a × b)) (h : ∀ σ : State (a × b), SchmittSutterNear σ)
    (γ : ℝ) (hγ : 0 ≤ γ) :
    ∃ ξ : State (a × b), ξ.relativeEntropy ρ ≤ (γ : EReal) ∧
      (entanglementCost ξ).toReal = converseCostMin ρ γ :=
  feasibleCostAttainment_of_mixedRepairNear ρ
    (fun σ ↦ (mixedRepairNear_iff_schmittSutterNear σ).mpr (h σ)) γ hγ

#print axioms mixedRepairNear_iff_schmittSutterNear
#print axioms entanglementCost_upperSemicontinuous_ennreal
#print axioms entanglementCost_continuousAt_iff_marginal_eq
#print axioms entanglementCost_toReal_continuousAt_iff_marginal_eq
#print axioms MixedRepairNear.continuousAt
#print axioms MixedRepairNear.continuousAt_toReal
#print axioms entanglementCost_continuous_of_mixedRepairNear
#print axioms entanglementCost_toReal_continuous_of_mixedRepairNear
#print axioms marginalPreparationCost_feasible_min
#print axioms converseCostMin_eq_of_marginal_min
#print axioms feasibleCostAttainment_of_mixedRepairNear
#print axioms marginal_gap_of_no_reliabilityMinimum
#print axioms reliabilityMinimum_of_mixedRepairNear_at_min
