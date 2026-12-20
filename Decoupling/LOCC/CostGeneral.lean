import Decoupling.LOCC.CostLower
import Decoupling.LOCC.RepairCostBlock
import Decoupling.LOCC.RepairFilterLimit

/-!
# Continuity and attainment for operational entanglement cost

A low operator Schmidt-rank approximation to the support test is used
only to bound the ranks of amplitudes. The proof works at singular states
and requires no assumption about implementing a nonlocal measurement.
-/

open QIT
open scoped Topology ENNReal
namespace Decoupling.LOCC

theorem repairBlockBound : RepairBlockBound := repairCost_block

variable (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem entanglementCost_toReal_lowerSemicontinuous :
    LowerSemicontinuous (fun σ : State (a × b) ↦ (entanglementCost σ).toReal) :=
  entanglementCost_lower_of_orthogonal (cost_orthogonal_of_block repairBlockBound)

theorem entanglementCost_continuous :
    Continuous (fun σ : State (a × b) ↦ entanglementCost σ) :=
  entanglementCost_continuous_of_toReal_lower (entanglementCost_toReal_lowerSemicontinuous a b)

theorem entanglementCost_lowerSemicontinuous :
    LowerSemicontinuous (fun σ : State (a × b) ↦ entanglementCost σ) :=
  (entanglementCost_continuous a b).lowerSemicontinuous

theorem entanglementCost_toReal_continuous :
    Continuous (fun σ : State (a × b) ↦ (entanglementCost σ).toReal) := by
  refine continuous_iff_continuousAt.mpr fun σ ↦ ?_
  rw [continuousAt_iff_lower_upperSemicontinuousAt]
  exact ⟨entanglementCost_toReal_lowerSemicontinuous a b σ,
    entanglementCost_upperSemicontinuous a b σ⟩

variable {a b}

/-- The marginal preparation cost equals the joint cost, even for
singular entangled targets. -/
theorem marginalPreparationCost_eq_entanglementCost (σ : State (a × b)) :
    marginalPreparationCost σ = entanglementCost σ :=
  (marginalPreparationCost_eq_iff_lsc σ).mpr (entanglementCost_lowerSemicontinuous a b σ)

/-- The comparison-state infimum is a minimum for every nonnegative exponent. -/
theorem reliabilityMinimum_general (ρ : State (a × b)) {γ : ℝ} (hγ : 0 ≤ γ) :
    ReliabilityCostMinimum ρ γ :=
  reliabilityMinimum_of_lsc ρ (entanglementCost_lowerSemicontinuous a b) hγ

theorem reliabilityFeasibleAttainment_general (ρ : State (a × b)) :
    FeasibleCostAttainmentHypothesis ρ :=
  reliabilityFeasibleAttainment_of_lsc ρ (entanglementCost_lowerSemicontinuous a b)

end Decoupling.LOCC
