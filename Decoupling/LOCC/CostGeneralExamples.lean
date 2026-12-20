import Decoupling.LOCC.CostGeneral

open QIT
open scoped Topology ENNReal
namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (σ : State (a × b)) : marginalPreparationCost σ = entanglementCost σ :=
  marginalPreparationCost_eq_entanglementCost σ

example : Continuous (fun ξ : State (Fin 2 × Fin 3) ↦ entanglementCost ξ) :=
  entanglementCost_continuous _ _

example (ρ : State (a × b)) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ ξ : State (a × b), ξ.relativeEntropy ρ ≤ (γ : EReal) ∧
      ∀ τ : State (a × b), τ.relativeEntropy ρ ≤ (γ : EReal) →
        entanglementCost ξ ≤ entanglementCost τ := by
  obtain ⟨ξ,hξ,hmin,_⟩ := reliabilityMinimum_general ρ hγ
  exact ⟨ξ,hξ,hmin⟩

#print axioms RepairSelect.exists_branch
#print axioms RepairSelect.branch_approx
#print axioms RepairSelect.extract
#print axioms RepairSelect.block_cost
#print axioms repairCost_block
#print axioms repairBlockBound
#print axioms entanglementCost_toReal_lowerSemicontinuous
#print axioms entanglementCost_continuous
#print axioms entanglementCost_lowerSemicontinuous
#print axioms entanglementCost_toReal_continuous
#print axioms marginalPreparationCost_eq_entanglementCost
#print axioms reliabilityMinimum_general
#print axioms reliabilityFeasibleAttainment_general

end Decoupling.LOCC
