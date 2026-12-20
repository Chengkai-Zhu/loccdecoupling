import Decoupling.LOCC.MixedRepairPreparation

open QIT
namespace Decoupling.LOCC

variable {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

example (σ : State (c × d)) (s : ℕ) :
    let k := s * repairTeleportationCost c d
    ∃ P : MultiRoundLOCC (BellHalf k) (BellHalf k) (TensorPower c s) (TensorPower d s),
      P.maxBellCost = 0 ∧ P.realization.applyState (bellResource k) = σ.tensorPowerBipartite s :=
  exists_bellPreparation_of_schmidtNumber _ (schmidtNumber_le_repair_budget σ s)

example (σ : State (c × d)) : schmidtNumber (σ.tensorPowerBipartite 0) ≤ 1 := by
  simpa using schmidtNumber_le_repair_budget σ 0

#print axioms exists_bellPreparation_of_schmidtNumber
#print axioms schmidtNumber_le_repair_budget

end Decoupling.LOCC
