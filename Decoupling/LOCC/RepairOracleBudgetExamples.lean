import Decoupling.LOCC.RepairOracleBudget

open Filter
open scoped Topology
namespace Decoupling.LOCC

variable (b : Type) [Fintype b]

example : repairOracleBudget b 0 = 2 * ceilLog2 (Fintype.card b) := by
  simp [repairOracleBudget, ceilLog2_one]

example : Tendsto
    (fun n : ℕ ↦ ((⌊Real.sqrt n⌋₊ * repairOracleBudget b n : ℕ) : ℝ) / n) atTop (𝓝 0) := by
  apply tendsto_repairOracleBudget_queries b (C := 1)
  exact Eventually.of_forall fun n ↦ by
    rw [one_mul]
    exact Nat.floor_le (Real.sqrt_nonneg _)

#print axioms repairOracleBudget_le
#print axioms ceilLog2_succ_le_log
#print axioms tendsto_repairOracleBudget_div_sqrt
#print axioms tendsto_repairOracleBudget_mul_sqrt_div
#print axioms tendsto_repairOracleBudget_queries

end Decoupling.LOCC
