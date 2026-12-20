import Decoupling.LOCC.RepairOracleTileCost

open Filter
open scoped Topology
namespace Decoupling.LOCC

example (a b : Type) [Fintype a] [Fintype b] :
    Tendsto (fun B : ℕ ↦ ((RepairGrover.iterations B 1 * repairOracleBudget b B +
      repairTeleportationCost a b : ℕ) : ℝ) / B) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := repairOracleTileCost a b
  have ht : Tendsto (fun B : ℕ ↦ (B : ℝ) ^ (1/4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1/4 by norm_num)).comp tendsto_natCast_atTop_atTop
  exact squeeze_zero' ((eventually_ge_atTop 2).mono fun B hB ↦ (hC B hB).1)
    ((eventually_ge_atTop 2).mono fun B hB ↦ (hC B hB).2) (ht.const_div_atTop C)

#print axioms repairOracleTileCost

end Decoupling.LOCC
