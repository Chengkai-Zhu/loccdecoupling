import Decoupling.LOCC.RepairCascadeSchedulePadding

open Filter Decoupling.LOCC
open scoped Topology

variable {f : ℕ → ℕ} {g : ℝ} (S : RepairCascadeSchedule f g)

example : S.blocks 0 = 0 := Nat.eq_zero_of_le_zero (S.blocks_le 0)

example (N : ℕ) : N ≤ S.blocks N * S.m (S.stage N) := (S.blocks_bounds N).1

example : Tendsto (fun N => Real.sqrt ((S.blocks N:ℝ) * S.q (S.stage N))) atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero] using S.blocks_error_vanish.sqrt

#print axioms Decoupling.LOCC.RepairCascadeSchedule.blocks_bounds
#print axioms Decoupling.LOCC.RepairCascadeSchedule.blocks_error_vanish
#print axioms Decoupling.LOCC.RepairCascadeSchedule.padding_cost_vanish
