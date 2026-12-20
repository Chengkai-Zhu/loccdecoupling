import Decoupling.LOCC.RepairCascadeSchedule

open Filter Decoupling.LOCC
open scoped Topology

variable {f : ℕ → ℕ} {g : ℝ} (S : RepairCascadeSchedule f g)

example : S.c 1 = f (S.B 0) := by
  simpa [S.c_zero, S.m_zero] using S.c_succ 0

example : Tendsto (fun N : ℕ => (N:ℝ) * (2 * S.q (S.stage N))) atTop (𝓝 0) := by
  simpa only [mul_left_comm (2:ℝ), mul_zero] using S.error_vanish.const_mul 2

#print axioms Decoupling.LOCC.RepairCascadeSchedule
