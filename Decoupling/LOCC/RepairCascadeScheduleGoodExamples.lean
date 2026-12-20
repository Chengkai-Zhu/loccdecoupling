import Decoupling.LOCC.RepairCascadeScheduleGood

open Decoupling.LOCC

variable {f : ℕ → ℕ} {g : ℝ} (S : RepairCascadeSchedule f g)

example (i : ℕ) : CascadeGood S i 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [CascadeGood]
    exact fun _ _ h => (h ih).elim

#print axioms Decoupling.LOCC.cascadeIndex
#print axioms Decoupling.LOCC.CascadeGood
