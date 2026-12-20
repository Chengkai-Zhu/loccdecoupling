import Decoupling.LOCC.RepairCascadeScheduleWeight

open Decoupling.LOCC

variable {f : ℕ → ℕ} {g : ℝ} (S : RepairCascadeSchedule f g)

/-- Requesting no tests accepts every word, even at length zero. -/
example (i n : ℕ) (e : Fin 0 → (Fin (S.m i) ↪ Fin n)) :
    cascadeGoodSet S i e = Finset.univ := by
  ext x
  simp

#print axioms Decoupling.LOCC.mem_cascadeGoodSet
#print axioms Decoupling.LOCC.cascadeBadWeight_le
#print axioms Decoupling.LOCC.cascadeGoodSet_weight
