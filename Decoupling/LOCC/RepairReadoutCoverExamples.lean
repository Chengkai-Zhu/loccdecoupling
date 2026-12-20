import Decoupling.LOCC.RepairReadoutCover

/-! Tests for a shifted final block, an exact multiple and the empty word. -/

open QIT Decoupling.LOCC

example : ∃ e : Fin 3 → (Fin 3 ↪ Fin 7), ∀ u, ∃ j v, e j v = u :=
  exists_repairReadoutCover (m := 3) (n := 7) (by norm_num) (by norm_num)

example : ∃ e : Fin 4 → (Fin 3 ↪ Fin 9), ∀ u, ∃ j v, e j v = u :=
  exists_repairReadoutCover (m := 3) (n := 9) (by norm_num) (by norm_num)

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (P : CMatrix (a × b)) (ω : State (a × b)) (D : ℕ) :
    IIDReadoutAt P ω 0 D 0 := (iidReadoutAt_zero P ω le_rfl).pad (Nat.zero_le D)

#print axioms exists_repairReadoutCover
#print axioms RepairCascadeSchedule.block_le_length
#print axioms RepairCascadeSchedule.cover_budget
#print axioms IIDReadoutAt.pad
#print axioms iidReadoutAt_zero
#print axioms RepairCascadeSchedule.cover_error_vanish
#print axioms groverIIDReadout_of_cover
