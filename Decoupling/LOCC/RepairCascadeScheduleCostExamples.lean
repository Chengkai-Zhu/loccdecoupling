import Decoupling.LOCC.RepairCascadeScheduleCost

open Decoupling.LOCC

example (a b : Type) [Fintype a] [Fintype b] {g : ℝ} (hg : 0 < g) :
    Nonempty (RepairCascadeSchedule (fun B =>
      RepairGrover.iterations B 1 * repairOracleBudget b B + repairTeleportationCost a b) g) :=
  exists_repairCascadeSchedule b _ hg

#print axioms Decoupling.LOCC.exists_repairCascadeSchedule_of_bound
#print axioms Decoupling.LOCC.exists_repairCascadeSchedule
