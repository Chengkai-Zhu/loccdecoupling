import Decoupling.LOCC.Teleportation

open scoped BigOperators ComplexOrder MatrixOrder

open QIT

namespace Decoupling.LOCC

noncomputable section

example (budget : ℕ) :
    bellResource budget =
      (teleportationEntanglementResource (BellHalf budget)).state := by
  exact bellResource_eq_teleportationEntanglementResource budget

example (q ref : Type) [Fintype q] [DecidableEq q] [Nonempty q]
    [Fintype ref] [DecidableEq ref] (ρ : State (Prod q ref)) :
    (liftedTeleportationResourceChannel q ref).applyState ρ = ρ := by
  exact liftedTeleportationResourceChannel_applyState q ref ρ

end

end Decoupling.LOCC
