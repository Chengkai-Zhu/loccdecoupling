import Decoupling.LOCC.TeleportationPreparationProtocol

open scoped BigOperators ComplexOrder MatrixOrder

open QIT

namespace Decoupling.LOCC

noncomputable section

example (q a : Type) [Fintype q] [DecidableEq q] [Nonempty q]
    [Fintype a] [DecidableEq a] (ρ : State (Prod a q)) :
    (targetTeleportationChannel q a).applyState ρ = ρ := by
  exact targetTeleportationChannel_applyState q a ρ

example (budget : ℕ) (a : Type) [Fintype a] [DecidableEq a]
    (ρ : State (Prod a (BellHalf budget))) :
    effectiveChannel budget
        (teleportationPreparationProtocol
          (a₀ := a) (b₀ := BellHalf budget) budget ρ) =
      Channel.replacer ρ := by
  exact teleportationPreparationProtocol_effectiveChannel budget ρ

example (budget : ℕ) (a : Type) [Fintype a] [DecidableEq a]
    (ρ : State (Prod a (BellHalf budget))) : operationalError budget ρ = 0 := by
  exact operationalError_teleportationTarget_zero budget ρ

end

end Decoupling.LOCC
