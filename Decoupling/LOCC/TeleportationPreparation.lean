import Decoupling.LOCC.Teleportation

/-!
# Teleporting one half of an already prepared bipartite state

The target channel below teleports the right-hand register while retaining the
left-hand register as an untouched spectator.  It is obtained by conjugating
the physical resource-augmented LOCC teleportation channel with the swap of the
two input registers.  Thus no matrix calculation or additional teleportation
correctness assumption is needed here.
-/

open scoped BigOperators ComplexOrder MatrixOrder

open QIT

namespace Decoupling.LOCC

noncomputable section

universe u v

/-- Append the canonical teleportation resource to the right-hand register,
teleport that register by finite one-way LOCC, and restore the original
left/right ordering.  The left register is an arbitrary spectator throughout. -/
def targetTeleportationChannel
    (q : Type u) [Fintype q] [DecidableEq q] [Nonempty q]
    (a : Type v) [Fintype a] [DecidableEq a] :
    Channel (Prod a q) (Prod a q) :=
  (Channel.reindex (Equiv.prodComm q a)).comp <|
    (liftedTeleportationResourceChannel q a).comp <|
      Channel.reindex (Equiv.prodComm a q)

/-- Teleporting the right-hand half preserves every joint state, including
mixed states and states entangled with the spectator. -/
theorem targetTeleportationChannel_applyState
    (q : Type u) [Fintype q] [DecidableEq q] [Nonempty q]
    (a : Type v) [Fintype a] [DecidableEq a]
    (ρ : State (Prod a q)) :
    (targetTeleportationChannel q a).applyState ρ = ρ := by
  simp only [targetTeleportationChannel, Channel.applyState_comp,
    Channel.reindex_applyState, liftedTeleportationResourceChannel_applyState]
  apply State.ext
  rfl

end

end Decoupling.LOCC
