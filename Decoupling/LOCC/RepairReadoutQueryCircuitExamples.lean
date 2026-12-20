import Decoupling.LOCC.RepairReadoutQueryCircuit

/-! Checks for cancellation on repeated addresses and exact bit readout. -/
open QIT Matrix
namespace Decoupling.LOCC.RepairGrover

example {α : Type} [Fintype α] [DecidableEq α] (R : Finset α) :
    Uses 1 (fun S ↦ oracle ((S \ R) ∪ (R \ S))) :=
  Uses.query.cancel R

example {α : Type} [Fintype α] [DecidableEq α] (i : α) :
    checkAddress i {i} *ᵥ Pi.single none 1 = Pi.single (some i) 1 := by
  rw [checkAddress_exact, ite_eq_left (Finset.mem_singleton_self i)]

example {α : Type} [Fintype α] [DecidableEq α] (i j : α) (h : i ≠ j) :
    checkAddress i {j} *ᵥ Pi.single none 1 = Pi.single none 1 := by
  rw [checkAddress_exact, ite_eq_right (by simpa using h)]

#print axioms Uses.cancel
#print axioms checkGate_unitary
#print axioms checkAddress_uses
#print axioms checkAddress_exact
end Decoupling.LOCC.RepairGrover
