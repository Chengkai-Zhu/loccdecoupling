import Decoupling.LOCC.RepairReadoutStep

/-! A transition preserves a completed record. On a singleton promise
the full register is recovered when all sites belong to the region. -/
namespace Decoupling.LOCC

variable {n B : ℕ} {f : Fin B → Fin n} {r x s : Fin n → Fin 2}

example (h : ReadoutStep f r r s) : s = r := le_antisymm h.2.1 h.1

example (h : ReadoutStep id r x s)
    (hu : ∀ i j, r i ≠ x i → r j ≠ x j → i = j) : s = x :=
  funext (h.2.2 hu)

#print axioms ReadoutStep
end Decoupling.LOCC
