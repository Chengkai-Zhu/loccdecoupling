import Decoupling.LOCC.RepairReadoutQueryCircuit

/-! A valid transition records only true marks and resolves any region
that contains at most one outstanding mark. -/

namespace Decoupling.LOCC

def ReadoutStep {n B : ℕ} (f : Fin B → Fin n) (r x s : Fin n → Fin 2) : Prop :=
  r ≤ s ∧ s ≤ x ∧ ((∀ i j, r (f i) ≠ x (f i) → r (f j) ≠ x (f j) → i = j) →
    ∀ i, s (f i) = x (f i))

end Decoupling.LOCC
