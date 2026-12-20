import Decoupling.LOCC.RepairString

open QIT Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (ρ σ : State (a × b)) :
    (entanglementCost ρ).toReal ≤
      (entanglementCost (reliabilityString ρ σ 2 ![1,0])).toReal := by
  have h : bellFlagCount ![1,0] = 1 := by decide
  simpa only [h, show 2 - 1 = (1 : ℕ) by decide, Nat.cast_one, one_mul] using
    repairString_cost ρ σ 2 ![1,0]

#print axioms Decoupling.LOCC.repairString_discard
#print axioms Decoupling.LOCC.repairString_cost
