import Decoupling.LOCC.RepairFilterBudget

open Decoupling.LOCC

example (K : ℝ) (L : ℕ) :
    ∃ B j d : ℕ, L ≤ B ∧ B ≤ 2^j ∧ K * Real.sqrt B ≤ d ∧ d * (1+j+3) * L ≤ B :=
  repairFilter_budget K 3 L

#print axioms Decoupling.LOCC.repairFilter_budget
