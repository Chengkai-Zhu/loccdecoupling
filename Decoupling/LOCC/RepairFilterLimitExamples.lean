import Decoupling.LOCC.RepairFilterLimit
import Decoupling.LOCC.SupportRepair

open QIT Decoupling.LOCC
open scoped ComplexOrder MatrixOrder

/-- The good projection may be the spectral support of an arbitrary target. -/
example (h : RepairBlockBound)
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (σ χ : State (a × b)) (hc : repairSupport σ * χ.matrix = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : unitInterval, 0 < (p:ℝ) ∧ (p:ℝ) < ε ∧
      (entanglementCost σ).toReal ≤
        (entanglementCost (convexMix p p.2.1 p.2.2 σ χ)).toReal + ε :=
  cost_orthogonal_of_block h σ χ _ (repairSupport_pos σ).isHermitian
    (repairSupport_idem σ) (repairSupport_fixes σ).1 hc ε hε

#print axioms Decoupling.LOCC.cost_orthogonal_of_block
