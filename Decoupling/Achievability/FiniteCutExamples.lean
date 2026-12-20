import Decoupling.Achievability.FiniteCut

open Decoupling.Achievability

-- The boundary label is retained.
example {r n h M : ℕ} (x : Fin M → Matrix.unitaryGroup (Fin r) ℂ) (l : Fin M)
    (he : phaseDistance (x l : Mat r) = (h : ℝ) / n) : cutControl n h x l = x l := by
  simp [cutControl, he]

#print axioms cutControl
#print axioms cutControl_distance
#print axioms finiteOutput
#print axioms FiniteControl.cutMass
#print axioms FiniteControl.cutMass_nonneg
#print axioms FiniteControl.cutMass_le
