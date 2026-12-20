import Decoupling.LOCC.FlaggedDephaseChannel

open QIT Decoupling.LOCC

example :
    (flaggedDephase.prod (Channel.idChannel (Fin 3))).applyState
      (flaggedQutritState flaggedHalfParameter) = flaggedQutritState flaggedHalfParameter :=
  flaggedDephase_fixed _

/-- Reading the flag retains the coherence of the embedded Bell vector. -/
example : (flaggedDephase.prod (Channel.idChannel (Fin 3))).applyState
    qutritBellVector.state = qutritBellVector.state := by
  simpa only [flaggedQutritState_one] using flaggedDephase_fixed 1

example : (flaggedDephase.prod (Channel.idChannel (Fin 3))).applyState
    (computationalBasisVector (2, 2)).state = (computationalBasisVector (2, 2)).state := by
  simpa only [flaggedQutritState_zero] using flaggedDephase_fixed 0

#print axioms Decoupling.LOCC.flaggedDephase
#print axioms Decoupling.LOCC.flaggedDephase_matrix
#print axioms Decoupling.LOCC.flaggedDephase_fixed
