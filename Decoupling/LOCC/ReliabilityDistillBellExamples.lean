import Decoupling.LOCC.ReliabilityDistillBell

namespace Decoupling.LOCC

example : distillableEntanglement phi2State = entanglementCost phi2State :=
  distillableEntanglement_phi2_eq_one.trans entanglementCost_phi2_eq_one.symm

#print axioms distillableEntanglement_phi2_eq_one
#print axioms entanglementCost_phi2_eq_one

end Decoupling.LOCC
