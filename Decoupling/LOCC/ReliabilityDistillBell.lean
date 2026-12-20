import Decoupling.LOCC.ReliabilityDistill
import Decoupling.LOCC.ConversionRates
import Decoupling.LOCC.ExactReplacementBlock

/-! # Operational normalization on a physical Bell pair -/

open QIT
open scoped ENNReal

namespace Decoupling.LOCC

/-- One copy of the two-qubit source costs exactly one Bell pair per copy. -/
theorem entanglementCost_phi2_eq_one : entanglementCost phi2State = 1 := by
  refine le_antisymm ?_ (distillableEntanglement_phi2_ge_one.trans
    (distillableEntanglement_le_entanglementCost _))
  have hc : ceilLog2 (schmidtNumber (phi2State.tensorPowerBipartite 1)) ≤ 1 :=
    ceilLog2_le_iff.mpr (schmidtNumber_le_iff.mpr (bellResource_schmidtClass 1))
  have h := (n_mul_entanglementCost_le_ceilLog2_schmidtNumber phi2State 1 le_rfl).trans
    (Nat.cast_le.mpr hc)
  simpa using h

/-- The per-copy distillation yield on the Bell source is exactly one. -/
theorem distillableEntanglement_phi2_eq_one : distillableEntanglement phi2State = 1 :=
  le_antisymm ((distillableEntanglement_le_entanglementCost _).trans_eq entanglementCost_phi2_eq_one)
    distillableEntanglement_phi2_ge_one

end Decoupling.LOCC
