import Decoupling.LOCC.MixedRepairSchedule

open scoped Topology ENNReal
open Filter QIT

namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- With a zero correction and an identity block, the schedule still handles
zero Bell demand and retains every strictly subunit positive rate. -/
example (ρ : State (a × b)) {d r : ℝ} (hd : 0 < d)
    (hED : ENNReal.ofReal d < distillableEntanglement ρ) (hr : 0 < r) (hr' : r < 1) :
    achievableConversionRate ρ ρ (ENNReal.ofReal r) := by
  apply (mixedRepair_self ρ).achievable ρ (m := 1) (q := 1)
    (B := fun _ ↦ 0) (δ := fun _ ↦ 0) one_pos one_pos hd hED hr
  · simpa using hr'
  · simp only [Nat.cast_zero, zero_div]
    exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · intro N _
    exact ConversionStep.layout (Equiv.refl _) (Equiv.refl _) (by apply State.ext; rfl)

#print axioms MixedRepair.nonneg
#print axioms MixedRepair.compose
#print axioms ConversionStep.consumeBell
#print axioms mixedRepair_split
#print axioms ConversionStep.distillThen
#print axioms ConversionStep.jointProtocol
#print axioms ConversionStep.trimSource
#print axioms ConversionStep.fitSource
#print axioms MixedRepair.achievable

end Decoupling.LOCC
