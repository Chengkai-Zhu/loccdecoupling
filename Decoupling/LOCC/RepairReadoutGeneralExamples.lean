import Decoupling.LOCC.RepairReadoutGeneral
import Decoupling.LOCC.RepairOracleGeneral

/-! The sparse measurement and both routes to the four rates use no
external measurement or repair premise. -/
open QIT Matrix
namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {n B : ℕ} {P : CMatrix (a × b)}

example : GroverIIDReadout (Fin 2) (Fin 3) := groverIIDReadout _ _

example (ρ : State (a × b)) (σ : State (Fin 3 × Fin 3))
    (hED : 0 < distillableEntanglement ρ) : ConversionTheoremConclusion ρ σ :=
  mixedConversion_via_readout ρ σ hED

example (σ : State (a × b)) : SchmittSutterNear σ :=
  schmittSutterNear_of_iidReadout (groverIIDReadout a b) σ

example (ρ : State (a × b)) (σ : State (a × b))
    (hED : 0 < distillableEntanglement ρ) : ConversionTheoremConclusion ρ σ :=
  mixedConversion_general ρ σ hED

#print axioms RepairGrover.Uses.region
#print axioms RepairGrover.Uses.runRegion
#print axioms ReadoutPlan.bind
#print axioms ReadoutPlan.all
#print axioms readoutPlan_block
#print axioms readoutPlan_cover
#print axioms ReadoutPlan.exact_on_span
#print axioms iidReadoutAt_cover
#print axioms groverIIDReadout
#print axioms mixedConversion_via_readout
#print axioms mixedConversion_general

end
end Decoupling.LOCC
