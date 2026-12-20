import Decoupling.LOCC.ReliabilityWinterLiminf
import Decoupling.LOCC.MixedConversion

open scoped ENNReal
open Filter QIT
namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  (ρ : State (a × b)) {s : ℕ → ℕ}

example (hf : ∀ μ : State (a × b), eqFree μ) (hs : SchmittSutterNear ρ)
    {γ : ℝ} (hγ : 0 < γ) (P : ProtocolSequence (a := a) (b := b) s)
    (hP : ProtocolAdmissible ρ (ENNReal.ofReal (γ * Real.log 2)) s P) :
    ENNReal.ofReal (reliabilityCost ρ γ) ≤ liminf (budgetRate s) atTop :=
  reliabilityConverse_of_marginal_eq ρ (marginalPreparationCost_eq_of_eqFree ρ hf hs) hγ P hP

#print axioms marginalPreparationCost_le_liminf
#print axioms reliabilityCostAccounting_marginal
#print axioms OneBitProtocolAdmissible.marginal_liminf
#print axioms reliabilityConverse_oneBit_of_marginal_eq
#print axioms reliabilityConverse_of_marginal_eq
#print axioms reliabilityMarginalMinimum
#print axioms reliabilityMinimum_of_marginal_eq

end Decoupling.LOCC
