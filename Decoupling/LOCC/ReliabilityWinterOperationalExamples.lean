import Decoupling.LOCC.ReliabilityWinterOperational

open scoped ENNReal
open Filter QIT
namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {ρ ξ : State (a × b)} {s : ℕ → ℕ}

example {γ : ℝ} (hγ : 0 < γ) (P : ProtocolSequence (a := a) (b := b) s)
    (hP : ProtocolAdmissible ρ (ENNReal.ofReal (γ * Real.log 2)) s P)
    (hξ : ξ.relativeEntropy ρ < (γ : EReal)) :
    entanglementCost ρ ≤ entanglementCost ξ + limsup (budgetRate s) atTop :=
  reliabilityCostAccounting_limsup ρ ξ P (hP.toOneBit.convert hγ hξ)

#print axioms reliabilityConvertedPreparation
#print axioms reliabilityCostAccounting_limsup
#print axioms ProtocolAdmissible.toOneBit
#print axioms OneBitProtocolAdmissible.convert

end Decoupling.LOCC
