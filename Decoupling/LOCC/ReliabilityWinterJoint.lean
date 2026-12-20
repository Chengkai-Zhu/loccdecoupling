import Decoupling.LOCC.ReliabilityConvexEstimate
import Decoupling.LOCC.ReliabilityWinterRank
import Decoupling.LOCC.ReliabilityWinterLiminf

/-!
# An operational liminf converse for joint preparation

Combining truncation at fixed accuracy with the comparison-state protocol
gives a bound for each admissible sequence, including one-bit references.
-/

open scoped Topology ENNReal
open Filter QIT

namespace Decoupling.LOCC
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {s : ℕ → ℕ}

theorem entanglementCost_le_liminf (ρ : State (a × b))
    (P : ProtocolSequence (a := a) (b := b) s)
    (he : Tendsto (fun n ↦ preparationError (s n) (P n) (ρ.tensorPowerBipartite n))
      atTop (𝓝 0)) :
    entanglementCost ρ ≤ liminf (budgetRate s) atTop :=
  entanglementCost_le_liminf_of_rank ρ
    (fun n L k d σ ↦ entanglementCost_le_of_close_rank (ρ.tensorPowerBipartite n) σ L k d) P he

theorem reliabilityCostAccounting_liminf (ρ ξ : State (a × b))
    (P : ProtocolSequence (a := a) (b := b) s)
    (hconv : Tendsto (fun n ↦ ((effectiveChannel (s n) (P n)).applyState
      (ξ.tensorPowerBipartite n)).traceNormDistance (ρ.tensorPowerBipartite n)) atTop (𝓝 0)) :
    entanglementCost ρ ≤ entanglementCost ξ + liminf (budgetRate s) atTop := by
  rw [entanglementCost_eq_sInf ξ, sInf_eq_iInf', ENNReal.iInf_add]
  refine le_iInf fun r ↦ ?_
  obtain ⟨k, Q, hk, he⟩ := reliabilityConvertedPreparation ρ ξ P hconv r.property
  refine (entanglementCost_le_liminf ρ Q he).trans ?_
  rw [← liminf_const_add atTop (budgetRate s) r.val (by isBoundedDefault) (by isBoundedDefault)]
  refine liminf_le_liminf ?_
  filter_upwards [hk, eventually_gt_atTop 0] with n hn hn0
  simp only [budgetRate, Nat.cast_add, ENNReal.add_div]
  exact add_le_add ((ENNReal.div_le_iff (Nat.cast_ne_zero.mpr hn0.ne')
    (ENNReal.natCast_ne_top _)).mpr hn) le_rfl

theorem reliabilityConverse_oneBit_liminf (ρ : State (a × b))
    {γ : ℝ} (hγ : 0 < γ) (P : ProtocolSequence (a := a) (b := b) s)
    (hP : OneBitProtocolAdmissible ρ (ENNReal.ofReal (γ * Real.log 2)) s P) :
    ENNReal.ofReal (reliabilityCost ρ γ) ≤ liminf (budgetRate s) atTop :=
  reliabilityBoundary_of_convex ρ hγ (fun ξ ↦ entanglementCost_convex ξ ρ)
    (C := entanglementCost ρ)
    (fun ξ hξ ↦ reliabilityCostAccounting_liminf ρ ξ P (hP.convert hγ hξ))

theorem reliabilityConverse_liminf (ρ : State (a × b))
    {γ : ℝ} (hγ : 0 < γ) (P : ProtocolSequence (a := a) (b := b) s)
    (hP : ProtocolAdmissible ρ (ENNReal.ofReal (γ * Real.log 2)) s P) :
    ENNReal.ofReal (reliabilityCost ρ γ) ≤ liminf (budgetRate s) atTop :=
  reliabilityConverse_oneBit_liminf ρ hγ P hP.toOneBit

end
end Decoupling.LOCC
