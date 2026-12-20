import Decoupling.LOCC.ReliabilityFaithfulnessSaturation

open QIT
namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (ρ : State (a × b)) (h : reverseRelativeEntropy ρ = ⊤) {γ : ℝ} (hγ : 0 ≤ γ) :
    converseCost ρ γ < (entanglementCost ρ).toReal :=
  sub_lt_self _ (reliabilityCostMin_pos ρ hγ (by rw [h]; exact EReal.coe_lt_top _))

example (ρ : State (a × b)) :
    converseCostMin ρ 0 = 0 ↔ QIT.IsSeparable.{0,0,0} ρ := by
  rw [reliabilityCostMin_zero_iff_reverse ρ le_rfl, ← reliabilityReverse_zero_iff,
    EReal.coe_zero]
  exact ⟨fun h ↦ le_antisymm h (le_iInf fun ξ ↦ reliabilityRelativeEntropy_nonneg ξ.val ρ),
    fun h ↦ h.le⟩

#print axioms reliabilityCost_local_pos
#print axioms reliabilityCost_uniform_pos
#print axioms reliabilityCostMin_pos
#print axioms reliabilityCost_saturated_iff_reverse
#print axioms reliabilityCostMin_zero_iff_reverse

end Decoupling.LOCC
