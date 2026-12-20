import Decoupling.LOCC.ReliabilityWinterFree
import Decoupling.LOCC.ReliabilitySeparable
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Literal minima in the reliability converse

Lower semicontinuity on the feasible sublevel set suffices. The zero exponent
and the entire interval above the reverse divergence need no regularity of
the joint preparation cost.
-/

open scoped ENNReal
open QIT Matrix

namespace Decoupling.LOCC

variable {a b X : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype X] [DecidableEq X]

/-- The literal minimum and its operational converse bound. -/
def ReliabilityCostMinimum (ρ : State (a × b)) (γ : ℝ) : Prop :=
  ∃ ξ : State (a × b), ξ.relativeEntropy ρ ≤ (γ : EReal) ∧
    (∀ τ : State (a × b), τ.relativeEntropy ρ ≤ (γ : EReal) →
      entanglementCost ξ ≤ entanglementCost τ) ∧
    ENNReal.ofReal ((entanglementCost ρ).toReal - (entanglementCost ξ).toReal) ≤
      reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2))

theorem reliabilityMinimum_of_optimizer (ρ ξ : State (a × b)) {γ : ℝ} (hγ : 0 ≤ γ)
    (hξ : ξ.relativeEntropy ρ ≤ (γ : EReal))
    (hmin : ∀ τ : State (a × b), τ.relativeEntropy ρ ≤ (γ : EReal) →
      entanglementCost ξ ≤ entanglementCost τ) :
    ReliabilityCostMinimum ρ γ := by
  refine ⟨ξ, hξ, hmin, ?_⟩
  rw [← reliabilityCost_eq_of_minimizer ρ γ (fun _ _ _ _ _ _ ↦ reliabilityECFinite) ξ hξ hmin]
  exact reliabilityRate_ge_operational ρ hγ

theorem ReliabilityCostMinimum.attained {ρ : State (a × b)} {γ : ℝ}
    (h : ReliabilityCostMinimum ρ γ) :
    ∃ ξ : State (a × b), ξ.relativeEntropy ρ ≤ (γ : EReal) ∧
      (entanglementCost ξ).toReal = converseCostMin ρ γ := by
  obtain ⟨ξ, hξ, hm, _⟩ := h
  refine ⟨ξ, hξ, le_antisymm ?_ (converseCostMin_le_of_feasible hξ)⟩
  apply le_csInf
  · exact ⟨_, ξ, hξ, rfl⟩
  rintro _ ⟨τ, hτ, rfl⟩
  exact ENNReal.toReal_mono (reliabilityECFinite τ) (hm τ hτ)

theorem reliabilityMinimum_of_lscOn (ρ : State (a × b)) {γ : ℝ} (hγ : 0 ≤ γ)
    (hl : LowerSemicontinuousOn entanglementCost {ξ | ξ.relativeEntropy ρ ≤ (γ : EReal)}) :
    ReliabilityCostMinimum ρ γ := by
  have hne : {ξ : State (a × b) | ξ.relativeEntropy ρ ≤ (γ : EReal)}.Nonempty :=
    ⟨ρ, by simp [Decoupling.Information.relativeEntropy_self, hγ]⟩
  obtain ⟨ξ, hξ, hm⟩ := hl.exists_isMinOn hne (reliabilityFeasible_compact ρ γ)
  exact reliabilityMinimum_of_optimizer ρ ξ hγ hξ (fun _ h ↦ hm h)

theorem reliabilityMinimum_of_lsc (ρ : State (a × b))
    (hl : LowerSemicontinuous (fun ξ : State (a × b) ↦ entanglementCost ξ))
    {γ : ℝ} (hγ : 0 ≤ γ) : ReliabilityCostMinimum ρ γ :=
  reliabilityMinimum_of_lscOn ρ hγ (hl.lowerSemicontinuousOn _)

theorem reliabilityFeasibleAttainment_of_lsc (ρ : State (a × b))
    (hl : LowerSemicontinuous (fun ξ : State (a × b) ↦ entanglementCost ξ)) :
    FeasibleCostAttainmentHypothesis ρ :=
  fun _ hγ ↦ (reliabilityMinimum_of_lsc ρ hl hγ).attained

/-- A zero-divergence constraint singles out the reference. -/
theorem reliabilityFeasible_zero (ρ : State X) :
    {ξ : State X | ξ.relativeEntropy ρ ≤ (0 : EReal)} = {ρ} := by
  ext ξ
  exact ⟨fun h ↦ reliabilityRelativeEntropy_faithful ξ ρ
    (le_antisymm h (reliabilityRelativeEntropy_nonneg ξ ρ)),
    by rintro (rfl : ξ = ρ); exact (Decoupling.Information.relativeEntropy_self _).le⟩

theorem reliabilityMinimum_zero (ρ : State (a × b)) : ReliabilityCostMinimum ρ 0 := by
  apply reliabilityMinimum_of_optimizer ρ ρ le_rfl
  · simp [Decoupling.Information.relativeEntropy_self]
  intro τ hτ
  rw [EReal.coe_zero] at hτ
  rw [reliabilityRelativeEntropy_faithful τ ρ (hτ.antisymm (reliabilityRelativeEntropy_nonneg τ ρ))]

/-- At and above the threshold there is a separable optimizer of cost zero. -/
theorem reliabilityMinimum_of_reverse (ρ : State (a × b)) {γ : ℝ}
    (h : reverseRelativeEntropy ρ ≤ (γ : EReal)) :
    (∃ χ : State (a × b), QIT.IsSeparable.{0,0,0} χ ∧
      χ.relativeEntropy ρ ≤ (γ : EReal) ∧ entanglementCost χ = 0) ∧
      ReliabilityCostMinimum ρ γ := by
  obtain ⟨χ, hs, hm, _⟩ := reliabilityReverseAttainment ρ (h.trans_lt (EReal.coe_lt_top γ)).ne
  have hχ := hm.le.trans h
  have hγ := EReal.coe_nonneg.mp ((reliabilityRelativeEntropy_nonneg χ ρ).trans hχ)
  have hz := reliabilitySeparable_zero hs
  exact ⟨⟨χ, hs, hχ, hz⟩, reliabilityMinimum_of_optimizer ρ χ hγ hχ
    (fun _ _ ↦ hz.le.trans bot_le)⟩

theorem reliabilityFeasibleAttainment_separable (ρ : State (a × b))
    (hs : QIT.IsSeparable.{0,0,0} ρ) : FeasibleCostAttainmentHypothesis ρ := by
  intro γ hγ
  exact (reliabilityMinimum_of_reverse ρ
    (((reliabilityReverse_zero_iff ρ).mpr hs).le.trans (EReal.coe_nonneg.mpr hγ))).2.attained

end Decoupling.LOCC
