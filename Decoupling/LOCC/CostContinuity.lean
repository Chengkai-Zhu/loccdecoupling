import Decoupling.LOCC.MixedEnvelope
import Decoupling.LOCC.MixedSmallStep
import Decoupling.LOCC.ReliabilityConvexEstimate
import Decoupling.LOCC.ReliabilityWinterNear
import Decoupling.LOCC.ReliabilityMinimum

/-!
# Continuity of entanglement cost and attainment of the reliability minimum

Upper semicontinuity comes from the finite Schmidt-rank estimate. The exact
remaining condition at a state is equality between joint and marginal cost.
For the minimum, it suffices to verify that equality at one marginal minimizer.
-/

open QIT Filter
open scoped Topology ENNReal ComplexOrder

namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {σ : State (a × b)}

/-- The source varies near a fixed target. We use the full trace norm and allow
the source to equal the target. The radius can depend on the target. -/
def MixedRepairNear (σ : State (a × b)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ γ : ℝ, 0 < γ ∧ ∀ μ : State (a × b),
    μ.traceNormDistance σ < γ → ∃ κ : ℝ, κ < ε ∧ MixedRepair μ σ κ

theorem mixedRepairNear_iff_schmittSutterNear (σ : State (a × b)) :
    MixedRepairNear σ ↔ SchmittSutterNear σ := by
  constructor
  · intro h ε hε
    obtain ⟨γ,hγ,hr⟩ := h ε hε
    refine ⟨γ / 2, half_pos hγ, fun μ _ hμ => ?_⟩
    have hd : (1/2 : ℝ) * μ.traceNormDistance σ < γ / 2 := (lt_min_iff.mp hμ).1
    obtain ⟨κ,hκ,hR⟩ := hr μ (by linarith)
    exact ⟨κ,hκ,hR.schmittSutterLemma21⟩
  intro h ε hε
  obtain ⟨γ,hγ,hr⟩ := h ε hε
  refine ⟨2 * min γ (1/16), by positivity, fun μ hμ => ?_⟩
  have hn : 0 ≤ μ.normalizedTraceDistance σ :=
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) (State.traceNormDistance_nonneg _ _)
  rcases hn.eq_or_lt with he | hp
  · exact ⟨0,hε,mixedRepair_of_distance_zero he.symm⟩
  have hd : (1/2 : ℝ) * μ.traceNormDistance σ < min γ (1/16) := by linarith
  obtain ⟨κ,hκ,hR⟩ := hr μ hp hd
  exact ⟨κ,hκ,mixedRepair_of_schmittSutter μ σ κ hR⟩

theorem entanglementCost_upperSemicontinuous_ennreal (a b : Type) [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] :
    UpperSemicontinuous (fun σ : State (a × b) ↦ entanglementCost σ) := by
  have h := ENNReal.continuous_ofReal.comp_upperSemicontinuous
    (entanglementCost_upperSemicontinuous a b) ENNReal.ofReal_mono
  simpa only [Function.comp_def, ENNReal.ofReal_toReal (reliabilityECFinite _)] using h

/-- A pointwise characterization requiring no uniform modulus of continuity. -/
theorem entanglementCost_continuousAt_iff_marginal_eq (σ : State (a × b)) :
    ContinuousAt entanglementCost σ ↔ marginalPreparationCost σ = entanglementCost σ := by
  rw [continuousAt_iff_lower_upperSemicontinuousAt, marginalPreparationCost_eq_iff_lsc]
  exact and_iff_left (entanglementCost_upperSemicontinuous_ennreal a b σ)

theorem entanglementCost_toReal_continuousAt_iff_marginal_eq (σ : State (a × b)) :
    ContinuousAt (fun ξ : State (a × b) ↦ (entanglementCost ξ).toReal) σ ↔
      marginalPreparationCost σ = entanglementCost σ := by
  rw [← entanglementCost_continuousAt_iff_marginal_eq]
  exact ENNReal.tendsto_toReal_iff reliabilityECFinite (reliabilityECFinite σ)

theorem MixedRepairNear.continuousAt (h : MixedRepairNear σ) :
    ContinuousAt entanglementCost σ :=
  (entanglementCost_continuousAt_iff_marginal_eq σ).mpr
    (marginalPreparationCost_eq_of_schmittSutter σ
      ((mixedRepairNear_iff_schmittSutterNear σ).mp h))

theorem MixedRepairNear.continuousAt_toReal (h : MixedRepairNear σ) :
    ContinuousAt (fun ξ : State (a × b) ↦ (entanglementCost ξ).toReal) σ :=
  (ENNReal.continuousAt_toReal (reliabilityECFinite σ)).comp h.continuousAt

theorem entanglementCost_continuous_of_mixedRepairNear
    (h : ∀ σ : State (a × b), MixedRepairNear σ) :
    Continuous (fun σ : State (a × b) ↦ entanglementCost σ) :=
  continuous_iff_continuousAt.mpr fun σ ↦ (h σ).continuousAt

theorem entanglementCost_toReal_continuous_of_mixedRepairNear
    (h : ∀ σ : State (a × b), MixedRepairNear σ) :
    Continuous (fun σ : State (a × b) ↦ (entanglementCost σ).toReal) :=
  continuous_iff_continuousAt.mpr fun σ ↦ (h σ).continuousAt_toReal

/-- A minimizer for the lower semicontinuous envelope always exists. -/
theorem marginalPreparationCost_feasible_min (ρ : State (a × b)) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ ξ : State (a × b), ξ.relativeEntropy ρ ≤ (γ : EReal) ∧
      ∀ τ : State (a × b), τ.relativeEntropy ρ ≤ (γ : EReal) →
        marginalPreparationCost ξ ≤ marginalPreparationCost τ := by
  have hne : {ξ : State (a × b) | ξ.relativeEntropy ρ ≤ (γ : EReal)}.Nonempty :=
    ⟨ρ, by simp [Decoupling.Information.relativeEntropy_self, hγ]⟩
  obtain ⟨ξ,hξ,hm⟩ := ((marginalPreparationCost_lowerSemicontinuous a b).lowerSemicontinuousOn
    _).exists_isMinOn hne (reliabilityFeasible_compact ρ γ)
  exact ⟨ξ,hξ,fun _ hτ ↦ hm hτ⟩

/-- Equality at a single feasible marginal minimizer suffices for attainment. -/
theorem converseCostMin_eq_of_marginal_min {ρ ξ : State (a × b)} {γ : ℝ}
    (hξ : ξ.relativeEntropy ρ ≤ (γ : EReal))
    (hm : ∀ τ : State (a × b), τ.relativeEntropy ρ ≤ (γ : EReal) →
      marginalPreparationCost ξ ≤ marginalPreparationCost τ)
    (he : marginalPreparationCost ξ = entanglementCost ξ) :
    (entanglementCost ξ).toReal = converseCostMin ρ γ := by
  refine le_antisymm ?_ (converseCostMin_le_of_feasible hξ)
  apply le_csInf
  · exact ⟨_,ξ,hξ,rfl⟩
  rintro _ ⟨τ,hτ,rfl⟩
  exact ENNReal.toReal_mono (reliabilityECFinite τ)
    (he.ge.trans ((hm τ hτ).trans (marginalPreparationCost_le_entanglementCost τ)))

theorem feasibleCostAttainment_of_mixedRepairNear (ρ : State (a × b))
    (h : ∀ σ : State (a × b), MixedRepairNear σ) : FeasibleCostAttainmentHypothesis ρ := by
  intro γ hγ
  obtain ⟨ξ,hξ,hm⟩ := marginalPreparationCost_feasible_min ρ hγ
  exact ⟨ξ,hξ,converseCostMin_eq_of_marginal_min hξ hm
    ((entanglementCost_continuousAt_iff_marginal_eq ξ).mp (h ξ).continuousAt)⟩

/-- A failure of attainment requires a gap at a singular entangled minimizer
of the marginal objective, strictly below the reverse-entropy threshold. -/
theorem marginal_gap_of_no_reliabilityMinimum (ρ : State (a × b)) {γ : ℝ} (hγ : 0 ≤ γ)
    (hn : ¬ ReliabilityCostMinimum ρ γ) :
    0 < γ ∧ (γ : EReal) < reverseRelativeEntropy ρ ∧
      ∃ ξ : State (a × b), ξ.relativeEntropy ρ ≤ (γ : EReal) ∧
        (∀ τ : State (a × b), τ.relativeEntropy ρ ≤ (γ : EReal) →
          marginalPreparationCost ξ ≤ marginalPreparationCost τ) ∧
        ¬ ξ.matrix.PosDef ∧ ¬ QIT.IsSeparable.{0,0,0} ξ ∧
        marginalPreparationCost ξ < entanglementCost ξ ∧
        ¬ ContinuousAt entanglementCost ξ := by
  have hp : 0 < γ := hγ.lt_of_ne fun he ↦ hn (he ▸ reliabilityMinimum_zero ρ)
  have hr : (γ : EReal) < reverseRelativeEntropy ρ :=
    lt_of_not_ge fun h ↦ hn (reliabilityMinimum_of_reverse ρ h).2
  obtain ⟨ξ,hξ,hm⟩ := marginalPreparationCost_feasible_min ρ hγ
  have hg : marginalPreparationCost ξ < entanglementCost ξ := by
    refine (marginalPreparationCost_le_entanglementCost ξ).lt_of_ne fun he ↦ hn ?_
    apply reliabilityMinimum_of_optimizer ρ ξ hγ hξ
    exact fun τ hτ ↦ he.ge.trans ((hm τ hτ).trans (marginalPreparationCost_le_entanglementCost τ))
  exact ⟨hp, hr, ξ, hξ, hm, fun h ↦ hg.ne (marginalPreparationCost_eq_fullRank ξ h),
    fun h ↦ hr.not_ge ((reverseRelativeEntropy_le_of_isSeparable h).trans hξ),
    hg, fun h ↦ hg.ne ((entanglementCost_continuousAt_iff_marginal_eq ξ).mp h)⟩

/-- The correction argument is needed only at marginal minimizers with a
possible gap, and only for a positive exponent below the threshold. -/
theorem reliabilityMinimum_of_mixedRepairNear_at_min (ρ : State (a × b)) {γ : ℝ}
    (hγ : 0 ≤ γ)
    (h : 0 < γ → (γ : EReal) < reverseRelativeEntropy ρ →
      ∀ ξ : State (a × b), ξ.relativeEntropy ρ ≤ (γ : EReal) →
        (∀ τ : State (a × b), τ.relativeEntropy ρ ≤ (γ : EReal) →
          marginalPreparationCost ξ ≤ marginalPreparationCost τ) →
        ¬ ξ.matrix.PosDef → ¬ QIT.IsSeparable.{0,0,0} ξ → MixedRepairNear ξ) :
    ReliabilityCostMinimum ρ γ := by
  by_contra hn
  obtain ⟨hp,hr,ξ,hξ,hm,hd,hs,_,hc⟩ := marginal_gap_of_no_reliabilityMinimum ρ hγ hn
  exact hc (h hp hr ξ hξ hm hd hs).continuousAt

end
end Decoupling.LOCC
