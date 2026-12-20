import Decoupling.LOCC.ReliabilityWinterLiminf
import Decoupling.LOCC.MixedSmallNear
import Decoupling.LOCC.MixedUniversal

/-!
# Lower semicontinuity from local correction

The correction property is required only at the limit state. In particular,
no uniform conversion radius or dimension-dependent modulus is assumed.
-/

open scoped Topology ENNReal ComplexOrder
open Filter QIT

namespace Decoupling.LOCC
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {ρ ξ : State (a × b)}

/-- The correction price bounds the increase in operational cost. -/
theorem MixedRepair.cost_le {κ : ℝ} (h : MixedRepair ξ ρ κ) :
    (entanglementCost ρ).toReal ≤ (entanglementCost ξ).toReal + κ := by
  obtain ⟨B, P, _, hb, he⟩ := h.protocols
  have he' : Tendsto (fun n ↦ ((effectiveChannel (B n) (P n)).applyState
      (ξ.tensorPowerBipartite n)).traceNormDistance (ρ.tensorPowerBipartite n)) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun x hx ↦ Eventually.of_forall fun _ ↦
      hx.trans_le (State.traceNormDistance_nonneg _ _), fun ε hε ↦ ?_⟩
    filter_upwards [he _ (half_pos hε)] with n hn
    exact (by simpa using hn (ξ.tensorPowerBipartite n) :
      ((effectiveChannel (B n) (P n)).applyState (ξ.tensorPowerBipartite n)).traceNormDistance
        (ρ.tensorPowerBipartite n) ≤ ε / 2).trans_lt (half_lt_self hε)
  have hr : Tendsto (fun n ↦ (B n : ℝ) / n) atTop (𝓝 κ) := by
    have ht := hb.add_const κ
    rw [zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
    ring
  have ht : Tendsto (budgetRate B) atTop (𝓝 (ENNReal.ofReal κ)) := by
    refine ((ENNReal.continuous_ofReal.tendsto _).comp hr).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply, budgetRate, ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn),
      ENNReal.ofReal_natCast]
  have hc := reliabilityCostAccounting_limsup ρ ξ P he'
  rw [ht.limsup_eq] at hc
  have hm := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨reliabilityECFinite ξ, ENNReal.ofReal_ne_top⟩) hc
  rwa [ENNReal.toReal_add (reliabilityECFinite ξ) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal h.nonneg] at hm

theorem SchmittSutterNear.lowerSemicontinuousAt (h : SchmittSutterNear ρ) :
    LowerSemicontinuousAt (fun ξ : State (a × b) ↦ entanglementCost ξ) ρ := by
  intro r hr
  have hr' : r ≠ ⊤ := (hr.trans_le le_top).ne
  have hgap := sub_pos.mpr ((ENNReal.toReal_lt_toReal hr' (reliabilityECFinite ρ)).mpr hr)
  obtain ⟨γ, hγ, he⟩ := h _ hgap
  have hc : Continuous (fun ξ : State (a × b) ↦ ξ.normalizedTraceDistance ρ) :=
    (traceNorm_continuous.comp (State.continuous_matrix.sub continuous_const)).const_mul _
  have hz : ρ.normalizedTraceDistance ρ < min γ (1/16) := by
    simp [State.normalizedTraceDistance, QIT.normalizedTraceDistance, hγ]
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hz)] with ξ hξ
  have hn : 0 ≤ ξ.normalizedTraceDistance ρ :=
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) (State.traceNormDistance_nonneg _ _)
  rcases hn.eq_or_lt with heq | hp
  · have hb := (mixedRepair_of_distance_zero heq.symm).cost_le
    apply (ENNReal.toReal_lt_toReal hr' (reliabilityECFinite ξ)).mp
    linarith
  obtain ⟨κ, hk, hs⟩ := he ξ hp hξ
  have hb := (mixedRepair_of_schmittSutter ξ ρ κ hs).cost_le
  apply (ENNReal.toReal_lt_toReal hr' (reliabilityECFinite ξ)).mp
  linarith

/-- The only local correction assumption concerns singular entangled targets. -/
theorem reliabilityCost_lsc_singular (h : ∀ ξ : State (a × b), ¬ ξ.matrix.PosDef →
    ¬ QIT.IsSeparable.{0,0,0} ξ → SchmittSutterNear ξ) :
    LowerSemicontinuous (fun ξ : State (a × b) ↦ entanglementCost ξ) := by
  intro ξ
  apply SchmittSutterNear.lowerSemicontinuousAt
  by_cases hp : ξ.matrix.PosDef
  · exact schmittSutterNear_posDef ξ hp
  by_cases hs : QIT.IsSeparable.{0,0,0} ξ
  · exact schmittSutterNear_separable ξ hs
  exact h ξ hp hs

/-- A literal minimum needs no column decoupling when correction is available
for singular entangled feasible states. -/
theorem reliabilityMinimum_of_near (ρ : State (a × b)) {γ : ℝ} (hγ : 0 ≤ γ)
    (h : ∀ ξ : State (a × b), ξ.relativeEntropy ρ ≤ (γ : EReal) → ¬ ξ.matrix.PosDef →
      ¬ QIT.IsSeparable.{0,0,0} ξ → SchmittSutterNear ξ) :
    ∃ ξ : State (a × b), ξ.relativeEntropy ρ ≤ (γ : EReal) ∧
      (∀ τ : State (a × b), τ.relativeEntropy ρ ≤ (γ : EReal) →
        entanglementCost ξ ≤ entanglementCost τ) ∧
      ENNReal.ofReal ((entanglementCost ρ).toReal - (entanglementCost ξ).toReal) ≤
        reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2)) := by
  let S := {ξ : State (a × b) | ξ.relativeEntropy ρ ≤ (γ : EReal)}
  have hne : S.Nonempty := ⟨ρ, by simp [S, Decoupling.Information.relativeEntropy_self, hγ]⟩
  have hl : LowerSemicontinuousOn (fun ξ ↦ entanglementCost ξ) S := by
    intro ξ hξ
    apply LowerSemicontinuousAt.lowerSemicontinuousWithinAt
    apply SchmittSutterNear.lowerSemicontinuousAt
    by_cases hp : ξ.matrix.PosDef
    · exact schmittSutterNear_posDef ξ hp
    by_cases hs : QIT.IsSeparable.{0,0,0} ξ
    · exact schmittSutterNear_separable ξ hs
    exact h ξ hξ hp hs
  obtain ⟨ξ, hξ, hm⟩ := hl.exists_isMinOn hne (reliabilityFeasible_compact ρ γ)
  have ht (τ : State (a × b)) (hτ : τ.relativeEntropy ρ ≤ (γ : EReal)) :
      entanglementCost ξ ≤ entanglementCost τ := hm hτ
  refine ⟨ξ, hξ, ht, ?_⟩
  rw [← reliabilityCost_eq_of_minimizer ρ γ (fun _ _ _ _ _ _ ↦ reliabilityECFinite) ξ hξ ht]
  exact reliabilityRate_ge_operational ρ hγ

theorem reliabilityConverse_liminf_of_near (ρ : State (a × b))
    (hs : SchmittSutterNear ρ)
    {γ : ℝ} (hγ : 0 < γ) {s : ℕ → ℕ} (P : ProtocolSequence (a := a) (b := b) s)
    (hP : OneBitProtocolAdmissible ρ (ENNReal.ofReal (γ * Real.log 2)) s P) :
    ENNReal.ofReal (reliabilityCost ρ γ) ≤ liminf (budgetRate s) atTop :=
  reliabilityConverse_oneBit_of_marginal_eq ρ
    (marginalPreparationCost_eq_of_schmittSutter ρ hs) hγ P hP

end
end Decoupling.LOCC
