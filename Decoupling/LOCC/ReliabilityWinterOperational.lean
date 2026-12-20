import Decoupling.LOCC.ReliabilityMonotone
import Decoupling.LOCC.ConversionSteps

/-!
# Direct operational accounting for the reliability rate

The rate definition uses a limsup. Every eventual upper bound on the budget
allows preparation of the target at every sufficiently large length, starting
with a preparation of the comparison state. No continuity theorem is needed.
-/

open scoped MatrixOrder ComplexOrder ENNReal Topology
open Filter QIT

namespace Decoupling.LOCC
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {ρ ξ : State (a × b)} {s : ℕ → ℕ}

/-- Compose approximate preparation and conversion. There is one preparation
tree for each length, with uniform error over all initial data states. -/
theorem reliabilityConvertedPreparation (ρ ξ : State (a × b))
    (P : ProtocolSequence (a := a) (b := b) s)
    (hconv : Tendsto (fun n ↦ ((effectiveChannel (s n) (P n)).applyState
      (ξ.tensorPowerBipartite n)).traceNormDistance (ρ.tensorPowerBipartite n)) atTop (𝓝 0))
    {r : ℝ≥0∞} (hr : achievablePrepRate ξ r) :
    ∃ (k : ℕ → ℕ) (Q : ProtocolSequence (a := a) (b := b) (fun n ↦ k n + s n)),
      (∀ᶠ n in atTop, (k n : ℝ≥0∞) ≤ r * n) ∧
      Tendsto (fun n ↦ preparationError (k n + s n) (Q n) (ρ.tensorPowerBipartite n))
        atTop (𝓝 0) := by
  obtain ⟨k, R, he, hk⟩ := hr
  choose Q _ hQ using fun n ↦ reliabilityPostprocess (ξ.tensorPowerBipartite n) (R n)
    (protocolEffectiveChannel_realizable (P n))
  refine ⟨k, Q, hk, ?_⟩
  have h := he.add hconv
  rw [add_zero] at h
  refine squeeze_zero (fun n ↦ preparationError_nonneg _ _ _) (fun n ↦ ?_) h
  refine preparationError_le_of_forall _ _ _
    (add_nonneg (preparationError_nonneg _ _ _) (State.traceNormDistance_nonneg _ _)) ?_
  intro τ
  exact (conversion_triangle _ _ _).trans
    (add_le_add ((preparationErrorAt_le_preparationError _ _ _ τ).trans (hQ n)) le_rfl)

/-- Direct operational cost accounting. Both infima range over eventual
bounds, without any requirement that an optimum be attained. -/
theorem reliabilityCostAccounting_limsup (ρ ξ : State (a × b))
    (P : ProtocolSequence (a := a) (b := b) s)
    (hconv : Tendsto (fun n ↦ ((effectiveChannel (s n) (P n)).applyState
      (ξ.tensorPowerBipartite n)).traceNormDistance (ρ.tensorPowerBipartite n)) atTop (𝓝 0)) :
    entanglementCost ρ ≤ entanglementCost ξ + limsup (budgetRate s) atTop := by
  rw [entanglementCost_eq_sInf ξ, sInf_eq_iInf', ENNReal.iInf_add]
  refine le_iInf fun r ↦ ?_
  obtain ⟨k, Q, hk, he⟩ := reliabilityConvertedPreparation ρ ξ P hconv r.property
  rw [limsup_eq, sInf_eq_iInf', ENNReal.add_iInf]
  refine le_iInf fun u ↦ entanglementCost_le_of_protocols he ?_
  have hu : ∀ᶠ n in atTop, budgetRate s n ≤ u.val := u.property
  filter_upwards [hk, hu, eventually_gt_atTop 0] with n hn hs hnpos
  rw [Nat.cast_add, add_mul]
  exact add_le_add hn ((ENNReal.div_le_iff (Nat.cast_ne_zero.mpr hnpos.ne')
    (ENNReal.natCast_ne_top _)).mp hs)

/-- Canonical purification admissibility implies the one-bit admissibility
used by the prescribed-component argument. -/
theorem ProtocolAdmissible.toOneBit {γ : ℝ≥0∞}
    {P : ProtocolSequence (a := a) (b := b) s} (h : ProtocolAdmissible ρ γ s P) :
    OneBitProtocolAdmissible ρ γ s P := by
  have hle (n : ℕ) : oneBitExtensionError (effectiveChannel (s n) (P n))
      (ρ.tensorPowerBipartite n) ≤ protocolError (s n) (P n) (ρ.tensorPowerBipartite n) := by
    let σ := ρ.tensorPowerBipartite n
    let Ω := flaggedExtension σ 1 σ.matrix zero_le_one σ.pos (by simp)
    have he : Ω.marginalB = σ := flaggedExtension_marginalB σ 1 σ.matrix zero_le_one σ.pos (by simp)
    refine csSup_le ⟨_, Ω, he, rfl⟩ ?_
    rintro _ ⟨τ, hτ, rfl⟩
    exact extensionError_le_canonicalPurificationError _ _ τ hτ
  exact ⟨squeeze_zero (fun _ ↦ oneBitExtensionError_nonneg _ _) hle h.1,
    h.2.trans (errExponent_antitone
      (Eventually.of_forall fun _ ↦ oneBitExtensionError_nonneg _ _) (Eventually.of_forall hle))⟩

/-- Strict feasibility gives an ordinary conversion on the entire sequence.
The argument uses only a two-dimensional reference. -/
theorem OneBitProtocolAdmissible.convert {γ : ℝ} (hγ : 0 < γ)
    {P : ProtocolSequence (a := a) (b := b) s}
    (h : OneBitProtocolAdmissible ρ (ENNReal.ofReal (γ * Real.log 2)) s P)
    (hξ : ξ.relativeEntropy ρ < (γ : EReal)) :
    Tendsto (fun n ↦ ((effectiveChannel (s n) (P n)).applyState
      (ξ.tensorPowerBipartite n)).traceNormDistance (ρ.tensorPowerBipartite n)) atTop (𝓝 0) := by
  have hD : ∃ D : ℝ, ξ.relativeEntropy ρ = (D : EReal) ∧ D < γ := by
    have hn := reliabilityRelativeEntropy_nonneg ξ ρ
    generalize ξ.relativeEntropy ρ = x at *
    cases x using EReal.rec with
    | bot => exact absurd hn (not_le_of_gt (EReal.bot_lt_coe 0))
    | top => exact absurd hξ (not_lt_of_ge le_top)
    | coe D => exact ⟨D, rfl, EReal.coe_lt_coe_iff.mp hξ⟩
  obtain ⟨D, hD, hlt⟩ := hD
  obtain ⟨t, ht, htγ⟩ := exists_between hlt
  obtain ⟨u, hu, huγ⟩ := exists_between
    (max_lt (mul_lt_mul_of_pos_right htγ (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
      (show 0 < γ * Real.log 2 by positivity))
  obtain ⟨T, hT, hle, _, hconv⟩ := exists_prescribedComponent_sequence_bipartite ξ ρ hD ht
  have he := tendsto_scaled_of_errExponent (fun _ ↦ oneBitExtensionError_nonneg _ _) h.2
    (max_lt_iff.mp hu).2 (max_lt_iff.mp hu).1 huγ
  have hb := he.add (hconv.const_mul 2)
  rw [mul_zero, add_zero] at hb
  refine squeeze_zero (fun _ ↦ State.traceNormDistance_nonneg _ _) (fun n ↦ ?_) hb
  have hm := traceNorm_map_sub_state_le (effectiveChannel (s n) (P n))
    (ρ.tensorPowerBipartite n) (ξ.tensorPowerBipartite n)
    (componentScale_pos n t) (hT n) (hle n)
  rw [componentScale_inv] at hm
  exact hm.trans (add_le_add (mul_le_mul_of_nonneg_left
    (extensionError_le_oneBitExtensionError _ _ _
      (flaggedExtension_marginalB _ _ _ _ _ _)) (by positivity)) le_rfl)

end
end Decoupling.LOCC
