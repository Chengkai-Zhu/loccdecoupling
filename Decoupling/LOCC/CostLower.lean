import Decoupling.LOCC.CostContinuity
import Decoupling.LOCC.SupportRepair

/-!
# Reduction of lower semicontinuity to orthogonal mixtures

The radius is chosen after one fixed mixture. Thus only arbitrarily small
weights along each orthogonal direction are required, with no uniformity in
the target or the direction.
-/

open QIT Filter
open scoped Topology ENNReal ComplexOrder MatrixOrder

namespace Decoupling.LOCC
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- A state orthogonal to the target is killed by its support projector. -/
theorem repairSupport_mul_eq_zero {X : Type} [Fintype X] [DecidableEq X]
    (σ χ : State X) (h : σ.matrix * χ.matrix = 0) : repairSupport σ * χ.matrix = 0 := by
  have hs : Matrix.Supports (repairSupport σ) σ.matrix := by
    have hS := supportProjector_supports _ σ.pos
    rw [psdInvSqrt_support_eq σ.pos] at hS
    exact hS
  ext i j
  have hz : σ.matrix.mulVec (fun k ↦ χ.matrix k j) = 0 := by
    funext k
    exact congrFun (congrFun h k) j
  exact congrFun (hs _ hz) i

private theorem continuousAt_of_repairSupport_one (σ : State (a × b))
    (hs : repairSupport σ = 1) :
    ContinuousAt (fun μ : State (a × b) ↦ (entanglementCost μ).toReal) σ := by
  apply MixedRepairNear.continuousAt_toReal
  apply (mixedRepairNear_iff_schmittSutterNear σ).mpr
  apply schmittSutterNear_of_orthogonal
  intro χ hχ
  have hz := repairSupport_mul_eq_zero σ χ hχ
  rw [hs, one_mul] at hz
  have ht := χ.trace_eq_one
  rw [hz, Matrix.trace_zero] at ht
  exact (zero_ne_one ht).elim

/-- Control of the joint cost on sparse orthogonal mixtures suffices to
control every nearby source by a fixed repair channel sequence. -/
theorem entanglementCost_lower_of_orthogonal
    (h : ∀ σ χ : State (a × b), ∀ P : CMatrix (a × b),
      P.IsHermitian → P * P = P → P * σ.matrix = σ.matrix → P * χ.matrix = 0 →
        ∀ ε : ℝ, 0 < ε → ∃ p : unitInterval, 0 < (p : ℝ) ∧ (p : ℝ) < ε ∧
          (entanglementCost σ).toReal ≤
            (entanglementCost (convexMix p p.2.1 p.2.2 σ χ)).toReal + ε) :
    LowerSemicontinuous (fun σ : State (a × b) ↦ (entanglementCost σ).toReal) := by
  intro σ
  by_cases hs : repairSupport σ = 1
  · exact (continuousAt_of_repairSupport_one σ hs).lowerSemicontinuousAt
  obtain ⟨χ,hχ,r,hr,hR⟩ := mixedRepair_to_orthogonal_ray σ hs
  intro y hy
  change y < (entanglementCost σ).toReal at hy
  let d : ℝ := repairTeleportationCost a b
  have hd : 0 ≤ d := Nat.cast_nonneg _
  let ε := min (1/2 : ℝ) (((entanglementCost σ).toReal - y) / (2*d+2))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hy) (by positivity))
  have hm : ε * (2*d+2) ≤ (entanglementCost σ).toReal - y :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨p,hp,hp',hc⟩ := h σ χ (repairSupport σ) (repairSupport_pos σ).isHermitian
    (repairSupport_idem σ) (repairSupport_fixes σ).1 (repairSupport_mul_eq_zero σ χ hχ) ε hε
  have hhalf : (p : ℝ) ≤ 1/2 := hp'.le.trans (min_le_left _ _)
  have ht : Continuous (fun μ : State (a × b) ↦ μ.normalizedTraceDistance σ) :=
    (traceNorm_continuous.comp (State.continuous_matrix.sub continuous_const)).const_mul _
  have hz : σ.normalizedTraceDistance σ < (p : ℝ) * r := by
    simpa [State.normalizedTraceDistance, QIT.normalizedTraceDistance] using mul_pos hp hr
  filter_upwards [ht.continuousAt.eventually (gt_mem_nhds hz)] with μ hμ
  have he := (hR p hp hhalf μ hμ.le).cost_le
  change y < (entanglementCost μ).toReal
  have hle := mul_le_mul_of_nonneg_right hp'.le hd
  unfold d at hm hle
  linarith

/-- The operational upper bound converts a real-valued lower bound to
continuity in the original extended nonnegative reals. -/
theorem entanglementCost_continuous_of_toReal_lower
    (h : LowerSemicontinuous (fun σ : State (a × b) ↦ (entanglementCost σ).toReal)) :
    Continuous (fun σ : State (a × b) ↦ entanglementCost σ) := by
  apply continuous_iff_continuousAt.mpr
  intro σ
  rw [entanglementCost_continuousAt_iff_marginal_eq,
    ← entanglementCost_toReal_continuousAt_iff_marginal_eq,
    continuousAt_iff_lower_upperSemicontinuousAt]
  exact ⟨h σ, entanglementCost_upperSemicontinuous a b σ⟩

end
end Decoupling.LOCC
