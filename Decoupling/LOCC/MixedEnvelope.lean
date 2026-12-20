import Decoupling.LOCC.MixedUniversal
import Decoupling.LOCC.ReliabilityWinterMarginal

/-! Joint preparations approximating the target of an arbitrary marginal
preparation. Each approximating state is fixed before the repetition limit. -/
open QIT Matrix Filter
open scoped Topology ComplexOrder MatrixOrder

namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
open scoped ENNReal

theorem MixedMarginalBlock.exists_nearby_cost {σ : State (a × b)} {m q : ℕ} {ε u : ℝ}
    (hb : MixedMarginalBlock σ m q ε) (hq : 0 < q) (hu : 0 ≤ u)
    (hmu : (m : ℝ) < u * q) :
    ∃ μ : State (a × b), μ.traceNormDistance σ ≤ ε ∧ entanglementCost μ ≤ ENNReal.ofReal u := by
  obtain ⟨ξ,hξ,hd⟩ := hb
  obtain ⟨ω,μ,ht,hw,he⟩ := conversionSymmetrize σ hq ξ
  obtain ⟨B,δ,hB,hδ,h⟩ := conversionColumnFamily (m := m) phi2State μ
    (Decoupling.Achievability.eqFree_general μ) hq ω hw (by simpa [phi2State, bellResource] using hξ.trans ht)
  obtain ⟨K,η,hK,hη,hF⟩ := (mixedRepair_self μ).compose phi2State hq hB hδ h
  exact ⟨μ,he.trans hd,mixedRepair_dense_cost hq hu (by simpa using hmu) hK hη hF⟩

theorem exists_nearby_cost_of_marginal {σ : State (a × b)} {u : ℝ}
    (hu : marginalPreparationCost σ < ENNReal.ofReal u) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : State (a × b), μ.traceNormDistance σ < ε ∧ entanglementCost μ ≤ ENNReal.ofReal u := by
  obtain ⟨v,hv,hvu⟩ := sInf_lt_iff.mp hu
  obtain ⟨k,P,herr,hk⟩ := (show achievableMarginalPrepRate σ v from hv)
  obtain ⟨q,hq,he,hb⟩ := ((eventually_gt_atTop 0).and
    ((herr.eventually (Iio_mem_nhds hε)).and hk)).exists
  have hu' := ENNReal.ofReal_pos.mp (zero_le.trans_lt hu)
  have hm : (k q : ℝ) < u * q := by
    have hq' : (0 : ℝ≥0∞) < (q : ℝ≥0∞) := by exact_mod_cast hq
    have h := hb.trans_lt (ENNReal.mul_lt_mul_left (ne_of_gt hq') (by finiteness) hvu)
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp
    rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul hu'.le, ENNReal.ofReal_natCast]
    exact h
  obtain ⟨μ,hd,hc⟩ := (mixedMarginalBlock_of_preparation (ρ := σ) (P q)).exists_nearby_cost hq hu'.le hm
  exact ⟨μ,hd.trans_lt he,hc⟩

/-- In the state topology, the marginal cost is precisely the lower
semicontinuous envelope of joint cost. -/
theorem marginalPreparationCost_eq_liminf (σ : State (a × b)) :
    marginalPreparationCost σ = liminf entanglementCost (𝓝 σ) := by
  refine le_antisymm ((lowerSemicontinuous_iff_le_liminf.mp
    (marginalPreparationCost_lowerSemicontinuous a b) σ).trans
    (liminf_le_liminf (Eventually.of_forall marginalPreparationCost_le_entanglementCost))) ?_
  by_contra! h
  obtain ⟨u,_,hu,hlim⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  obtain ⟨U,hU,ho,hσ⟩ := mem_nhds_iff.mp (eventually_lt_of_lt_liminf hlim)
  have hc : Continuous (fun μ : State (a × b) ↦ μ.traceNormDistance σ) :=
    traceNorm_continuous.comp (State.continuous_matrix.sub continuous_const)
  have hout {μ : State (a × b)} (hμ : entanglementCost μ ≤ ENNReal.ofReal u) : μ ∈ Uᶜ :=
    fun hm ↦ hμ.not_gt (hU hm)
  obtain ⟨μ,_,hcμ⟩ := exists_nearby_cost_of_marginal hu (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨ν,hν,hmin⟩ := ho.isClosed_compl.isCompact.exists_isMinOn ⟨μ,hout hcμ⟩ hc.continuousOn
  have hp : 0 < ν.traceNormDistance σ := by
    apply (State.traceNormDistance_nonneg _ _).lt_of_ne
    intro he
    have heq : ν = σ := State.ext (sub_eq_zero.mp ((traceNorm_eq_zero_iff _).mp he.symm))
    exact hν (heq.symm ▸ hσ)
  obtain ⟨ξ,hd,hcξ⟩ := exists_nearby_cost_of_marginal hu hp
  exact hd.not_ge (hmin (hout hcξ))

theorem marginalPreparationCost_eq_iff_lsc (σ : State (a × b)) :
    marginalPreparationCost σ = entanglementCost σ ↔
      LowerSemicontinuousAt entanglementCost σ := by
  rw [lowerSemicontinuousAt_iff_le_liminf, ← marginalPreparationCost_eq_liminf]
  exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (marginalPreparationCost_le_entanglementCost σ) h⟩

end
end Decoupling.LOCC
