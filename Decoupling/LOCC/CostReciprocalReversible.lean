import Decoupling.LOCC.CostReciprocal
import Decoupling.LOCC.MixedRepairAmortization

/-!
# Conversion from a reversible source

A source preparation followed by a marginal conversion gives a marginal
preparation of the target. In the opposite direction, distill first and use
the resulting Bell pairs for joint preparation.
-/

open Filter QIT
open scoped Topology ENNReal

namespace Decoupling.LOCC
noncomputable section
variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

private theorem marginalBlock_of_preparation_conversion (ρ : State (a × b))
    (σ : State (c × d)) {m q k : ℕ}
    (P : MultiRoundLOCC (TensorPower a m × BellHalf k) (TensorPower b m × BellHalf k)
      (TensorPower a m) (TensorPower b m))
    (Q : MultiRoundLOCC (TensorPower a m × BellHalf 0) (TensorPower b m × BellHalf 0)
      (TensorPower c q) (TensorPower d q)) {ε : ℝ}
    (h : preparationError k P (ρ.tensorPowerBipartite m) + conversionMarginalError ρ σ Q ≤ ε) :
    MixedMarginalBlock σ k q ε := by
  obtain ⟨τ,hτ⟩ := exists_mixedBell_conversion (ρ.tensorPowerBipartite m) P
  let ξ := (effectiveChannel k P).applyState τ
  let F := protocolEffectiveChannel 0 Q
  have hc : ConversionStep 0 0 ξ (F.applyState ξ) :=
    ⟨F,protocolEffectiveChannel_realizable Q,by simp⟩
  refine ⟨F.applyState ξ, by simpa using hτ.trans hc, ?_⟩
  refine (mixedRepair_marginal_le σ _ (F.applyState (ρ.tensorPowerBipartite m))).trans ?_
  exact (add_le_add ((conversion_contract F _ _).trans
    (preparationErrorAt_le_preparationError k P _ τ)) le_rfl).trans h

/-- Any rate strictly below the marginal supremum obeys the cost converse. -/
theorem entanglementCost_le_of_marginal_rate (ρ : State (a × b)) (σ : State (c × d))
    {t u : ℝ} (ht : 0 < t) (ht' : ENNReal.ofReal t < conversionRateMarginal ρ σ)
    (hu : (entanglementCost ρ).toReal < u * t) :
    (entanglementCost σ).toReal ≤ u := by
  have hu' : 0 < u := pos_of_mul_pos_left (ENNReal.toReal_nonneg.trans_lt hu) ht.le
  obtain ⟨B,P,he,hB⟩ := achievablePrepRate_of_lt_entanglementCost ρ
    ((ENNReal.lt_ofReal_iff_toReal_lt (reliabilityECFinite ρ)).mpr hu)
  obtain ⟨v,hv,hv'⟩ := lt_sSup_iff.mp ht'
  obtain ⟨m,q,Q,hm,he',hq⟩ := (show achievableMarginalConversionRate ρ σ v from hv)
  have hrate : ∀ᶠ n in atTop, t * (m n : ℝ) ≤ q n := by
    filter_upwards [hq] with n hn
    apply (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg (q n))).mp
    rw [ENNReal.ofReal_mul ht.le, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    exact (mul_le_mul_of_nonneg_right hv'.le zero_le).trans hn
  have hqtop : Tendsto (fun n ↦ (q n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' _ hrate ((tendsto_natCast_atTop_atTop.comp hm).const_mul_atTop ht)
  apply (ENNReal.le_ofReal_iff_toReal_le (reliabilityECFinite σ) hu'.le).mp
  rw [← marginalPreparationCost_eq_entanglementCost]
  apply marginalPreparationCost_le_of_sparse hu'
  intro N ε hε
  have herr := (he.comp hm).add he'
  rw [add_zero] at herr
  obtain ⟨n,hn,hprice,hq',herror⟩ := ((hqtop.eventually (eventually_ge_atTop (N : ℝ))).and
    ((hm.eventually hB).and (hrate.and (herr.eventually (Iio_mem_nhds hε))))).exists
  refine ⟨q n, B (m n), Nat.cast_le.mp hn, ?_,
    marginalBlock_of_preparation_conversion ρ σ (P (m n)) (Q n) (le_of_lt herror)⟩
  have hcost : (B (m n) : ℝ) ≤ u * t * m n := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal
      (mul_pos hu' ht).le] using ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)) hprice
  rw [mul_assoc] at hcost
  exact hcost.trans (mul_le_mul_of_nonneg_left hq' hu'.le)

private theorem joint_of_distill_then_bell (ρ : State (a × b)) (σ : State (c × d)) {m k n : ℕ}
    (P : MultiRoundLOCC (TensorPower a m × BellHalf 0) (TensorPower b m × BellHalf 0)
      (BellHalf k) (BellHalf k))
    (Q : MultiRoundLOCC (BellHalf k × BellHalf 0) (BellHalf k × BellHalf 0)
      (TensorPower c n) (TensorPower d n)) :
    ∃ T : MultiRoundLOCC (TensorPower a m × BellHalf 0) (TensorPower b m × BellHalf 0)
        (TensorPower c n) (TensorPower d n),
      conversionJointError ρ σ T ≤ distillError 0 k P (ρ.tensorPowerBipartite m) +
        conversionJointError phi2State σ Q := by
  have hd : ConversionStep 0 (distillError 0 k P (ρ.tensorPowerBipartite m))
      (ρ.tensorPowerBipartite m) (bellResource k) :=
    ⟨_,protocolEffectiveChannel_realizable P,le_rfl⟩
  have hc : ConversionStep 0 (conversionJointError phi2State σ Q)
      (bellResource k) (σ.tensorPowerBipartite n) :=
    ⟨_,protocolEffectiveChannel_realizable Q,le_rfl⟩
  obtain ⟨T,_,hT⟩ := (hd.trans hc).jointProtocol
  exact ⟨T,hT⟩

/-- Distillation at a rate strictly above the target preparation requirements
supplies a joint conversion, with no external Bell input. -/
theorem achievable_joint_of_distillable (ρ : State (a × b)) (σ : State (c × d))
    {r u : ℝ} (hr : 0 < r) (hu : (entanglementCost σ).toReal < u)
    (hd : ENNReal.ofReal (r*u) < distillableEntanglement ρ) :
    achievableConversionRate ρ σ (ENNReal.ofReal r) := by
  have hpos : 0 < u := ENNReal.toReal_nonneg.trans_lt hu
  obtain ⟨w,_,hw,hw'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hd
  have hrw := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_pos hr hpos).le).mp hw
  have hw0 := (mul_pos hr hpos).trans hrw
  obtain ⟨B,P,he,hB⟩ := achievablePrepRate_of_lt_entanglementCost σ
    ((ENNReal.lt_ofReal_iff_toReal_lt (reliabilityECFinite σ)).mpr hu)
  obtain ⟨y,D,hD,hy⟩ := exists_distillation_for_budget ρ B hw0 hw'
  choose τ hτ using fun n ↦ exists_mixedBell_conversion (σ.tensorPowerBipartite n) (P n)
  choose Q _ hQ using fun n ↦ (hτ n).fitSource (ρ := phi2State) (m := B n) (n := y n)
  choose T hT using fun n ↦ joint_of_distill_then_bell ρ σ (D n) (Q n)
  refine ⟨distillLength B w, id, T, distillLength_atTop _ _, ?_, ?_⟩
  · have hlim := hD.add he
    rw [add_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ jointError_nonneg _ _) ?_ hlim
    filter_upwards [hy] with n hn
    have hzero := hQ n hn
    have heq := State.ext (sub_eq_zero.mp ((traceNorm_eq_zero_iff _).mp
      (le_antisymm hzero (State.traceNormDistance_nonneg _ _))))
    refine (hT n).trans (add_le_add le_rfl ?_)
    unfold conversionJointError
    rw [heq]
    exact preparationErrorAt_le_preparationError (B n) (P n) (σ.tensorPowerBipartite n) (τ n)
  have hgap : 0 < 1 / r - u / w :=
    sub_pos.mpr ((div_lt_div_iff₀ hw0 hr).mpr (by linarith))
  filter_upwards [hB, eventually_gt_atTop 0,
    (distillLength_overhead B hw0).eventually (Iio_mem_nhds hgap)] with n hb hn hl
  have hb' : (B n : ℝ) ≤ u * n := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hpos.le]
      using ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)) hb
  have h₁ := (div_lt_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mp
    (show ((distillLength B w n : ℝ) - B n / w) / n < 1 / r - u / w from hl)
  have h₂ := div_le_div_of_nonneg_right hb' hw0.le
  have h₃ : r * (distillLength B w n : ℝ) ≤ n := by
    apply (le_div_iff₀' hr).mp
    rw [show (n : ℝ) / r = 1 / r * n by ring]
    rw [show u * n / w = u / w * n by ring] at h₂
    linarith
  have h₄ := ENNReal.ofReal_le_ofReal h₃
  rw [ENNReal.ofReal_mul hr.le, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at h₄
  exact h₄

/-- A positive reversible source attains the same rates for all four
conversion criteria, for an arbitrary mixed target. -/
theorem mixedConversion_reversible (ρ : State (a × b)) (σ : State (c × d))
    (hED : 0 < distillableEntanglement ρ)
    (hrev : distillableEntanglement ρ = entanglementCost ρ) :
    ConversionTheoremConclusion ρ σ := by
  apply conversionRates_eq_of_main_inequalities ρ σ _
    (conversionRateCatalyticMarginal_le_of_distillable ρ σ hED)
  by_contra! hlt
  obtain ⟨r,_,hr,hr'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  obtain ⟨t,_,hrt,ht⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr'
  have hr0 := ENNReal.ofReal_pos.mp (zero_le.trans_lt hr)
  have hrt' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr0.le).mp hrt
  have ht0 := hr0.trans hrt'
  have hp : 0 < (entanglementCost ρ).toReal :=
    ENNReal.toReal_pos (hED.trans_eq hrev).ne' (reliabilityECFinite ρ)
  obtain ⟨u,hu,hu'⟩ := exists_between (div_lt_div_of_pos_left hp hr0 hrt')
  have hcost := entanglementCost_le_of_marginal_rate ρ σ ht0 ht ((div_lt_iff₀ ht0).mp hu)
  obtain ⟨v,hv,hv'⟩ := exists_between (hcost.trans_lt hu')
  have hd : ENNReal.ofReal (r*v) < distillableEntanglement ρ := by
    rw [hrev, ENNReal.ofReal_lt_iff_lt_toReal
      (mul_pos hr0 (ENNReal.toReal_nonneg.trans_lt hv)).le (reliabilityECFinite ρ)]
    exact (lt_div_iff₀' hr0).mp hv'
  exact hr.not_ge (le_sSup (achievable_joint_of_distillable ρ σ hr0 hv hd))

end
end Decoupling.LOCC
