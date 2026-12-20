import Decoupling.LOCC.ReliabilityWinterOperational

/-!
# Taking the divergence boundary without a continuity assumption

For a feasible comparison state, mix it toward the reference. Convexity of
the cost supplies the upper estimate needed to pass to zero mixing weight.
Only an affine function of the mixing parameter is sent to its limit.
-/

open scoped ENNReal Topology
open Filter QIT

namespace Decoupling.LOCC
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {ρ : State (a × b)} {s : ℕ → ℕ}

/-- Pass from the strict inequality to the whole relative-entropy ball.
The target benchmark can be either the joint or the marginal cost. -/
theorem reliabilityBoundary_of_convex (ρ : State (a × b)) {γ : ℝ} (hγ : 0 < γ)
    (h : ∀ ξ, ECConvexityHypothesis ξ ρ) {C bnd : ℝ≥0∞}
    (hs : ∀ ξ : State (a × b), ξ.relativeEntropy ρ < (γ : EReal) →
      C ≤ entanglementCost ξ + bnd) :
    ENNReal.ofReal (C.toReal - converseCostMin ρ γ) ≤ bnd := by
  by_cases hb : bnd = ⊤
  · rw [hb]
    exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal hb, sub_le_comm]
  apply le_csInf
  · exact ⟨_, ρ, by simp [Decoupling.Information.relativeEntropy_self, hγ.le], rfl⟩
  rintro _ ⟨ξ, hξ, rfl⟩
  let f (t : ℝ) := (1 - t) * (entanglementCost ξ).toReal + t * (entanglementCost ρ).toReal
  have hf : Tendsto f (𝓝[>] 0) (𝓝 (entanglementCost ξ).toReal) := by
    have hc : Continuous f := by unfold f; fun_prop
    simpa [f] using (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
  apply ge_of_tendsto hf
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
    with t ht0 ht1
  have ht : 0 < t := ht0
  have ht' : t ≤ 1 := le_of_lt ht1
  have hstrict : (convexMix t ht.le ht' ξ ρ).relativeEntropy ρ < (γ : EReal) := by
    refine (reliabilityRelativeEntropy_convex ρ ξ t ht.le ht').trans_lt ?_
    have hnn : 0 ≤ 1 - (t : EReal) := by
      rw [← EReal.coe_one, ← EReal.coe_sub]
      exact EReal.coe_nonneg.mpr (sub_nonneg.mpr ht')
    refine (mul_le_mul_of_nonneg_left hξ hnn).trans_lt ?_
    rw [← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
    nlinarith
  have hc := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨reliabilityECFinite _, hb⟩)
    (hs _ hstrict)
  rw [ENNReal.toReal_add (reliabilityECFinite _) hb] at hc
  exact (sub_le_iff_le_add.mpr hc).trans (h ξ t ht.le ht')

/-- The one-bit version of the operational bound with a limsup budget. -/
theorem OneBitProtocolAdmissible.cost_limsup_of_convex {γ : ℝ} (hγ : 0 < γ)
    {P : ProtocolSequence (a := a) (b := b) s}
    (hP : OneBitProtocolAdmissible ρ (ENNReal.ofReal (γ * Real.log 2)) s P)
    (h : ∀ ξ, ECConvexityHypothesis ξ ρ) :
    ENNReal.ofReal (reliabilityCost ρ γ) ≤ limsup (budgetRate s) atTop :=
  reliabilityBoundary_of_convex ρ hγ h (C := entanglementCost ρ)
    (fun ξ hξ ↦ reliabilityCostAccounting_limsup ρ ξ P (hP.convert hγ hξ))

/-- The reliability rate is defined with a limsup over all lengths. The
protocol preparation argument therefore applies to its defining infimum. -/
theorem reliabilityConverseCost_of_convex (ρ : State (a × b))
    (h : ∀ ξ, ECConvexityHypothesis ξ ρ) : ConverseCostHypothesis ρ := by
  intro γ hγ
  rw [converseCost_eq_reliabilityCost]
  rcases hγ.eq_or_lt with rfl | hγ
  · simp [reliabilityCost_zero ρ (fun ξ ↦ reliabilityRelativeEntropy_nonneg ξ ρ)
      (fun ξ ↦ reliabilityRelativeEntropy_faithful ξ ρ)]
  rw [← protocolReliabilityRate_eq_reliabilityRate]
  exact le_protocolReliabilityRate fun _ _ hP ↦ hP.toOneBit.cost_limsup_of_convex hγ h

end
end Decoupling.LOCC
