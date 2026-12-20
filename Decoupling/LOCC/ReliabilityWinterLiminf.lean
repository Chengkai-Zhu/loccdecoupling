import Decoupling.LOCC.ReliabilityWinterFree
import Decoupling.LOCC.ReliabilityWinterMarginal
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Liminf budgets and existence of minimizing comparisons

A subsequence controls marginal preparation directly. Recovering the joint
cost in the liminf bound uses only equality of the costs at the target.
For attainment it suffices that the two costs agree on the feasible set.
-/

open scoped Topology ENNReal
open Filter QIT

namespace Decoupling.LOCC
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {ρ : State (a × b)} {s : ℕ → ℕ}

/-- A sparse cheap subsequence of joint preparations bounds marginal cost. -/
theorem marginalPreparationCost_le_liminf (ρ : State (a × b))
    (P : ProtocolSequence (a := a) (b := b) s)
    (he : Tendsto (fun n ↦ preparationError (s n) (P n) (ρ.tensorPowerBipartite n))
      atTop (𝓝 0)) :
    marginalPreparationCost ρ ≤ liminf (budgetRate s) atTop := by
  by_contra! h
  obtain ⟨u, _, hu, hu'⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hu0 := ENNReal.ofReal_pos.mp (zero_le.trans_lt hu)
  apply hu'.not_ge
  apply marginalPreparationCost_le_of_sparse hu0
  intro N ε hε
  obtain ⟨n, hn, hN, hn0, herr⟩ := ((frequently_lt_of_liminf_lt (by isBoundedDefault) hu).and_eventually
    ((eventually_ge_atTop N).and ((eventually_gt_atTop 0).and
      (he.eventually (Iio_mem_nhds hε))))).exists
  refine ⟨n, s n, hN, ?_, ?_⟩
  · apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul hu0.le, ENNReal.ofReal_natCast]
    exact (ENNReal.div_le_iff (Nat.cast_ne_zero.mpr hn0.ne')
      (ENNReal.natCast_ne_top _)).mp hn.le
  · obtain ⟨ω, hω, hξ⟩ := mixedMarginalBlock_of_preparation (ρ := ρ) (P n)
    exact ⟨ω, hω, hξ.trans ((marginalPreparationError_le_preparationError _ _ _ _).trans
      (le_of_lt herr))⟩

/-- Joint conversion from a comparison state suffices, with no condition on
the density of the lengths where the budget rate is close to its liminf. -/
theorem reliabilityCostAccounting_marginal (ρ ξ : State (a × b))
    (P : ProtocolSequence (a := a) (b := b) s)
    (hconv : Tendsto (fun n ↦ ((effectiveChannel (s n) (P n)).applyState
      (ξ.tensorPowerBipartite n)).traceNormDistance (ρ.tensorPowerBipartite n)) atTop (𝓝 0)) :
    marginalPreparationCost ρ ≤ entanglementCost ξ + liminf (budgetRate s) atTop := by
  rw [entanglementCost_eq_sInf ξ, sInf_eq_iInf', ENNReal.iInf_add]
  refine le_iInf fun r ↦ ?_
  obtain ⟨k, Q, hk, he⟩ := reliabilityConvertedPreparation ρ ξ P hconv r.property
  refine (marginalPreparationCost_le_liminf ρ Q he).trans ?_
  rw [← liminf_const_add atTop (budgetRate s) r.val (by isBoundedDefault) (by isBoundedDefault)]
  refine liminf_le_liminf ?_
  filter_upwards [hk, eventually_gt_atTop 0] with n hn hn0
  simp only [budgetRate, Nat.cast_add, ENNReal.add_div]
  exact add_le_add ((ENNReal.div_le_iff (Nat.cast_ne_zero.mpr hn0.ne')
    (ENNReal.natCast_ne_top _)).mpr hn) le_rfl

theorem OneBitProtocolAdmissible.marginal_liminf {γ : ℝ} (hγ : 0 < γ)
    {P : ProtocolSequence (a := a) (b := b) s}
    (hP : OneBitProtocolAdmissible ρ (ENNReal.ofReal (γ * Real.log 2)) s P) :
    ENNReal.ofReal ((marginalPreparationCost ρ).toReal - converseCostMin ρ γ) ≤
      liminf (budgetRate s) atTop :=
  reliabilityBoundary_of_convex ρ hγ (fun ξ ↦ entanglementCost_convex ξ ρ)
    (fun ξ hξ ↦ reliabilityCostAccounting_marginal ρ ξ P (hP.convert hγ hξ))

theorem reliabilityConverse_oneBit_of_marginal_eq (ρ : State (a × b))
    (hρ : marginalPreparationCost ρ = entanglementCost ρ) {γ : ℝ} (hγ : 0 < γ)
    (P : ProtocolSequence (a := a) (b := b) s)
    (hP : OneBitProtocolAdmissible ρ (ENNReal.ofReal (γ * Real.log 2)) s P) :
    ENNReal.ofReal (reliabilityCost ρ γ) ≤ liminf (budgetRate s) atTop := by
  have h := hP.marginal_liminf hγ
  rw [hρ] at h
  exact h

theorem reliabilityConverse_of_marginal_eq (ρ : State (a × b))
    (hρ : marginalPreparationCost ρ = entanglementCost ρ) {γ : ℝ} (hγ : 0 < γ)
    (P : ProtocolSequence (a := a) (b := b) s)
    (hP : ProtocolAdmissible ρ (ENNReal.ofReal (γ * Real.log 2)) s P) :
    ENNReal.ofReal (reliabilityCost ρ γ) ≤ liminf (budgetRate s) atTop :=
  reliabilityConverse_oneBit_of_marginal_eq ρ hρ hγ P hP.toOneBit

/-- Unconditional attainment for the marginal cost. -/
theorem reliabilityMarginalMinimum (ρ : State (a × b)) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ ξ : State (a × b), ξ.relativeEntropy ρ ≤ (γ : EReal) ∧
      ∀ τ : State (a × b), τ.relativeEntropy ρ ≤ (γ : EReal) →
        marginalPreparationCost ξ ≤ marginalPreparationCost τ := by
  have hne : {ξ : State (a × b) | ξ.relativeEntropy ρ ≤ (γ : EReal)}.Nonempty :=
    ⟨ρ, by simp [Decoupling.Information.relativeEntropy_self, hγ]⟩
  obtain ⟨ξ, hξ, hm⟩ := LowerSemicontinuousOn.exists_isMinOn hne
    (reliabilityFeasible_compact ρ γ)
    ((marginalPreparationCost_lowerSemicontinuous a b).lowerSemicontinuousOn _)
  exact ⟨ξ, hξ, fun _ hτ ↦ hm hτ⟩

/-- Equality on the feasible set suffices for a literal joint-cost minimum. -/
theorem reliabilityMinimum_of_marginal_eq (ρ : State (a × b)) {γ : ℝ} (hγ : 0 ≤ γ)
    (h : ∀ ξ : State (a × b), ξ.relativeEntropy ρ ≤ (γ : EReal) →
      marginalPreparationCost ξ = entanglementCost ξ) :
    ∃ ξ : State (a × b), ξ.relativeEntropy ρ ≤ (γ : EReal) ∧
      (∀ τ : State (a × b), τ.relativeEntropy ρ ≤ (γ : EReal) →
        entanglementCost ξ ≤ entanglementCost τ) ∧
      ENNReal.ofReal ((entanglementCost ρ).toReal - (entanglementCost ξ).toReal) ≤
        reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2)) := by
  obtain ⟨ξ, hξ, hm⟩ := reliabilityMarginalMinimum ρ hγ
  have ht (τ : State (a × b)) (hτ : τ.relativeEntropy ρ ≤ (γ : EReal)) :
      entanglementCost ξ ≤ entanglementCost τ := by
    rw [← h ξ hξ, ← h τ hτ]
    exact hm τ hτ
  refine ⟨ξ, hξ, ht, ?_⟩
  rw [← reliabilityCost_eq_of_minimizer ρ γ (fun _ _ _ _ _ _ ↦ reliabilityECFinite) ξ hξ ht]
  exact reliabilityRate_ge_operational ρ hγ

end
end Decoupling.LOCC
