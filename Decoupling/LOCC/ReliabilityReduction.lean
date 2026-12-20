import Decoupling.LOCC.ReliabilityFaithful

/-! # Reliability converse from four operational properties

No separate mixture-continuity assumption is needed. At block length one, Winter's
estimate applies to the two tensor powers, whose costs agree with the original costs
by single-copy additivity. The distance of these tensor powers scales linearly.
-/

open scoped BigOperators ComplexOrder MatrixOrder ENNReal Topology
open Filter QIT Matrix

namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem reliabilityWinter_continuous (d : ℕ) : Continuous (winterBound d 1) := by
  have hy : Continuous winterY := by unfold winterY; fun_prop
  have hq : Continuous (fun x ↦ winterY x / (1 + winterY x)) :=
    hy.div (continuous_const.add hy) (fun x ↦ by unfold winterY; positivity)
  exact (((continuous_const.mul hy).mul continuous_const).mul continuous_const).add
    ((continuous_const.add hy).mul (continuous_binaryEntropyBits.comp hq))

private theorem winter_mix_one (ξ ρ : State (a × b)) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    winterX ((mixState t ξ ρ ht ht').tensorPowerBipartite 1) (ξ.tensorPowerBipartite 1) =
      t * winterX (ρ.tensorPowerBipartite 1) (ξ.tensorPowerBipartite 1) := by
  have hm : ((mixState t ξ ρ ht ht').tensorPowerBipartite 1).matrix -
      (ξ.tensorPowerBipartite 1).matrix = (t : ℂ) •
      ((ρ.tensorPowerBipartite 1).matrix - (ξ.tensorPowerBipartite 1).matrix) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply,
      Decoupling.Converse.tensorPowerBipartite_matrix_apply, Fin.prod_univ_one,
      mixState, Matrix.add_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  unfold winterX
  rw [hm, traceNorm_real_smul_eq ht, mul_div_assoc]

theorem reliabilityMixtureContinuity (ρ : State (a × b))
    (hAdd : ∀ (σ : State (a × b)) (n : ℕ), 1 ≤ n →
      entanglementCost (σ.tensorPowerBipartite n) = (n : ℝ≥0∞) * entanglementCost σ)
    (hWinter : ∀ (n : ℕ) (σ τ : State (TensorPower a n × TensorPower b n)),
      |(entanglementCost σ).toReal - (entanglementCost τ).toReal| ≤
        winterBound (min (Fintype.card a) (Fintype.card b)) n (winterX σ τ))
    (ξ : State (a × b)) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, ∃ (hδ : 0 < δ ∧ δ ≤ 1), ∀ (t : ℝ) (ht0 : 0 < t) (htδ : t < δ),
      |(entanglementCost (mixState t ξ ρ ht0.le (htδ.le.trans hδ.2))).toReal -
        (entanglementCost ξ).toReal| < ε := by
  let d := min (Fintype.card a) (Fintype.card b)
  let x := winterX (ρ.tensorPowerBipartite 1) (ξ.tensorPowerBipartite 1)
  have hc : Continuous (fun t : ℝ ↦ winterBound d 1 (t * x)) :=
    (reliabilityWinter_continuous d).comp (continuous_id.mul continuous_const)
  have hz : winterBound d 1 (0 * x) = 0 := by
    simp [winterBound, winterY, binaryEntropyBits_zero]
  obtain ⟨δ, hδ, hle⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε hε
  refine ⟨min δ 1, ⟨lt_min hδ zero_lt_one, min_le_right _ _⟩, ?_⟩
  intro t ht hlt
  have hdist := hle (x := t) (by simpa [Real.dist_eq, abs_of_pos ht] using (lt_min_iff.mp hlt).1)
  rw [Real.dist_eq, hz, sub_zero] at hdist
  have hw := hWinter 1 ((mixState t ξ ρ ht.le (lt_min_iff.mp hlt).2.le).tensorPowerBipartite 1)
    (ξ.tensorPowerBipartite 1)
  rw [hAdd _ _ le_rfl, hAdd ξ _ le_rfl, Nat.cast_one, one_mul, one_mul, winter_mix_one] at hw
  exact hw.trans_lt ((le_abs_self _).trans_lt hdist)

/-- The four operational inequalities still needed for the general converse. -/
structure ReliabilityCostProperties (a b : Type) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] : Prop where
  copies : ∀ (σ : State (a × b)) (n : ℕ), 1 ≤ n →
    entanglementCost (σ.tensorPowerBipartite n) = (n : ℝ≥0∞) * entanglementCost σ
  mono : ∀ (n budget : ℕ)
    (Q : MultiRoundLOCC (TensorPower a n × BellHalf budget)
      (TensorPower b n × BellHalf budget) (TensorPower a n) (TensorPower b n))
    (σ : State (TensorPower a n × TensorPower b n)),
    entanglementCost ((effectiveChannel budget Q).applyState σ) ≤
      entanglementCost ((appendBellResource budget).applyState σ)
  bell : ∀ (n budget : ℕ) (σ : State (TensorPower a n × TensorPower b n)),
    entanglementCost ((appendBellResource budget).applyState σ) ≤
      entanglementCost σ + (budget : ℝ≥0∞)
  winter : ∀ (n : ℕ) (σ τ : State (TensorPower a n × TensorPower b n)),
    |(entanglementCost σ).toReal - (entanglementCost τ).toReal| ≤
      winterBound (min (Fintype.card a) (Fintype.card b)) n (winterX σ τ)

variable (ρ : State (a × b)) (h : ReliabilityCostProperties a b)
include h

theorem reliabilityConverse_of_costProperties {γ : ℝ} (hγ : 0 < γ) {schedule : ℕ → ℕ}
    (P : ProtocolSequence (a := a) (b := b) schedule)
    (hP : ProtocolAdmissible ρ (ENNReal.ofReal (γ * Real.log 2)) schedule P) :
    ENNReal.ofReal (reliabilityCost ρ γ) ≤ liminf (budgetRate schedule) atTop :=
  reliabilityConverse ρ hγ P hP (fun _ _ _ _ _ _ ↦ reliabilityECFinite)
    h.copies h.mono h.bell h.winter (fun ξ ↦ reliabilityRelativeEntropy_nonneg ξ ρ)
    (reliabilityRelativeEntropy_convex ρ) (reliabilityMixtureContinuity ρ h.copies h.winter)

theorem converseCostHypothesis_of_costProperties : ConverseCostHypothesis ρ :=
  converseCostHypothesis_of_reliabilityConverse ρ (fun _ _ _ _ _ _ ↦ reliabilityECFinite)
    h.copies h.mono h.bell h.winter (fun ξ ↦ reliabilityRelativeEntropy_nonneg ξ ρ)
    (fun ξ ↦ reliabilityRelativeEntropy_faithful ξ ρ) (reliabilityRelativeEntropy_convex ρ)
    (reliabilityMixtureContinuity ρ h.copies h.winter)

theorem reliabilityConverse_oneBit_of_costProperties {γ : ℝ} (hγ : 0 < γ)
    {schedule : ℕ → ℕ} (P : ProtocolSequence (a := a) (b := b) schedule)
    (hP : OneBitProtocolAdmissible ρ (ENNReal.ofReal (γ * Real.log 2)) schedule P) :
    ENNReal.ofReal (reliabilityCost ρ γ) ≤ liminf (budgetRate schedule) atTop :=
  reliabilityConverse_oneBit ρ hγ P hP (fun _ _ _ _ _ _ ↦ reliabilityECFinite)
    h.copies h.mono h.bell h.winter (fun ξ ↦ reliabilityRelativeEntropy_nonneg ξ ρ)
    (reliabilityRelativeEntropy_convex ρ) (reliabilityMixtureContinuity ρ h.copies h.winter)

end Decoupling.LOCC
