import Decoupling.LOCC.ReliabilityConvexMix
import Decoupling.LOCC.ReliabilityRouting

/-! # Finite preparation of IID mixtures from two independent preparation protocols -/

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

private def overflow (n m k : ℕ) (x : Fin n → Fin 2) : ℝ :=
  (if m < bellFlagCount (complementFlags n x) then 2 else 0) +
  (if k < bellFlagCount x then 2 else 0)

private theorem overflow_mean (n m k : ℕ) (p : unitInterval) :
    ∑ x, flaggedWeight p x * overflow n m k x =
      2 * flaggedTailWeight (oneMinusUnitInterval p) n m + 2 * flaggedTailWeight p n k := by
  simp only [overflow, mul_add, Finset.sum_add_distrib, flaggedTailWeight, Finset.mul_sum]
  congr 1
  · apply Fintype.sum_equiv (complementFlagsEquiv n)
    intro x
    change _ = 2 * (if m < bellFlagCount (complementFlags n x) then
      flaggedWeight (oneMinusUnitInterval p) (complementFlags n x) else 0)
    rw [flaggedWeight_complementFlags]
    split <;> ring
  · apply Finset.sum_congr rfl
    intro x _
    split <;> ring

/-- Public Bernoulli sampling followed by deterministic local routing. A shortage on
either side triggers a local product fallback, with no conditioning on success. -/
theorem reliabilityMixRoute (ρ σ : State (a × b)) (p : unitInterval) (n m k : ℕ) :
    ConversionStep 0 (2 * flaggedTailWeight (oneMinusUnitInterval p) n m +
      2 * flaggedTailWeight p n k)
      (bipartiteProd (ρ.tensorPowerBipartite m) (σ.tensorPowerBipartite k))
      ((convexMix p p.2.1 p.2.2 ρ σ).tensorPowerBipartite n) := by
  rw [← overflow_mean]
  refine ConversionStep.mix _ _ (flaggedWeight_nonneg p) (sum_flaggedWeight p n)
    _ _ _ (reliabilityString_average ρ σ p n) ?_
  intro x
  by_cases h : n - bellFlagCount x ≤ m ∧ bellFlagCount x ≤ k
  · rw [overflow, bellFlagCount_complementFlags, ite_eq_right (not_lt.mpr h.1),
      ite_eq_right (not_lt.mpr h.2), add_zero]
    exact reliabilityRoute ρ σ n x m k h.1 h.2
  · let τ := reliabilityString ρ σ n x
    refine ⟨_, BellRealizable.localChannels (Channel.replacer τ.marginalA)
      (Channel.replacer τ.marginalB), (State.traceNormDistance_le_two _ _).trans ?_⟩
    rw [overflow, bellFlagCount_complementFlags]
    split_ifs <;> norm_num1
    all_goals omega

/-- Turn preparation at a fixed budget into a conversion from a trivial product input. -/
private theorem from_unit (ρ : State (a × b)) {k : ℕ}
    (P : MultiRoundLOCC (a × BellHalf k) (b × BellHalf k) a b) :
    ConversionStep k (preparationError k P ρ)
      ((State.unit : State PUnit).prod (State.unit : State PUnit)) ρ := by
  have hp : BellRealizable k (effectiveChannel k P) := protocolEffectiveChannel_realizable P
  have h := (BellRealizable.localChannels (Channel.replacer (a := PUnit) ρ.marginalA)
    (Channel.replacer (a := PUnit) ρ.marginalB)).thenChannel hp
  rw [Nat.zero_add] at h
  refine ⟨_, h, ?_⟩
  rw [Channel.applyState_comp]
  exact preparationErrorAt_le_preparationError k P ρ _

/-- A conversion with a product source supplies a uniform preparation protocol. -/
theorem reliabilityPrepare_of_product (ξ : State a) (η : State b) (ρ : State (c × d))
    {k : ℕ} {ε : ℝ} (h : ConversionStep k ε (ξ.prod η) ρ) :
    ∃ P : MultiRoundLOCC (c × BellHalf k) (d × BellHalf k) c d,
      P.maxBellCost ≤ k ∧ preparationError k P ρ ≤ ε := by
  obtain ⟨F, hF, he⟩ := h
  have hG := (BellRealizable.localChannels (Channel.replacer (a := c) ξ)
    (Channel.replacer (a := d) η)).thenChannel hF
  rw [Nat.zero_add] at hG
  obtain ⟨P, hp, hP⟩ := hG.protocol le_rfl
  refine ⟨P, hp, preparationError_le_of_forall _ _ _
    ((traceNorm_nonneg _).trans he) ?_⟩
  intro τ
  rw [preparationErrorAt, hP, Channel.applyState_comp, replacer_prod_applyState]
  exact he

/-- Combine two preparations with Bell budgets s and t. The only extra error is
the cost of the two overflow tails in the full trace norm. -/
theorem reliabilityMixPrepare (ρ σ : State (a × b)) (p : unitInterval) (n m k : ℕ)
    {s t : ℕ} (P : MultiRoundLOCC (TensorPower a m × BellHalf s) (TensorPower b m × BellHalf s)
      (TensorPower a m) (TensorPower b m))
    (Q : MultiRoundLOCC (TensorPower a k × BellHalf t) (TensorPower b k × BellHalf t)
      (TensorPower a k) (TensorPower b k)) :
    ∃ T : MultiRoundLOCC (TensorPower a n × BellHalf (s+t)) (TensorPower b n × BellHalf (s+t))
        (TensorPower a n) (TensorPower b n),
      T.maxBellCost ≤ s + t ∧
      preparationError (s+t) T ((convexMix p p.2.1 p.2.2 ρ σ).tensorPowerBipartite n) ≤
        preparationError s P (ρ.tensorPowerBipartite m) +
        preparationError t Q (σ.tensorPowerBipartite k) +
        (2 * flaggedTailWeight (oneMinusUnitInterval p) n m + 2 * flaggedTailWeight p n k) := by
  have h := ((from_unit (ρ.tensorPowerBipartite m) P).tensor
    (from_unit (σ.tensorPowerBipartite k) Q)).trans (reliabilityMixRoute ρ σ p n m k)
  rw [Nat.add_zero] at h
  let U := (State.unit : State PUnit).prod (State.unit : State PUnit)
  exact reliabilityPrepare_of_product U U _ h

end
end Decoupling.LOCC
