import Decoupling.LOCC.ReliabilityFaithfulness

/-! # A quantitative lower bound from any local separating score

Keeping the numerical score gap makes the lower bound uniform on an open
neighborhood of a fixed entangled state.
-/

open QIT Decoupling.Converse
open scoped ComplexOrder MatrixOrder ENNReal

namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {ρ : State (a × b)}

/-- The local acceptance test is feasible at tolerance one quarter once its
type-I bound drops below that threshold. -/
theorem reliabilityTestingValue_le (S : SeparatingMeasurement a b ρ) (k m : ℕ)
    (hk : (2 : ℝ) ^ (-(k : ℝ) * scoreRate S.score) ≤ 1 / 4) :
    testingValue a b ρ (m+k) (1 / 4) ≤ (2 : ℝ) ^ (-(k : ℝ) * scoreRate S.score) := by
  have ha := ρ.nonempty.map Prod.fst
  have hb := ρ.nonempty.map Prod.snd
  let L := localTestOfScore S k m
  let A : Channel (Pair a b m) (Pair a b (m+k)) := Channel.replacer (ρ.tensorPowerBipartite (m+k))
  let T := compositeEffect L A 1
  have he (τ : State (Pair a b (m+k))) : payoff τ T =
      ∑ u, acceptIndicator S.score k u * (L.test.branch u τ.matrix).trace.re := by
    unfold payoff T compositeEffect resourceEffect
    rw [heisenberg_one, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, trace_mul_heisenberg, Matrix.mul_one,
      Complex.smul_re, smul_eq_mul]
  have ht := compositeEffect_mem_effectSet L A (T := 1) zero_le_one le_rfl
  have hf : T ∈ feasibleEffects (ρ.tensorPowerBipartite (m+k)) (1 / 4) := by
    refine ⟨ht.1, ht.2, ?_⟩
    have hl := L.htypeI.trans hk
    have hn := congrArg Complex.re (L.test.sum_trace_branch (ρ.tensorPowerBipartite (m+k)).matrix)
    rw [Complex.re_sum, State.trace_eq_one, Complex.one_re] at hn
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, hn] at hl
    have h := he (ρ.tensorPowerBipartite (m+k))
    unfold payoff at h
    linarith
  apply (testingValue_le _ _ _ _ _ hf).trans
  obtain ⟨τ, hτ⟩ := separableSet_nonempty a b (m+k)
  refine csSup_le ⟨_, τ, hτ, rfl⟩ ?_
  rintro _ ⟨σ, hs, rfl⟩
  exact (he σ).trans_le (L.htypeII σ hs)

private theorem score_lower (S : SeparatingMeasurement a b ρ) (n budget : ℕ)
    (he : iidOperationalPreparationError (0+n) budget ρ < 1 / 4) :
    (n : ℝ) * scoreRate S.score - 2 ≤ (budget : ℝ) := by
  have ha := ρ.nonempty.map Prod.fst
  have hb := ρ.nonempty.map Prod.snd
  by_contra! hlt
  have hsmall : (2 : ℝ) ^ (-(n : ℝ) * scoreRate S.score) ≤ 1 / 4 := by
    calc
      _ ≤ (2 : ℝ) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) budget])
      _ = 1 / 4 := by rw [Real.rpow_neg (by norm_num)]; norm_num
  have ht := reliabilityTestingValue_le S n 0 hsmall
  obtain ⟨T, hT, hop⟩ := exists_testingValue_eq a b ρ (0+n) (ε := 1/4) (by norm_num)
  apply he.not_ge
  apply le_operationalPreparationError
  intro P
  let τ := ρ.tensorPowerBipartite (0+n)
  let A : Channel (TensorPower a 0) (TensorPower a (0+n)) := Channel.replacer τ.marginalA
  let B : Channel (TensorPower b 0) (TensorPower b (0+n)) := Channel.replacer τ.marginalB
  have hr : BellRealizable budget ((effectiveChannel budget P).comp (A.prod B)) := by
    have h := (BellRealizable.localChannels A B).thenChannel (protocolEffectiveChannel_realizable P)
    rw [Nat.zero_add budget] at h
    exact h
  obtain ⟨Q, _, hQ⟩ := hr
  let ξ : State (Pair a b 0) := State.unit.prod State.unit
  let σ := (effectiveChannel budget P).applyState ((A.prod B).applyState ξ)
  have hsep : QIT.IsSeparable.{0,0,0} ξ := .product _ _
  have hu := resource_payoff_le_of_subSeparable ρ 0 n budget Q hT.1 hT.2.1 hop.symm
    (subSeparable_of_isSeparable hsep)
  rw [ξ.trace_re_eq_one, mul_one] at hu
  have heq : (Q.realization.comp (appendBellResource budget)).map ξ.matrix = σ.matrix :=
    hQ ξ.matrix
  rw [heq] at hu
  have hc : payoff σ T ≤ 1 / 4 := by
    apply hu.trans
    apply (mul_le_mul_of_nonneg_left ht (by positivity :
      (0 : ℝ) ≤ (2 : ℝ) ^ (budget : ℝ))).trans
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ (2 : ℝ) ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 4 := by rw [Real.rpow_neg (by norm_num)]; norm_num
  have htgt : 3 / 4 ≤ payoff τ T := by
    unfold payoff τ
    linarith [hT.2.2]
  apply le_trans _ (preparationErrorAt_le_preparationError budget P τ ((A.prod B).applyState ξ))
  change (1 / 4 : ℝ) ≤ traceNorm (σ.matrix - τ.matrix)
  linarith [abs_payoff_sub_le_traceNorm σ τ hT.1 hT.2.1, neg_le_abs (payoff σ T - payoff τ T)]

/-- The rate `gap² / (2 log 2)` works for any separating measurement. -/
theorem reliabilityScore_le_entanglementCost (S : SeparatingMeasurement a b ρ) :
    scoreRate S.score ≤ (entanglementCost ρ).toReal := by
  apply (ENNReal.ofReal_le_iff_le_toReal (reliabilityECFinite ρ)).mp
  apply reliabilityPreparation_rate ρ (C := 2)
  intro n budget hn he
  have hs := score_lower S n budget (by simpa using he)
  have hsq : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  linarith

end
end Decoupling.LOCC
