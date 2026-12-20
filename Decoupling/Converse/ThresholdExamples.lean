import Decoupling.Converse.Threshold

/-!
# Regression checks for the converse threshold assembly

Every exported theorem of `Decoupling/Converse/Threshold.lean` is re-proved
here by `exact`, together with small concrete arithmetic instances of the
insertion-size formula `thresholdK` and `#print axioms` lines for the main
results.

Most of the theorems below are conditional on the named hypotheses
(`CentreHypothesis`, `GainHypothesis`, `BudgetUpperHypothesis`,
`LinearZeroErrorBudgetHypothesis`) and on the support premise
`ThresholdSupportContainsProductVector`; the examples take those hypotheses as
arguments exactly as in the module itself. The arithmetic checks for
`thresholdK` take no hypotheses.
-/

open scoped BigOperators ComplexOrder MatrixOrder Kronecker NNReal Topology

open Filter QIT

open Decoupling.Converse
open Decoupling.LOCC

noncomputable section

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b) :
    thresholdEffectiveChannel budget P = effectiveChannel budget P
  := by exact Decoupling.Converse.thresholdEffectiveChannel_eq_effectiveChannel budget P

example {u C₀ : ℝ} (hu : 0 < u) (hC₀ : 0 < C₀) :
    ∃ n₀ : ℕ, 0 < n₀ ∧
      ∀ (n budget : ℕ), n₀ ≤ n →
        (budget : ℝ) ≤ (u / 4) * (n : ℝ) →
        1 ≤ thresholdK u C₀ n budget ∧
        thresholdK u C₀ n budget ≤ n ∧
        2 * thresholdK u C₀ n budget ≤ n ∧
        (thresholdK u C₀ n budget : ℝ) * u - C₀ * Real.sqrt (n : ℝ) ≥
          (budget : ℝ) + Real.sqrt (n : ℝ) ∧
        ((thresholdK u C₀ n budget : ℝ) ^ 2) / (n : ℝ) ≤
          (3 / u ^ 2 + 3 * (C₀ + 1) ^ 2 / u ^ 2 + 3) *
            (1 + (budget : ℝ) ^ 2 / (n : ℝ))
  := by exact Decoupling.Converse.threshold_k_bounds hu hC₀

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (hCentre : CentreHypothesis ρ)
    (hGain : GainHypothesis ρ)
    (hprod : ThresholdSupportContainsProductVector ρ) :
    ∃ (C δ : ℝ), 0 < C ∧ 0 < δ ∧ ∃ (n₀ : ℕ),
      ∀ (n budget : ℕ), n₀ ≤ n → (budget : ℝ) ≤ δ * (n : ℝ) →
        (2 : ℝ) ^ (-(C * (1 + (budget : ℝ) ^ 2 / (n : ℝ)))) ≤
          iidOperationalError n budget ρ
  := by exact Decoupling.Converse.threshold_lower_bound ρ hCentre hGain hprod

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (hCentre : CentreHypothesis ρ)
    (hGain : GainHypothesis ρ)
    (hprod : ThresholdSupportContainsProductVector ρ) :
    ∀ M : ℝ, 0 < M → ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧
      ∀ (budget : ℕ → ℕ) (n : ℕ), N ≤ n →
        (budget n : ℝ) ≤ M * Real.sqrt (n : ℝ) →
        ε ≤ iidOperationalError n (budget n) ρ
  := by exact Decoupling.Converse.threshold_bounded_subsequence_lower_bound ρ hCentre hGain hprod

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (hCentre : CentreHypothesis ρ)
    (hGain : GainHypothesis ρ)
    (hprod : ThresholdSupportContainsProductVector ρ)
    (budget : ℕ → ℕ)
    (he : Tendsto (fun n => iidOperationalError n (budget n) ρ) atTop (𝓝 0)) :
    Tendsto (fun n => (budget n : ℝ) / Real.sqrt (n : ℝ)) atTop atTop
  := by
    exact Decoupling.Converse.threshold_budget_div_sqrt_atTop_of_tendsto_zero
      ρ hCentre hGain hprod budget he

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (hCentre : CentreHypothesis ρ)
    (hGain : GainHypothesis ρ)
    (hprod : ThresholdSupportContainsProductVector ρ)
    (hUpper : BudgetUpperHypothesis ρ) :
    ∃ (B aRate ARate δ : ℝ), 0 < B ∧ 0 < aRate ∧ 0 < ARate ∧ 0 < δ ∧
      ∃ (n₀ : ℕ),
        ∀ (n budget : ℕ), n₀ ≤ n →
          B * Real.sqrt (n : ℝ) ≤ (budget : ℝ) →
          (budget : ℝ) ≤ δ * (n : ℝ) →
          (2 : ℝ) ^ (-(ARate * (budget : ℝ) ^ 2 / (n : ℝ))) ≤
              iidOperationalError n budget ρ ∧
            iidOperationalError n budget ρ ≤
              (2 : ℝ) ^ (-(aRate * (budget : ℝ) ^ 2 / (n : ℝ)))
  := by exact Decoupling.Converse.threshold_match ρ hCentre hGain hprod hUpper

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (hUpper : BudgetUpperHypothesis ρ)
    (budget : ℕ → ℕ)
    (hb : Tendsto (fun n => (budget n : ℝ) / Real.sqrt (n : ℝ)) atTop atTop) :
    Tendsto (fun n => iidOperationalError n (budget n) ρ) atTop (𝓝 0)
  := by exact Decoupling.Converse.threshold_tendsto_zero_of_budget_div_sqrt_atTop ρ hUpper budget hb

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (hCentre : CentreHypothesis ρ)
    (hGain : GainHypothesis ρ)
    (hprod : ThresholdSupportContainsProductVector ρ)
    (hUpper : BudgetUpperHypothesis ρ) (budget : ℕ → ℕ) :
    Tendsto (fun n => iidOperationalError n (budget n) ρ) atTop (𝓝 0) ↔
      Tendsto (fun n => (budget n : ℝ) / Real.sqrt (n : ℝ)) atTop atTop
  := by
    exact Decoupling.Converse.threshold_tendsto_error_zero_iff
      ρ hCentre hGain hprod hUpper budget

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (n budget : ℕ) (ε : ℝ)
    (h : iidOperationalError n budget ρ ≤ ε) :
    thresholdMinBudget ρ n ε ≤ (budget : ℝ)
  := by exact Decoupling.Converse.thresholdMinBudget_le_of_error_le ρ n budget ε h

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (n : ℕ) (ε : ℝ)
    (hne : ∃ budget : ℕ, iidOperationalError n budget ρ ≤ ε)
    (c : ℝ) (h : ∀ budget : ℕ, iidOperationalError n budget ρ ≤ ε → c ≤ (budget : ℝ)) :
    c ≤ thresholdMinBudget ρ n ε
  := by exact Decoupling.Converse.le_thresholdMinBudget_of_forall ρ n ε hne c h

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (hCentre : CentreHypothesis ρ)
    (hGain : GainHypothesis ρ)
    (hprod : ThresholdSupportContainsProductVector ρ)
    (hUpper : BudgetUpperHypothesis ρ)
    (hZero : LinearZeroErrorBudgetHypothesis ρ) :
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (ε : ℕ → ℝ), (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) → ∃ (n₀ : ℕ),
        ∀ n : ℕ, n₀ ≤ n →
          c₁ * min (n : ℝ) (Real.sqrt ((n : ℝ) * Real.logb 2 (1 / ε n))) ≤
            thresholdMinBudget ρ n (ε n) ∧
          thresholdMinBudget ρ n (ε n) ≤
            c₂ * min (n : ℝ) (Real.sqrt ((n : ℝ) * Real.logb 2 (1 / ε n)))
  := by
    exact Decoupling.Converse.threshold_minBudget_theta
      ρ hCentre hGain hprod hUpper hZero

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (hCentre : CentreHypothesis ρ)
    (hGain : GainHypothesis ρ)
    (hprod : ThresholdSupportContainsProductVector ρ) :
    ∃ (C δ : ℝ), 0 < C ∧ 0 < δ ∧ ∃ (n₀ : ℕ),
      ∀ (n budget : ℕ), n₀ ≤ n → (budget : ℝ) ≤ δ * (n : ℝ) →
        ∀ P : MultiRoundLOCC
            (Prod (TensorPower a n) (BellHalf budget))
            (Prod (TensorPower b n) (BellHalf budget))
            (TensorPower a n) (TensorPower b n),
          (2 : ℝ) ^ (-(C * (1 + (budget : ℝ) ^ 2 / (n : ℝ)))) ≤
            thresholdOneBitProtocolError ρ n budget P
  := by
    exact Decoupling.Converse.threshold_oneBit_protocol_lower_bound
      ρ hCentre hGain hprod

/-! ### Small arithmetic instances of `thresholdK` -/

example : thresholdK (1 : ℝ) 0 4 0 = 2 := by
  rw [thresholdK]
  have h4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hval : (((0 : ℕ) : ℝ) + ((0 : ℝ) + 1) * Real.sqrt ((4 : ℕ) : ℝ)) / (1 : ℝ) =
      (2 : ℝ) := by
    rw [h4]; norm_num
  rw [hval]
  simp

example : thresholdK (1 : ℝ) 1 4 1 = 5 := by
  rw [thresholdK]
  have h4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hval : (((1 : ℕ) : ℝ) + ((1 : ℝ) + 1) * Real.sqrt ((4 : ℕ) : ℝ)) / (1 : ℝ) =
      (5 : ℝ) := by
    rw [h4]; norm_num
  rw [hval]
  simp

example : thresholdK (1 / 2 : ℝ) 0 9 0 = 6 := by
  rw [thresholdK]
  have h9 : Real.sqrt ((9 : ℕ) : ℝ) = 3 := by
    rw [show ((9 : ℕ) : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hval : (((0 : ℕ) : ℝ) + ((0 : ℝ) + 1) * Real.sqrt ((9 : ℕ) : ℝ)) / (1 / 2 : ℝ) =
      (6 : ℝ) := by
    rw [h9]; norm_num
  rw [hval]
  simp

/-! ### Kernel axiom audit for the exported theorems -/

#print axioms Decoupling.Converse.thresholdEffectiveChannel_eq_effectiveChannel
#print axioms Decoupling.Converse.threshold_k_bounds
#print axioms Decoupling.Converse.threshold_lower_bound
#print axioms Decoupling.Converse.threshold_bounded_subsequence_lower_bound
#print axioms Decoupling.Converse.threshold_budget_div_sqrt_atTop_of_tendsto_zero
#print axioms Decoupling.Converse.threshold_match
#print axioms Decoupling.Converse.threshold_tendsto_zero_of_budget_div_sqrt_atTop
#print axioms Decoupling.Converse.threshold_tendsto_error_zero_iff
#print axioms Decoupling.Converse.thresholdMinBudget_le_of_error_le
#print axioms Decoupling.Converse.le_thresholdMinBudget_of_forall
#print axioms Decoupling.Converse.threshold_minBudget_theta
#print axioms Decoupling.Converse.threshold_oneBit_protocol_lower_bound

end
