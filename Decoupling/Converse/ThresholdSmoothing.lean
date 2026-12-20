import Decoupling.LOCC.ExactReplacementBlock
import Decoupling.Converse.GainBridge
import Decoupling.Converse.Minimax

/-!
# The converse from the Grinko–Lami smoothing estimates

The threshold module optimizes a negative logarithm. The fixed-tolerances
module takes a negative logarithm after minimization. We identify these two
expressions using attainment and strict positivity, then instantiate both
inputs of the protocol lower bound. No achievability estimate is used.
-/

open scoped ComplexOrder MatrixOrder Topology
open Filter QIT Decoupling.LOCC

namespace Decoupling.Converse
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

private theorem feasible_iff (ρ : State (a × b)) (j : ℕ) (ε : ℝ)
    (T : CMatrix (TensorPower a j × TensorPower b j)) :
    T ∈ thresholdFeasibleEffects ρ j ε ↔
      T ∈ feasibleEffects (ρ.tensorPowerBipartite j) ε := by
  constructor
  · rintro ⟨⟨hT, hI⟩, hρ⟩
    exact ⟨Matrix.nonneg_iff_posSemidef.mpr hT, Matrix.le_iff.mpr hI, hρ⟩
  · rintro ⟨hT, hI, hρ⟩
    exact ⟨⟨Matrix.nonneg_iff_posSemidef.mp hT, Matrix.le_iff.mp hI⟩, hρ⟩

private theorem separableMax_eq (j : ℕ) (T : CMatrix (TensorPower a j × TensorPower b j)) :
    thresholdSeparableMax j T = separableMax a b j T := by
  unfold thresholdSeparableMax separableMax
  congr 1
  ext x
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ, hτ, rfl⟩
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ, hτ, rfl⟩

/-- Both implementations of Eq. `sm:eq:testing` agree for `0 ≤ ε < 1`. -/
theorem thresholdTestingExponent_eq (ρ : State (a × b)) (j : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) (hε' : ε < 1) :
    thresholdTestingExponent ρ j ε = testingExponent a b ρ j ε := by
  have : Nonempty a := Nonempty.map Prod.fst (State.nonempty ρ)
  have : Nonempty b := Nonempty.map Prod.snd (State.nonempty ρ)
  have hd : 0 < dimAB a b := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have hpos : 0 < testingValue a b ρ j ε :=
    lt_of_lt_of_le (div_pos (sub_pos.mpr hε') (by positivity)) (testingValue_ge a b ρ j hε)
  unfold thresholdTestingExponent testingExponent
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨T, hT, hmin⟩ := exists_testingValue_eq a b ρ j hε
    exact ⟨T, (feasible_iff ρ j ε T).mpr hT, by rw [separableMax_eq, hmin]⟩
  · rintro _ ⟨T, hT, rfl⟩
    rw [separableMax_eq]
    exact neg_le_neg (log2_mono_of_pos hpos
      (testingValue_le a b ρ j ε ((feasible_iff ρ j ε T).mp hT)))

/-- The positive constant required by the threshold interface can be enlarged uniformly. -/
theorem centreHypothesis_of_gl (ρ : State (a × b)) (hGL : GLSmoothingEstimate (dimAB a b)) :
    CentreHypothesis ρ := by
  obtain ⟨C, hC⟩ := fixedTolerances_of_gl ρ hGL
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun j hj ↦ ?_⟩
  rw [thresholdTestingExponent_eq ρ j (by norm_num) (by norm_num),
    thresholdTestingExponent_eq ρ j (by norm_num) (by norm_num)]
  exact (hC j hj).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

/-- The concrete adaptive local test supplies the gain inequality with the same
smoothing input as the centre estimate. -/
theorem gainHypothesis_of_gl (ρ : State (a × b)) (hent : ThresholdIsEntangled ρ)
    (hGL : GLSmoothingEstimate (dimAB a b)) : GainHypothesis ρ :=
  gainHypothesis_of_additionalCopies ρ hent hGL (minimaxIdentification ρ)

/-- Theorem `th:threshold` conditional only on the smoothing input, beyond the
paper's entanglement and support assumptions. -/
theorem threshold_lower_bound_of_gl (ρ : State (a × b)) (hent : ThresholdIsEntangled ρ)
    (hprod : ThresholdSupportContainsProductVector ρ) (hGL : GLSmoothingEstimate (dimAB a b)) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ n₀ : ℕ, ∀ n budget : ℕ,
      n₀ ≤ n → (budget : ℝ) ≤ δ * n →
        (2 : ℝ) ^ (-(C * (1 + (budget : ℝ) ^ 2 / n))) ≤ iidOperationalError n budget ρ :=
  threshold_lower_bound ρ (centreHypothesis_of_gl ρ hGL) (gainHypothesis_of_gl ρ hent hGL) hprod

/-- The one-bit reference may depend on the protocol. The constants do not. -/
theorem threshold_oneBit_protocol_lower_bound_of_gl (ρ : State (a × b))
    (hent : ThresholdIsEntangled ρ) (hprod : ThresholdSupportContainsProductVector ρ)
    (hGL : GLSmoothingEstimate (dimAB a b)) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ n₀ : ℕ, ∀ n budget : ℕ,
      n₀ ≤ n → (budget : ℝ) ≤ δ * n →
        ∀ P : MultiRoundLOCC (TensorPower a n × BellHalf budget)
            (TensorPower b n × BellHalf budget) (TensorPower a n) (TensorPower b n),
          (2 : ℝ) ^ (-(C * (1 + (budget : ℝ) ^ 2 / n))) ≤
            thresholdOneBitProtocolError ρ n budget P :=
  threshold_oneBit_protocol_lower_bound ρ (centreHypothesis_of_gl ρ hGL)
    (gainHypothesis_of_gl ρ hent hGL) hprod

/-- Corollary `cor:threshold` for arbitrary integer budget sequences. Sufficiency
still needs the achievability upper bound. -/
theorem threshold_tendsto_error_zero_iff_of_gl (ρ : State (a × b))
    (hent : ThresholdIsEntangled ρ) (hprod : ThresholdSupportContainsProductVector ρ)
    (hGL : GLSmoothingEstimate (dimAB a b)) (hUpper : BudgetUpperHypothesis ρ)
    (budget : ℕ → ℕ) :
    Tendsto (fun n ↦ iidOperationalError n (budget n) ρ) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ (budget n : ℝ) / Real.sqrt n) atTop atTop :=
  threshold_tendsto_error_zero_iff ρ (centreHypothesis_of_gl ρ hGL)
    (gainHypothesis_of_gl ρ hent hGL) hprod hUpper budget

/-- The one-copy Schmidt-number ceiling gives a linear exact budget for every
state, including those whose support contains no product vector. -/
theorem linearZeroErrorBudget (ρ : State (a × b)) : LinearZeroErrorBudgetHypothesis ρ := by
  let D := schmidtNumber (ρ.tensorPowerBipartite 1)
  refine ⟨ceilLog2 D, fun n _ ↦ ?_⟩
  unfold iidOperationalError
  apply operationalError_eq_zero_of_schmidtNumber_le_two_pow
  calc
    schmidtNumber (ρ.tensorPowerBipartite n) ≤ D ^ n := by
      have h := schmidtNumber_tensorPowerBipartite_mul_le ρ 1 n
      rw [Nat.mul_one] at h
      exact h
    _ ≤ (2 ^ ceilLog2 D) ^ n := Nat.pow_le_pow_left (le_two_pow_ceilLog2 D) n
    _ = 2 ^ (ceilLog2 D * n) := (pow_mul _ _ _).symm

/-- Necessity in the square-root threshold uses no upper bound. -/
theorem threshold_necessary_of_gl (ρ : State (a × b))
    (hent : ThresholdIsEntangled ρ) (hprod : ThresholdSupportContainsProductVector ρ)
    (hGL : GLSmoothingEstimate (dimAB a b)) (budget : ℕ → ℕ)
    (he : Tendsto (fun n ↦ iidOperationalError n (budget n) ρ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (budget n : ℝ) / Real.sqrt n) atTop atTop :=
  threshold_budget_div_sqrt_atTop_of_tendsto_zero ρ (centreHypothesis_of_gl ρ hGL)
    (gainHypothesis_of_gl ρ hent hGL) hprod budget he

/-- Matching bounds in the moderate range of Corollary `cor:threshold`. -/
theorem threshold_match_of_gl (ρ : State (a × b))
    (hent : ThresholdIsEntangled ρ) (hprod : ThresholdSupportContainsProductVector ρ)
    (hGL : GLSmoothingEstimate (dimAB a b)) (hUpper : BudgetUpperHypothesis ρ) :
    ∃ B u v δ : ℝ, 0 < B ∧ 0 < u ∧ 0 < v ∧ 0 < δ ∧ ∃ n₀ : ℕ,
      ∀ n budget : ℕ, n₀ ≤ n → B * Real.sqrt n ≤ (budget : ℝ) → (budget : ℝ) ≤ δ * n →
        (2 : ℝ) ^ (-(v * (budget : ℝ) ^ 2 / n)) ≤ iidOperationalError n budget ρ ∧
          iidOperationalError n budget ρ ≤ (2 : ℝ) ^ (-(u * (budget : ℝ) ^ 2 / n)) :=
  threshold_match ρ (centreHypothesis_of_gl ρ hGL) (gainHypothesis_of_gl ρ hent hGL)
    hprod hUpper

/-- The same two inputs suffice for the minimum budget at vanishing error.
The constants are independent of the error sequence. -/
theorem threshold_minBudget_theta_of_gl (ρ : State (a × b))
    (hent : ThresholdIsEntangled ρ) (hprod : ThresholdSupportContainsProductVector ρ)
    (hGL : GLSmoothingEstimate (dimAB a b)) (hUpper : BudgetUpperHypothesis ρ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) → ∃ n₀ : ℕ,
        ∀ n : ℕ, n₀ ≤ n →
          c₁ * min (n : ℝ) (Real.sqrt ((n : ℝ) * Real.logb 2 (1 / ε n))) ≤
            thresholdMinBudget ρ n (ε n) ∧
          thresholdMinBudget ρ n (ε n) ≤
            c₂ * min (n : ℝ) (Real.sqrt ((n : ℝ) * Real.logb 2 (1 / ε n))) :=
  threshold_minBudget_theta ρ (centreHypothesis_of_gl ρ hGL) (gainHypothesis_of_gl ρ hent hGL)
    hprod hUpper (linearZeroErrorBudget ρ)

end
end Decoupling.Converse
