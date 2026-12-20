import Decoupling.Converse.SmoothingSaddle
import Decoupling.Converse.ProjectedState

/-!
# From a hypothesis test to a normalized smoothing witness

For any tolerance strictly between zero and one, the least favorable separable
alternative dominates a normalized state in the purified-distance ball of
radius `√(1 - ε)` after rescaling by the reciprocal testing value. This proves
the S33 field of `GLSmoothingEstimate` with no additive loss.
-/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open QIT Matrix

namespace Decoupling.Converse

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

/-- For a fixed positive direction, the low spectral subspace retains at least
`ε` mass. Otherwise its complement violates the type-II bound. -/
theorem exists_smoothing_for_test (α τ : State X) {β ε : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (h : ∀ T ∈ feasibleEffects α ε, β ≤ payoff τ T)
    (Q : CMatrix X) (hQ : 0 ≤ Q) : ∃ ξ : State X,
      ξ.purifiedDistance α ≤ Real.sqrt (1 - ε) ∧ payoff ξ Q ≤ β⁻¹ * payoff τ Q := by
  have hne : {ξ | α.purifiedBall (Real.sqrt (1 - ε)) ξ}.Nonempty :=
    ⟨α, α.purifiedBall_self_of_nonneg (Real.sqrt_nonneg _)⟩
  obtain ⟨ξ, hξ, hmin⟩ := (α.purifiedBall_isCompact _).exists_isMinOn hne
    (continuous_payoff_left Q).continuousOn
  refine ⟨ξ, ?_, ?_⟩
  · rw [State.purifiedDistance_comm]
    exact (State.purifiedBall_eq α ξ _).mp hξ
  by_contra! hgt
  obtain ⟨c, hc, hc'⟩ := exists_between hgt
  have hc0 : 0 < c := lt_of_le_of_lt
    (mul_nonneg (inv_nonneg.mpr hβ.le) (payoff_nonneg τ hQ)) hc
  obtain ⟨P, hP, hP1, hPP, hcut, hcut'⟩ := exists_lowSpectralCut Q hQ hc0.le
  have hmass : ε ≤ payoff α P := by
    by_contra! hl
    have ht : 1 - P ∈ feasibleEffects α ε := by
      refine ⟨sub_nonneg.mpr hP1, sub_le_self _ hP, ?_⟩
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re, α.trace_re_eq_one]
      exact sub_le_sub_left hl.le _
    have hτ := payoff_nonneg τ (sub_nonneg.mpr hcut)
    unfold payoff at hτ
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      Complex.sub_re, Complex.smul_re, smul_eq_mul] at hτ
    have he : c * payoff τ (1 - P) ≤ payoff τ Q := sub_nonneg.mp hτ
    have hcontra : c * β ≤ payoff τ Q := (mul_le_mul_of_nonneg_left (h _ ht) hc0.le).trans he
    exact (not_le.mpr hc) (by rw [← div_eq_inv_mul]; exact (le_div_iff₀ hβ).mpr hcontra)
  obtain ⟨ζ, hζ, hd⟩ := exists_projected_state α P hP hPP (lt_of_lt_of_le hε hmass)
  have hζball : α.purifiedBall (Real.sqrt (1 - ε)) ζ := by
    rw [State.purifiedBall_eq, ← State.purifiedDistance_comm α ζ]
    exact hd.trans (Real.sqrt_le_sqrt (sub_le_sub_left hmass 1))
  exact hc'.not_ge ((hmin hζball).trans (payoff_le_of_spectralCut ζ hζ hcut'))

/-- A single normalized smoothing witness works simultaneously in all directions. -/
theorem exists_smoothing_of_testing_bound (α τ : State X) {β ε : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (h : ∀ T ∈ feasibleEffects α ε, β ≤ payoff τ T) :
    ∃ ξ : State X, ξ.purifiedDistance α ≤ Real.sqrt (1 - ε) ∧ ξ.matrix ≤ β⁻¹ • τ.matrix := by
  refine exists_dominated_in_purifiedBall α (Real.sqrt_nonneg _) _
    (τ.pos.isHermitian.smul (star_trivial _)) ?_
  intro Q hQ _
  rw [Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  exact exists_smoothing_for_test α τ hβ hε h Q hQ

/-- The normalized smooth max-relative entropy to separable states at
radius `√(1 - ε)` is bounded by the testing exponent at tolerance `ε`. -/
theorem smoothingExponent_le_testingExponent {a b : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (j : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    smoothingExponent a b ρ j (Real.sqrt (1 - ε)) ≤ testingExponent a b ρ j ε := by
  have ha : Nonempty a := Nonempty.map Prod.fst (State.nonempty ρ)
  have hb : Nonempty b := Nonempty.map Prod.snd (State.nonempty ρ)
  have hd : 0 < dimAB a b := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have hβ : 0 < testingValue a b ρ j ε :=
    lt_of_lt_of_le (div_pos (sub_pos.mpr hε1) (by positivity)) (testingValue_ge a b ρ j hε.le)
  obtain ⟨τ, hτ, ht⟩ := exists_leastFavorableSeparable ρ j hε.le
  obtain ⟨ξ, hξ, hle⟩ :=
    exists_smoothing_of_testing_bound (ρ.tensorPowerBipartite j) τ hβ hε ht
  unfold smoothingExponent
  refine csInf_le ⟨0, ?_⟩ ⟨ξ, τ, hτ, ?_, hξ⟩
  · rintro l ⟨ξ', τ', _, hle', _⟩
    exact nonneg_of_le_rpow_smul hle'
  · rw [testingExponent, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hβ]
    exact hle

/-- The consequence of (S33) needed in the manuscript, with `Cd = 0`.
The original inequality includes an additional nonnegative logarithm on the left. -/
theorem smoothingEstimate_S33 (d : ℕ) (a b : Type)
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (j : ℕ) :
    smoothingExponent a b ρ j (Real.sqrt (1 - etaOf d)) ≤
      -Real.logb 2 (dualTestingValue a b ρ j (etaOf d)) := by
  have hε : etaOf d < 1 := by
    unfold etaOf
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by positivity))
  rw [← testingValue_eq_dualTestingValue ρ j (etaOf_pos d).le]
  exact smoothingExponent_le_testingExponent ρ j (etaOf_pos d) hε

/-- Construct the full smoothing input from the remaining estimate (S34). -/
def glSmoothingEstimate_of_S34 {d : ℕ} (K : ℝ) (hK : 0 ≤ K)
    (hS34 : ∀ (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      (ρ : State (Prod a b)), dimAB a b = d → ∀ j : ℕ, smoothingThreshold d ≤ j →
        smoothingExponent a b ρ j (Real.sqrt (2 * etaOf d)) ≤
          smoothingExponent a b ρ j (Real.sqrt (1 - etaOf d)) +
            K * Real.sqrt ((j : ℝ) * Real.logb 2 (1 / etaOf d)) +
            Real.logb 2 (1 / (1 - 2 * etaOf d))) : GLSmoothingEstimate d where
  K := K
  hK_nonneg := hK
  Cd := 0
  hCd_nonneg := le_rfl
  eqS34 := hS34
  eqS33 := by
    intro a b _ _ _ _ ρ _ j _
    rw [zero_mul, add_zero]
    exact smoothingEstimate_S33 d a b ρ j

end

end Decoupling.Converse
