import Decoupling.Converse.ThresholdGeneral

open scoped Topology
open Filter QIT Decoupling.LOCC

namespace Decoupling.Converse

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

-- The upper bound holds for every state, with constants independent of n and budget.
example (ρ : State (a × b)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n k : ℕ, 1 ≤ n →
      iidOperationalError n k ρ ≤ C * (2 : ℝ) ^ (-(c * (k : ℝ) ^ 2 / n)) :=
  budgetUpper_general ρ

-- A finite square-root ratio on a subsequence rules out vanishing error.
example (ρ : State (a × b)) (he : ThresholdIsEntangled ρ)
    (hp : ThresholdSupportContainsProductVector ρ) (k : ℕ → ℕ) (B : ℝ)
    (hk : ∃ᶠ n in atTop, (k n : ℝ) / Real.sqrt n ≤ B) :
    ¬ Tendsto (fun n ↦ iidOperationalError n (k n) ρ) atTop (𝓝 0) := by
  intro h
  have hg := (threshold_iff_general ρ he hp k).mp h
  exact hk (hg.eventually (eventually_gt_atTop B) |>.mono fun _ hgt ↦ not_le.mpr hgt)

-- Test inversion against the operational error at integer budgets.
example (ρ : State (a × b)) (he : ThresholdIsEntangled ρ)
    (hp : ThresholdSupportContainsProductVector ρ) :
    ∃ u v η : ℝ, 0 < u ∧ 0 < v ∧ 0 < η ∧ ∃ N : ℕ, ∀ n k : ℕ, N ≤ n →
      ∀ ε : ℝ, 0 < ε → ε ≤ η →
        let m := min (n : ℝ) (Real.sqrt (n * Real.logb 2 (1 / ε)))
        (iidOperationalError n k ρ ≤ ε → u * m ≤ k) ∧
          (v * m ≤ k → iidOperationalError n k ρ ≤ ε) := by
  obtain ⟨u,v,η,hu,hv,hη,N,h⟩ := threshold_minBudget_uniform_general ρ he hp
  refine ⟨u,v,η,hu,hv,hη,N, fun n k hn ε hε he' ↦ ?_⟩
  obtain ⟨hl,hr⟩ := h n hn ε hε he'
  have hiff := thresholdMinBudget_le_nat_iff ρ n k hε.le
  exact ⟨fun he ↦ hl.trans (hiff.mpr he), fun hk ↦ hiff.mp (hr.trans hk)⟩

-- These tests keep the hypotheses and quantifier order of the final corollary explicit.
example (ρ : State (a × b))
    (he : ThresholdIsEntangled ρ) (hp : ThresholdSupportContainsProductVector ρ) :
    ∃ B u v δ : ℝ, 0 < B ∧ 0 < u ∧ 0 < v ∧ 0 < δ ∧ ∃ n₀ : ℕ,
      ∀ n budget : ℕ, n₀ ≤ n → B * Real.sqrt n ≤ (budget : ℝ) → (budget : ℝ) ≤ δ * n →
        (2 : ℝ) ^ (-(v * (budget : ℝ) ^ 2 / n)) ≤ iidOperationalError n budget ρ ∧
          iidOperationalError n budget ρ ≤ (2 : ℝ) ^ (-(u * (budget : ℝ) ^ 2 / n)) := by
  exact threshold_match_general ρ he hp

example (ρ : State (a × b)) (he : ThresholdIsEntangled ρ)
    (hp : ThresholdSupportContainsProductVector ρ) (budget : ℕ → ℕ) :
    Tendsto (fun n ↦ iidOperationalError n (budget n) ρ) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ (budget n : ℝ) / Real.sqrt n) atTop atTop := by
  exact threshold_iff_general ρ he hp budget

example (ρ : State (a × b))
    (he : ThresholdIsEntangled ρ) (hp : ThresholdSupportContainsProductVector ρ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) → ∃ n₀ : ℕ,
        ∀ n : ℕ, n₀ ≤ n →
          c₁ * min (n : ℝ) (Real.sqrt ((n : ℝ) * Real.logb 2 (1 / ε n))) ≤
            thresholdMinBudget ρ n (ε n) ∧
          thresholdMinBudget ρ n (ε n) ≤
            c₂ * min (n : ℝ) (Real.sqrt ((n : ℝ) * Real.logb 2 (1 / ε n))) := by
  exact threshold_minBudget_theta_general ρ he hp

example (ρ : State (a × b))
    (budget : ℕ → ℕ) (hb : Tendsto (fun n ↦ (budget n : ℝ) / Real.sqrt n) atTop atTop) :
    Tendsto (fun n ↦ iidOperationalError n (budget n) ρ) atTop (𝓝 0) := by
  exact threshold_sufficient_general ρ budget hb

example (ρ : State (a × b)) (he : ThresholdIsEntangled ρ)
    (hp : ThresholdSupportContainsProductVector ρ) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ ∀ k : ℕ → ℕ,
      Tendsto (fun n ↦ (k n : ℝ) / Real.sqrt n) atTop atTop →
      Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0) →
      ∀ᶠ n in atTop, 0 < iidOperationalError n (k n) ρ ∧
        u * (k n : ℝ) ^ 2 / n ≤ -Real.logb 2 (iidOperationalError n (k n) ρ) ∧
        -Real.logb 2 (iidOperationalError n (k n) ρ) ≤ v * (k n : ℝ) ^ 2 / n := by
  exact threshold_moderate_log_general ρ he hp

example (ρ : State (a × b)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ K : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      thresholdMinBudget ρ n ε ≤
        min ((K : ℝ) * n) (⌈Real.sqrt (n * (Real.logb 2 (C / ε) / c))⌉₊ : ℝ) := by
  exact threshold_minBudget_upper_general ρ

example (ρ : State (a × b)) (he : ThresholdIsEntangled ρ)
    (hp : ThresholdSupportContainsProductVector ρ) :
    ∃ u v η : ℝ, 0 < u ∧ 0 < v ∧ 0 < η ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ ε : ℝ, 0 < ε → ε ≤ η →
        u * min (n : ℝ) (Real.sqrt (n * Real.logb 2 (1 / ε))) ≤ thresholdMinBudget ρ n ε ∧
        thresholdMinBudget ρ n ε ≤ v * min (n : ℝ) (Real.sqrt (n * Real.logb 2 (1 / ε))) := by
  exact threshold_minBudget_uniform_general ρ he hp

example (ρ : State (a × b)) (he : ThresholdIsEntangled ρ)
    (hp : ThresholdSupportContainsProductVector ρ) (k : ℕ → ℕ)
    (hk : Tendsto (fun n ↦ (k n : ℝ) / Real.sqrt n) atTop atTop)
    (hk' : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0)) :
    (fun n ↦ -Real.logb 2 (iidOperationalError n (k n) ρ)) =Θ[atTop]
      (fun n ↦ (k n : ℝ) ^ 2 / n) := by
  exact threshold_moderate_isTheta_general ρ he hp k hk hk'

example (ρ : State (a × b)) (he : ThresholdIsEntangled ρ)
    (hp : ThresholdSupportContainsProductVector ρ) :
    (fun p : ℕ × ℝ ↦ thresholdMinBudget ρ p.1 p.2) =Θ[atTop ×ˢ 𝓝[>] 0]
      (fun p ↦ min (p.1 : ℝ) (Real.sqrt (p.1 * Real.logb 2 (1 / p.2)))) := by
  exact threshold_minBudget_isTheta_general ρ he hp

#print axioms budgetUpper_general
#print axioms threshold_match_general
#print axioms threshold_iff_general
#print axioms threshold_minBudget_theta_general
#print axioms threshold_sufficient_general
#print axioms threshold_moderate_log_general
#print axioms threshold_minBudget_upper_general
#print axioms threshold_minBudget_uniform_general
#print axioms threshold_moderate_isTheta_general
#print axioms threshold_minBudget_isTheta_general

end Decoupling.Converse
