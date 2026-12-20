import Decoupling.Converse.ThresholdExtension

open scoped Topology
open Filter QIT Decoupling.LOCC

namespace Decoupling.Converse

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

-- A path in the joint limit may have finitely many zero tolerances.
example (ρ : State (a × b)) (he : ThresholdIsEntangled ρ)
    (hp : ThresholdSupportContainsProductVector ρ) (hf : eqFree ρ)
    (ε : ℕ → ℝ) (hε : ∀ᶠ n in atTop, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0)) :
    (fun n ↦ thresholdMinBudget ρ n (ε n)) =Θ[atTop]
      (fun n ↦ min (n : ℝ) (Real.sqrt (n * Real.logb 2 (1 / ε n)))) := by
  have hpath : Tendsto (fun n ↦ (n, ε n)) atTop (atTop ×ˢ 𝓝[>] 0) :=
    tendsto_id.prodMk (tendsto_nhdsWithin_iff.mpr ⟨ht, hε⟩)
  have h := threshold_minBudget_isTheta_of_eqFree ρ he hp hf
  have hθ := (h.1.comp_tendsto hpath).antisymm (h.2.comp_tendsto hpath)
  simpa only [Function.comp_def] using hθ

-- The necessary bound still applies at identically zero tolerance.
example (ρ : State (a × b)) (he : ThresholdIsEntangled ρ)
    (hp : ThresholdSupportContainsProductVector ρ) :
    Tendsto (fun n ↦ thresholdMinBudget ρ n 0 / Real.sqrt n) atTop atTop :=
  threshold_minBudget_necessary ρ he hp (fun _ ↦ 0) (fun _ ↦ le_rfl) tendsto_const_nhds

-- A moderate sequence has vanishing error and a two-sided exponent estimate.
example (ρ : State (a × b)) (he : ThresholdIsEntangled ρ)
    (hp : ThresholdSupportContainsProductVector ρ) (hf : eqFree ρ) (k : ℕ → ℕ)
    (hk : Tendsto (fun n ↦ (k n : ℝ) / Real.sqrt n) atTop atTop)
    (hk' : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ iidOperationalError n (k n) ρ) atTop (𝓝 0) ∧
      (fun n ↦ -Real.logb 2 (iidOperationalError n (k n) ρ)) =Θ[atTop]
        (fun n ↦ (k n : ℝ) ^ 2 / n) :=
  ⟨threshold_sufficient_of_eqFree ρ hf k hk,
    threshold_moderate_isTheta_of_eqFree ρ he hp hf k hk hk'⟩

#print axioms threshold_sufficient_of_eqFree
#print axioms threshold_minBudget_necessary
#print axioms threshold_moderate_log_of_eqFree
#print axioms threshold_minBudget_lower
#print axioms threshold_minBudget_upper_of_eqFree
#print axioms threshold_minBudget_uniform_of_eqFree
#print axioms threshold_moderate_isTheta_of_eqFree
#print axioms threshold_minBudget_isTheta_of_eqFree

end Decoupling.Converse
