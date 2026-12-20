import Decoupling.Converse.Threshold
import Decoupling.Converse.AdditionalCopies

/-!
# Bridge from `additionalCopies` to `GainHypothesis`

This module connects Lemma `sm:lem:gain` (additional copies), exported as
`additionalCopies` in the `n − k` form with `k ≤ n`, to the interface
`GainHypothesis` / `GainHypothesisCore` consumed by `Threshold.lean`, which is
stated in the `m + k` form.  No declaration of `Threshold.lean` is shadowed and
neither `Threshold.lean` nor `Decoupling.lean` is modified.
-/

namespace Decoupling.Converse
noncomputable section
open scoped BigOperators ComplexOrder MatrixOrder NNReal
open QIT Matrix Decoupling.LOCC

/-- Lemma `sm:lem:gain` in the `m + k` form in which `Threshold.lean` consumes it
(`GainHypothesisCore`). -/
theorem gainHypothesisCore_of_additionalCopies {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) (hent : ThresholdIsEntangled ρ)
    (hGL : GLSmoothingEstimate (dimAB a b)) (hMM : MinimaxIdentification a b ρ) :
    ∃ (u C₀ : ℝ), 0 < u ∧ 0 < C₀ ∧ GainHypothesisCore ρ u C₀ := by
  obtain ⟨u, C₀, hu, hC₀, h⟩ := additionalCopies ρ hent hGL hMM
  refine ⟨u, C₀, hu, hC₀, fun m k budget hk P hclose => ?_⟩
  have hk' : k ≤ m + k := Nat.le_add_left k m
  have hsub : m + k - k = m := Nat.add_sub_cancel m k
  have hspec := h (m + k) k budget hk hk'
  rw [hsub] at hspec
  have hclose' : traceNorm (((P.realization.comp (appendBellResource budget)).applyState
      (ρ.tensorPowerBipartite m)).matrix -
      (ρ.tensorPowerBipartite (m + k)).matrix) ≤ (1 / 4 : ℝ) := by
    simpa only [thresholdEffectiveChannel] using hclose
  have hgain := hspec P hclose'
  simpa using hgain

/-- **Lemma `sm:lem:gain` in the interface of the accepted assembly.** -/
theorem gainHypothesis_of_additionalCopies {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) (hent : ThresholdIsEntangled ρ)
    (hGL : GLSmoothingEstimate (dimAB a b)) (hMM : MinimaxIdentification a b ρ) :
    GainHypothesis ρ :=
  ⟨hent, gainHypothesisCore_of_additionalCopies ρ hent hGL hMM⟩

end
end Decoupling.Converse
