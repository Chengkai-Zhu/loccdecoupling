import Decoupling.Converse.GainBridge

/-!
# Regression checks for the gain bridge

The two bridge theorems `gainHypothesisCore_of_additionalCopies` and
`gainHypothesis_of_additionalCopies` are re-proved here by `exact` with their
full signatures, together with `#check` lines for the public interface and
`#print axioms` lines for the kernel dependencies (`propext`,
`Classical.choice`, `Quot.sound`) of the bridge and of `additionalCopies`.
-/

open scoped BigOperators ComplexOrder MatrixOrder NNReal

open QIT Matrix

namespace Decoupling.Converse

noncomputable section

#check @additionalCopies
#check @gainHypothesisCore_of_additionalCopies
#check @gainHypothesis_of_additionalCopies

/-- Lemma `sm:lem:gain` in the `m + k` form of `GainHypothesisCore`, restated
verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (hent : ThresholdIsEntangled ρ)
    (hGL : GLSmoothingEstimate (dimAB a b)) (hMM : MinimaxIdentification a b ρ) :
    ∃ (u C₀ : ℝ), 0 < u ∧ 0 < C₀ ∧ GainHypothesisCore ρ u C₀ :=
  gainHypothesisCore_of_additionalCopies ρ hent hGL hMM

/-- Lemma `sm:lem:gain` in the accepted interface `GainHypothesis`, restated
verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (hent : ThresholdIsEntangled ρ)
    (hGL : GLSmoothingEstimate (dimAB a b)) (hMM : MinimaxIdentification a b ρ) :
    GainHypothesis ρ :=
  gainHypothesis_of_additionalCopies ρ hent hGL hMM

end

#print axioms Decoupling.Converse.additionalCopies
#print axioms Decoupling.Converse.gainHypothesisCore_of_additionalCopies
#print axioms Decoupling.Converse.gainHypothesis_of_additionalCopies

end Decoupling.Converse
