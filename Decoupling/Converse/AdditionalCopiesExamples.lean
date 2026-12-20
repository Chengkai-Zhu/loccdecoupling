import Decoupling.Converse.AdditionalCopies

/-!
# Regression checks for `additionalCopies`

Lemma `sm:lem:gain` (additional copies) is restated verbatim by `exact` and
its kernel axiom dependencies are printed.
-/

open scoped BigOperators ComplexOrder MatrixOrder NNReal

open QIT Matrix Decoupling.LOCC

namespace Decoupling.Converse

noncomputable section

#check @additionalCopies

/-- Lemma `sm:lem:gain` (additional copies), restated verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (hent : ¬ Decoupling.Converse.IsSeparable ρ)
    (hGL : GLSmoothingEstimate (dimAB a b)) (hMM : MinimaxIdentification a b ρ) :
    ∃ u C0 : ℝ, 0 < u ∧ 0 < C0 ∧
      ∀ (n k budget : ℕ), 1 ≤ k → k ≤ n →
        ∀ P : MultiRoundLOCC (Prod (TensorPower a (n - k)) (BellHalf budget))
            (Prod (TensorPower b (n - k)) (BellHalf budget)) (TensorPower a n) (TensorPower b n),
          traceNorm (((P.realization.comp (appendBellResource budget)).applyState
              (ρ.tensorPowerBipartite (n - k))).matrix - (ρ.tensorPowerBipartite n).matrix) ≤ 1 / 4 →
          (budget : ℝ) ≥ (k : ℝ) * u - C0 * Real.sqrt (n : ℝ) :=
  additionalCopies ρ hent hGL hMM

end

#print axioms Decoupling.Converse.additionalCopies

end Decoupling.Converse
