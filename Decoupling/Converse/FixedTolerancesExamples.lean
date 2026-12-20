import Decoupling.Converse.FixedTolerances

/-!
Regression checks for the conditional fixed-tolerances theorem. The examples
instantiate the operational definitions and elementary separable-set API without
discharging the explicit Grinko–Lami or minimax hypotheses.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open QIT Matrix

namespace Decoupling.Converse

#check separableSet
#check feasibleEffects
#check testingValue
#check testingExponent
#check dualTestingValue
#check smoothingExponent
#check GLSmoothingEstimate
#check MinimaxIdentification
#check maximallyMixed_mem_separableSet
#check separableSet_tensor
#check separableSet_permute
#check separableSet_discardFirst
#check isCompact_separableSet
#check isClosed_separableSet
#check exists_separableMax_eq
#check exists_testingValue_eq
#check exists_smoothingExponent_eq
#check testingExponent_nonneg
#check testingExponent_mono
#check testingExponent_half_le
#check testingExponent_half_le_smoothingExponent_add_two
#check fixedTolerances

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State a) (σ : State b) : IsSeparable (ρ.prod σ) :=
  isSeparable_prod ρ σ

example :
    State.maximallyMixed
        (Prod (TensorPower (Fin 2) 2) (TensorPower (Fin 2) 2)) ∈
      separableSet (Fin 2) (Fin 2) 2 :=
  maximallyMixed_mem_separableSet (Fin 2) (Fin 2) 2

example (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (hGL : GLSmoothingEstimate (dimAB a b))
    (hMM : MinimaxIdentification a b ρ) :
    ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j →
      testingExponent a b ρ j (1 / 2) - testingExponent a b ρ j (1 / 4) ≤
        C * Real.sqrt (j : ℝ) :=
  fixedTolerances a b ρ hGL hMM

end Decoupling.Converse
