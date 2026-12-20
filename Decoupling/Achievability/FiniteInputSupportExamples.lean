import Decoupling.Achievability.FiniteInputSupport

open Decoupling.Achievability QIT Matrix

-- The entire space is a possible support, including for a singular marginal.
example {X R : Type} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    (τ : State (R × X)) :
    ∃ ω : State (X × R), ω.marginalA.matrix = τ.marginalB.matrix ∧
      ω.marginalB = τ.marginalA ∧ τ.matrix = present 1 ω.matrix :=
  exists_input_compression τ 1 (by simp) _ (by simp)

#print axioms exists_input_compression
