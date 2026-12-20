import Decoupling.LOCC.SeparablePreservation

/-!
Regression checks for the preservation of separability under adaptive LOCC:
the exported statement at the pinned ensemble universe, the same statement
with the hypothesis accepted at another ensemble universe, and a concrete
product-input instance on two qubits.
-/

open scoped BigOperators ComplexOrder MatrixOrder NNReal

open QIT Decoupling.LOCC

#check MultiRoundLOCC.isSeparable_realization_applyState

/-- The exported statement, restated verbatim: every adaptive tree, every input
state, native separability on both sides, no further hypothesis. -/
example {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (P : MultiRoundLOCC a b c d) (ρ : State (Prod a b))
    (hρ : QIT.IsSeparable.{0, 0, 0} ρ) :
    QIT.IsSeparable.{0, 0, 0} (P.realization.applyState ρ) :=
  MultiRoundLOCC.isSeparable_realization_applyState P ρ hρ

/-- The hypothesis is accepted at another ensemble-index universe while the
conclusion stays at the pinned instantiation. -/
example {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (P : MultiRoundLOCC a b c d) (ρ : State (Prod a b))
    (hρ : QIT.IsSeparable.{0, 0, 1} ρ) :
    QIT.IsSeparable.{0, 0, 0} (P.realization.applyState ρ) :=
  MultiRoundLOCC.isSeparable_realization_applyState P ρ hρ

/-- A concrete instance: a product input is separable, so the output of any
adaptive tree acting on two qubits is separable. -/
example (P : MultiRoundLOCC (Fin 2) (Fin 2) (Fin 2) (Fin 2))
    (ρ : State (Fin 2)) (σ : State (Fin 2)) :
    QIT.IsSeparable.{0, 0, 0} (P.realization.applyState (ρ.prod σ)) :=
  MultiRoundLOCC.isSeparable_realization_applyState.{0} P (ρ.prod σ) (isSeparable_prod ρ σ)

/-- The statement covers an Alice measurement followed by outcome-dependent
continuations, not only terminal trees. -/
example {a b c d a' o : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype a'] [DecidableEq a']
    [Fintype o] [DecidableEq o]
    (M : FiniteInstrument a a' o) (cost : o → ℕ)
    (next : o → MultiRoundLOCC a' b c d) (ρ : State (Prod a b))
    (hρ : QIT.IsSeparable.{0, 0, 0} ρ) :
    QIT.IsSeparable.{0, 0, 0}
      ((MultiRoundLOCC.alice M cost next).realization.applyState ρ) :=
  MultiRoundLOCC.isSeparable_realization_applyState _ ρ hρ

/-- The same for a Bob measurement. -/
example {a b c d b' o : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype b'] [DecidableEq b']
    [Fintype o] [DecidableEq o]
    (M : FiniteInstrument b b' o) (cost : o → ℕ)
    (next : o → MultiRoundLOCC a b' c d) (ρ : State (Prod a b))
    (hρ : QIT.IsSeparable.{0, 0, 0} ρ) :
    QIT.IsSeparable.{0, 0, 0}
      ((MultiRoundLOCC.bob M cost next).realization.applyState ρ) :=
  MultiRoundLOCC.isSeparable_realization_applyState _ ρ hρ
