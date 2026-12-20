import Decoupling.Converse.SubSeparable

/-!
Regression checks for subnormalized separability: the public interface, the
closure lemmas restated verbatim, and a concrete product-state instance.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix NNReal

open QIT

namespace Decoupling.Converse

#check SubSeparable
#check subSeparable_of_isSeparable
#check subSeparable_zero
#check subSeparable_smul
#check subSeparable_add
#check subSeparable_sum
#check subSeparable_posSemidef
#check subSeparable_trace_nonneg
#check subSeparable_kron_sandwich
#check subSeparable_reindex
#check subSeparable_kron
#check subSeparable_kron_pair
#check subSeparable_discardFirstPair
#check subSeparable_discardSecondPair
#check not_forall_subSeparable_partialTraceB
#check not_forall_subSeparable_partialTraceA
#check not_forall_subSeparable_sum
#check not_forall_subSeparable_kron_sandwich
#check isSeparable_reindex_prodCongr'
#check isSeparable_reindex_iff_prodCongr
#check exists_state_of_posSemidef_trace_pos
#check matrix_eq_zero_of_posSemidef_trace_re_eq_zero
#check isSeparable_prod_pairs'

/-- Every separable state is subnormalized separable. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {σ : State (Prod a b)} (hσ : IsSeparable σ) : SubSeparable σ.matrix :=
  subSeparable_of_isSeparable hσ

/-- The local Kraus sandwich preserves subnormalized separability. -/
example {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Nonempty c] [Nonempty d]
    (A : Matrix c a ℂ) (B : Matrix d b ℂ) {X : CMatrix (Prod a b)} (hX : SubSeparable X) :
    SubSeparable (Matrix.kronecker A B * X * (Matrix.kronecker A B)ᴴ) :=
  subSeparable_kron_sandwich A B hX

/-- Discarding one register from each side of the cut preserves subnormalized
separability: the form Piani's step uses. -/
example {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {X : CMatrix (Prod (Prod a c) (Prod b d))} (hX : SubSeparable X) :
    SubSeparable (QIT.partialTraceA (WireFam.matReindex (pairProdEquiv a c b d) X)) :=
  subSeparable_discardFirstPair hX

/-- The normalization bridge: a positive semidefinite matrix with positive
trace is a nonnegative multiple of a state, and a positive semidefinite matrix
with zero trace is zero. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {X : CMatrix (Prod a b)} (hX : X.PosSemidef) (ht : 0 < X.trace.re) :
    ∃ (c : ℝ≥0) (σ : State (Prod a b)), X = (c : ℝ) • σ.matrix :=
  exists_state_of_posSemidef_trace_pos hX ht

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {X : CMatrix (Prod a b)} (hX : X.PosSemidef) (ht : X.trace.re = 0) : X = 0 :=
  matrix_eq_zero_of_posSemidef_trace_re_eq_zero hX ht

/-- The product of separable states on `(A,B)` and `(C,D)` is separable on the
interleaved cut `(A×C, B×D)`. -/
example {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {ρ : State (Prod a b)} (hρ : IsSeparable ρ) {σ : State (Prod c d)} (hσ : IsSeparable σ) :
    IsSeparable ((ρ.prod σ).reindex (Equiv.prodProdProdComm a b c d)) :=
  isSeparable_prod_pairs' hρ hσ

/-- Separability is invariant under relabelling the two registers. -/
example {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {ρ : State (Prod a b)} (e₁ : a ≃ c) (e₂ : b ≃ d) :
    IsSeparable (ρ.reindex (e₁.prodCongr e₂)) ↔ IsSeparable ρ :=
  isSeparable_reindex_iff_prodCongr e₁ e₂

/-- The closure under a plain partial trace over one whole side is false. -/
example {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Nonempty c] [Nonempty d]
    {ρ : State (Prod a b)} (hρ : ¬ IsSeparable ρ) :
    ¬ (∀ X : CMatrix (Prod (Prod a b) (Prod c d)), SubSeparable X →
        SubSeparable (QIT.partialTraceB X)) :=
  not_forall_subSeparable_partialTraceB hρ

/-- A concrete instance: a product state on two qubits is subnormalized
separable, and so is its Kronecker product with a product state on two more
qubits. -/
example (τ₁ τ₂ υ₁ υ₂ : State (Fin 2)) :
    SubSeparable (Matrix.kronecker (τ₁.prod τ₂).matrix (υ₁.prod υ₂).matrix) :=
  subSeparable_kron (subSeparable_of_isSeparable (isSeparable_prod τ₁ τ₂))
    (subSeparable_of_isSeparable (isSeparable_prod υ₁ υ₂))

end Decoupling.Converse
