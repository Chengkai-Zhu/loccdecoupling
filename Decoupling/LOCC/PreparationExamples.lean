import Decoupling.LOCC.Preparation

open scoped BigOperators ComplexOrder MatrixOrder

open QIT

namespace Decoupling.LOCC

noncomputable section

example {a r : Type} [Fintype a] [DecidableEq a]
    [Fintype r] [DecidableEq r] (ρ : State a) (τ : State (Prod r a)) :
    extensionError (Channel.replacer ρ) ρ τ = 0 := by
  exact extensionError_replacer ρ τ

example {a : Type} [Fintype a] [DecidableEq a] (ρ : State a) :
    canonicalPurificationError (Channel.replacer ρ) ρ = 0 := by
  exact canonicalPurificationError_replacer ρ

example {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b))
    (hP : effectiveChannel budget P = Channel.replacer ρ) :
    protocolError budget P ρ = 0 := by
  exact protocolError_eq_zero_of_effectiveChannel_eq_replacer budget P ρ hP

example {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ) (ρ : State (Prod a b))
    (h : ∃ P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b,
      effectiveChannel budget P = Channel.replacer ρ) :
    operationalError budget ρ = 0 := by
  exact operationalError_eq_zero_of_exists_exactPreparation budget ρ h

example {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (σ : State c) (ξ : State d)
    (τ : State (Prod a b)) :
    ((Channel.replacer σ).prod (Channel.replacer ξ)).applyState τ = σ.prod ξ := by
  exact replacer_prod_applyState σ ξ τ

example {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ) (σ : State a) (ξ : State b)
    (τ : State (Prod a b)) :
    (effectiveChannel budget (productPreparationProtocol budget σ ξ)).applyState τ =
      σ.prod ξ := by
  exact productPreparationProtocol_effectiveChannel_applyState budget σ ξ τ

example {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ) (σ : State a) (ξ : State b) :
    protocolError budget (productPreparationProtocol budget σ ξ) (σ.prod ξ) = 0 := by
  exact productPreparationProtocol_protocolError budget σ ξ

example {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (σ : State a) (ξ : State b) :
    operationalError 0 (σ.prod ξ) = 0 := by
  exact operationalError_product_zero σ ξ

example {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (n : ℕ) (σ : State a) (ξ : State b) :
    iidOperationalError n 0 (σ.prod ξ) = 0 := by
  exact iidOperationalError_product_zero n σ ξ

end

end Decoupling.LOCC
