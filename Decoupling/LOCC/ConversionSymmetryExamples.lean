import Decoupling.LOCC.ConversionSymmetry

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example (σ : State (a × b)) (ω : State (TensorPower a 2 × TensorPower b 2)) :
    ∃ (τ : State (TensorPower a 2 × TensorPower b 2)) (μ : State (a × b)),
      ConversionStep 0 0 ω τ ∧ (∀ i : Fin 2, pairMarginal a b i τ = μ) ∧
      μ.traceNormDistance σ ≤ marginalError σ ω := conversionSymmetrize σ (by decide) ω
#print axioms pairMarginal_permute
#print axioms conversionSymmetrize
end
end Decoupling.LOCC
