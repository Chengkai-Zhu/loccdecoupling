import Decoupling.LOCC.ConversionColumnProtocol

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example (μ : State (a × b))
    (ω : State (TensorPower a 2 × TensorPower b 2))
    (hω : ∀ i : Fin 2, pairMarginal a b i ω = μ)
    (P : MultiRoundLOCC (TensorPower a t × BellHalf k) (TensorPower b t × BellHalf k)
      (TensorPower a t) (TensorPower b t)) :
    ConversionStep k (protocolError k P (μ.tensorPowerBipartite t))
      (ω.tensorPowerBipartite t) (μ.tensorPowerBipartite (2*t)) := by
  simpa using conversionColumnProtocol μ P le_rfl (q := 2) (by decide) ω hω
#print axioms singleColumn
#print axioms conversionColumnProtocol
#print axioms conversionColumns_of_eqFree
end
end Decoupling.LOCC
