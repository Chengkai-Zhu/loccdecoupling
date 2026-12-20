import Decoupling.LOCC.ConversionColumnFamily

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example {m : ℕ} (ρ : State (a × b)) (σ : State (c × d))
    (h : ConversionStep 0 0 (ρ.tensorPowerBipartite m) σ) :
    ConversionStep 0 0 (ρ.tensorPowerBipartite (m*2)) (σ.tensorPowerBipartite 2) :=
  h.repeatBlock 2
#print axioms ConversionStep.repeatBlock
#print axioms conversion_column_exp
#print axioms conversionColumnFamily
end
end Decoupling.LOCC
