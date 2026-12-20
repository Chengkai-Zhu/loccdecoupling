import Decoupling.LOCC.MixedSmallNear

open QIT Matrix
open scoped ComplexOrder

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example (σ : State (a × b)) (h : σ.matrix.PosDef ∨ QIT.IsSeparable.{0,0,0} σ) :
    SchmittSutterNear σ :=
  h.elim (schmittSutterNear_posDef σ) (schmittSutterNear_separable σ)
#print axioms mixedSmallFraction
#print axioms schmittSutterNear_posDef
#print axioms mixedRepair_separable
#print axioms schmittSutterNear_separable
end
end Decoupling.LOCC
