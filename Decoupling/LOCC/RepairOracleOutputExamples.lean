import Decoupling.LOCC.RepairOracleOutput

open QIT Matrix
open scoped ComplexOrder

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example {M X : CMatrix ((c × a) × b)} {Q : CMatrix (a × b)}
    {U R : CMatrix c} (h : OracleAction M Q U) (ρ : State (a × b)) (hz : Q * ρ.matrix = ρ.matrix)
    (hx : ∀ i j, oracleBlock X i j = R i j • ρ.matrix) (i j : c) :
    oracleBlock (M * X * Mᴴ) i j = (U * R * Uᴴ) i j • ρ.matrix :=
  h.conj hz ρ.pos.isHermitian hx i j
#print axioms OracleAction.left
#print axioms OracleAction.apply_left
#print axioms oracleBlock_adjoint
#print axioms OracleAction.cross
#print axioms OracleAction.conj
end
end Decoupling.LOCC
