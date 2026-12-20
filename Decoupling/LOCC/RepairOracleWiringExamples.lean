import Decoupling.LOCC.RepairOracleWiring

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example (e : a × b ≃ c × d) (h : OracleLink k e)
    (U : CMatrix c) (hU : U ∈ Matrix.unitaryGroup c ℂ) :
    BellRealizable (2*k) (unitaryChannel _ (oraclePortUnitary e hU)) := h.run hU
#print axioms OracleLink.relabel
#print axioms OracleLink.trans
#print axioms oracleUnitaryProd
#print axioms oraclePortUnitary
#print axioms OracleLink.run
end
end Decoupling.LOCC
