import Decoupling.LOCC.RepairRankPolynomial

/-! Regression checks for product expansions and rank-sensitive filters. -/

open QIT Matrix
open scoped Kronecker
namespace Decoupling.LOCC.OpRankLE

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

-- An arbitrary two-site operator is charged only for Alice's dimension.
example (T : CMatrix (Fin 2 × b)) : OpRankLE T 4 := by
  simpa using card_sq T

-- A local product never increases the Schmidt rank of a vector.
example (F : CMatrix a) (G : CMatrix b) (v : a × b → ℂ) :
    schmidtRank ((F ⊗ₖ G) *ᵥ v) ≤ schmidtRank v := by
  simpa using (product F G).schmidtRank_mulVec v

-- Sparse truncation: keeping just the base product needs no error budget.
example {m r d : ℕ} (A B : Fin m → CMatrix (a × b))
    (hB : ∀ i, OpRankLE (B i) r) (hD : ∀ i, OpRankLE (A i - B i) d)
    (hr : 1 ≤ r) (hd : 1 ≤ d) :
    OpRankLE (RepairRankCut.cut A B 0) (2^m * r^m) := by
  simpa using cut A B 0 hB hD hr hd

#print axioms Decoupling.LOCC.OpRankLE
#print axioms Decoupling.LOCC.OpRankLE.of_sum
#print axioms Decoupling.LOCC.OpRankLE.product
#print axioms Decoupling.LOCC.OpRankLE.one
#print axioms Decoupling.LOCC.OpRankLE.zero
#print axioms Decoupling.LOCC.OpRankLE.mono
#print axioms Decoupling.LOCC.OpRankLE.add
#print axioms Decoupling.LOCC.OpRankLE.smul
#print axioms Decoupling.LOCC.OpRankLE.real_smul
#print axioms Decoupling.LOCC.OpRankLE.sub
#print axioms Decoupling.LOCC.OpRankLE.adjoint
#print axioms Decoupling.LOCC.OpRankLE.sum
#print axioms Decoupling.LOCC.OpRankLE.sum_le
#print axioms Decoupling.LOCC.OpRankLE.card_sq
#print axioms Decoupling.LOCC.OpRankLE.mul
#print axioms Decoupling.LOCC.OpRankLE.pow
#print axioms Decoupling.LOCC.OpRankLE.schmidtRank_mulVec
#print axioms Decoupling.LOCC.OpRankLE.tensor
#print axioms Decoupling.LOCC.OpRankLE.tensor_const
#print axioms Decoupling.LOCC.OpRankLE.cut
#print axioms Decoupling.LOCC.OpRankLE.tensor_site
#print axioms Decoupling.LOCC.OpRankLE.aeval
#print axioms Decoupling.LOCC.OpRankLE.aeval_sum_compl
#print axioms Decoupling.LOCC.OpRankLE.aeval_sum_compl_pow

end Decoupling.LOCC.OpRankLE
