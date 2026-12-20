import Decoupling.LOCC.MixedRepairMarginal

open QIT
namespace Decoupling.LOCC

variable {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
  {σ : State (c × d)} {m q : ℕ} {ε : ℝ}

example (h : MixedMarginalBlock σ m q ε) :
    MixedMarginalBlock σ (m*10) (q*10) ε := h.repeatBlock 10

#print axioms MixedMarginalBlock.of_protocol
#print axioms MixedMarginalBlock.append
#print axioms MixedMarginalBlock.teleport
#print axioms MixedMarginalBlock.repeatBlock
#print axioms MixedMarginalBlock.preparation
#print axioms MixedMarginalBlock.tile

end Decoupling.LOCC
