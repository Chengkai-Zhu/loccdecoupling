import Decoupling.LOCC.ReliabilityWinterRank

open QIT
namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (ρ : State (a × b)) {k : ℕ}
    (P : MultiRoundLOCC (a × BellHalf k) (b × BellHalf k) a b)
    (he : preparationError k P ρ = 0) : schmidtNumber ρ ≤ 2 ^ k := by
  obtain ⟨σ, hs, hd⟩ := preparationError_rank_witness ρ k P
  rw [he] at hd
  have heq : σ = ρ := State.ext
    (sub_eq_zero.mp ((traceNorm_eq_zero_iff _).mp (hd.antisymm (traceNorm_nonneg _))))
  exact heq ▸ hs

#print axioms preparationError_rank_witness
#print axioms entanglementCost_le_liminf_of_rank

end Decoupling.LOCC
