import Decoupling.LOCC.ExactReplacementBlock

/-!
# Regression examples for block repetitions and the exact Bell budget bound

Checks for the relabelling and block-submultiplicativity lemmas
(`reindex_prod_eq_prodCongr`, `schmidtNumber_reindex_prodCongr_le`,
`tensorPowerBipartite_add_reindex`,
`schmidtNumber_tensorPowerBipartite_mul_le`), the zeroth-power normalization
(`schmidtNumber_tensorPowerBipartite_zero`), the block ceiling
(`schmidtNumber_tensorPowerBipartite_le_two_pow_div_mul`), and the final
entanglement-cost bounds
(`entanglementCost_le_ceilLog2_schmidtNumber_div`,
`n_mul_entanglementCost_le_exactBellBudget`).  Axiom footprints of the main
results are printed at the end.
-/

open scoped BigOperators ComplexOrder MatrixOrder NNReal ENNReal Topology

open QIT

namespace Decoupling.LOCC

namespace ExactReplacementBlockExamples

noncomputable section

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) :
    schmidtNumber (ρ.tensorPowerBipartite 0) = 1 :=
  schmidtNumber_tensorPowerBipartite_zero ρ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (m k : ℕ) :
    schmidtNumber (ρ.tensorPowerBipartite (m + k)) ≤
      schmidtNumber (ρ.tensorPowerBipartite m) *
        schmidtNumber (ρ.tensorPowerBipartite k) :=
  schmidtNumber_tensorPowerBipartite_add_le ρ m k

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (n q : ℕ) :
    schmidtNumber (ρ.tensorPowerBipartite (q * n)) ≤
      (schmidtNumber (ρ.tensorPowerBipartite n)) ^ q :=
  schmidtNumber_tensorPowerBipartite_mul_le ρ n q

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (n N : ℕ) (hn : 1 ≤ n) :
    schmidtNumber (ρ.tensorPowerBipartite N) ≤
      2 ^ ((N / n) * ceilLog2 (schmidtNumber (ρ.tensorPowerBipartite n)) +
           ceilLog2 (schmidtNumber (ρ.tensorPowerBipartite (N % n)))) :=
  schmidtNumber_tensorPowerBipartite_le_two_pow_div_mul ρ n N hn

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (n : ℕ) (hn : 1 ≤ n) :
    entanglementCost ρ ≤
      (ceilLog2 (schmidtNumber (ρ.tensorPowerBipartite n)) : ℝ≥0∞) / (n : ℝ≥0∞) :=
  entanglementCost_le_ceilLog2_schmidtNumber_div ρ n hn

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (n : ℕ) (hn : 1 ≤ n)
    (hprod : HasProductVectorInSupport ρ) :
    (n : ℝ≥0∞) * entanglementCost ρ ≤ (exactBellBudget ρ n : ℝ≥0∞) :=
  n_mul_entanglementCost_le_exactBellBudget ρ n hn hprod

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (eA : a ≃ a) (eB : b ≃ b) :
    (Channel.reindex eA).prod (Channel.reindex eB) =
      Channel.reindex (Equiv.prodCongr eA eB) :=
  reindex_prod_eq_prodCongr eA eB

#print axioms Decoupling.LOCC.reindex_prod_eq_prodCongr
#print axioms Decoupling.LOCC.schmidtNumber_reindex_prodCongr_le
#print axioms Decoupling.LOCC.tensorPowerBipartite_add_reindex
#print axioms Decoupling.LOCC.schmidtNumber_tensorPowerBipartite_add_le
#print axioms Decoupling.LOCC.schmidtNumber_tensorPowerBipartite_zero
#print axioms Decoupling.LOCC.schmidtNumber_tensorPowerBipartite_mul_le
#print axioms Decoupling.LOCC.schmidtNumber_tensorPowerBipartite_le_two_pow_div_mul
#print axioms Decoupling.LOCC.entanglementCost_le_ceilLog2_schmidtNumber_div
#print axioms Decoupling.LOCC.n_mul_entanglementCost_le_ceilLog2_schmidtNumber
#print axioms Decoupling.LOCC.entanglementCost_le_exactBellBudget_div
#print axioms Decoupling.LOCC.n_mul_entanglementCost_le_exactBellBudget
#print axioms Decoupling.LOCC.exists_effectiveChannel_replacer_exactBellBudget

end

end ExactReplacementBlockExamples

end Decoupling.LOCC
