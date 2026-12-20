import Decoupling.LOCC.ConversionRow
import Decoupling.LOCC.ConversionTensor

open Decoupling.Converse
open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

variable {n : ℕ}

/-- One group is the unprocessed row tail, the other is its first pair. -/
def groupedRows (ω : State (TensorPower a (n+1) × TensorPower b (n+1))) (N : ℕ) :
    State ((TensorPower (TensorPower a n) N × TensorPower (TensorPower b n) N) ×
      (TensorPower a N × TensorPower b N)) :=
  ((rowParts ω).tensorPowerBipartite N).reindex
    ((tensorPowerProdEquiv _ _ N).prodCongr (tensorPowerProdEquiv _ _ N))

theorem groupedRows_tail (ω : State (TensorPower a (n+1) × TensorPower b (n+1))) (N : ℕ) :
    (groupedRows ω N).marginalA = (rowParts ω).marginalA.tensorPowerBipartite N := by
  rw [groupedRows, State.marginalA_reindex_prodCongr, State.tensorPowerBipartite_marginalA]
  rfl

theorem groupedRows_head (ω : State (TensorPower a (n+1) × TensorPower b (n+1))) (N : ℕ) :
    (groupedRows ω N).marginalB = (pairMarginal a b 0 ω).tensorPowerBipartite N := by
  rw [← rowParts_head]
  unfold groupedRows
  rw [show ∀ {u v w z : Type} [Fintype u] [DecidableEq u] [Fintype v] [DecidableEq v]
      [Fintype w] [DecidableEq w] [Fintype z] [DecidableEq z] (ρ : State (u × v))
      (A : u ≃ w) (B : v ≃ z),
      (ρ.reindex (A.prodCongr B)).marginalB = ρ.marginalB.reindex B from ?_,
    State.tensorPowerBipartite_marginalB]
  · rfl
  intro u v w z _ _ _ _ _ _ _ _ ρ A B
  apply State.ext
  ext i j
  simp [State.marginalB, State.reindex, partialTraceA]
  apply Fintype.sum_equiv A.symm
  intro _
  rfl

def collectColumn (a : Type) (n N : ℕ) :
    TensorPower (TensorPower a (n+1)) N ≃ TensorPower (TensorPower a n) N × TensorPower a N :=
  (tensorPowerProdEquiv a (TensorPower a n) N).trans (Equiv.prodComm _ _)

/-- This regrouping is implemented by two local permutations. -/
theorem groupedRows_layout (ω : State (TensorPower a (n+1) × TensorPower b (n+1))) (N : ℕ) :
    (ω.tensorPowerBipartite N).reindex ((collectColumn a n N).prodCongr (collectColumn b n N)) =
      (groupedRows ω N).reindex (swapFactorsEquiv _ _ _ _) := by
  apply State.ext
  ext ⟨⟨s,i⟩,t,j⟩ ⟨⟨s',i'⟩,t',j'⟩
  simp only [groupedRows, State.reindex_matrix, Matrix.submatrix_apply,
    tensorPowerBipartite_matrix_apply]
  apply Finset.prod_congr rfl
  intro l _
  change ω.matrix
    (tensorPowerEquiv N ((tensorPowerProdEquiv _ _ N).symm (i,s)) l,
      tensorPowerEquiv N ((tensorPowerProdEquiv _ _ N).symm (j,t)) l)
    (tensorPowerEquiv N ((tensorPowerProdEquiv _ _ N).symm (i',s')) l,
      tensorPowerEquiv N ((tensorPowerProdEquiv _ _ N).symm (j',t')) l) =
    (rowParts ω).matrix
    (tensorPowerEquiv N ((tensorPowerProdEquiv _ _ N).symm (s,t)) l,
      tensorPowerEquiv N ((tensorPowerProdEquiv _ _ N).symm (i,j)) l)
    (tensorPowerEquiv N ((tensorPowerProdEquiv _ _ N).symm (s',t')) l,
      tensorPowerEquiv N ((tensorPowerProdEquiv _ _ N).symm (i',j')) l)
  erw [tensorPowerEquiv_prodEquiv_symm N (i,s), tensorPowerEquiv_prodEquiv_symm N (j,t),
    tensorPowerEquiv_prodEquiv_symm N (i',s'), tensorPowerEquiv_prodEquiv_symm N (j',t')]
  simp only [tensorPowerEquiv_prodEquiv_symm]
  rfl

end
end Decoupling.LOCC
