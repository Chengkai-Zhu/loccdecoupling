import Decoupling.LOCC.ConversionSteps

/-! A correlated output and a fresh block. Only the catalyst marginal enters
the next application. The previous block is retained as an idle register. -/
open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

namespace CatalystLayout

theorem idle_marginals (P : MultiRoundLOCC a b c d)
    (Ω : State ((a × x) × (b × y))) :
    let W := Ω.reindex (swapFactorsEquiv a b x y).symm
    let V := ((P.withIdle x y).realization.applyState Ω).reindex
      (swapFactorsEquiv c d x y).symm
    V.marginalA = P.realization.applyState W.marginalA ∧ V.marginalB = W.marginalB := by
  intro W V
  have he : V = (P.realization.prod (Channel.idChannel (x × y))).applyState W := by
    apply State.ext
    ext ⟨⟨i,j⟩,u,v⟩ ⟨⟨i',j'⟩,u',v'⟩
    change (P.withIdle x y).realization.map Ω.matrix ((i,u),(j,v)) ((i',u'),(j',v')) =
      MatrixMap.kron P.realization.map (Channel.idChannel (x × y)).map W.matrix
        ((i,j),(u,v)) ((i',j'),(u',v'))
    rw [MultiRoundLOCC.withIdle_realization_map, MatrixMap.kron_idChannel_apply_slice]
    erw [Matrix.submatrix_apply, MatrixMap.kron_idChannel_apply_slice,
      MatrixMap.kron_idChannel_apply_slice]
    rfl
  rw [he, State.marginalA_applyState_prod_id, State.marginalB_applyState_prod_id]
  exact ⟨rfl,rfl⟩

/-- Move the fresh data to the catalyst and set aside the first output. -/
def rotate (a c x : Type) : (a × c) × x ≃ (x × c) × a where
  toFun z := ((z.2,z.1.2),z.1.1)
  invFun z := ((z.2,z.1.2),z.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem fresh_marginals (Ω : State ((a × c) × (b × d))) (ξ : State (x × y)) :
    let W := Ω.reindex (swapFactorsEquiv a b c d).symm
    let V := ((bipartiteProd Ω ξ).reindex
      ((rotate a c x).prodCongr (rotate b d y))).reindex
        (swapFactorsEquiv (x × c) (y × d) a b).symm
    V.marginalA = bipartiteProd ξ W.marginalB ∧ V.marginalB = W.marginalA := by
  intro W V
  constructor
  · apply State.ext
    ext ⟨⟨i,u⟩,j,v⟩ ⟨⟨i',u'⟩,j',v'⟩
    change (∑ z : a × b, W.matrix (z,(u,v)) (z,(u',v')) * ξ.matrix (i,j) (i',j')) =
      ξ.matrix (i,j) (i',j') * (∑ z : a × b, W.matrix (z,(u,v)) (z,(u',v')))
    rw [← Finset.sum_mul, mul_comm]
  · apply State.ext
    ext i j
    change (∑ z : (x × c) × (y × d),
      W.matrix (i,(z.1.2,z.2.2)) (j,(z.1.2,z.2.2)) *
        ξ.matrix (z.1.1,z.2.1) (z.1.1,z.2.1)) = ∑ u : c × d, W.matrix (i,u) (j,u)
    rw [← Equiv.sum_comp (swapFactorsEquiv x y c d), Fintype.sum_prod_type, Finset.sum_comm]
    have hξ : ∑ z, ξ.matrix z z = 1 := ξ.trace_eq_one
    apply Finset.sum_congr rfl
    intro u _
    change (∑ z, W.matrix (i,u) (j,u) * ξ.matrix z z) = _
    rw [← Finset.mul_sum, hξ, mul_one]

end CatalystLayout
end
end Decoupling.LOCC
