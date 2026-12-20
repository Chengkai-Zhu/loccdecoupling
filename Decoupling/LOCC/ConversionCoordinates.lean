import Decoupling.LOCC.ConversionRow

/-! Pair marginals in coordinate form, for register permutations and catalyst reuse. -/
open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

variable {q : ℕ}

def pairCoord (i : Fin q) (z : TensorPower a q × TensorPower b q) : a × b :=
  (tensorPowerEquiv q z.1 i, tensorPowerEquiv q z.2 i)

def pairWrite (i : Fin q) (z : TensorPower a q × TensorPower b q) (v : a × b) :
    TensorPower a q × TensorPower b q :=
  ((tensorPowerEquiv q).symm (Function.update (tensorPowerEquiv q z.1) i v.1),
    (tensorPowerEquiv q).symm (Function.update (tensorPowerEquiv q z.2) i v.2))

omit [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] in
theorem pairCoord_write (i j : Fin q) (z : TensorPower a q × TensorPower b q) (v : a × b) :
    pairCoord j (pairWrite i z v) = if j = i then v else pairCoord j z := by
  by_cases h : j = i <;> simp [pairCoord, pairWrite, h]

omit [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] in
theorem pairCoord_ext {z w : TensorPower a q × TensorPower b q}
    (h : ∀ i, pairCoord i z = pairCoord i w) : z = w :=
  Prod.ext ((tensorPowerEquiv q).injective (funext fun i ↦ congrArg Prod.fst (h i)))
    ((tensorPowerEquiv q).injective (funext fun i ↦ congrArg Prod.snd (h i)))

omit [Fintype a] [Fintype b] in
private theorem read_split {n : ℕ} (i j : Fin (n+1)) (v : a × b)
    (z : TensorPower a n × TensorPower b n) :
    pairCoord j ((pairSplitEquiv a b n i).symm ((v.1,z.1),(v.2,z.2))) =
      (Fin.cons v (fun l ↦ pairCoord l z) : Fin (n+1) → a × b) (Equiv.swap i 0 j) := by
  simp only [pairCoord, pairSplitEquiv, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map, ← permEquiv_symm, tensorPowerEquiv_permEquiv,
    tensorPowerEquiv_tensorPowerHeadEquiv_symm, Equiv.Perm.inv_def, Equiv.symm_symm]
  cases Equiv.swap i 0 j using Fin.cases <;> simp

/-- A sum over all labels, with the observed coordinate constrained and the
second label updated in that coordinate only. -/
theorem pairMarginal_coordinate (i : Fin q) (ω : State (TensorPower a q × TensorPower b q))
    (u v : a × b) :
    (pairMarginal a b i ω).matrix u v =
      ∑ z, if pairCoord i z = u then ω.matrix z (pairWrite i z v) else 0 := by
  cases q with
  | zero => exact i.elim0
  | succ n =>
    let E := (swapFactorsEquiv a b (TensorPower a n) (TensorPower b n)).trans
      (pairSplitEquiv a b n i).symm
    have he (w : a × b) (r : TensorPower a n × TensorPower b n) :
        pairCoord i (E (w,r)) = w := by
      change pairCoord i ((pairSplitEquiv a b n i).symm ((w.1,r.1),(w.2,r.2))) = _
      rw [read_split]; simp
    have hw (r : TensorPower a n × TensorPower b n) :
        pairWrite i (E (u,r)) v = E (v,r) := by
      apply pairCoord_ext
      intro j
      rw [pairCoord_write]
      split
      · next h => subst j; exact (he v r).symm
      · next h =>
        have hn : Equiv.swap i 0 j ≠ 0 := fun e ↦ h ((Equiv.swap i 0).injective
          (e.trans (Equiv.swap_apply_left i 0).symm))
        change pairCoord j ((pairSplitEquiv a b n i).symm ((u.1,r.1),(u.2,r.2))) =
          pairCoord j ((pairSplitEquiv a b n i).symm ((v.1,r.1),(v.2,r.2)))
        rw [read_split, read_split]
        generalize Equiv.swap i 0 j = l at *
        cases l using Fin.cases <;> simp_all only [Fin.cons_succ, ne_eq, not_true_eq_false]
    rw [pairMarginal_succ_matrix, ← Equiv.sum_comp E]
    conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hw]
    conv_rhs => rw [Fintype.sum_prod_type]
    rfl

end
end Decoupling.LOCC
