import Decoupling.LOCC.ConversionPhysical

/-! The comparison state for one recursive column step. -/
open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

variable {n : ℕ}

def rowParts (ω : State (TensorPower a (n+1) × TensorPower b (n+1))) :
    State ((TensorPower a n × TensorPower b n) × (a × b)) :=
  ω.reindex (((swapFactorsEquiv a (TensorPower a n) b (TensorPower b n))).trans
    (Equiv.prodComm _ _))

private def atPair (a : Type) [DecidableEq a] (i : Fin (n+1)) :
    TensorPower a (n+1) ≃ a × TensorPower a n :=
  (permEquiv (a := a) (n+1) (Equiv.swap i 0)).trans (tensorPowerHeadEquiv a n)

omit [Fintype a] in
private theorem read_atPair (i j : Fin (n+1)) (u : a) (z : TensorPower a n) :
    tensorPowerEquiv (n+1) ((atPair a i).symm (u,z)) j =
      (Fin.cons u (tensorPowerEquiv n z) : Fin (n+1) → a) (Equiv.swap i 0 j) := by
  unfold atPair
  change tensorPowerEquiv (n+1) ((permEquiv (n+1) (Equiv.swap i 0)).symm
    ((tensorPowerHeadEquiv a n).symm (u,z))) j = _
  rw [← permEquiv_symm, tensorPowerEquiv_permEquiv]
  simp

omit [Fintype a] in
private theorem atPair_zero (u : a) (z : TensorPower a n) :
    (atPair a 0).symm (u,z) = (u,z) := by
  apply (tensorPowerEquiv (a := a) (n+1)).injective
  funext j
  rw [read_atPair]
  simp
  rfl

omit [Fintype a] in
private theorem atPair_next (i : Fin (n+1)) (u v : a) (z : TensorPower a n) :
    (atPair a i.succ).symm (u, (atPair a i).symm (v,z)) =
      (v, (atPair a i).symm (u,z)) := by
  apply (tensorPowerEquiv (a := a) (n+2)).injective
  funext j
  rw [read_atPair]
  cases j using Fin.cases with
  | zero => simp [read_atPair]
  | succ j =>
    by_cases h : j = i
    · subst j
      simp [read_atPair]
    · have h' : Equiv.swap i 0 j ≠ 0 := by
        exact fun hj ↦ h ((Equiv.swap i 0).injective
          (hj.trans (Equiv.swap_apply_left i 0).symm))
      rw [Equiv.swap_apply_of_ne_of_ne (by simpa using h) (Fin.succ_ne_zero _)]
      simp only [Fin.cons_succ, tensorPowerEquiv_succ_succ, read_atPair]
      generalize Equiv.swap i 0 j = l at *
      cases l using Fin.cases with
      | zero => contradiction
      | succ l => simp

private theorem pair_entry (i : Fin (n+1))
    (ω : State (TensorPower a (n+1) × TensorPower b (n+1))) (u v : a × b) :
    (pairMarginal a b i ω).matrix u v =
      ∑ z : TensorPower a n × TensorPower b n, ω.matrix
        ((atPair a i).symm (u.1,z.1), (atPair b i).symm (u.2,z.2))
        ((atPair a i).symm (v.1,z.1), (atPair b i).symm (v.2,z.2)) := by
  rw [pairMarginal_succ_matrix, Fintype.sum_prod_type]
  rfl

theorem rowParts_head (ω : State (TensorPower a (n+1) × TensorPower b (n+1))) :
    (rowParts ω).marginalB = pairMarginal a b 0 ω := by
  apply State.ext
  ext u v
  rw [pair_entry]
  simp only [atPair_zero]
  rfl

theorem rowParts_tail (ω : State (TensorPower a (n+1) × TensorPower b (n+1))) (i : Fin n) :
    pairMarginal a b i (rowParts ω).marginalA = pairMarginal a b i.succ ω := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    apply State.ext
    ext u v
    rw [pair_entry, pair_entry]
    let E := ((swapFactorsEquiv (TensorPower a n) (TensorPower b n) a b).trans
      ((Equiv.prodComm _ _).prodCongr (Equiv.prodComm _ _))).trans
      ((atPair a i).symm.prodCongr (atPair b i).symm)
    rw [← Equiv.sum_comp E]
    conv_rhs => rw [Fintype.sum_prod_type]
    simp only [E, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
      Equiv.prodComm_apply, swapFactorsEquiv, Equiv.coe_fn_mk, Prod.swap, atPair_next]
    rfl

end
end Decoupling.LOCC
