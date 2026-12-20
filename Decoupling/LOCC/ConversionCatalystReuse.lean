import Decoupling.LOCC.ConversionCatalystLayout
import Decoupling.LOCC.ConversionAppend
import Decoupling.LOCC.MixedRepairAmortization

/-! Reuse a single catalyst, including arbitrary correlations with old outputs.
The terminal case discards it locally. No approximation enters this induction. -/
open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

namespace CatalystLayout

def feed (a x : Type) [Fintype a] [DecidableEq a] (m n : ℕ) :
    TensorPower a (n+m) × x ≃ ((TensorPower a m × BellHalf 0) × x) × TensorPower a n where
  toFun z := ((((TensorPower.takeDropEquiv a n m z.1).2,PUnit.unit),z.2),
    (TensorPower.takeDropEquiv a n m z.1).1)
  invFun z := ((TensorPower.takeDropEquiv a n m).symm (z.2,z.1.1.1),z.1.2)
  left_inv z := by simp
  right_inv z := by simp; rfl

variable {m n q : ℕ}

theorem feed_state (ρ : State (a × b)) (κ : State (x × y)) :
    (bipartiteProd (ρ.tensorPowerBipartite (n+m)) κ).reindex
      ((feed a x m n).prodCongr (feed b y m n)) =
    bipartiteProd (catalyticInput ρ κ (m := m)) (ρ.tensorPowerBipartite n) := by
  rw [← bipartiteProd_join ρ n m]
  apply State.ext
  ext ⟨⟨⟨⟨i,r⟩,u⟩,s⟩,⟨⟨j,t⟩,v⟩,w⟩ ⟨⟨⟨⟨i',r'⟩,u'⟩,s'⟩,⟨⟨j',t'⟩,v'⟩,w'⟩
  simp only [bipartiteProd, State.reindex_matrix, Matrix.submatrix_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map, feed, Equiv.coe_fn_symm_mk, swapFactorsEquiv,
    Equiv.symm_symm, Equiv.apply_symm_apply, State.prod, Matrix.kronecker,
    Matrix.kroneckerMap_apply]
  change (ρ.tensorPowerBipartite n).matrix (s,w) (s',w') *
      (ρ.tensorPowerBipartite m).matrix (i,j) (i',j') * κ.matrix (u,v) (u',v') =
    ((appendBellResource 0).map (ρ.tensorPowerBipartite m).matrix
      ((i,r),(j,t)) ((i',r'),(j',t')) * κ.matrix (u,v) (u',v')) *
        (ρ.tensorPowerBipartite n).matrix (s,w) (s',w')
  rw [appendBellResource_apply]
  have hunit : (bellResource 0).matrix (r,t) (r',t') = 1 := rfl
  rw [hunit, mul_one, mul_assoc, mul_comm]

/-- Run one block, then expose only the fresh copies and returned catalyst
to the continuation. The finished output remains in an idle register. -/
theorem prepend (ρ : State (a × b)) (κ : State (x × y))
    (P : MultiRoundLOCC ((TensorPower a m × BellHalf 0) × x)
      ((TensorPower b m × BellHalf 0) × y) (TensorPower c q × x) (TensorPower d q × y))
    (n : ℕ) :
    let Ω := P.realization.applyState (catalyticInput ρ κ (m := m))
    ∃ T : MultiRoundLOCC (TensorPower a (n+m) × x) (TensorPower b (n+m) × y)
        ((TensorPower a n × x) × TensorPower c q) ((TensorPower b n × y) × TensorPower d q),
      let V := (T.realization.applyState (bipartiteProd (ρ.tensorPowerBipartite (n+m)) κ)).reindex
        (swapFactorsEquiv _ _ _ _).symm
      V.marginalA = bipartiteProd (ρ.tensorPowerBipartite n) (catalyticCatalyst Ω) ∧
      V.marginalB = catalyticOutputs Ω := by
  intro Ω
  let A := rotate (TensorPower c q) x (TensorPower a n)
  let B := rotate (TensorPower d q) y (TensorPower b n)
  let T := (P.withIdle (TensorPower a n) (TensorPower b n)).reindex
    (feed a x m n) (feed b y m n) A B
  refine ⟨T, ?_⟩
  have he : T.realization.applyState (bipartiteProd (ρ.tensorPowerBipartite (n+m)) κ) =
      (bipartiteProd Ω (ρ.tensorPowerBipartite n)).reindex (A.prodCongr B) := by
    apply State.ext
    change T.realization.map _ = _
    unfold T
    rw [MultiRoundLOCC.reindex_realization_map, LinearMap.comp_apply, LinearMap.comp_apply]
    have hs := congrArg State.matrix (feed_state (m := m) (n := n) ρ κ)
    rw [← Channel.reindex_applyState] at hs
    change (Channel.reindex _).map _ = localPair _ _ at hs
    rw [hs, MultiRoundLOCC.withIdle_localPair]
    ext i j
    rw [reindex_map_apply]
    rfl
  rw [he]
  exact fresh_marginals Ω (ρ.tensorPowerBipartite n)

end CatalystLayout

/-- One exact marginal return suffices to run the fixed tree on arbitrarily
many fresh blocks. Earlier outputs are never assumed independent. -/
theorem mixedCatalystReuse (ρ : State (a × b)) (σ : State (c × d)) :
    MixedCatalystReuse ρ σ := by
  intro m q i j κ P Ω hret k
  have hε := marginalError_nonneg σ (catalyticOutputs Ω)
  suffices ∀ t : ℕ, ∃ T : MultiRoundLOCC (TensorPower a (m*t) × Fin i)
      (TensorPower b (m*t) × Fin j) (TensorPower c (q*t)) (TensorPower d (q*t)),
      marginalError σ (T.realization.applyState (bipartiteProd (ρ.tensorPowerBipartite (m*t)) κ)) ≤
        marginalError σ (catalyticOutputs Ω) from fun _ ↦ this k
  intro t
  induction t with
  | zero =>
    rw [Nat.mul_zero, Nat.mul_zero]
    refine ⟨.terminal (Channel.replacer State.unit) (Channel.replacer State.unit), ?_⟩
    unfold marginalError
    rw [Set.range_eq_empty, Real.sSup_empty]
    exact hε
  | succ t ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    obtain ⟨Q,hQ⟩ := ih
    obtain ⟨R,hR⟩ := CatalystLayout.prepend ρ κ P (m*t)
    let ξ := bipartiteProd (ρ.tensorPowerBipartite (m*t+m)) κ
    let ζ := R.realization.applyState ξ
    let Z := (Q.withIdle (TensorPower c q) (TensorPower d q)).realization.applyState ζ
    let A := (TensorPower.takeDropEquiv c (q*t) q).symm
    let B := (TensorPower.takeDropEquiv d (q*t) q).symm
    let T := (R.seq' (Q.withIdle (TensorPower c q) (TensorPower d q))).seq'
      (.terminal (Channel.reindex A) (Channel.reindex B))
    refine ⟨T, ?_⟩
    have he : T.realization.applyState ξ = Z.reindex (A.prodCongr B) := by
      apply State.ext
      change T.realization.map ξ.matrix = _
      unfold T
      rw [MultiRoundLOCC.seq'_realization_map, LinearMap.comp_apply,
        MultiRoundLOCC.seq'_realization_map, LinearMap.comp_apply]
      change ((Channel.reindex A).prod (Channel.reindex B)).map Z.matrix = _
      rw [reindex_prod_eq_prodCongr]
      exact congrArg State.matrix (Channel.reindex_applyState _ _)
    have hA : (ζ.reindex (swapFactorsEquiv _ _ _ _).symm).marginalA =
        bipartiteProd (ρ.tensorPowerBipartite (m*t)) κ :=
      hR.1.trans (congrArg (bipartiteProd _) hret)
    have hB : (ζ.reindex (swapFactorsEquiv _ _ _ _).symm).marginalB = catalyticOutputs Ω := hR.2
    have hz := CatalystLayout.idle_marginals Q ζ
    rw [he]
    apply marginalError_append_le σ Z hε
    · unfold Z
      rw [hz.1, hA]
      exact hQ
    · unfold Z
      rw [hz.2, hB]

/-- Amortization needs no decoupling or external repair result. -/
theorem conversionRateCatalyticMarginal_le_of_distillable (ρ : State (a × b))
    (σ : State (c × d)) (hED : 0 < distillableEntanglement ρ) :
    conversionRateCatalyticMarginal ρ σ ≤ conversionRateMarginal ρ σ :=
  (mixedCatalystReuse ρ σ).rate_le hED

end
end Decoupling.LOCC
