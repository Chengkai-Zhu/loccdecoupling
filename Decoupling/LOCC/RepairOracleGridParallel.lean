import Decoupling.LOCC.RepairOracleGridLayout

/-! # Parallel physical execution on arbitrary tensor products

Each Bell register is allocated before its own subtree. The row or column
states can differ, and the identity holds on general matrix inputs of product
form, including unnormalized inputs.
-/

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] {k t : ℕ}

private def gridSupply (a c : Type) (k : ℕ) :
    (a × c) × BellHalf k ≃ (a × BellHalf k) × c where
  toFun u := ((u.1.1,u.2),u.1.2)
  invFun u := ((u.1.1,u.2),u.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem gridIdleRight (c d : Type) [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] {F : Channel (a × b) (a × b)} (h : BellRealizable k F) :
    ∃ G : Channel ((a × c) × (b × d)) ((a × c) × (b × d)), BellRealizable k G ∧
      ∀ (M : CMatrix (a × b)) (N : CMatrix (c × d)),
        G.map (localPair M N) = localPair (F.map M) N := by
  obtain ⟨P,hp,he⟩ := h
  let R := (P.withIdle c d).reindex (gridSupply a c k) (gridSupply b d k)
    (Equiv.refl _) (Equiv.refl _)
  have hr : R.maxBellCost ≤ k := by
    unfold R
    rw [MultiRoundLOCC.reindex_maxBellCost, MultiRoundLOCC.withIdle_maxBellCost]
    exact hp
  refine ⟨_, BellRealizable.effective R hr, ?_⟩
  intro M N
  have hl : (Channel.reindex ((gridSupply a c k).prodCongr (gridSupply b d k))).map
      ((appendBellResource k).map (localPair M N)) =
      localPair ((appendBellResource k).map M) N := by
    ext i j
    rw [reindex_map_apply, appendBellResource_apply, localPair, Matrix.of_apply,
      localPair, Matrix.of_apply, appendBellResource_apply]
    exact mul_right_comm _ _ _
  change R.realization.map ((appendBellResource k).map _) = _
  unfold R
  rw [MultiRoundLOCC.reindex_realization_map, LinearMap.comp_apply, LinearMap.comp_apply,
    hl, MultiRoundLOCC.withIdle_localPair, he]
  ext i j
  rw [reindex_map_apply]
  rfl

private theorem gridSwap (M : CMatrix (a × b)) (N : CMatrix (c × d)) :
    ((Channel.reindex (Equiv.prodComm a c)).prod (Channel.reindex (Equiv.prodComm b d))).map
      (localPair M N) = localPair N M := by
  rw [reindex_prod_eq_prodCongr]
  ext i j
  rw [reindex_map_apply]
  exact mul_comm _ _

/-- The physical cost of executing two independent data channels adds. -/
theorem oracleGridPair {F : Channel (a × b) (a × b)} {H : Channel (c × d) (c × d)}
    (hf : BellRealizable k F) (hh : BellRealizable t H) :
    ∃ G : Channel ((a × c) × (b × d)) ((a × c) × (b × d)), BellRealizable (k+t) G ∧
      ∀ (M : CMatrix (a × b)) (N : CMatrix (c × d)),
        G.map (localPair M N) = localPair (F.map M) (H.map N) := by
  obtain ⟨U, hu, eu⟩ := gridIdleRight c d hf
  obtain ⟨V, hv, ev⟩ := gridIdleRight a b hh
  have hs := ((hu.thenChannel (BellRealizable.localChannels
      (Channel.reindex (Equiv.prodComm a c)) (Channel.reindex (Equiv.prodComm b d)))).thenChannel
    hv).thenChannel (BellRealizable.localChannels (Channel.reindex (Equiv.prodComm c a))
      (Channel.reindex (Equiv.prodComm d b)))
  rw [Nat.add_zero, Nat.add_zero] at hs
  refine ⟨_,hs,?_⟩
  intro M N
  simp only [Channel.comp, LinearMap.comp_apply, eu, gridSwap, ev]

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
private theorem gridSplit {n : ℕ} (Y : Fin (n+1) → CMatrix (a × b)) :
    RepairRankCut.tensor Y =
      localPair (Y 0) (RepairRankCut.tensor (fun i : Fin n ↦ Y i.succ)) := by
  ext i j
  unfold RepairRankCut.tensor
  rw [Fin.prod_univ_succ]
  rfl

/-- Parallel execution on an arbitrary list of matrices, allowing zero copies. -/
theorem oracleGridParallel {F : Channel (a × b) (a × b)} (hf : BellRealizable k F) (n : ℕ) :
    ∃ G : Channel (TensorPower a n × TensorPower b n) (TensorPower a n × TensorPower b n),
      BellRealizable (n*k) G ∧ ∀ Y : Fin n → CMatrix (a × b),
        G.map (RepairRankCut.tensor Y) = RepairRankCut.tensor (fun i ↦ F.map (Y i)) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    refine ⟨_, BellRealizable.localChannels (Channel.reindex (Equiv.refl _))
      (Channel.reindex (Equiv.refl _)), ?_⟩
    intro Y
    rw [reindex_prod_eq_prodCongr]
    ext i j
    rw [reindex_map_apply]
    simp [RepairRankCut.tensor]
  | succ n ih =>
    obtain ⟨U, hu, eu⟩ := ih
    obtain ⟨G, hg, eg⟩ := oracleGridPair hf hu
    rw [Nat.succ_mul, Nat.add_comm (n*k) k]
    refine ⟨G, hg, ?_⟩
    intro Y
    rw [gridSplit, gridSplit (fun i ↦ F.map (Y i))]
    exact (eg (Y 0) (RepairRankCut.tensor (fun i : Fin n ↦ Y i.succ))).trans
      (congrArg (localPair (F.map (Y 0))) (eu _))

end
end Decoupling.LOCC
