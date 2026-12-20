import Decoupling.LOCC.BellComposition
import Decoupling.LOCC.ExactReplacementBlock
import QIT.Channels.Diamond

/-!
# Physical preprocessing for the finite control

Both laboratories split their local tensor powers and discard the last
`h` sites. They convert the retained registers to word coordinates, and Alice
appends the coherent packet without reading its label.
-/

open QIT Matrix Decoupling.LOCC

namespace Decoupling.Achievability
noncomputable section

variable {a b R : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype R] [DecidableEq R] {M : ℕ}

/-- The first block is retained on each side, in recursive tensor coordinates. -/
def retainSites (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (s h : ℕ) : Channel (TensorPower a (s+h) × TensorPower b (s+h))
      (TensorPower a s × TensorPower b s) :=
  let e := Equiv.prodCongr (TensorPower.appendEquiv a s h) (TensorPower.appendEquiv b s h)
  let A := Channel.traceOutRight (TensorPower a s) (TensorPower a h)
  let B := Channel.traceOutRight (TensorPower b s) (TensorPower b h)
  (A.prod (Channel.idChannel _)).comp
    (((Channel.idChannel _).prod B).comp (Channel.reindex e.symm))

theorem retainSites_free (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (s h : ℕ) : BellRealizable 0 (retainSites a b s h) := by
  unfold retainSites
  dsimp only
  rw [Equiv.prodCongr_symm, ← reindex_prod_eq_prodCongr]
  exact ((BellRealizable.localChannels _ _).thenChannel
    (BellRealizable.localChannels _ _)).thenChannel (BellRealizable.localChannels _ _)

private theorem discard_tail {c d : Type} [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (ρ : State (a × b)) (τ : State (c × d)) :
    let A := Channel.traceOutRight a c
    let B := Channel.traceOutRight b d
    (A.prod (Channel.idChannel b)).applyState
      (((Channel.idChannel (a × c)).prod B).applyState (bipartiteProd ρ τ)) = ρ := by
  intro A B
  apply State.ext
  ext ⟨x,y⟩ ⟨x',y'⟩
  change MatrixMap.kron A.map (Channel.idChannel b).map
    (MatrixMap.kron (Channel.idChannel (a × c)).map B.map (bipartiteProd ρ τ).matrix)
      (x,y) (x',y') = _
  rw [MatrixMap.kron_idChannel_apply_slice]
  change (∑ i, MatrixMap.kron (Channel.idChannel (a × c)).map B.map
    (bipartiteProd ρ τ).matrix ((x,i),y) ((x',i),y')) = _
  simp only [MatrixMap.kron_idChannel_left_apply_slice]
  change (∑ i : c, ∑ j : d, ρ.matrix (x,y) (x',y') * τ.matrix (i,j) (i,j)) = _
  rw [← Fintype.sum_prod_type' (fun i j ↦ ρ.matrix (x,y) (x',y') * τ.matrix (i,j) (i,j)),
    ← Finset.mul_sum]
  change ρ.matrix (x,y) (x',y') * τ.matrix.trace = _
  rw [τ.trace_eq_one, mul_one]

/-- Discarding sites preserves exactly the desired number of IID copies. -/
theorem retainSites_iid (ρ : State (a × b)) (s h : ℕ) :
    (retainSites a b s h).applyState (ρ.tensorPowerBipartite (s+h)) =
      ρ.tensorPowerBipartite s := by
  let e := Equiv.prodCongr (TensorPower.appendEquiv a s h) (TensorPower.appendEquiv b s h)
  have he : (ρ.tensorPowerBipartite (s+h)).reindex e.symm =
      bipartiteProd (ρ.tensorPowerBipartite s) (ρ.tensorPowerBipartite h) := by
    rw [← tensorPowerBipartite_add_reindex ρ s h]
    apply State.ext
    ext i j
    simp only [State.reindex_matrix, Matrix.submatrix_apply, Equiv.symm_symm, e,
      Equiv.symm_apply_apply]
  unfold retainSites
  dsimp only
  rw [Channel.applyState_comp, Channel.applyState_comp, Channel.reindex_applyState, he]
  exact discard_tail _ _

private def prependPacket (a : Type) [Fintype a] [DecidableEq a]
    (g : PureVector (Fin M)) : Channel a (Fin M × a) :=
  ((Channel.prepare (fun _ : PUnit.{1} ↦ g.state)).prod (Channel.idChannel a)).comp
    (Channel.reindex (Equiv.punitProd a).symm)

private theorem prependPacket_map (g : PureVector (Fin M)) (Z : CMatrix a)
    (i j : Fin M × a) :
    (prependPacket a g).map Z i j = g.state.matrix i.1 j.1 * Z i.2 j.2 := by
  let P := Channel.prepare (fun _ : PUnit.{1} ↦ g.state)
  change MatrixMap.kron P.map (Channel.idChannel a).map
    ((Channel.reindex (Equiv.punitProd a).symm).map Z) i j = _
  rw [MatrixMap.kron_idChannel_apply_slice]
  unfold P
  erw [Channel.prepare_map]
  simp [reindex_map_apply, mul_comm]

/-- Convert the retained pair of laboratories to words and adjoin Alice's packet. -/
def attachPacket (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (s : ℕ) (g : PureVector (Fin M)) :
    Channel (TensorPower a s × TensorPower b s) ((Fin M × (Fin s → a)) × (Fin s → b)) :=
  ((prependPacket _ g).prod (Channel.idChannel _)).comp
    (Channel.reindex (Equiv.prodCongr (tensorPowerEquiv s) (tensorPowerEquiv s)))

theorem attachPacket_map (s : ℕ) (g : PureVector (Fin M))
    (Z : CMatrix (TensorPower a s × TensorPower b s))
    (i j : (Fin M × (Fin s → a)) × (Fin s → b)) :
    (attachPacket a b s g).map Z i j = g.state.matrix i.1.1 j.1.1 *
      Z ((tensorPowerEquiv s).symm i.1.2, (tensorPowerEquiv s).symm i.2)
        ((tensorPowerEquiv s).symm j.1.2, (tensorPowerEquiv s).symm j.2) := by
  change MatrixMap.kron (prependPacket _ g).map (Channel.idChannel _).map
    ((Channel.reindex (Equiv.prodCongr (tensorPowerEquiv s) (tensorPowerEquiv s))).map Z) i j = _
  rw [MatrixMap.kron_idChannel_apply_slice]
  erw [prependPacket_map]
  rw [reindex_map_apply]
  rfl

/-- The physical preprocessing channel uses no shared entanglement. -/
def finitePre (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (s h : ℕ) (g : PureVector (Fin M)) :
    Channel (TensorPower a (s+h) × TensorPower b (s+h)) ((Fin M × (Fin s → a)) × (Fin s → b)) :=
  (attachPacket a b s g).comp (retainSites a b s h)

theorem finitePre_free (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (s h : ℕ) (g : PureVector (Fin M)) : BellRealizable 0 (finitePre a b s h g) := by
  unfold finitePre attachPacket
  rw [← reindex_prod_eq_prodCongr]
  exact (retainSites_free a b s h).thenChannel ((BellRealizable.localChannels _ _).thenChannel
    (BellRealizable.localChannels _ _))

theorem retainSites_extension (ρ : State (a × b)) (s h : ℕ)
    (σ : State (R × (TensorPower a (s+h) × TensorPower b (s+h))))
    (hσ : σ.marginalB = ρ.tensorPowerBipartite (s+h)) :
    let τ := ((Channel.idChannel R).prod (retainSites a b s h)).applyState σ
    τ.marginalA = σ.marginalA ∧ τ.marginalB = ρ.tensorPowerBipartite s := by
  refine ⟨State.marginalA_applyState_id_prod _ _, ?_⟩
  apply State.ext
  exact (MatrixMap.partialTraceA_kron_idChannel_left (retainSites a b s h).map σ.matrix).trans
    (congrArg State.matrix (show (retainSites a b s h).applyState σ.marginalB =
      ρ.tensorPowerBipartite s by rw [hσ, retainSites_iid]))

end
end Decoupling.Achievability
