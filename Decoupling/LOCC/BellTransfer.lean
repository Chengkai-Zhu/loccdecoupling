import Decoupling.LOCC.BellComposition
import Decoupling.LOCC.HighAngleBranch

/-!
# Transferring the decoded message

A local decoder outputs a message of dimension 2^t and a retained register.
Teleportation acts on the message alone. Both laboratories may hold
spectator registers correlated with the message and an arbitrary reference.
-/

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b x y c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
  [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y]

/-- Change ownership of the first wire while preserving its contents. -/
def moveMessage (q a b : Type) : (q × a) × b ≃ a × (q × b) where
  toFun i := (i.1.2,i.1.1,i.2)
  invFun j := ((j.2.1,j.1),j.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def alignMessage (q a : Type) : (q × a) × q ≃ (q × q) × a where
  toFun i := ((i.1.1,i.2),i.1.2)
  invFun j := ((j.1.1,j.2),j.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem load_transfer (t : ℕ) (M : CMatrix ((BellHalf t × a) × b)) :
    (Channel.reindex ((alignMessage (BellHalf t) a).prodCongr
      (Equiv.prodComm b (BellHalf t)))).map ((appendBellResource t).map M) =
    (twoSpectatorTeleportationLoadedChannel (BellHalf t) a b).map
      ((Channel.reindex (Equiv.prodAssoc (BellHalf t) a b)).map M) := by
  let N := (Channel.reindex (Equiv.prodAssoc (BellHalf t) a b)).map M
  ext ⟨⟨⟨i,u⟩,j⟩,v,k⟩ ⟨⟨⟨i',u'⟩,j'⟩,v',k'⟩
  rw [reindex_map_apply, appendBellResource_apply, bellResource_eq_teleportationEntanglementResource]
  change _ = (Channel.reindex (twoSpectatorTeleportationLoadedInputEquiv (BellHalf t) a b)).map
    (MatrixMap.kron (teleportationAppendResourceChannel (BellHalf t)).map
      (Channel.idChannel (a × b)).map N) _ _
  rw [reindex_map_apply, MatrixMap.kron_idChannel_apply_slice]
  have h := teleportationAppendResourceChannel_map (BellHalf t)
    (fun p q ↦ N (p,j,k) (q,j',k'))
  refine Eq.trans ?_ (congrFun (congrFun h (i,u,v)) (i',u',v')).symm
  change M ((i,j),k) ((i',j'),k') * _ = N (i,j,k) (i',j',k') * _
  unfold N
  rw [reindex_map_apply]
  rfl

/-- The move consumes exactly the physical input supply of t pairs. -/
theorem BellRealizable.transfer (a b : Type) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (t : ℕ) :
    BellRealizable t (Channel.reindex (moveMessage (BellHalf t) a b)) := by
  let P := twoSpectatorTeleportationProtocol (BellHalf t) a b
  refine ⟨P.reindex (alignMessage (BellHalf t) a) (Equiv.prodComm b (BellHalf t))
    (Equiv.punitProd a) (Equiv.refl _), ?_, ?_⟩
  · rw [MultiRoundLOCC.reindex_maxBellCost, show P.maxBellCost = 0 from
      twoSpectatorTeleportationProtocol_maxBellCost _ _ _]
    exact Nat.zero_le _
  intro M
  rw [MultiRoundLOCC.reindex_realization_map, LinearMap.comp_apply, LinearMap.comp_apply,
    load_transfer]
  have he := congrArg (fun Φ ↦ Φ.map ((Channel.reindex (Equiv.prodAssoc (BellHalf t) a b)).map M))
    (twoSpectatorTeleportationProtocol_loadedChannel (BellHalf t) a b)
  change P.realization.map _ = _ at he
  rw [he]
  ext i j
  simp only [reindex_map_apply]
  rfl

/-- Local decoding and packing, physical transfer, then local unpacking.
The budget depends only on the transmitted register. -/
theorem BellRealizable.decodeTransfer {t : ℕ}
    (decode : Channel x (BellHalf t × a)) (retain : Channel y b)
    (finishA : Channel a c) (finishB : Channel (BellHalf t × b) d) :
    BellRealizable t ((finishA.prod finishB).comp
      ((Channel.reindex (moveMessage (BellHalf t) a b)).comp (decode.prod retain))) := by
  simpa only [zero_add, add_zero] using
    ((BellRealizable.localChannels decode retain).thenChannel
      (BellRealizable.transfer a b t)).thenChannel
        (BellRealizable.localChannels finishA finishB)

end
end Decoupling.LOCC
