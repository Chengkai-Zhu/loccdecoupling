import Decoupling.LOCC.BellTransfer
import Decoupling.LOCC.PureStateMajorization
import Decoupling.Achievability.UniversalExtensionSwap

/-! # Exact two-way transfer of finite-dimensional data

Embed a message in the smallest sufficient qubit register and decode on the
receiver's side. Both spectator systems remain in place. The identities hold
on all matrices, so an external reference can be retained.
-/

open QIT Matrix Decoupling.Achievability

namespace Decoupling.LOCC
noncomputable section

variable {X Y b c : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]

/-- Move the last register from Bob's laboratory to Alice's. -/
def repairMoveLeftEquiv (X Y b : Type) : X × (Y × b) ≃ (X × b) × Y where
  toFun i := ((i.1,i.2.2),i.2.1)
  invFun i := (i.1.1,i.2,i.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem codec (b c : Type) [Fintype b] [DecidableEq b] [Nonempty b]
    [Fintype c] [DecidableEq c] (h : Fintype.card b ≤ Fintype.card c) :
    ∃ (E : Channel b c) (D : Channel c b), ∀ M, D.map (E.map M) = M := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let V : ReferenceIsometry b c := {
    matrix := Matrix.of fun i j ↦ if e j = i then 1 else 0
    isometry := by
      ext i j
      simp [Matrix.mul_apply, one_apply, e.injective.eq_iff, eq_comm] }
  obtain ⟨D,hD⟩ := exists_coisometry_channel (Classical.arbitrary b) V
  exact ⟨isometryChannel V, D, fun M ↦ by rw [isometryChannel_map_eq_conj, hD]⟩

private theorem transfer_codec (X Y : Type) [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (E : Channel b c) (D : Channel c b)
    (h : ∀ M, D.map (E.map M) = M) :
    ((Channel.idChannel X).prod (D.prod (Channel.idChannel Y))).comp
      ((Channel.reindex (moveMessage c X Y)).comp
        ((E.prod (Channel.idChannel X)).prod (Channel.idChannel Y))) =
    Channel.reindex (moveMessage b X Y) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro M
  ext ⟨x,i,y⟩ ⟨x',j,y'⟩
  change MatrixMap.kron (Channel.idChannel X).map
    (MatrixMap.kron D.map (Channel.idChannel Y).map)
    ((Channel.reindex (moveMessage c X Y)).map
      (MatrixMap.kron (MatrixMap.kron E.map (Channel.idChannel X).map)
        (Channel.idChannel Y).map M)) (x,i,y) (x',j,y') = _
  erw [MatrixMap.kron_idChannel_left_apply_slice, MatrixMap.kron_idChannel_apply_slice,
    reindex_map_apply]
  let N : CMatrix b := fun p q ↦ M ((p,x),y) ((q,x'),y')
  refine Eq.trans ?_ (congrFun (congrFun (h N) i) j)
  suffices (fun p q ↦ (Channel.reindex (moveMessage c X Y)).map
      (MatrixMap.kron (MatrixMap.kron E.map (Channel.idChannel X).map)
        (Channel.idChannel Y).map M) (x,p,y) (x',q,y')) = E.map N by
    rw [← this]
  funext p q
  erw [reindex_map_apply, MatrixMap.kron_idChannel_apply_slice,
    MatrixMap.kron_idChannel_apply_slice]
  rfl

/-- Changing the laboratory roles preserves a realization and its cost. -/
theorem BellRealizable.exchange {k : ℕ} {Φ : Channel (X × Y) (b × c)}
    (h : BellRealizable k Φ) :
    BellRealizable k ((Channel.reindex (Equiv.prodComm b c)).comp
      (Φ.comp (Channel.reindex (Equiv.prodComm Y X)))) := by
  obtain ⟨P,hP,he⟩ := h
  refine ⟨swapProtocol P, by simpa using hP, ?_⟩
  intro M
  let N := M.submatrix Prod.swap Prod.swap
  change (swapProtocol P).realization.map ((appendBellResource k).map
    (N.submatrix Prod.swap Prod.swap)) = _
  rw [appendBellResource_swap, swapProtocol_realization, he]
  have hn : (Channel.reindex (Equiv.prodComm Y X)).map M = N := by
    ext i j
    rw [reindex_map_apply]
    rfl
  change _ = (Channel.reindex (Equiv.prodComm b c)).map (Φ.map
    ((Channel.reindex (Equiv.prodComm Y X)).map M))
  rw [hn]
  ext i j
  rw [reindex_map_apply]
  rfl

private theorem BellRealizable.of_eq {k : ℕ} {Φ Ψ : Channel (X × Y) (b × c)}
    (h : BellRealizable k Φ) (he : Φ = Ψ) : BellRealizable k Ψ := he ▸ h

/-- With empty input on Alice's side the input matrix space is zero.
The instrument with no outcomes realizes the unique map. -/
private theorem empty_left [IsEmpty X] (Φ : Channel (X × Y) (b × c)) (k : ℕ) :
    BellRealizable k Φ := by
  let I : FiniteInstrument (X × BellHalf k) (X × BellHalf k) Empty := {
    branch := Empty.elim
    branchTraceNonincreasingCP := fun i ↦ nomatch i
    total := Channel.idChannel _
    sum_branch_eq_total := by
      apply LinearMap.ext
      intro M
      ext i
      exact isEmptyElim i }
  refine ⟨.alice I Empty.elim Empty.elim, ?_, ?_⟩
  · simp [MultiRoundLOCC.maxBellCost]
  intro M
  have h : M = 0 := by ext i; exact isEmptyElim i
  rw [h, map_zero, map_zero, map_zero]

/-- Physical transfer from Alice to Bob at the dimension bound. -/
theorem repairMoveRight (X Y b : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype b] [DecidableEq b] :
    BellRealizable (ceilLog2 (Fintype.card b)) (Channel.reindex (repairMoveLeftEquiv X Y b).symm) := by
  rcases isEmpty_or_nonempty b with he | hb
  · exact empty_left _ _
  let t := ceilLog2 (Fintype.card b)
  have hdim : Fintype.card b ≤ Fintype.card (BellHalf t) := by
    unfold BellHalf
    rw [tensorPower_card, Fintype.card_fin]
    exact le_two_pow_ceilLog2 _
  obtain ⟨E,D,h⟩ := codec b (BellHalf t) hdim
  have ht := BellRealizable.decodeTransfer (E.prod (Channel.idChannel X)) (Channel.idChannel Y)
    (Channel.idChannel X) (D.prod (Channel.idChannel Y))
  rw [transfer_codec X Y E D h] at ht
  have hs := ((BellRealizable.localChannels (Channel.reindex (Equiv.prodComm X b))
    (Channel.reindex (Equiv.refl Y))).thenChannel ht).thenChannel
    (BellRealizable.localChannels (Channel.reindex (Equiv.refl X))
      (Channel.reindex (Equiv.prodComm b Y)))
  rw [zero_add, add_zero, reindex_prod_eq_prodCongr, reindex_prod_eq_prodCongr] at hs
  refine hs.of_eq ?_
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro M
  ext i j
  simp only [Channel.comp, LinearMap.comp_apply, reindex_map_apply]
  rfl

/-- The reverse direction uses the same Bell supply, with roles exchanged. -/
theorem repairMoveLeft (X Y b : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype b] [DecidableEq b] :
    BellRealizable (ceilLog2 (Fintype.card b)) (Channel.reindex (repairMoveLeftEquiv X Y b)) := by
  have ht := (repairMoveRight Y X b).exchange
  refine ht.of_eq ?_
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro M
  ext i j
  simp only [Channel.comp, LinearMap.comp_apply, reindex_map_apply]
  rfl

end
end Decoupling.LOCC
