import Decoupling.LOCC.Preparation
import Decoupling.LOCC.TeleportationPreparation

/-!
# Exact state preparation by physical Bell-assisted LOCC

Alice locally prepares both halves of a target state, retains her half of the
supplied Bell resource, and Bob discards his original input while retaining his
Bell half.  A finite one-way LOCC teleportation then transfers Alice's prepared
Bob register.  The main theorem identifies the resulting physical effective
channel with the exact target replacer on every matrix, not merely on product
input states.
-/

open scoped BigOperators ComplexOrder MatrixOrder

open QIT

namespace Decoupling.LOCC

noncomputable section

universe u v w

private theorem channel_ext_map_preparation
    {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {R S : Channel a b}
    (h : R.map = S.map) : R = S := by
  cases R
  cases S
  cases h
  rfl

private theorem reindex_map_preparation
    {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (e : a ≃ b) (X : CMatrix a) :
    (Channel.reindex e).map X = X.submatrix e.symm e.symm := by
  ext i j
  have hmap : ((Channel.reindex e).map X) i j =
      ((ReferenceIsometry.ofEquiv e).matrix * X *
        Matrix.conjTranspose (ReferenceIsometry.ofEquiv e).matrix) i j :=
    congrFun (congrFun (MatrixMap.ofReferenceIsometry_apply
      (ReferenceIsometry.ofEquiv e) X) i) j
  refine hmap.trans ?_
  show (∑ y : a, (∑ x : a,
        (if i = e x then (1 : ℂ) else 0) * X x y) *
      (starRingEnd ℂ) (if j = e y then 1 else 0)) =
    X (e.symm i) (e.symm j)
  rw [Finset.sum_eq_single (e.symm j)]
  · rw [Finset.sum_eq_single (e.symm i)]
    · simp
    · intro x _ hx
      have hne : i ≠ e x := by
        intro hi
        apply hx
        simp [hi]
      simp [hne]
    · simp
  · intro x _ hx
    have hne : j ≠ e x := by
      intro hj
      apply hx
      simp [hj]
    simp [hne]
  · simp

private theorem id_comp_map_preparation
    {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (Φ : MatrixMap a b) :
    (Channel.idChannel b).map.comp Φ = Φ := by
  ext X i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

private theorem comp_id_map_preparation
    {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (Φ : MatrixMap a b) :
    Φ.comp (Channel.idChannel a).map = Φ := by
  ext X i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

private theorem appendStateRight_map_preparation
    {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (τ : State b) (X : CMatrix a) :
    (fqswAppendStateRight τ).map X = Matrix.kronecker X τ.matrix := by
  change MatrixMap.kron (Channel.idChannel a).map
    (Channel.prepare (fun _ : PUnit.{u + 1} => τ)).map
      ((Channel.reindex (fqswAppendRightUnitEquiv a)).map X) = _
  rw [reindex_map_preparation]
  have hunit :
      X.submatrix (fqswAppendRightUnitEquiv a).symm
        (fqswAppendRightUnitEquiv a).symm =
        Matrix.kronecker X (1 : CMatrix PUnit.{u + 1}) := by
    ext i j
    simp [fqswAppendRightUnitEquiv, Matrix.kronecker,
      Matrix.kroneckerMap_apply]
  rw [hunit, MatrixMap.kron_apply_kronecker]
  have hid : (Channel.idChannel a).map X = X := by
    ext i j
    simp [Channel.idChannel, MatrixMap.ofKraus]
  have hprepare :
      (Channel.prepare (fun _ : PUnit.{u + 1} => τ)).map
        (1 : CMatrix PUnit.{u + 1}) = τ.matrix := by
    rw [Channel.prepare_map]
    simp
  rw [hid, hprepare]

/-- The canonical maximally entangled resource, appended and distributed to the
two laboratories.  This is the generic form of `appendBellResource`. -/
def appendTeleportationResource (a b q : Type) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype q] [DecidableEq q] [Nonempty q] :
    Channel (Prod a b) (Prod (Prod a q) (Prod b q)) :=
  (Channel.reindex (resourceInputEquiv a b q)).comp
    (fqswAppendStateRight (teleportationEntanglementResource q).state)

private theorem appendTeleportationResource_map
    (a b q : Type) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype q] [DecidableEq q] [Nonempty q]
    (X : CMatrix (Prod a b)) :
    (appendTeleportationResource a b q).map X =
      (Matrix.kronecker X (teleportationEntanglementResource q).state.matrix).submatrix
        (resourceInputEquiv a b q).symm (resourceInputEquiv a b q).symm := by
  change (Channel.reindex (resourceInputEquiv a b q)).map
    ((fqswAppendStateRight (teleportationEntanglementResource q).state).map X) = _
  rw [appendStateRight_map_preparation, reindex_map_preparation]

private theorem appendBellResource_eq_appendTeleportationResource
    (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) :
    appendBellResource (a := a) (b := b) budget =
      appendTeleportationResource a b (BellHalf budget) := by
  unfold appendBellResource appendTeleportationResource
  rw [bellResource_eq_teleportationEntanglementResource]

/-- Move Alice's locally prepared `q × a` state and her retained Bell half into
the input order expected by spectator-lifted teleportation. -/
def targetPreparationAliceEquiv (a q : Type) :
    Prod (Prod q a) q ≃ Prod (Prod q q) a where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun x := ((x.1.1, x.2), x.1.2)
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- Alice discards only her original input, locally prepares both halves of the
target (in `q × a` order), and retains the supplied Alice Bell half. -/
def targetPreparationAliceChannel (a₀ a q : Type) [Fintype a₀] [DecidableEq a₀]
    [Fintype a] [DecidableEq a] [Fintype q] [DecidableEq q]
    (ρ : State (Prod a q)) : Channel (Prod a₀ q) (Prod (Prod q q) a) :=
  (Channel.reindex (targetPreparationAliceEquiv a q)).comp
    ((Channel.replacer (ρ.reindex (Equiv.prodComm a q))).prod
      (Channel.idChannel q))

/-- The target and resource in the exact input order of the lifted finite LOCC
teleportation protocol. -/
def loadedTargetState (a q : Type) [Fintype a] [DecidableEq a]
    [Fintype q] [DecidableEq q] [Nonempty q] (ρ : State (Prod a q)) :
    State (Prod (Prod (Prod q q) a) q) :=
  (((teleportationAppendResourceChannel q).prod (Channel.idChannel a)).applyState
    (ρ.reindex (Equiv.prodComm a q))).reindex (liftedTeleportationInputEquiv q a)

private theorem loadedTargetState_matrix_apply
    (a q : Type) [Fintype a] [DecidableEq a]
    [Fintype q] [DecidableEq q] [Nonempty q] (ρ : State (Prod a q))
    (qi qi' ea ea' eb eb' : q) (x y : a) :
    (loadedTargetState a q ρ).matrix
        (((qi, ea), x), eb) (((qi', ea'), y), eb') =
      ρ.matrix (x, qi) (y, qi') *
        (teleportationEntanglementResource q).state.matrix (ea, eb) (ea', eb') := by
  simp only [loadedTargetState, State.reindex_matrix, Matrix.submatrix_apply,
    liftedTeleportationInputEquiv]
  change MatrixMap.kron (teleportationAppendResourceChannel q).map
    (Channel.idChannel a).map (ρ.reindex (Equiv.prodComm a q)).matrix
      ((qi, (ea, eb)), x) ((qi', (ea', eb')), y) = _
  rw [MatrixMap.kron_idChannel_apply_slice]
  change (teleportationAppendResourceChannel q).map
    (fun i i' => (ρ.reindex (Equiv.prodComm a q)).matrix (i, x) (i', y))
    (qi, (ea, eb)) (qi', (ea', eb')) = _
  have hmap := congrFun (congrFun
    (teleportationAppendResourceChannel_map q
      (fun i i' : q => (ρ.reindex (Equiv.prodComm a q)).matrix (i, x) (i', y)))
    (qi, (ea, eb))) (qi', (ea', eb'))
  exact hmap

/-- All physical resource appending and local processing before teleportation. -/
def preTeleportationChannel (a₀ b₀ a q : Type) [Fintype a₀] [DecidableEq a₀]
    [Fintype b₀] [DecidableEq b₀] [Fintype a] [DecidableEq a]
    [Fintype q] [DecidableEq q] [Nonempty q] (ρ : State (Prod a q)) :
    Channel (Prod a₀ b₀) (Prod (Prod (Prod q q) a) q) :=
  ((targetPreparationAliceChannel a₀ a q ρ).prod
    (Channel.traceOutLeft b₀ q)).comp (appendTeleportationResource a₀ b₀ q)

/-- The local preparation/resource stage is an exact replacer up to the input
trace.  In particular, this identity holds for off-diagonal and nonpositive
matrices, so it is sufficient for a full channel equality later. -/
private theorem preTeleportationChannel_map
    (a₀ b₀ a q : Type) [Fintype a₀] [DecidableEq a₀]
    [Fintype b₀] [DecidableEq b₀] [Fintype a] [DecidableEq a]
    [Fintype q] [DecidableEq q] [Nonempty q] (ρ : State (Prod a q))
    (X : CMatrix (Prod a₀ b₀)) :
    (preTeleportationChannel a₀ b₀ a q ρ).map X =
      X.trace • (loadedTargetState a q ρ).matrix := by
  classical
  change ((targetPreparationAliceChannel a₀ a q ρ).prod
    (Channel.traceOutLeft b₀ q)).map ((appendTeleportationResource a₀ b₀ q).map X) = _
  rw [appendTeleportationResource_map]
  let σ := ρ.reindex (Equiv.prodComm a q)
  let L : MatrixMap (Prod a₀ q) (Prod (Prod q a) q) :=
    MatrixMap.kron (Channel.replacer σ).map (Channel.idChannel q).map
  let T : MatrixMap (Prod b₀ q) q := (Channel.traceOutLeft b₀ q).map
  let Y : CMatrix (Prod (Prod a₀ q) (Prod b₀ q)) :=
    (Matrix.kronecker X (teleportationEntanglementResource q).state.matrix).submatrix
      (resourceInputEquiv a₀ b₀ q).symm (resourceInputEquiv a₀ b₀ q).symm
  change MatrixMap.kron
    ((Channel.reindex (targetPreparationAliceEquiv a q)).map.comp L) T Y = _
  have hsplit₁ :
      MatrixMap.kron
          ((Channel.reindex (targetPreparationAliceEquiv a q)).map.comp L) T Y =
        MatrixMap.kron (Channel.reindex (targetPreparationAliceEquiv a q)).map
          (Channel.idChannel q).map (MatrixMap.kron L T Y) := by
    calc
      _ = MatrixMap.kron
          ((Channel.reindex (targetPreparationAliceEquiv a q)).map.comp L)
          ((Channel.idChannel q).map.comp T) Y := by
        rw [id_comp_map_preparation]
      _ = _ := (MatrixMap.kron_comp_apply_general
        (Channel.reindex (targetPreparationAliceEquiv a q)).map
        (Channel.idChannel q).map L T Y).symm
  have hsplit₂ : MatrixMap.kron L T Y =
      MatrixMap.kron (Channel.idChannel (Prod (Prod q a) q)).map T
        (MatrixMap.kron L (Channel.idChannel (Prod b₀ q)).map Y) := by
    calc
      _ = MatrixMap.kron
          ((Channel.idChannel (Prod (Prod q a) q)).map.comp L)
          (T.comp (Channel.idChannel (Prod b₀ q)).map) Y := by
        rw [id_comp_map_preparation, comp_id_map_preparation]
      _ = _ := (MatrixMap.kron_comp_apply_general
        (Channel.idChannel (Prod (Prod q a) q)).map T L
        (Channel.idChannel (Prod b₀ q)).map Y).symm
  rw [hsplit₁, hsplit₂]
  ext out out'
  rcases out with ⟨⟨⟨qi, ea⟩, x⟩, eb⟩
  rcases out' with ⟨⟨⟨qi', ea'⟩, y⟩, eb'⟩
  rw [MatrixMap.kron_idChannel_apply_slice]
  change (Channel.reindex (targetPreparationAliceEquiv a q)).map
    (fun i i' => MatrixMap.kron (Channel.idChannel (Prod (Prod q a) q)).map T
      (MatrixMap.kron L (Channel.idChannel (Prod b₀ q)).map Y) (i, eb) (i', eb'))
    ((qi, ea), x) ((qi', ea'), y) = _
  have hreindex := congrFun (congrFun
    (reindex_map_preparation (targetPreparationAliceEquiv a q)
      (fun i i' => MatrixMap.kron (Channel.idChannel (Prod (Prod q a) q)).map T
        (MatrixMap.kron L (Channel.idChannel (Prod b₀ q)).map Y) (i, eb) (i', eb')))
    ((qi, ea), x)) ((qi', ea'), y)
  rw [hreindex]
  change MatrixMap.kron (Channel.idChannel (Prod (Prod q a) q)).map T
    (MatrixMap.kron L (Channel.idChannel (Prod b₀ q)).map Y)
    (((qi, x), ea), eb) (((qi', y), ea'), eb') = _
  rw [MatrixMap.kron_idChannel_left_apply_slice]
  change (∑ b : b₀, MatrixMap.kron L (Channel.idChannel (Prod b₀ q)).map Y
    (((qi, x), ea), (b, eb)) (((qi', y), ea'), (b, eb'))) = _
  have hbranch (b : b₀) :
      MatrixMap.kron (Channel.replacer σ).map (Channel.idChannel q).map
        (fun i i' => Y (i, (b, eb)) (i', (b, eb')))
        ((qi, x), ea) ((qi', y), ea') =
      (∑ z : a₀, Y ((z, ea), (b, eb)) ((z, ea'), (b, eb'))) *
        σ.matrix (qi, x) (qi', y) := by
    have hslice := MatrixMap.kron_idChannel_apply_slice
      (Channel.replacer σ).map (fun i i' => Y (i, (b, eb)) (i', (b, eb')))
      ((qi, x), ea) ((qi', y), ea')
    have hreplacer := congrFun (congrFun
      (Channel.replacer_map σ
        (fun z z' : a₀ => Y ((z, ea), (b, eb)) ((z', ea'), (b, eb'))))
      (qi, x)) (qi', y)
    exact hslice.trans hreplacer
  simp only [L]
  simp_rw [MatrixMap.kron_idChannel_apply_slice]
  simp_rw [hbranch]
  simp only [Matrix.trace, Matrix.smul_apply, smul_eq_mul]
  simp only [Y, Matrix.submatrix_apply, resourceInputEquiv, Matrix.kronecker,
    Matrix.kroneckerMap_apply]
  rw [loadedTargetState_matrix_apply]
  simp only [σ, State.reindex_matrix, Matrix.submatrix_apply, Equiv.prodComm]
  simp [Fintype.sum_prod_type, Finset.mul_sum, mul_comm, mul_left_comm]
  rw [Finset.sum_comm]

/-- Remove Alice's terminal teleportation unit system. -/
def teleportationUnitOutputEquiv (_q : Type u) (a : Type v) :
    Prod PUnit.{u + 1} a ≃ a where
  toFun x := x.2
  invFun x := (PUnit.unit, x)
  left_inv := by intro x; cases x.1; rfl
  right_inv := by intro x; rfl

private theorem reindex_prod_id_applyState_preparation
    {a : Type u} {b : Type v} {r : Type w} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype r] [DecidableEq r]
    (E : a ≃ b) (τ : State (Prod a r)) :
    ((Channel.reindex E).prod (Channel.idChannel r)).applyState τ =
      τ.reindex (Equiv.prodCongr E (Equiv.refl r)) := by
  apply State.ext
  ext x y
  simp only [State.reindex_matrix, Matrix.submatrix_apply, Equiv.prodCongr,
    Equiv.refl]
  change MatrixMap.kron (Channel.reindex E).map (Channel.idChannel r).map
    τ.matrix x y = _
  have hslice := MatrixMap.kron_idChannel_apply_slice
    (Channel.reindex E).map τ.matrix x y
  have hreindex := congrFun (congrFun
    (reindex_map_preparation E
      (fun i i' => τ.matrix (i, x.2) (i', y.2))) x.1) y.1
  change (Channel.reindex E).map (fun i i' => τ.matrix (i, x.2) (i', y.2)) x.1 y.1 =
    τ.matrix (E.symm x.1, x.2) (E.symm y.1, y.2) at hreindex
  simpa [Equiv.prodCongr, Equiv.refl, Prod.map] using hslice.trans hreindex

/-- The actual lifted one-way LOCC protocol followed by Alice's local terminal
unit removal. -/
def loadedTeleportationChannel
    (q : Type) [Fintype q] [DecidableEq q] [Nonempty q]
    (a : Type) [Fintype a] [DecidableEq a] :
    Channel (Prod (Prod (Prod q q) a) q) (Prod a q) :=
  ((Channel.reindex (teleportationUnitOutputEquiv q a)).prod
    (Channel.idChannel q)).comp
      ((teleportationLOCC q).prodIdRight (R := a)).toChannel

/-- Once the target and resource have been loaded, the actual finite LOCC
teleportation and terminal local processing return exactly the target state. -/
theorem loadedTeleportationChannel_applyState_loadedTarget
    (q : Type) [Fintype q] [DecidableEq q] [Nonempty q]
    (a : Type) [Fintype a] [DecidableEq a] (ρ : State (Prod a q)) :
    (loadedTeleportationChannel q a).applyState (loadedTargetState a q ρ) = ρ := by
  have h := liftedTeleportationResourceChannel_applyState q a
    (ρ.reindex (Equiv.prodComm a q))
  unfold liftedTeleportationResourceChannel at h
  simp only [Channel.applyState_comp, Channel.reindex_applyState] at h
  rw [loadedTeleportationChannel, Channel.applyState_comp,
    reindex_prod_id_applyState_preparation]
  let τ := ((teleportationLOCC q).prodIdRight (R := a)).toChannel.applyState
    (loadedTargetState a q ρ)
  change τ.reindex
    (Equiv.prodCongr (teleportationUnitOutputEquiv q a) (Equiv.refl q)) = ρ
  change τ.reindex (liftedTeleportationOutputEquiv q a) =
    ρ.reindex (Equiv.prodComm a q) at h
  calc
    _ = (τ.reindex (liftedTeleportationOutputEquiv q a)).reindex
        (Equiv.prodComm q a) := by
      apply State.ext
      rfl
    _ = (ρ.reindex (Equiv.prodComm a q)).reindex (Equiv.prodComm q a) := by
      rw [h]
    _ = ρ := by
      apply State.ext
      rfl

private theorem local_preparation_prod_map
    {a₀ a b₀ b : Type} [Fintype a₀] [DecidableEq a₀] [Fintype a] [DecidableEq a]
    [Fintype b₀] [DecidableEq b₀] [Fintype b] [DecidableEq b]
    (Φ : Channel a₀ a) (Ψ : Channel b₀ b) (X : CMatrix (Prod a₀ b₀)) :
    (Φ.prod (Channel.idChannel b)).map
        (((Channel.idChannel a₀).prod Ψ).map X) = (Φ.prod Ψ).map X := by
  change MatrixMap.kron Φ.map (Channel.idChannel b).map
    (MatrixMap.kron (Channel.idChannel a₀).map Ψ.map X) = MatrixMap.kron Φ.map Ψ.map X
  rw [MatrixMap.kron_comp_apply_general, comp_id_map_preparation,
    id_comp_map_preparation]

/-- Exact preparation of `ρ : State (a × BellHalf budget)` from arbitrary local
input registers.  Alice locally prepares both target halves, Bob discards his
original input, and the supplied Bell halves are used by the lifted one-way LOCC
teleportation tree. -/
def teleportationPreparationProtocol
    {a₀ b₀ a : Type} [Fintype a₀] [DecidableEq a₀]
    [Fintype b₀] [DecidableEq b₀] [Fintype a] [DecidableEq a]
    (budget : ℕ) (ρ : State (Prod a (BellHalf budget))) :
    MultiRoundLOCC (Prod a₀ (BellHalf budget)) (Prod b₀ (BellHalf budget))
      a (BellHalf budget) :=
  (((MultiRoundLOCC.ofOneWay
      ((teleportationLOCC (BellHalf budget)).prodIdRight (R := a))).prependAlice
        (targetPreparationAliceChannel a₀ a (BellHalf budget) ρ)).prependBob
          (Channel.traceOutLeft b₀ (BellHalf budget))).postprocessAlice
            (Channel.reindex (teleportationUnitOutputEquiv (BellHalf budget) a))

private theorem teleportationPreparationProtocol_effectiveChannel_eq_loaded
    {a : Type} [Fintype a] [DecidableEq a]
    (budget : ℕ) (ρ : State (Prod a (BellHalf budget))) :
    effectiveChannel budget
        (teleportationPreparationProtocol
          (a₀ := a) (b₀ := BellHalf budget) budget ρ) =
      (loadedTeleportationChannel (BellHalf budget) a).comp
        (((targetPreparationAliceChannel a a (BellHalf budget) ρ).prod
          (Channel.traceOutLeft (BellHalf budget) (BellHalf budget))).comp
            (appendBellResource budget)) := by
  apply channel_ext_map_preparation
  apply LinearMap.ext
  intro X
  simp only [effectiveChannel, teleportationPreparationProtocol, Channel.comp,
    MultiRoundLOCC.postprocessAlice_realization_map,
    MultiRoundLOCC.prependBob_realization_map,
    MultiRoundLOCC.prependAlice_realization_map,
    MultiRoundLOCC.ofOneWay_realization_map, loadedTeleportationChannel,
    LinearMap.comp_apply]
  rw [local_preparation_prod_map]

/-- The physical Bell-assisted adaptive LOCC protocol is an exact replacer for
every target state on a qubit tensor-power Bob register.  This is a full channel
equality, hence it covers every entangled reference extension. -/
theorem teleportationPreparationProtocol_effectiveChannel
    {a : Type} [Fintype a] [DecidableEq a]
    (budget : ℕ) (ρ : State (Prod a (BellHalf budget))) :
    effectiveChannel budget
        (teleportationPreparationProtocol
          (a₀ := a) (b₀ := BellHalf budget) budget ρ) =
      Channel.replacer ρ := by
  rw [teleportationPreparationProtocol_effectiveChannel_eq_loaded,
    appendBellResource_eq_appendTeleportationResource]
  apply channel_ext_map_preparation
  apply LinearMap.ext
  intro X
  change (loadedTeleportationChannel (BellHalf budget) a).map
    ((preTeleportationChannel a (BellHalf budget) a (BellHalf budget) ρ).map X) =
      (Channel.replacer ρ).map X
  rw [preTeleportationChannel_map, map_smul]
  have h := loadedTeleportationChannel_applyState_loadedTarget (BellHalf budget) a ρ
  have hmat : (loadedTeleportationChannel (BellHalf budget) a).map
      (loadedTargetState a (BellHalf budget) ρ).matrix = ρ.matrix :=
    congrArg State.matrix h
  rw [hmat, Channel.replacer_map]

/-- The constructed physical protocol has zero full trace-norm error on every
reference extension. -/
theorem teleportationPreparationProtocol_protocolError
    {a : Type} [Fintype a] [DecidableEq a]
    (budget : ℕ) (ρ : State (Prod a (BellHalf budget))) :
    protocolError budget
      (teleportationPreparationProtocol
        (a₀ := a) (b₀ := BellHalf budget) budget ρ) ρ = 0 := by
  exact protocolError_eq_zero_of_effectiveChannel_eq_replacer _ _ _
    (teleportationPreparationProtocol_effectiveChannel budget ρ)

/-- Any state whose Bob register is the supplied `budget`-qubit tensor power has
zero optimal operational error at that same deterministic Bell budget. -/
theorem operationalError_teleportationTarget_zero
    {a : Type} [Fintype a] [DecidableEq a]
    (budget : ℕ) (ρ : State (Prod a (BellHalf budget))) :
    operationalError budget ρ = 0 := by
  exact operationalError_eq_zero_of_exists_exactPreparation budget ρ
    ⟨teleportationPreparationProtocol (a₀ := a) (b₀ := BellHalf budget) budget ρ,
      teleportationPreparationProtocol_effectiveChannel budget ρ⟩

end

end Decoupling.LOCC
