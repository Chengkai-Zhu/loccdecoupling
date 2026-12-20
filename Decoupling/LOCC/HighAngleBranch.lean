import Decoupling.LOCC.SignCorrectionStage

/-!
# Exact high-angle branch of the sign-correction protocol (issue #39, second component)

For `1/2 < |x|` the paper replaces the measurement stage by an exact route that
costs two Bell pairs: Bob records the `B = ±1` eigenspace label coherently in a
qubit, teleports the label to Alice, Alice applies `exp(± i x A)` controlled on
the label, teleports the label back, and Bob uncomputes it.

`highAngleProtocol` is this route as a finite adaptive `MultiRoundLOCC` tree
(sequential composition of five subtrees). `highAngleProtocol_effectiveChannel`
proves that its physical two-Bell effective channel
(`effectiveChannel 2 P = P.realization.comp (appendBellResource 2)`) is exactly
the unitary channel `X ↦ rotationGate x A B * X * (rotationGate x A B)ᴴ`, for
every real `x` and without any nonzeroness assumption on either eigenspace of
`B`; `highAngleProtocol_maxBellCost_le` bounds the tree's cost by the two
physically supplied pairs. `coherentRotationCircuit` is the abstract
record / controlled-rotation / uncompute circuit, and
`coherentRotationCircuit_eq_unitaryChannel` identifies it with the same unitary
channel.

This module does not construct the adaptive wrong-sign correction loop for
`|x| ≤ 1/2`, the overflow bookkeeping or the Rényi truncation; `hSim` and issue
#17 remain open.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix

open QIT

namespace Decoupling.LOCC

noncomputable section

private theorem g39b_channel_reindex_map
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (e : a ≃ b) (X : CMatrix a) :
    (Channel.reindex e).map X = X.submatrix e.symm e.symm := by
  ext i j
  simp [Channel.reindex, MatrixMap.ofReferenceIsometry_apply,
    ReferenceIsometry.ofEquiv, Matrix.mul_apply]
  show ∑ j₁ : a,
      (∑ k : a, (if i = e k then (1 : ℂ) else 0) * X k j₁) *
        star (if j = e j₁ then 1 else 0) = X (e.symm i) (e.symm j)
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

private theorem g39b_channel_reindex_map_single
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (e : a ≃ b) (i j : a) :
    (Channel.reindex e).map (Matrix.single i j (1 : ℂ)) =
      Matrix.single (e i) (e j) (1 : ℂ) := by
  rw [g39b_channel_reindex_map]
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.single_apply]
  have hx : i = e.symm x ↔ e i = x := by
    constructor
    · intro h
      rw [h, e.apply_symm_apply]
    · intro h
      apply e.injective
      rw [e.apply_symm_apply, h]
  have hy : j = e.symm y ↔ e j = y := by
    constructor
    · intro h
      rw [h, e.apply_symm_apply]
    · intro h
      apply e.injective
      rw [e.apply_symm_apply, h]
  simp only [hx, hy]

private theorem g39b_kron_add_left
    {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ Γ : MatrixMap a b) (Ψ : MatrixMap c d) :
    MatrixMap.kron (Φ + Γ) Ψ = MatrixMap.kron Φ Ψ + MatrixMap.kron Γ Ψ := by
  apply LinearMap.ext
  intro X
  ext i j
  simp only [MatrixMap.kron]
  show (∑ jc : c, ∑ jc' : c, ∑ ia : a, ∑ ia' : a,
      X (ia, jc) (ia', jc') * (Φ (Matrix.single ia ia' 1) i.1 j.1 +
        Γ (Matrix.single ia ia' 1) i.1 j.1) * Ψ (Matrix.single jc jc' 1) i.2 j.2) =
    ((∑ jc : c, ∑ jc' : c, ∑ ia : a, ∑ ia' : a,
      X (ia, jc) (ia', jc') * Φ (Matrix.single ia ia' 1) i.1 j.1 *
        Ψ (Matrix.single jc jc' 1) i.2 j.2) +
    (∑ jc : c, ∑ jc' : c, ∑ ia : a, ∑ ia' : a,
      X (ia, jc) (ia', jc') * Γ (Matrix.single ia ia' 1) i.1 j.1 *
        Ψ (Matrix.single jc jc' 1) i.2 j.2))
  simp only [add_mul, mul_add, Finset.sum_add_distrib]

private theorem g39b_kron_sum_left
    {a b c d ι : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype ι]
    (Φ : ι → MatrixMap a b) (Ψ : MatrixMap c d) :
    MatrixMap.kron (∑ i, Φ i) Ψ = ∑ i, MatrixMap.kron (Φ i) Ψ := by
  classical
  have hsum : ∀ s : Finset ι,
      MatrixMap.kron (∑ i ∈ s, Φ i) Ψ = ∑ i ∈ s, MatrixMap.kron (Φ i) Ψ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        apply LinearMap.ext
        intro X
        ext i j
        simp [MatrixMap.kron]
        rfl
    | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        rw [g39b_kron_add_left, ih]
  simpa using hsum Finset.univ

/-- Regroup the two spectators of a two-sided teleportation input. -/
def teleportationTwoSpectatorInputEquiv (q ra rb : Type) :
    Prod (Prod (Prod q q) ra) (Prod q rb) ≃
      Prod (Prod (Prod q q) q) (Prod ra rb) where
  toFun x := (((x.1.1.1, x.1.1.2), x.2.1), (x.1.2, x.2.2))
  invFun x := (((x.1.1.1, x.1.1.2), x.2.1), (x.1.2, x.2.2))
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- Regroup the two spectators of a two-sided teleportation output. -/
def teleportationTwoSpectatorOutputEquiv (q ra rb : Type) :
    Prod (Prod PUnit.{1} ra) (Prod q rb) ≃
      Prod (Prod PUnit.{1} q) (Prod ra rb) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- Qudit teleportation with independent untouched spectators on the sender's
and receiver's sides.  The Bell instrument and every correction are exactly
those of `teleportationLOCC`. -/
def twoSpectatorTeleportationLOCC (q ra rb : Type)
    [Fintype q] [DecidableEq q] [Nonempty q]
    [Fintype ra] [DecidableEq ra] [Fintype rb] [DecidableEq rb] :
    OneWayLOCC (Prod (Prod q q) ra) (Prod PUnit.{1} ra)
      (Prod q rb) (Prod q rb) (TeleportationOutcome q) :=
  OneWayLOCC.ofFiniteInstrument
    ((teleportationBellInstrument q).prodIdRight (R := ra))
    (fun result => (teleportationCorrection q result).prod (Channel.idChannel rb))

private lemma twoSpectatorTeleportation_branch_single
    (q ra rb : Type) [Fintype q] [DecidableEq q] [Nonempty q]
    [Fintype ra] [DecidableEq ra] [Fintype rb] [DecidableEq rb]
    (result : TeleportationOutcome q)
    (i j : Prod (Prod (Prod q q) ra) (Prod q rb)) :
    (Channel.reindex (teleportationTwoSpectatorOutputEquiv q ra rb).symm).map
        (MatrixMap.kron
          (MatrixMap.kron ((teleportationBellInstrument q).branch result)
            (teleportationCorrection q result).map)
          (Channel.idChannel (Prod ra rb)).map
          (Matrix.single (teleportationTwoSpectatorInputEquiv q ra rb i)
            (teleportationTwoSpectatorInputEquiv q ra rb j) (1 : ℂ))) =
      MatrixMap.kron
        (((teleportationBellInstrument q).prodIdRight (R := ra)).branch result)
        ((teleportationCorrection q result).prod (Channel.idChannel rb)).map
        (Matrix.single i j (1 : ℂ)) := by
  rcases i with ⟨⟨⟨m, ea⟩, u⟩, ⟨eb, v⟩⟩
  rcases j with ⟨⟨⟨m', ea'⟩, u'⟩, ⟨eb', v'⟩⟩
  rw [g39b_channel_reindex_map]
  simp only [teleportationTwoSpectatorInputEquiv, Equiv.coe_fn_mk,
    teleportationTwoSpectatorOutputEquiv, Equiv.symm_symm]
  rw [show Matrix.single ((((m, ea), eb), (u, v)) : Prod (Prod (Prod q q) q) (Prod ra rb))
      ((((m', ea'), eb'), (u', v'))) (1 : ℂ) =
      Matrix.kronecker
        (Matrix.single ((m, ea), eb) ((m', ea'), eb') (1 : ℂ))
        (Matrix.single (u, v) (u', v') (1 : ℂ)) by
    exact single_prod_eq_kronecker_single _ _ _ _]
  rw [MatrixMap.kron_apply_kronecker]
  rw [show Matrix.single ((m, ea), eb) ((m', ea'), eb') (1 : ℂ) =
      Matrix.kronecker (Matrix.single (m, ea) (m', ea') (1 : ℂ))
        (Matrix.single eb eb' (1 : ℂ)) by
    exact single_prod_eq_kronecker_single _ _ _ _]
  rw [MatrixMap.kron_apply_kronecker]
  rw [show Matrix.single (((m, ea), u), (eb, v)) (((m', ea'), u'), (eb', v')) (1 : ℂ) =
      Matrix.kronecker (Matrix.single ((m, ea), u) ((m', ea'), u') (1 : ℂ))
        (Matrix.single (eb, v) (eb', v') (1 : ℂ)) by
    exact single_prod_eq_kronecker_single _ _ _ _]
  rw [MatrixMap.kron_apply_kronecker]
  rw [show Matrix.single ((m, ea), u) ((m', ea'), u') (1 : ℂ) =
      Matrix.kronecker (Matrix.single (m, ea) (m', ea') (1 : ℂ))
        (Matrix.single u u' (1 : ℂ)) by
    exact single_prod_eq_kronecker_single _ _ _ _]
  rw [show Matrix.single (eb, v) (eb', v') (1 : ℂ) =
      Matrix.kronecker (Matrix.single eb eb' (1 : ℂ))
        (Matrix.single v v' (1 : ℂ)) by
    exact single_prod_eq_kronecker_single _ _ _ _]
  simp only [FiniteInstrument.prodIdRight_branch, Channel.prod]
  rw [MatrixMap.kron_apply_kronecker, MatrixMap.kron_apply_kronecker]
  ext k l
  rcases k with ⟨⟨z, u''⟩, ⟨m'', v''⟩⟩
  rcases l with ⟨⟨z', u'''⟩, ⟨m''', v'''⟩⟩
  cases z
  cases z'
  simp [Matrix.submatrix_apply, Matrix.kronecker, Matrix.single,
    Channel.idChannel, MatrixMap.ofKraus, mul_comm]
  by_cases hu : u = u'' ∧ u' = u''' <;>
    by_cases hv : v = v'' ∧ v' = v''' <;> simp [hu, hv]
  all_goals aesop

/-- The two-spectator one-way protocol is the original teleportation channel
tensored with both spectator identities, up to the displayed wire permutations. -/
theorem twoSpectatorTeleportationLOCC_toChannel
    (q ra rb : Type) [Fintype q] [DecidableEq q] [Nonempty q]
    [Fintype ra] [DecidableEq ra] [Fintype rb] [DecidableEq rb] :
    (twoSpectatorTeleportationLOCC q ra rb).toChannel =
      (Channel.reindex (teleportationTwoSpectatorOutputEquiv q ra rb).symm).comp
        (((teleportationLOCC q).toChannel.prod
          (Channel.idChannel (Prod ra rb))).comp
            (Channel.reindex (teleportationTwoSpectatorInputEquiv q ra rb))) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  rw [MatrixMap.map_eq_sum_single _ X, MatrixMap.map_eq_sum_single _ X]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  change (twoSpectatorTeleportationLOCC q ra rb).toChannel.map
      (Matrix.single i j (1 : ℂ)) =
    (Channel.reindex (teleportationTwoSpectatorOutputEquiv q ra rb).symm).map
      (((teleportationLOCC q).toChannel.prod (Channel.idChannel (Prod ra rb))).map
        ((Channel.reindex (teleportationTwoSpectatorInputEquiv q ra rb)).map
          (Matrix.single i j (1 : ℂ))))
  rw [g39b_channel_reindex_map_single]
  change (twoSpectatorTeleportationLOCC q ra rb).toChannel.map
      (Matrix.single i j (1 : ℂ)) =
    (Channel.reindex (teleportationTwoSpectatorOutputEquiv q ra rb).symm).map
      (MatrixMap.kron (teleportationLOCC q).toChannel.map
        (Channel.idChannel (Prod ra rb)).map
        (Matrix.single (teleportationTwoSpectatorInputEquiv q ra rb i)
          (teleportationTwoSpectatorInputEquiv q ra rb j) (1 : ℂ)))
  rw [show (twoSpectatorTeleportationLOCC q ra rb).toChannel.map =
      ∑ result : TeleportationOutcome q,
        MatrixMap.kron
          (((teleportationBellInstrument q).prodIdRight (R := ra)).branch result)
          ((teleportationCorrection q result).prod (Channel.idChannel rb)).map from rfl]
  rw [teleportationLOCC_toChannel_map]
  simp_rw [g39b_kron_sum_left]
  simp only [LinearMap.sum_apply]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro result _
  exact (twoSpectatorTeleportation_branch_single q ra rb result i j).symm

/-- Append one canonical teleportation pair and distribute its halves to the
sender and receiver, retaining both spectators. -/
def twoSpectatorTeleportationLoadedInputEquiv (q ra rb : Type) :
    Prod (Prod q (Prod q q)) (Prod ra rb) ≃
      Prod (Prod (Prod q q) ra) (Prod q rb) where
  toFun x := (((x.1.1, x.1.2.1), x.2.1), (x.1.2.2, x.2.2))
  invFun x := ((x.1.1.1, (x.1.1.2, x.2.1)), (x.1.2, x.2.2))
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- The original message/spectator order, relabelled as the physical output of
the two-sided teleportation tree. -/
def twoSpectatorTeleportationLoadedOutputEquiv (q ra rb : Type) :
    Prod q (Prod ra rb) ≃ Prod (Prod PUnit.{1} ra) (Prod q rb) where
  toFun x := ((PUnit.unit, x.2.1), (x.1, x.2.2))
  invFun x := (x.2.1, (x.1.2, x.2.2))
  left_inv := by intro x; rfl
  right_inv := by intro x; cases x.1.1; rfl

/-- The state obtained by appending the exact canonical Bell resource and
putting every wire in the input order of `twoSpectatorTeleportationLOCC`. -/
def twoSpectatorTeleportationLoadedState {q ra rb : Type}
    [Fintype q] [DecidableEq q] [Nonempty q]
    [Fintype ra] [DecidableEq ra] [Fintype rb] [DecidableEq rb]
    (ρ : State (Prod q (Prod ra rb))) :
    State (Prod (Prod (Prod q q) ra) (Prod q rb)) :=
  (((teleportationAppendResourceChannel q).prod
    (Channel.idChannel (Prod ra rb))).applyState ρ).reindex
      (twoSpectatorTeleportationLoadedInputEquiv q ra rb)

/-- The actual two-spectator LOCC teleportation preserves every state of the
message and both spectators when supplied its canonical Bell resource. -/
theorem twoSpectatorTeleportationLOCC_applyState_loaded
    (q ra rb : Type) [Fintype q] [DecidableEq q] [Nonempty q]
    [Fintype ra] [DecidableEq ra] [Fintype rb] [DecidableEq rb]
    (ρ : State (Prod q (Prod ra rb))) :
    (twoSpectatorTeleportationLOCC q ra rb).toChannel.applyState
        (twoSpectatorTeleportationLoadedState ρ) =
      ρ.reindex (twoSpectatorTeleportationLoadedOutputEquiv q ra rb) := by
  have h := congrArg (fun σ : State (Prod q (Prod ra rb)) =>
      σ.reindex (twoSpectatorTeleportationLoadedOutputEquiv q ra rb))
    (liftedTeleportationResourceChannel_applyState q (Prod ra rb) ρ)
  rw [twoSpectatorTeleportationLOCC_toChannel]
  simp only [twoSpectatorTeleportationLoadedState, Channel.applyState_comp,
    Channel.reindex_applyState] at h ⊢
  simp only [liftedTeleportationResourceChannel, OneWayLOCC.prodIdRight_toChannel,
    Channel.applyState_comp, Channel.reindex_applyState] at h
  apply State.ext
  have hm := congrArg State.matrix h
  ext i j
  exact congrFun (congrFun hm i) j

/-- The same construction as a finite adaptive `MultiRoundLOCC` tree. -/
def twoSpectatorTeleportationProtocol (q ra rb : Type)
    [Fintype q] [DecidableEq q] [Nonempty q]
    [Fintype ra] [DecidableEq ra] [Fintype rb] [DecidableEq rb] :
    MultiRoundLOCC (Prod (Prod q q) ra) (Prod q rb)
      (Prod PUnit.{1} ra) (Prod q rb) :=
  MultiRoundLOCC.ofOneWay (twoSpectatorTeleportationLOCC q ra rb)

@[simp] theorem twoSpectatorTeleportationProtocol_maxBellCost
    (q ra rb : Type) [Fintype q] [DecidableEq q] [Nonempty q]
    [Fintype ra] [DecidableEq ra] [Fintype rb] [DecidableEq rb] :
    (twoSpectatorTeleportationProtocol q ra rb).maxBellCost = 0 := by
  simp [twoSpectatorTeleportationProtocol]

/-- State correctness of the actual adaptive-tree realization, rather than of
an independently postulated teleportation channel. -/
theorem twoSpectatorTeleportationProtocol_applyState_loaded
    (q ra rb : Type) [Fintype q] [DecidableEq q] [Nonempty q]
    [Fintype ra] [DecidableEq ra] [Fintype rb] [DecidableEq rb]
    (ρ : State (Prod q (Prod ra rb))) :
    (twoSpectatorTeleportationProtocol q ra rb).realization.applyState
        (twoSpectatorTeleportationLoadedState ρ) =
      ρ.reindex (twoSpectatorTeleportationLoadedOutputEquiv q ra rb) := by
  apply State.ext
  change (twoSpectatorTeleportationProtocol q ra rb).realization.map
    (twoSpectatorTeleportationLoadedState ρ).matrix = _
  rw [show (twoSpectatorTeleportationProtocol q ra rb).realization.map =
      (twoSpectatorTeleportationLOCC q ra rb).toChannel.map by
    exact MultiRoundLOCC.ofOneWay_realization_map _]
  exact congrArg State.matrix (twoSpectatorTeleportationLOCC_applyState_loaded q ra rb ρ)

private theorem g39b_id_comp_left
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (Φ : MatrixMap a b) : (Channel.idChannel b).map.comp Φ = Φ := by
  ext X i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

private theorem g39b_comp_id_right
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (Φ : MatrixMap a b) : Φ.comp (Channel.idChannel a).map = Φ := by
  ext X i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

/-- Run a one-way LOCC operation in the opposite party direction: Bob performs
the original Alice instrument, broadcasts the outcome, and Alice applies the
original outcome-conditioned Bob correction. -/
def reverseOneWayProtocol {a b c d outcome : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype outcome]
    (L : OneWayLOCC a c b d outcome) : MultiRoundLOCC b a d c :=
  .bob L.aliceInstrument (fun _ => 0) (fun result =>
    .terminal (L.bobChannel result) (Channel.idChannel c))

@[simp] theorem reverseOneWayProtocol_maxBellCost {a b c d outcome : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype outcome]
    (L : OneWayLOCC a c b d outcome) : (reverseOneWayProtocol L).maxBellCost = 0 := by
  simp [reverseOneWayProtocol, MultiRoundLOCC.maxBellCost]

/-- Explicit transcript sum of a party-reversed one-way tree. -/
theorem reverseOneWayProtocol_realization_map {a b c d outcome : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype outcome]
    (L : OneWayLOCC a c b d outcome) :
    (reverseOneWayProtocol L).realization.map =
      ∑ result, MatrixMap.kron (L.bobChannel result).map
        (L.aliceInstrument.branch result) := by
  apply LinearMap.ext
  intro X
  simp only [reverseOneWayProtocol, MultiRoundLOCC.realization, instrumentChannel,
    Channel.prod, prodIdLeft_branch, LinearMap.sum_apply, LinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro result _
  calc
    _ = MatrixMap.kron ((L.bobChannel result).map.comp (Channel.idChannel b).map)
        ((Channel.idChannel c).map.comp (L.aliceInstrument.branch result)) X :=
      MatrixMap.kron_comp_apply_general _ _ _ _ X
    _ = _ := by rw [g39b_comp_id_right, g39b_id_comp_left]

private lemma g39b_swap_kron_single
    {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : MatrixMap a c) (Ψ : MatrixMap b d) (i j : Prod b a) :
    (Channel.reindex (Equiv.prodComm c d)).map
        (MatrixMap.kron Φ Ψ ((Channel.reindex (Equiv.prodComm b a)).map
          (Matrix.single i j (1 : ℂ)))) =
      MatrixMap.kron Ψ Φ (Matrix.single i j (1 : ℂ)) := by
  rcases i with ⟨ib, ia⟩
  rcases j with ⟨jb, ja⟩
  rw [g39b_channel_reindex_map_single]
  change (Channel.reindex (Equiv.prodComm c d)).map
      (MatrixMap.kron Φ Ψ (Matrix.single (ia, ib) (ja, jb) (1 : ℂ))) = _
  rw [show Matrix.single (ia, ib) (ja, jb) (1 : ℂ) =
      Matrix.kronecker (Matrix.single ia ja (1 : ℂ)) (Matrix.single ib jb (1 : ℂ)) by
    exact single_prod_eq_kronecker_single _ _ _ _]
  rw [MatrixMap.kron_apply_kronecker]
  rw [show Matrix.single (ib, ia) (jb, ja) (1 : ℂ) =
      Matrix.kronecker (Matrix.single ib jb (1 : ℂ)) (Matrix.single ia ja (1 : ℂ)) by
    exact single_prod_eq_kronecker_single _ _ _ _]
  rw [MatrixMap.kron_apply_kronecker, g39b_channel_reindex_map]
  ext k l
  simp [Matrix.submatrix_apply, Matrix.kronecker, Matrix.single, mul_comm]

/-- The reversed tree is exactly the original one-way channel conjugated by the
two party swaps. -/
theorem reverseOneWayProtocol_realization {a b c d outcome : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype outcome]
    (L : OneWayLOCC a c b d outcome) :
    (reverseOneWayProtocol L).realization =
      (Channel.reindex (Equiv.prodComm c d)).comp
        (L.toChannel.comp (Channel.reindex (Equiv.prodComm b a))) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  rw [MatrixMap.map_eq_sum_single _ X, MatrixMap.map_eq_sum_single _ X]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  change (reverseOneWayProtocol L).realization.map (Matrix.single i j (1 : ℂ)) =
    (Channel.reindex (Equiv.prodComm c d)).map
      (L.toChannel.map ((Channel.reindex (Equiv.prodComm b a)).map
        (Matrix.single i j (1 : ℂ))))
  rw [reverseOneWayProtocol_realization_map, L.toChannel_map]
  simp only [LinearMap.sum_apply]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro result _
  exact (g39b_swap_kron_single (L.aliceInstrument.branch result)
    (L.bobChannel result).map i j).symm

/-- Bob-to-Alice teleportation with independent spectators, obtained by
reversing the explicit one-way tree. -/
def reverseTwoSpectatorTeleportationProtocol (q ra rb : Type)
    [Fintype q] [DecidableEq q] [Nonempty q]
    [Fintype ra] [DecidableEq ra] [Fintype rb] [DecidableEq rb] :
    MultiRoundLOCC (Prod q rb) (Prod (Prod q q) ra)
      (Prod q rb) (Prod PUnit.{1} ra) :=
  reverseOneWayProtocol (twoSpectatorTeleportationLOCC q ra rb)

@[simp] theorem reverseTwoSpectatorTeleportationProtocol_maxBellCost
    (q ra rb : Type) [Fintype q] [DecidableEq q] [Nonempty q]
    [Fintype ra] [DecidableEq ra] [Fintype rb] [DecidableEq rb] :
    (reverseTwoSpectatorTeleportationProtocol q ra rb).maxBellCost = 0 := by
  simp [reverseTwoSpectatorTeleportationProtocol]

/-- The physical input state for the reversed teleportation tree. -/
def reverseTwoSpectatorTeleportationLoadedState {q ra rb : Type}
    [Fintype q] [DecidableEq q] [Nonempty q]
    [Fintype ra] [DecidableEq ra] [Fintype rb] [DecidableEq rb]
    (ρ : State (Prod q (Prod ra rb))) :
    State (Prod (Prod q rb) (Prod (Prod q q) ra)) :=
  (twoSpectatorTeleportationLoadedState ρ).reindex
    (Equiv.prodComm (Prod (Prod q q) ra) (Prod q rb))

/-- The message/spectator order relabelled as the reversed physical output. -/
def reverseTwoSpectatorTeleportationLoadedOutputEquiv (q ra rb : Type) :
    Prod q (Prod ra rb) ≃ Prod (Prod q rb) (Prod PUnit.{1} ra) where
  toFun x := ((x.1, x.2.2), (PUnit.unit, x.2.1))
  invFun x := (x.1.1, (x.2.2, x.1.2))
  left_inv := by intro x; rfl
  right_inv := by intro x; cases x.2.1; rfl

/-- Exact state correctness of the Bob-to-Alice adaptive teleportation tree. -/
theorem reverseTwoSpectatorTeleportationProtocol_applyState_loaded
    (q ra rb : Type) [Fintype q] [DecidableEq q] [Nonempty q]
    [Fintype ra] [DecidableEq ra] [Fintype rb] [DecidableEq rb]
    (ρ : State (Prod q (Prod ra rb))) :
    (reverseTwoSpectatorTeleportationProtocol q ra rb).realization.applyState
        (reverseTwoSpectatorTeleportationLoadedState ρ) =
      ρ.reindex (reverseTwoSpectatorTeleportationLoadedOutputEquiv q ra rb) := by
  have h := congrArg (fun σ : State (Prod (Prod PUnit.{1} ra) (Prod q rb)) =>
      σ.reindex (Equiv.prodComm (Prod PUnit.{1} ra) (Prod q rb)))
    (twoSpectatorTeleportationLOCC_applyState_loaded q ra rb ρ)
  rw [show (reverseTwoSpectatorTeleportationProtocol q ra rb).realization =
      (Channel.reindex (Equiv.prodComm (Prod PUnit.{1} ra) (Prod q rb))).comp
        ((twoSpectatorTeleportationLOCC q ra rb).toChannel.comp
          (Channel.reindex (Equiv.prodComm (Prod q rb) (Prod (Prod q q) ra)))) by
    exact reverseOneWayProtocol_realization _]
  simp only [reverseTwoSpectatorTeleportationLoadedState, Channel.applyState_comp,
    Channel.reindex_applyState] at h ⊢
  apply State.ext
  have hm := congrArg State.matrix h
  ext i j
  exact congrFun (congrFun hm i) j

/-- Spectral projector onto the `+1` eigenspace of a Hermitian involution. -/
def eigenPlus {b : Type} [Fintype b] [DecidableEq b] (B : CMatrix b) : CMatrix b :=
  (2 : ℂ)⁻¹ • (1 + B)

/-- Spectral projector onto the `-1` eigenspace of a Hermitian involution. -/
def eigenMinus {b : Type} [Fintype b] [DecidableEq b] (B : CMatrix b) : CMatrix b :=
  (2 : ℂ)⁻¹ • (1 - B)

private lemma eigenPlus_isHermitian {b : Type} [Fintype b] [DecidableEq b]
    (B : CMatrix b) (hB : B.IsHermitian) : (eigenPlus B).IsHermitian := by
  simp [eigenPlus, Matrix.IsHermitian, Matrix.conjTranspose_add, hB.eq]

private lemma eigenMinus_isHermitian {b : Type} [Fintype b] [DecidableEq b]
    (B : CMatrix b) (hB : B.IsHermitian) : (eigenMinus B).IsHermitian := by
  simp [eigenMinus, Matrix.IsHermitian, Matrix.conjTranspose_sub, hB.eq]

private lemma eigenPlus_mul_self {b : Type} [Fintype b] [DecidableEq b]
    (B : CMatrix b) (hB2 : B * B = 1) : eigenPlus B * eigenPlus B = eigenPlus B := by
  simp only [eigenPlus, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, hB2]
  module

private lemma eigenMinus_mul_self {b : Type} [Fintype b] [DecidableEq b]
    (B : CMatrix b) (hB2 : B * B = 1) : eigenMinus B * eigenMinus B = eigenMinus B := by
  simp only [eigenMinus, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, hB2]
  module

private lemma eigenPlus_mul_eigenMinus {b : Type} [Fintype b] [DecidableEq b]
    (B : CMatrix b) (hB2 : B * B = 1) : eigenPlus B * eigenMinus B = 0 := by
  simp only [eigenPlus, eigenMinus, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
    Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hB2]
  module

private lemma eigenMinus_mul_eigenPlus {b : Type} [Fintype b] [DecidableEq b]
    (B : CMatrix b) (hB2 : B * B = 1) : eigenMinus B * eigenPlus B = 0 := by
  simp only [eigenPlus, eigenMinus, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
    Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hB2]
  module

private lemma eigenPlus_add_eigenMinus {b : Type} [Fintype b] [DecidableEq b]
    (B : CMatrix b) : eigenPlus B + eigenMinus B = 1 := by
  simp only [eigenPlus, eigenMinus]
  module

/-- Bob's coherent record: the `+1` block is labelled `0`, and the `-1` block
is labelled `1`.  No nonzeroness assumption on either eigenspace is needed. -/
def eigenLabelMatrix {b : Type} [Fintype b] [DecidableEq b] (B : CMatrix b) :
    Matrix (Prod b (Fin 2)) b ℂ :=
  fun jq i => if jq.2 = 0 then eigenPlus B jq.1 i else eigenMinus B jq.1 i

/-- A second isometry spanning the orthogonal complement of the coherent-label
range.  It is used only to make uncomputation trace preserving on every input. -/
def eigenLabelComplementMatrix {b : Type} [Fintype b] [DecidableEq b] (B : CMatrix b) :
    Matrix (Prod b (Fin 2)) b ℂ :=
  fun jq i => if jq.2 = 0 then eigenMinus B jq.1 i else eigenPlus B jq.1 i

private lemma eigenLabel_conjTranspose_mul_self_decomp {b : Type} [Fintype b] [DecidableEq b]
    (B : CMatrix b) :
    (eigenLabelMatrix B)ᴴ * eigenLabelMatrix B =
      (eigenPlus B)ᴴ * eigenPlus B + (eigenMinus B)ᴴ * eigenMinus B := by
  ext i j
  simp [eigenLabelMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.add_apply, Finset.sum_add_distrib]

private lemma eigenLabelComplement_conjTranspose_mul_self_decomp {b : Type}
    [Fintype b] [DecidableEq b] (B : CMatrix b) :
    (eigenLabelComplementMatrix B)ᴴ * eigenLabelComplementMatrix B =
      (eigenMinus B)ᴴ * eigenMinus B + (eigenPlus B)ᴴ * eigenPlus B := by
  ext i j
  simp [eigenLabelComplementMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.add_apply, Finset.sum_add_distrib]

private lemma eigenLabelComplement_conjTranspose_mul_label {b : Type}
    [Fintype b] [DecidableEq b] (B : CMatrix b) :
    (eigenLabelComplementMatrix B)ᴴ * eigenLabelMatrix B =
      (eigenMinus B)ᴴ * eigenPlus B + (eigenPlus B)ᴴ * eigenMinus B := by
  ext i j
  simp [eigenLabelComplementMatrix, eigenLabelMatrix, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.add_apply,
    Finset.sum_add_distrib]

/-- The coherent record is a genuine finite reference isometry. -/
def eigenLabelIsometry {b : Type} [Fintype b] [DecidableEq b]
    (B : CMatrix b) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    ReferenceIsometry b (Prod b (Fin 2)) where
  matrix := eigenLabelMatrix B
  isometry := by
    rw [eigenLabel_conjTranspose_mul_self_decomp,
      (eigenPlus_isHermitian B hB).eq, (eigenMinus_isHermitian B hB).eq,
      eigenPlus_mul_self B hB2, eigenMinus_mul_self B hB2,
      eigenPlus_add_eigenMinus]

private lemma eigenLabelComplement_isometry {b : Type} [Fintype b] [DecidableEq b]
    (B : CMatrix b) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    (eigenLabelComplementMatrix B)ᴴ * eigenLabelComplementMatrix B = 1 := by
  rw [eigenLabelComplement_conjTranspose_mul_self_decomp,
    (eigenPlus_isHermitian B hB).eq, (eigenMinus_isHermitian B hB).eq,
    eigenPlus_mul_self B hB2, eigenMinus_mul_self B hB2, add_comm,
    eigenPlus_add_eigenMinus]

private lemma eigenLabelComplement_conjTranspose_mul_label_zero {b : Type}
    [Fintype b] [DecidableEq b] (B : CMatrix b) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    (eigenLabelComplementMatrix B)ᴴ * eigenLabelMatrix B = 0 := by
  rw [eigenLabelComplement_conjTranspose_mul_label,
    (eigenPlus_isHermitian B hB).eq, (eigenMinus_isHermitian B hB).eq,
    eigenMinus_mul_eigenPlus B hB2, eigenPlus_mul_eigenMinus B hB2, add_zero]

private lemma eigenLabel_range_complement_complete {b : Type} [Fintype b] [DecidableEq b]
    (B : CMatrix b) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    eigenLabelMatrix B * (eigenLabelMatrix B)ᴴ +
      eigenLabelComplementMatrix B * (eigenLabelComplementMatrix B)ᴴ = 1 := by
  have hpp : eigenPlus B * (eigenPlus B)ᴴ = eigenPlus B := by
    rw [(eigenPlus_isHermitian B hB).eq]
    exact eigenPlus_mul_self B hB2
  have hmm : eigenMinus B * (eigenMinus B)ᴴ = eigenMinus B := by
    rw [(eigenMinus_isHermitian B hB).eq]
    exact eigenMinus_mul_self B hB2
  have hpm : eigenPlus B * (eigenMinus B)ᴴ = 0 := by
    rw [(eigenMinus_isHermitian B hB).eq]
    exact eigenPlus_mul_eigenMinus B hB2
  have hmp : eigenMinus B * (eigenPlus B)ᴴ = 0 := by
    rw [(eigenPlus_isHermitian B hB).eq]
    exact eigenMinus_mul_eigenPlus B hB2
  have hpp' (j k : b) :
      (∑ i, eigenPlus B j i * (starRingEnd ℂ) (eigenPlus B k i)) = eigenPlus B j k := by
    have h := congrFun (congrFun hpp j) k
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hmm' (j k : b) :
      (∑ i, eigenMinus B j i * (starRingEnd ℂ) (eigenMinus B k i)) = eigenMinus B j k := by
    have h := congrFun (congrFun hmm j) k
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hpm' (j k : b) :
      (∑ i, eigenPlus B j i * (starRingEnd ℂ) (eigenMinus B k i)) = 0 := by
    have h := congrFun (congrFun hpm j) k
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hmp' (j k : b) :
      (∑ i, eigenMinus B j i * (starRingEnd ℂ) (eigenPlus B k i)) = 0 := by
    have h := congrFun (congrFun hmp j) k
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hs (j k : b) : eigenPlus B j k + eigenMinus B j k = (1 : CMatrix b) j k := by
    exact congrFun (congrFun (eigenPlus_add_eigenMinus B) j) k
  ext jq kr
  rcases jq with ⟨j, q⟩
  rcases kr with ⟨k, r⟩
  fin_cases q <;> fin_cases r
  · simp [eigenLabelMatrix, eigenLabelComplementMatrix, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.one_apply]
    rw [hpp', hmm']
    simpa [Matrix.one_apply] using hs j k
  · simp [eigenLabelMatrix, eigenLabelComplementMatrix, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.add_apply]
    rw [hpm', hmp']
    simp
  · simp [eigenLabelMatrix, eigenLabelComplementMatrix, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.add_apply]
    rw [hmp', hpm']
    simp
  · simp [eigenLabelMatrix, eigenLabelComplementMatrix, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.one_apply]
    rw [hmm', hpp', add_comm]
    simpa [Matrix.one_apply] using hs j k

/-- The two Kraus operators for Bob's trace-preserving uncomputation.  On the
recorded range the second Kraus operator vanishes. -/
def eigenUncomputeKraus {b : Type} [Fintype b] [DecidableEq b] (B : CMatrix b) :
    Fin 2 → Matrix b (Prod b (Fin 2)) ℂ
  | 0 => (eigenLabelMatrix B)ᴴ
  | 1 => (eigenLabelComplementMatrix B)ᴴ

private lemma eigenUncomputeKraus_complete {b : Type} [Fintype b] [DecidableEq b]
    (B : CMatrix b) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    MatrixMap.krausAdjoint (eigenUncomputeKraus B) 1 = 1 := by
  simpa [MatrixMap.krausAdjoint, eigenUncomputeKraus, Fin.sum_univ_two] using
    eigenLabel_range_complement_complete B hB hB2

/-- Bob's full CPTP uncomputation, including the complement of the recorded
range so that trivial eigenspaces and arbitrary intermediate matrices are
handled without postselection. -/
def eigenUncomputeChannel {b : Type} [Fintype b] [DecidableEq b]
    (B : CMatrix b) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    Channel (Prod b (Fin 2)) b :=
  channelOfKraus (eigenUncomputeKraus B) (eigenUncomputeKraus_complete B hB hB2)

/-- The one-sided rotation `cos x · I + i sin x · A`. -/
def localRotation {a : Type} [Fintype a] [DecidableEq a] (x : ℝ) (A : CMatrix a) : CMatrix a :=
  (Real.cos x : ℂ) • 1 + (Complex.I * (Real.sin x : ℂ)) • A

private lemma g39b_add_smul_mul_sub_smul {s : Type} [Fintype s] [DecidableEq s]
    (c d : ℂ) (K : CMatrix s) (hK : K * K = 1) :
    (c • 1 + d • K) * (c • 1 - d • K) = (c * c - d * d) • 1 := by
  have h1 : (c • 1 + d • K) * (c • 1 - d • K) =
      (c • 1 + d • K) * (c • 1) - (c • 1 + d • K) * (d • K) := by rw [Matrix.mul_sub]
  have h2 : (c • 1 + d • K) * (c • 1) = c • (c • 1) + d • (c • K) := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one]
  have h3 : (c • 1 + d • K) * (d • K) = c • (d • K) + d • (d • (K * K)) := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  rw [h1, h2, h3]
  simp only [smul_smul, hK]
  rw [mul_comm d c]
  have hcancel : (c * c) • (1 : CMatrix s) + (c * d) • K -
      ((c * d) • K + (d * d) • (1 : CMatrix s)) =
      (c * c) • (1 : CMatrix s) - (d * d) • (1 : CMatrix s) := by abel
  rw [hcancel, ← sub_smul]

private lemma localRotation_mem_unitaryGroup {a : Type} [Fintype a] [DecidableEq a]
    (x : ℝ) (A : CMatrix a) (hA : A.IsHermitian) (hA2 : A * A = 1) :
    localRotation x A ∈ Matrix.unitaryGroup a ℂ := by
  have hct : (localRotation x A)ᴴ =
      (Real.cos x : ℂ) • 1 - (Complex.I * (Real.sin x : ℂ)) • A := by
    simp only [localRotation, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hA.eq, Complex.star_def, Complex.conj_ofReal,
      star_mul', Complex.conj_I]
    rw [sub_eq_add_neg, ← neg_smul]
    congr 2
    ring
  have htrig : (Real.cos x : ℂ) * (Real.cos x : ℂ) -
      (Complex.I * (Real.sin x : ℂ)) * (Complex.I * (Real.sin x : ℂ)) = 1 := by
    calc
      _ = (Real.cos x : ℂ) ^ 2 - (Complex.I * Complex.I) * (Real.sin x : ℂ) ^ 2 := by ring
      _ = (Real.cos x : ℂ) ^ 2 + (Real.sin x : ℂ) ^ 2 := by rw [Complex.I_mul_I]; ring
      _ = ((Real.cos x ^ 2 + Real.sin x ^ 2 : ℝ) : ℂ) := by push_cast; ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq]; simp
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hct]
  have h1 := g39b_add_smul_mul_sub_smul (Real.cos x : ℂ) (Complex.I * (Real.sin x : ℂ)) A hA2
  unfold localRotation
  rw [h1, htrig, one_smul]

private lemma localRotation_neg {a : Type} [Fintype a] [DecidableEq a]
    (x : ℝ) (A : CMatrix a) :
    localRotation (-x) A =
      (Real.cos x : ℂ) • 1 - (Complex.I * (Real.sin x : ℂ)) • A := by
  simp only [localRotation, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg,
    sub_eq_add_neg]
  rw [neg_smul]

/-- Alice's controlled local rotation on `A × label`: label `0` applies angle
`+x`, label `1` applies angle `-x`. -/
def controlledLocalRotation {a : Type} [Fintype a] [DecidableEq a]
    (x : ℝ) (A : CMatrix a) : CMatrix (Prod a (Fin 2)) :=
  fun iq jr => if iq.2 = jr.2 then
    localRotation (if iq.2 = 0 then x else -x) A iq.1 jr.1 else 0

private lemma controlledLocalRotation_mem_unitaryGroup {a : Type} [Fintype a] [DecidableEq a]
    (x : ℝ) (A : CMatrix a) (hA : A.IsHermitian) (hA2 : A * A = 1) :
    controlledLocalRotation x A ∈ Matrix.unitaryGroup (Prod a (Fin 2)) ℂ := by
  have h0 := Matrix.mem_unitaryGroup_iff.mp (localRotation_mem_unitaryGroup x A hA hA2)
  have h1 := Matrix.mem_unitaryGroup_iff.mp (localRotation_mem_unitaryGroup (-x) A hA hA2)
  rw [Matrix.star_eq_conjTranspose] at h0 h1
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext iq jr
  rcases iq with ⟨i, q⟩
  rcases jr with ⟨j, r⟩
  fin_cases q <;> fin_cases r
  · have h := congrFun (congrFun h0 i) j
    simpa [controlledLocalRotation, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply] using h
  · simp [controlledLocalRotation, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
  · simp [controlledLocalRotation, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
  · have h := congrFun (congrFun h1 i) j
    simpa [controlledLocalRotation, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply] using h

private lemma eigenPlus_sub_eigenMinus {b : Type} [Fintype b] [DecidableEq b]
    (B : CMatrix b) : eigenPlus B - eigenMinus B = B := by
  simp only [eigenPlus, eigenMinus]
  module

/-- Bob's coherent label isometry, in the `(A × label) × B` wire order used
between the two teleportations. -/
def jointEigenLabelMatrix {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (B : CMatrix b) :
    Matrix (Prod (Prod a (Fin 2)) b) (Prod a b) ℂ :=
  fun p ij => if p.1.1 = ij.1 then eigenLabelMatrix B (p.2, p.1.2) ij.2 else 0

/-- The complementary record in the same wire order. -/
def jointEigenLabelComplementMatrix {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (B : CMatrix b) :
    Matrix (Prod (Prod a (Fin 2)) b) (Prod a b) ℂ :=
  fun p ij => if p.1.1 = ij.1 then eigenLabelComplementMatrix B (p.2, p.1.2) ij.2 else 0

private lemma jointEigenLabel_main_block_identity {a b : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (x : ℝ) (A : CMatrix a) (B : CMatrix b) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    (jointEigenLabelMatrix B)ᴴ *
        Matrix.kronecker (controlledLocalRotation x A) (1 : CMatrix b) *
          jointEigenLabelMatrix B =
      Matrix.kronecker (localRotation x A) (eigenPlus B) +
        Matrix.kronecker (localRotation (-x) A) (eigenMinus B) := by
  have hp : (eigenPlus B)ᴴ * eigenPlus B = eigenPlus B := by
    rw [(eigenPlus_isHermitian B hB).eq]
    exact eigenPlus_mul_self B hB2
  have hm : (eigenMinus B)ᴴ * eigenMinus B = eigenMinus B := by
    rw [(eigenMinus_isHermitian B hB).eq]
    exact eigenMinus_mul_self B hB2
  have hp' (j j' : b) :
      (∑ k, (starRingEnd ℂ) (eigenPlus B k j) * eigenPlus B k j') = eigenPlus B j j' := by
    have h := congrFun (congrFun hp j) j'
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hm' (j j' : b) :
      (∑ k, (starRingEnd ℂ) (eigenMinus B k j) * eigenMinus B k j') = eigenMinus B j j' := by
    have h := congrFun (congrFun hm j) j'
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hp'' (L : ℂ) (j j' : b) :
      (∑ k, (starRingEnd ℂ) (eigenPlus B k j) * (L * eigenPlus B k j')) =
        L * eigenPlus B j j' := by
    calc
      _ = L * ∑ k, (starRingEnd ℂ) (eigenPlus B k j) * eigenPlus B k j' := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by rw [hp']
  have hm'' (L : ℂ) (j j' : b) :
      (∑ k, (starRingEnd ℂ) (eigenMinus B k j) * (L * eigenMinus B k j')) =
        L * eigenMinus B j j' := by
    calc
      _ = L * ∑ k, (starRingEnd ℂ) (eigenMinus B k j) * eigenMinus B k j' := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by rw [hm']
  ext ij kl
  rcases ij with ⟨i, j⟩
  rcases kl with ⟨i', j'⟩
  simp [jointEigenLabelMatrix, controlledLocalRotation, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kronecker, Fintype.sum_prod_type,
    Fin.sum_univ_two, Matrix.one_apply, Matrix.add_apply]
  simp_rw [apply_ite (starRingEnd ℂ)]
  simp [eigenLabelMatrix, mul_assoc]
  rw [hp'', hm'']

/-- The central coherent-circuit identity: after the label goes to Alice and
back, Bob's principal uncompute Kraus operator gives exactly the desired gate. -/
theorem jointEigenLabel_controlledLocalRotation {a b : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (x : ℝ) (A : CMatrix a) (B : CMatrix b) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    (jointEigenLabelMatrix B)ᴴ *
        Matrix.kronecker (controlledLocalRotation x A) (1 : CMatrix b) *
          jointEigenLabelMatrix B = rotationGate x A B := by
  rw [jointEigenLabel_main_block_identity x A B hB hB2, localRotation_neg]
  have hs := eigenPlus_add_eigenMinus B
  have hd := eigenPlus_sub_eigenMinus B
  unfold rotationGate
  rw [← Matrix.one_kronecker_one]
  ext ij kl
  rcases ij with ⟨i, j⟩
  rcases kl with ⟨i', j'⟩
  have hs' := congrFun (congrFun hs j) j'
  have hd' := congrFun (congrFun hd j) j'
  simp only [localRotation, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply] at *
  linear_combination (Real.cos x : ℂ) * (if i = i' then (1 : ℂ) else 0) * hs' +
    (Complex.I * (Real.sin x : ℂ)) * A i i' * hd'

private lemma jointEigenLabel_complement_block_zero {a b : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (x : ℝ) (A : CMatrix a) (B : CMatrix b) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    (jointEigenLabelComplementMatrix B)ᴴ *
        Matrix.kronecker (controlledLocalRotation x A) (1 : CMatrix b) *
          jointEigenLabelMatrix B = (0 : CMatrix (Prod a b)) := by
  have hmp : (eigenMinus B)ᴴ * eigenPlus B = 0 := by
    rw [(eigenMinus_isHermitian B hB).eq]
    exact eigenMinus_mul_eigenPlus B hB2
  have hpm : (eigenPlus B)ᴴ * eigenMinus B = 0 := by
    rw [(eigenPlus_isHermitian B hB).eq]
    exact eigenPlus_mul_eigenMinus B hB2
  have hmp' (L : ℂ) (j j' : b) :
      (∑ k, (starRingEnd ℂ) (eigenMinus B k j) * (L * eigenPlus B k j')) = 0 := by
    have h := congrFun (congrFun hmp j) j'
    have h0 : (∑ k, (starRingEnd ℂ) (eigenMinus B k j) * eigenPlus B k j') = 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    calc
      _ = L * ∑ k, (starRingEnd ℂ) (eigenMinus B k j) * eigenPlus B k j' := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = 0 := by rw [h0, mul_zero]
  have hpm' (L : ℂ) (j j' : b) :
      (∑ k, (starRingEnd ℂ) (eigenPlus B k j) * (L * eigenMinus B k j')) = 0 := by
    have h := congrFun (congrFun hpm j) j'
    have h0 : (∑ k, (starRingEnd ℂ) (eigenPlus B k j) * eigenMinus B k j') = 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    calc
      _ = L * ∑ k, (starRingEnd ℂ) (eigenPlus B k j) * eigenMinus B k j' := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = 0 := by rw [h0, mul_zero]
  ext ij kl
  rcases ij with ⟨i, j⟩
  rcases kl with ⟨i', j'⟩
  simp [jointEigenLabelComplementMatrix, jointEigenLabelMatrix, controlledLocalRotation,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker, Fintype.sum_prod_type,
    Fin.sum_univ_two, Matrix.one_apply, Matrix.zero_apply]
  simp_rw [apply_ite (starRingEnd ℂ)]
  simp [eigenLabelComplementMatrix, eigenLabelMatrix, mul_assoc]
  rw [hmp', hpm']
  simp

private lemma controlledLocalRotation_zero {a : Type} [Fintype a] [DecidableEq a]
    (A : CMatrix a) : controlledLocalRotation 0 A = 1 := by
  ext iq jr
  rcases iq with ⟨i, q⟩
  rcases jr with ⟨j, r⟩
  by_cases hij : i = j <;> by_cases hqr : q = r <;>
    simp [controlledLocalRotation, localRotation, Matrix.one_apply, hij, hqr]

private lemma localRotation_zero_one {a : Type} [Fintype a] [DecidableEq a] :
    localRotation 0 (1 : CMatrix a) = 1 := by
  simp [localRotation]

/-- The coherent record as one isometry from `A × B` to `(A × label) × B`. -/
def jointEigenLabelIsometry {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (B : CMatrix b) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    ReferenceIsometry (Prod a b) (Prod (Prod a (Fin 2)) b) where
  matrix := jointEigenLabelMatrix B
  isometry := by
    calc
      (jointEigenLabelMatrix B)ᴴ * jointEigenLabelMatrix B =
          (jointEigenLabelMatrix B)ᴴ *
            Matrix.kronecker (controlledLocalRotation 0 (1 : CMatrix a)) (1 : CMatrix b) *
              jointEigenLabelMatrix B := by
        rw [controlledLocalRotation_zero]
        simp only [Matrix.kronecker]
        rw [Matrix.one_kronecker_one, Matrix.mul_one]
      _ = Matrix.kronecker (localRotation 0 (1 : CMatrix a)) (eigenPlus B) +
          Matrix.kronecker (localRotation 0 (1 : CMatrix a)) (eigenMinus B) := by
        simpa only [neg_zero] using
          (jointEigenLabel_main_block_identity 0 (1 : CMatrix a) B hB hB2)
      _ = 1 := by
        rw [localRotation_zero_one]
        simp only [Matrix.kronecker]
        rw [← Matrix.kronecker_add, eigenPlus_add_eigenMinus, Matrix.one_kronecker_one]

/-- Alice's controlled rotation as a reference isometry. -/
def controlledLocalRotationIsometry {a : Type} [Fintype a] [DecidableEq a]
    (x : ℝ) (A : CMatrix a) (hA : A.IsHermitian) (hA2 : A * A = 1) :
    ReferenceIsometry (Prod a (Fin 2)) (Prod a (Fin 2)) where
  matrix := controlledLocalRotation x A
  isometry := by
    have h := Matrix.mem_unitaryGroup_iff'.mp
      (controlledLocalRotation_mem_unitaryGroup x A hA hA2)
    rwa [Matrix.star_eq_conjTranspose] at h

/-- The two Kraus operators in the `(A × label) × B` wire order. -/
def jointEigenUncomputeKraus {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (B : CMatrix b) :
    Fin 2 → Matrix (Prod a b) (Prod (Prod a (Fin 2)) b) ℂ
  | 0 => (jointEigenLabelMatrix B)ᴴ
  | 1 => (jointEigenLabelComplementMatrix B)ᴴ

private lemma jointEigenUncomputeKraus_complete {a b : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (B : CMatrix b) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    MatrixMap.krausAdjoint (jointEigenUncomputeKraus (a := a) B) 1 = 1 := by
  have h := eigenLabel_range_complement_complete B hB hB2
  simp only [MatrixMap.krausAdjoint, Matrix.mul_one, jointEigenUncomputeKraus,
    Fin.sum_univ_two]
  ext p p'
  rcases p with ⟨⟨i, q⟩, j⟩
  rcases p' with ⟨⟨i', q'⟩, j'⟩
  by_cases hi : i = i'
  · subst i'
    have he := congrFun (congrFun h (j, q)) (j', q')
    simpa [jointEigenLabelMatrix, jointEigenLabelComplementMatrix, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.add_apply,
      Matrix.one_apply, and_comm] using he
  · have hi' : i' ≠ i := Ne.symm hi
    simp [jointEigenLabelMatrix, jointEigenLabelComplementMatrix, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.add_apply, hi]
    simp_rw [apply_ite (starRingEnd ℂ)]
    simp [hi']

/-- Full CPTP uncomputation in the between-teleportation wire order. -/
def jointEigenUncomputeChannel {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (B : CMatrix b) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    Channel (Prod (Prod a (Fin 2)) b) (Prod a b) :=
  channelOfKraus (jointEigenUncomputeKraus B) (jointEigenUncomputeKraus_complete B hB hB2)

/-- Alice's controlled rotation tensored with Bob's untouched system. -/
def middleControlledRotationIsometry {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (x : ℝ) (A : CMatrix a)
    (hA : A.IsHermitian) (hA2 : A * A = 1) :
    ReferenceIsometry (Prod (Prod a (Fin 2)) b) (Prod (Prod a (Fin 2)) b) :=
  (controlledLocalRotationIsometry x A hA hA2).prod
    (ReferenceIsometry.ofEquiv (Equiv.refl b))

private lemma middleControlledRotationIsometry_matrix {a b : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (x : ℝ) (A : CMatrix a) (hA : A.IsHermitian) (hA2 : A * A = 1) :
    (middleControlledRotationIsometry (b := b) x A hA hA2).matrix =
      Matrix.kronecker (controlledLocalRotation x A) (1 : CMatrix b) := by
  ext p p'
  by_cases h : p.2 = p'.2 <;>
    simp [middleControlledRotationIsometry, ReferenceIsometry.prod,
      ReferenceIsometry.ofEquiv, controlledLocalRotationIsometry,
      Matrix.kronecker, Matrix.kroneckerMap, Matrix.one_apply, h]

/-- The coherent record/controlled-rotation/uncompute circuit, written before
inserting the two exact teleportation identities. -/
def coherentRotationCircuit {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (x : ℝ) (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    Channel (Prod a b) (Prod a b) :=
  (jointEigenUncomputeChannel B hB hB2).comp
    ((Channel.ofReferenceIsometry (middleControlledRotationIsometry (b := b) x A hA hA2)).comp
      (Channel.ofReferenceIsometry (jointEigenLabelIsometry (a := a) B hB hB2)))

/-- The full matrix action of the coherent circuit is the target unitary
conjugation.  The second uncompute branch is exactly zero on the recorded range. -/
theorem coherentRotationCircuit_map {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (x : ℝ) (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1)
    (X : CMatrix (Prod a b)) :
    (coherentRotationCircuit x A B hA hA2 hB hB2).map X =
      rotationGate x A B * X * (rotationGate x A B)ᴴ := by
  let J := jointEigenLabelMatrix (a := a) B
  let Jc := jointEigenLabelComplementMatrix (a := a) B
  let U := Matrix.kronecker (controlledLocalRotation x A) (1 : CMatrix b)
  have hmiddle := middleControlledRotationIsometry_matrix (b := b) x A hA hA2
  change (jointEigenUncomputeChannel B hB hB2).map
    ((Channel.ofReferenceIsometry (middleControlledRotationIsometry (b := b) x A hA hA2)).map
      ((Channel.ofReferenceIsometry (jointEigenLabelIsometry (a := a) B hB hB2)).map X)) = _
  simp only [Channel.ofReferenceIsometry_map, MatrixMap.ofReferenceIsometry_apply]
  change (jointEigenUncomputeChannel B hB hB2).map
    ((middleControlledRotationIsometry (b := b) x A hA hA2).matrix *
      (J * X * Jᴴ) * (middleControlledRotationIsometry (b := b) x A hA hA2).matrixᴴ) = _
  rw [hmiddle]
  change (∑ s : Fin 2, jointEigenUncomputeKraus B s *
    (U * (J * X * Jᴴ) * Uᴴ) * (jointEigenUncomputeKraus B s)ᴴ) = _
  rw [Fin.sum_univ_two]
  simp only [jointEigenUncomputeKraus, Matrix.conjTranspose_conjTranspose]
  change (Jᴴ * (U * (J * X * Jᴴ) * Uᴴ) * J) +
    (Jcᴴ * (U * (J * X * Jᴴ) * Uᴴ) * Jc) = _
  have hmain : Jᴴ * (U * (J * X * Jᴴ) * Uᴴ) * J =
      (Jᴴ * U * J) * X * (Jᴴ * U * J)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hcomp : Jcᴴ * (U * (J * X * Jᴴ) * Uᴴ) * Jc =
      (Jcᴴ * U * J) * X * (Jcᴴ * U * J)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [hmain, hcomp]
  have hmainK : Jᴴ * U * J = rotationGate x A B :=
    jointEigenLabel_controlledLocalRotation x A B hB hB2
  have hcompK : Jcᴴ * U * J = 0 :=
    jointEigenLabel_complement_block_zero x A B hB hB2
  rw [hmainK, hcompK]
  simp

/-- The abstract coherent circuit is exactly the target unitary channel. -/
theorem coherentRotationCircuit_eq_unitaryChannel {a b : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (x : ℝ) (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    coherentRotationCircuit x A B hA hA2 hB hB2 =
      unitaryChannel (rotationGate x A B)
        (rotationGate_mem_unitaryGroup x A B hA hA2 hB hB2) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  rw [coherentRotationCircuit_map, unitaryChannel_map]

/-- Sequential composition of finite adaptive trees.  Every terminal leaf of
`P` is replaced by `Q`, after the leaf's two local channels. -/
private def g39b_seq {a b c d e f : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
    [Fintype f] [DecidableEq f] (P : MultiRoundLOCC a b c d)
    (Q : MultiRoundLOCC c d e f) : MultiRoundLOCC a b e f := by
  induction P with
  | terminal A B => exact (Q.prependAlice A).prependBob B
  | alice M cost next ih => exact .alice M cost (fun result => ih result Q)
  | bob M cost next ih => exact .bob M cost (fun result => ih result Q)

private lemma g39b_seq_realization_map {a b c d e f : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype e] [DecidableEq e] [Fintype f] [DecidableEq f]
    (P : MultiRoundLOCC a b c d) (Q : MultiRoundLOCC c d e f) :
    (g39b_seq P Q).realization.map = Q.realization.map.comp P.realization.map := by
  induction P with
  | terminal A B =>
      change ((Q.prependAlice A).prependBob B).realization.map =
        Q.realization.map.comp (A.prod B).map
      rw [MultiRoundLOCC.prependBob_realization_map,
        MultiRoundLOCC.prependAlice_realization_map]
      apply LinearMap.ext
      intro X
      simp only [LinearMap.comp_apply]
      congr 1
      change MatrixMap.kron A.map (Channel.idChannel _).map
        (MatrixMap.kron (Channel.idChannel _).map B.map X) =
          MatrixMap.kron A.map B.map X
      rw [MatrixMap.kron_comp_apply_general, g39b_id_comp_left, g39b_comp_id_right]
  | alice M cost next ih =>
      apply LinearMap.ext
      intro X
      simp only [g39b_seq, MultiRoundLOCC.realization, instrumentChannel,
        LinearMap.comp_apply, LinearMap.sum_apply]
      change (∑ result, (g39b_seq (next result) Q).realization.map
        (MatrixMap.kron (M.branch result) (Channel.idChannel _).map X)) =
          Q.realization.map (∑ result, (next result).realization.map
            (MatrixMap.kron (M.branch result) (Channel.idChannel _).map X))
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro result _
      exact LinearMap.congr_fun (ih result Q) _
  | bob M cost next ih =>
      apply LinearMap.ext
      intro X
      simp only [g39b_seq, MultiRoundLOCC.realization, instrumentChannel,
        LinearMap.comp_apply, LinearMap.sum_apply]
      change (∑ result, (g39b_seq (next result) Q).realization.map
        (MatrixMap.kron (Channel.idChannel _).map (M.branch result) X)) =
          Q.realization.map (∑ result, (next result).realization.map
            (MatrixMap.kron (Channel.idChannel _).map (M.branch result) X))
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro result _
      exact LinearMap.congr_fun (ih result Q) _

private lemma g39b_seq_maxBellCost_le {a b c d e f : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype e] [DecidableEq e] [Fintype f] [DecidableEq f]
    (P : MultiRoundLOCC a b c d) (Q : MultiRoundLOCC c d e f) :
    (g39b_seq P Q).maxBellCost ≤ P.maxBellCost + Q.maxBellCost := by
  induction P with
  | terminal A B => simp [g39b_seq]
  | alice M cost next ih =>
      change (Finset.univ.sup fun result =>
        cost result + (g39b_seq (next result) Q).maxBellCost) ≤
          (Finset.univ.sup fun result => cost result + (next result).maxBellCost) +
            Q.maxBellCost
      apply Finset.sup_le
      intro result
      have hhead := Finset.le_sup
        (f := fun result => cost result + (next result).maxBellCost)
        (Finset.mem_univ result)
      have htail := ih result Q
      omega
  | bob M cost next ih =>
      change (Finset.univ.sup fun result =>
        cost result + (g39b_seq (next result) Q).maxBellCost) ≤
          (Finset.univ.sup fun result => cost result + (next result).maxBellCost) +
            Q.maxBellCost
      apply Finset.sup_le
      intro result
      have hhead := Finset.le_sup
        (f := fun result => cost result + (next result).maxBellCost)
        (Finset.mem_univ result)
      have htail := ih result Q
      omega

/-- Split the two physical Bell halves into their two qubit wires. -/
def twoBellHalfEquiv : BellHalf 2 ≃ Prod (Fin 2) (Fin 2) where
  toFun x := (x.1, x.2.1)
  invFun x := (x.1, (x.2, PUnit.unit))
  left_inv := by intro x; cases x.2.2; rfl
  right_inv := by intro x; rfl

/-- Alice's input-wire permutation before the first teleportation. -/
def highAngleAliceInputEquiv (a : Type) :
    Prod a (BellHalf 2) ≃ Prod (Fin 2) (Prod a (Fin 2)) where
  toFun x := (x.2.1, (x.1, x.2.2.1))
  invFun x := (x.2.1, (x.1, (x.2.2, PUnit.unit)))
  left_inv := by intro x; cases x.2.2.2; rfl
  right_inv := by intro x; rfl

/-- Bob's resource split before his coherent eigenspace record. -/
def highAngleBobInputEquiv (b : Type) :
    Prod b (BellHalf 2) ≃ Prod b (Prod (Fin 2) (Fin 2)) where
  toFun x := (x.1, (x.2.1, x.2.2.1))
  invFun x := (x.1, (x.2.1, (x.2.2, PUnit.unit)))
  left_inv := by intro x; cases x.2.2.2; rfl
  right_inv := by intro x; rfl

/-- Put Bob's recorded label, first Bell half, data, and second Bell half in
the input order of the reversed two-spectator teleportation tree. -/
def highAngleBobRecordEquiv (b : Type) :
    Prod (Prod b (Fin 2)) (Prod (Fin 2) (Fin 2)) ≃
      Prod (Prod (Fin 2) (Fin 2)) (Prod b (Fin 2)) where
  toFun x := ((x.1.2, x.2.1), (x.1.1, x.2.2))
  invFun x := ((x.2.1, x.1.1), (x.1.2, x.2.2))
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- Alice's local input preparation: only a wire permutation. -/
def highAngleAlicePreChannel (a : Type) [Fintype a] [DecidableEq a] :
    Channel (Prod a (BellHalf 2)) (Prod (Fin 2) (Prod a (Fin 2))) :=
  Channel.reindex (highAngleAliceInputEquiv a)

/-- Bob's local coherent record.  No measurement or eigenspace nonemptiness
assumption is involved. -/
def highAngleBobPreChannel {b : Type} [Fintype b] [DecidableEq b]
    (B : CMatrix b) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    Channel (Prod b (BellHalf 2))
      (Prod (Prod (Fin 2) (Fin 2)) (Prod b (Fin 2))) :=
  (Channel.reindex (highAngleBobRecordEquiv b)).comp
    (((Channel.ofReferenceIsometry (eigenLabelIsometry B hB hB2)).prod
      (Channel.idChannel (Prod (Fin 2) (Fin 2)))).comp
        (Channel.reindex (highAngleBobInputEquiv b)))

/-- Reorder Alice's returned label and data for the controlled rotation. -/
def highAngleMiddleAliceInputEquiv (a : Type) :
    Prod (Fin 2) (Prod a (Fin 2)) ≃ Prod (Prod a (Fin 2)) (Fin 2) where
  toFun x := ((x.2.1, x.1), x.2.2)
  invFun x := (x.1.2, (x.1.1, x.2))
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- Reorder Alice's rotated data and label for the return teleportation. -/
def highAngleMiddleAliceOutputEquiv (a : Type) :
    Prod (Prod a (Fin 2)) (Fin 2) ≃ Prod (Prod (Fin 2) (Fin 2)) a where
  toFun x := ((x.1.2, x.2), x.1.1)
  invFun x := ((x.2, x.1.1), x.1.2)
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- Remove the trivial sender output on Bob and arrange his second Bell half
and data for the return teleportation. -/
def highAngleMiddleBobEquiv (b : Type) :
    Prod PUnit.{1} (Prod b (Fin 2)) ≃ Prod (Fin 2) b where
  toFun x := (x.2.2, x.2.1)
  invFun x := (PUnit.unit, (x.2, x.1))
  left_inv := by intro x; cases x.1; rfl
  right_inv := by intro x; rfl

/-- Alice applies `exp(+ixA)` on label zero and `exp(-ixA)` on label one. -/
def highAngleMiddleAliceChannel {a : Type} [Fintype a] [DecidableEq a]
    (x : ℝ) (A : CMatrix a) (hA : A.IsHermitian) (hA2 : A * A = 1) :
    Channel (Prod (Fin 2) (Prod a (Fin 2)))
      (Prod (Prod (Fin 2) (Fin 2)) a) :=
  (Channel.reindex (highAngleMiddleAliceOutputEquiv a)).comp
    (((Channel.ofReferenceIsometry (controlledLocalRotationIsometry x A hA hA2)).prod
      (Channel.idChannel (Fin 2))).comp
        (Channel.reindex (highAngleMiddleAliceInputEquiv a)))

/-- Bob's matching local wire permutation between the teleportations. -/
def highAngleMiddleBobChannel (b : Type) [Fintype b] [DecidableEq b] :
    Channel (Prod PUnit.{1} (Prod b (Fin 2))) (Prod (Fin 2) b) :=
  Channel.reindex (highAngleMiddleBobEquiv b)

/-- Remove Alice's trivial sender output after the return teleportation. -/
def highAngleFinalAliceEquiv (a : Type) : Prod PUnit.{1} a ≃ a where
  toFun x := x.2
  invFun x := (PUnit.unit, x)
  left_inv := by intro x; cases x.1; rfl
  right_inv := by intro x; rfl

/-- Bob uncomputes the coherent label with both Kraus branches, so this final
step is trace preserving on the whole intermediate space. -/
def highAngleFinalBobChannel {b : Type} [Fintype b] [DecidableEq b]
    (B : CMatrix b) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    Channel (Prod (Fin 2) b) b :=
  (eigenUncomputeChannel B hB hB2).comp
    (Channel.reindex (Equiv.prodComm (Fin 2) b))

/-- The exact high-angle route as a finite adaptive two-teleportation tree.
The tree has zero internal numerical cost because its two Bell pairs are the
physical input of `effectiveChannel 2`; no additional pairs can be generated. -/
def highAngleProtocol {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (x : ℝ) (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    MultiRoundLOCC (Prod a (BellHalf 2)) (Prod b (BellHalf 2)) a b :=
  g39b_seq
    (g39b_seq
      (g39b_seq
        (g39b_seq
          (MultiRoundLOCC.terminal (highAngleAlicePreChannel a)
            (highAngleBobPreChannel B hB hB2))
          (reverseTwoSpectatorTeleportationProtocol (Fin 2) (Prod b (Fin 2))
            (Prod a (Fin 2))))
        (MultiRoundLOCC.terminal (highAngleMiddleAliceChannel x A hA hA2)
          (highAngleMiddleBobChannel b)))
      (twoSpectatorTeleportationProtocol (Fin 2) a b))
    (MultiRoundLOCC.terminal (Channel.reindex (highAngleFinalAliceEquiv a))
      (highAngleFinalBobChannel B hB hB2))

/-- The adaptive tree cannot spend more than the two physically supplied Bell
pairs; in fact every internal cost label is zero. -/
theorem highAngleProtocol_maxBellCost_le {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (x : ℝ) (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    (highAngleProtocol x A B hA hA2 hB hB2).maxBellCost ≤ 2 := by
  let P₀ := MultiRoundLOCC.terminal (highAngleAlicePreChannel a)
    (highAngleBobPreChannel B hB hB2)
  let P₁ := reverseTwoSpectatorTeleportationProtocol (Fin 2) (Prod b (Fin 2))
    (Prod a (Fin 2))
  let P₂ := MultiRoundLOCC.terminal (highAngleMiddleAliceChannel x A hA hA2)
    (highAngleMiddleBobChannel b)
  let P₃ := twoSpectatorTeleportationProtocol (Fin 2) a b
  let P₄ := MultiRoundLOCC.terminal (Channel.reindex (highAngleFinalAliceEquiv a))
    (highAngleFinalBobChannel B hB hB2)
  have h₀ := g39b_seq_maxBellCost_le P₀ P₁
  have h₁ := g39b_seq_maxBellCost_le (g39b_seq P₀ P₁) P₂
  have h₂ := g39b_seq_maxBellCost_le (g39b_seq (g39b_seq P₀ P₁) P₂) P₃
  have h₃ := g39b_seq_maxBellCost_le
    (g39b_seq (g39b_seq (g39b_seq P₀ P₁) P₂) P₃) P₄
  change (g39b_seq (g39b_seq (g39b_seq (g39b_seq P₀ P₁) P₂) P₃) P₄).maxBellCost ≤ 2
  have hP₀ : P₀.maxBellCost = 0 := rfl
  have hP₁ : P₁.maxBellCost = 0 := by
    exact reverseTwoSpectatorTeleportationProtocol_maxBellCost _ _ _
  have hP₂ : P₂.maxBellCost = 0 := rfl
  have hP₃ : P₃.maxBellCost = 0 := by
    exact twoSpectatorTeleportationProtocol_maxBellCost _ _ _
  have hP₄ : P₄.maxBellCost = 0 := rfl
  omega

private theorem g39b_channel_prod_comp {a₀ a₁ a₂ b₀ b₁ b₂ : Type}
    [Fintype a₀] [DecidableEq a₀] [Fintype a₁] [DecidableEq a₁]
    [Fintype a₂] [DecidableEq a₂] [Fintype b₀] [DecidableEq b₀]
    [Fintype b₁] [DecidableEq b₁] [Fintype b₂] [DecidableEq b₂]
    (Φ₁ : Channel a₁ a₂) (Ψ₁ : Channel b₁ b₂)
    (Φ₂ : Channel a₀ a₁) (Ψ₂ : Channel b₀ b₁) :
    (Φ₁.prod Ψ₁).comp (Φ₂.prod Ψ₂) = (Φ₁.comp Φ₂).prod (Ψ₁.comp Ψ₂) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  exact MatrixMap.kron_comp_apply_general Φ₁.map Ψ₁.map Φ₂.map Ψ₂.map X

private theorem g39b_channel_comp_assoc {a b c d : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : Channel a b) (Ψ : Channel b c) (Χ : Channel c d) :
    (Χ.comp Ψ).comp Φ = Χ.comp (Ψ.comp Φ) := by
  rw [Channel.mk.injEq]
  rfl

private theorem g39b_channel_comp_id {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (Φ : Channel a b) :
    Φ.comp (Channel.idChannel a) = Φ := by
  rw [Channel.mk.injEq]
  exact g39b_comp_id_right _

private theorem g39b_channel_id_comp {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (Φ : Channel a b) :
    (Channel.idChannel b).comp Φ = Φ := by
  rw [Channel.mk.injEq]
  exact g39b_id_comp_left _

private theorem g39b_reindex_prod {a b c d : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (e : a ≃ b) (f : c ≃ d) :
    (Channel.reindex e).prod (Channel.reindex f) =
      Channel.reindex (Equiv.prodCongr e f) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  rw [MatrixMap.map_eq_sum_single _ X, MatrixMap.map_eq_sum_single _ X]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rcases i with ⟨ia, ic⟩
  rcases j with ⟨ja, jc⟩
  change MatrixMap.kron (Channel.reindex e).map (Channel.reindex f).map
    (Matrix.single (ia, ic) (ja, jc) (1 : ℂ)) =
      (Channel.reindex (Equiv.prodCongr e f)).map
        (Matrix.single (ia, ic) (ja, jc) (1 : ℂ))
  rw [g39b_channel_reindex_map_single]
  rw [show Matrix.single (ia, ic) (ja, jc) (1 : ℂ) =
      Matrix.kronecker (Matrix.single ia ja (1 : ℂ)) (Matrix.single ic jc (1 : ℂ)) by
    exact single_prod_eq_kronecker_single _ _ _ _]
  rw [MatrixMap.kron_apply_kronecker, g39b_channel_reindex_map_single,
    g39b_channel_reindex_map_single]
  exact (single_prod_eq_kronecker_single _ _ _ _).symm

private theorem g39b_reindex_comp {a b c : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] (e : a ≃ b) (f : b ≃ c) :
    (Channel.reindex f).comp (Channel.reindex e) = Channel.reindex (e.trans f) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  simp only [Channel.comp, LinearMap.comp_apply, g39b_channel_reindex_map]
  rfl

private theorem g39b_reindex_refl {a : Type} [Fintype a] [DecidableEq a] :
    Channel.reindex (Equiv.refl a) = Channel.idChannel a := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  rw [g39b_channel_reindex_map]
  ext i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

private theorem g39b_channel_id_prod {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] :
    (Channel.idChannel a).prod (Channel.idChannel b) = Channel.idChannel (Prod a b) := by
  rw [← g39b_reindex_refl (a := a), ← g39b_reindex_refl (a := b),
    ← g39b_reindex_refl (a := Prod a b), g39b_reindex_prod]
  congr 1

/-- The channel that appends one canonical teleportation pair and distributes
its halves, retaining two independent spectators. -/
def twoSpectatorTeleportationLoadedChannel (q ra rb : Type)
    [Fintype q] [DecidableEq q] [Nonempty q]
    [Fintype ra] [DecidableEq ra] [Fintype rb] [DecidableEq rb] :
    Channel (Prod q (Prod ra rb))
      (Prod (Prod (Prod q q) ra) (Prod q rb)) :=
  (Channel.reindex (twoSpectatorTeleportationLoadedInputEquiv q ra rb)).comp
    ((teleportationAppendResourceChannel q).prod (Channel.idChannel (Prod ra rb)))

/-- The forward adaptive teleportation tree composed with its physical loaded
resource is exactly the displayed output reindexing. -/
theorem twoSpectatorTeleportationProtocol_loadedChannel
    (q ra rb : Type) [Fintype q] [DecidableEq q] [Nonempty q]
    [Fintype ra] [DecidableEq ra] [Fintype rb] [DecidableEq rb] :
    (twoSpectatorTeleportationProtocol q ra rb).realization.comp
        (twoSpectatorTeleportationLoadedChannel q ra rb) =
      Channel.reindex (twoSpectatorTeleportationLoadedOutputEquiv q ra rb) := by
  have hreal : (twoSpectatorTeleportationProtocol q ra rb).realization =
      (twoSpectatorTeleportationLOCC q ra rb).toChannel := by
    rw [Channel.mk.injEq]
    exact MultiRoundLOCC.ofOneWay_realization_map _
  have hinput :
      (Channel.reindex (teleportationTwoSpectatorInputEquiv q ra rb)).comp
          (Channel.reindex (twoSpectatorTeleportationLoadedInputEquiv q ra rb)) =
        (Channel.reindex (teleportationLOCCInputEquiv q)).prod
          (Channel.idChannel (Prod ra rb)) := by
    rw [g39b_reindex_comp, ← g39b_reindex_refl (a := Prod ra rb),
      g39b_reindex_prod]
    congr 1
  have houtput :
      Channel.reindex (teleportationTwoSpectatorOutputEquiv q ra rb).symm =
        (Channel.reindex (twoSpectatorTeleportationLoadedOutputEquiv q ra rb)).comp
          ((Channel.reindex (teleportationLOCCOutputEquiv q)).prod
            (Channel.idChannel (Prod ra rb))) := by
    rw [← g39b_reindex_refl (a := Prod ra rb), g39b_reindex_prod,
      g39b_reindex_comp]
    congr 1
  have hinput' :
      (Channel.reindex (teleportationTwoSpectatorInputEquiv q ra rb)).comp
        ((Channel.reindex (twoSpectatorTeleportationLoadedInputEquiv q ra rb)).comp
          ((teleportationAppendResourceChannel q).prod
            (Channel.idChannel (Prod ra rb)))) =
      ((Channel.reindex (teleportationLOCCInputEquiv q)).prod
        (Channel.idChannel (Prod ra rb))).comp
          ((teleportationAppendResourceChannel q).prod
            (Channel.idChannel (Prod ra rb))) := by
    rw [← g39b_channel_comp_assoc, hinput]
  rw [hreal, twoSpectatorTeleportationLOCC_toChannel]
  simp only [twoSpectatorTeleportationLoadedChannel, g39b_channel_comp_assoc]
  rw [hinput', houtput]
  rw [g39b_channel_comp_assoc]
  rw [show
      ((Channel.reindex (teleportationLOCCOutputEquiv q)).prod
        (Channel.idChannel (Prod ra rb))).comp
        (((teleportationLOCC q).toChannel.prod (Channel.idChannel (Prod ra rb))).comp
          (((Channel.reindex (teleportationLOCCInputEquiv q)).prod
            (Channel.idChannel (Prod ra rb))).comp
              ((teleportationAppendResourceChannel q).prod
                (Channel.idChannel (Prod ra rb))))) =
      (teleportationLOCCResourceChannel q).prod (Channel.idChannel (Prod ra rb)) by
    rw [teleportationLOCCResourceChannel]
    simp only [← g39b_channel_comp_assoc]
    simp only [g39b_channel_prod_comp, g39b_channel_comp_id]]
  rw [teleportationLOCCResourceChannel_eq_idChannel, g39b_channel_id_prod,
    g39b_channel_comp_id]

/-- The same physical resource channel in the party-reversed wire order. -/
def reverseTwoSpectatorTeleportationLoadedChannel (q ra rb : Type)
    [Fintype q] [DecidableEq q] [Nonempty q]
    [Fintype ra] [DecidableEq ra] [Fintype rb] [DecidableEq rb] :
    Channel (Prod q (Prod ra rb))
      (Prod (Prod q rb) (Prod (Prod q q) ra)) :=
  (Channel.reindex (Equiv.prodComm (Prod (Prod q q) ra) (Prod q rb))).comp
    (twoSpectatorTeleportationLoadedChannel q ra rb)

/-- The Bob-to-Alice adaptive teleportation tree with its physical resource is
exactly the reversed output reindexing. -/
theorem reverseTwoSpectatorTeleportationProtocol_loadedChannel
    (q ra rb : Type) [Fintype q] [DecidableEq q] [Nonempty q]
    [Fintype ra] [DecidableEq ra] [Fintype rb] [DecidableEq rb] :
    (reverseTwoSpectatorTeleportationProtocol q ra rb).realization.comp
        (reverseTwoSpectatorTeleportationLoadedChannel q ra rb) =
      Channel.reindex (reverseTwoSpectatorTeleportationLoadedOutputEquiv q ra rb) := by
  have hf := twoSpectatorTeleportationProtocol_loadedChannel q ra rb
  have hreal : (twoSpectatorTeleportationProtocol q ra rb).realization =
      (twoSpectatorTeleportationLOCC q ra rb).toChannel := by
    rw [Channel.mk.injEq]
    exact MultiRoundLOCC.ofOneWay_realization_map _
  rw [hreal] at hf
  have hcancel :
      (Channel.reindex (Equiv.prodComm (Prod q rb) (Prod (Prod q q) ra))).comp
        (Channel.reindex (Equiv.prodComm (Prod (Prod q q) ra) (Prod q rb))) =
      Channel.idChannel (Prod (Prod (Prod q q) ra) (Prod q rb)) := by
    rw [g39b_reindex_comp, ← g39b_reindex_refl]
    congr 1
  have hcancel' :
      (Channel.reindex (Equiv.prodComm (Prod q rb) (Prod (Prod q q) ra))).comp
        ((Channel.reindex (Equiv.prodComm (Prod (Prod q q) ra) (Prod q rb))).comp
          (twoSpectatorTeleportationLoadedChannel q ra rb)) =
      twoSpectatorTeleportationLoadedChannel q ra rb := by
    rw [← g39b_channel_comp_assoc, hcancel, g39b_channel_id_comp]
  have houtput :
      (Channel.reindex (Equiv.prodComm (Prod PUnit.{1} ra) (Prod q rb))).comp
        (Channel.reindex (twoSpectatorTeleportationLoadedOutputEquiv q ra rb)) =
      Channel.reindex (reverseTwoSpectatorTeleportationLoadedOutputEquiv q ra rb) := by
    rw [g39b_reindex_comp]
    congr 1
  rw [reverseTwoSpectatorTeleportationProtocol, reverseOneWayProtocol_realization]
  simp only [reverseTwoSpectatorTeleportationLoadedChannel, g39b_channel_comp_assoc]
  rw [hcancel', hf, houtput]

private theorem g39b_fqswAppendStateRight_map {a b : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (τ : State b) (X : CMatrix a) :
    (fqswAppendStateRight τ).map X = X.kronecker τ.matrix := by
  unfold fqswAppendStateRight
  change ((Channel.idChannel a).prod
    (Channel.prepare (fun _ : PUnit.{1} => τ))).map
      ((Channel.reindex (fqswAppendRightUnitEquiv a)).map X) = _
  rw [g39b_channel_reindex_map]
  have hunit :
      X.submatrix (fqswAppendRightUnitEquiv a).symm
        (fqswAppendRightUnitEquiv a).symm = X.kronecker (1 : CMatrix PUnit.{1}) := by
    ext i j
    rcases i with ⟨x, ⟨⟩⟩
    rcases j with ⟨y, ⟨⟩⟩
    simp [fqswAppendRightUnitEquiv, Matrix.kronecker, Matrix.kroneckerMap_apply]
  rw [hunit, Channel.prod_map_kronecker]
  have hid : (Channel.idChannel a).map X = X := by
    ext i j
    simp [Channel.idChannel, MatrixMap.ofKraus]
  have hprepare :
      (Channel.prepare (fun _ : PUnit.{1} => τ)).map (1 : CMatrix PUnit.{1}) = τ.matrix := by
    rw [Channel.prepare_map]
    simp
  rw [hid, hprepare]

private theorem g39b_appendBellResource_map {a b : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (X : CMatrix (Prod a b)) :
    (appendBellResource (a := a) (b := b) budget).map X =
      (X.kronecker (bellResource budget).matrix).submatrix
        (resourceInputEquiv a b (BellHalf budget)).symm
        (resourceInputEquiv a b (BellHalf budget)).symm := by
  unfold appendBellResource
  change (Channel.reindex (resourceInputEquiv a b (BellHalf budget))).map
    ((fqswAppendStateRight (bellResource budget)).map X) = _
  rw [g39b_fqswAppendStateRight_map, g39b_channel_reindex_map]

/-- Put a locally recorded Bob label in the abstract input order of the return
teleportation resource channel. -/
def highAngleLocalForwardEquiv (a b : Type) :
    Prod a (Prod b (Fin 2)) ≃ Prod (Fin 2) (Prod a b) where
  toFun x := (x.2.2, (x.1, x.2.1))
  invFun x := (x.2.1, (x.2.2, x.1))
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- The abstract coherent record used between the two resource channels. -/
def highAngleRecordChannel {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (B : CMatrix b) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    Channel (Prod a b) (Prod (Fin 2) (Prod a b)) :=
  (Channel.reindex (highAngleLocalForwardEquiv a b)).comp
    ((Channel.idChannel a).prod
      (Channel.ofReferenceIsometry (eigenLabelIsometry B hB hB2)))

/-- Reclassify the second physical teleportation input as the message and two
spectators of the first, reversed teleportation. -/
def highAngleSecondResourceOutputEquiv (a b : Type) :
    Prod (Prod (Prod (Fin 2) (Fin 2)) a) (Prod (Fin 2) b) ≃
      Prod (Fin 2) (Prod (Prod b (Fin 2)) (Prod a (Fin 2))) where
  toFun x := (x.1.1.1, ((x.2.2, x.2.1), (x.1.2, x.1.1.2)))
  invFun x := (((x.1, x.2.2.2), x.2.2.1), (x.2.1.2, x.2.1.1))
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- Bob's wire permutations after the coherent record, with the record itself
left out of this resource-only calculation. -/
def highAngleRecordedBobPreChannel (b : Type) [Fintype b] [DecidableEq b] :
    Channel (Prod (Prod b (Fin 2)) (BellHalf 2))
      (Prod (Prod (Fin 2) (Fin 2)) (Prod b (Fin 2))) :=
  (Channel.reindex (highAngleBobRecordEquiv b)).comp
    (Channel.reindex (highAngleBobInputEquiv (Prod b (Fin 2))))

/-- All local wire permutations following an already recorded label, as one
global reindexing. -/
def highAngleRecordedWireEquiv (a b : Type) :
    Prod (Prod a (BellHalf 2)) (Prod (Prod b (Fin 2)) (BellHalf 2)) ≃
      Prod (Prod (Fin 2) (Prod a (Fin 2)))
        (Prod (Prod (Fin 2) (Fin 2)) (Prod b (Fin 2))) where
  toFun x := ((x.1.2.1, (x.1.1, x.1.2.2.1)),
    ((x.2.1.2, x.2.2.1), (x.2.1.1, x.2.2.2.1)))
  invFun y := ((y.1.2.1, (y.1.1, (y.1.2.2, PUnit.unit))),
    ((y.2.2.1, y.2.1.1), (y.2.1.2, (y.2.2.2, PUnit.unit))))
  left_inv := by intro x; cases x.1.2.2.2; cases x.2.2.2.2; rfl
  right_inv := by intro y; rfl

/-- The local wire permutations following an already recorded label. -/
def highAngleRecordedWireChannel (a b : Type) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] :
    Channel (Prod (Prod a (BellHalf 2)) (Prod (Prod b (Fin 2)) (BellHalf 2)))
      (Prod (Prod (Fin 2) (Prod a (Fin 2)))
        (Prod (Prod (Fin 2) (Fin 2)) (Prod b (Fin 2)))) :=
  Channel.reindex (highAngleRecordedWireEquiv a b)

private theorem g39b_append_prod_id_map {q s : Type}
    [Fintype q] [DecidableEq q] [Nonempty q] [Fintype s] [DecidableEq s]
    (X : CMatrix (Prod q s)) :
    MatrixMap.kron (teleportationAppendResourceChannel q).map (Channel.idChannel s).map X =
      fun x y => (Matrix.kronecker (fun i i' : q => X (i, x.2) (i', y.2))
        (State.maximallyEntangled (Equiv.refl q)).matrix) x.1 y.1 := by
  ext x y
  rw [MatrixMap.kron_idChannel_apply_slice]
  have h := teleportationAppendResourceChannel_map q
    (fun i i' : q => X (i, x.2) (i', y.2))
  rw [teleportationEntanglementResource_state_eq_maximallyEntangled] at h
  exact congrFun (congrFun h x.1) y.1

private theorem g39b_bellResource_zero_apply
    (x y : Prod (BellHalf 0) (BellHalf 0)) :
    (bellResource 0).matrix x y = 1 := by
  rcases x with ⟨⟨⟩, ⟨⟩⟩
  rcases y with ⟨⟨⟩, ⟨⟩⟩
  rfl

private theorem g39b_bellResource_two_apply
    (x y : Prod (BellHalf 2) (BellHalf 2)) :
    (bellResource 2).matrix x y =
      (State.maximallyEntangled (Equiv.refl (Fin 2))).matrix
        (x.1.1, x.2.1) (y.1.1, y.2.1) *
      (State.maximallyEntangled (Equiv.refl (Fin 2))).matrix
        (x.1.2.1, x.2.2.1) (y.1.2.1, y.2.2.1) := by
  have hhead : (bellResource 2).matrix x y =
      (State.maximallyEntangled (Equiv.refl (Fin 2))).matrix
        (x.1.1, x.2.1) (y.1.1, y.2.1) *
      (bellResource 1).matrix (x.1.2, x.2.2) (y.1.2, y.2.2) := rfl
  have htail : (bellResource 1).matrix (x.1.2, x.2.2) (y.1.2, y.2.2) =
      (State.maximallyEntangled (Equiv.refl (Fin 2))).matrix
        (x.1.2.1, x.2.2.1) (y.1.2.1, y.2.2.1) *
      (bellResource 0).matrix (x.1.2.2, x.2.2.2) (y.1.2.2, y.2.2.2) := rfl
  rw [hhead, htail, g39b_bellResource_zero_apply, mul_one]

private theorem g39b_maxEnt_amp_swap (u v : Fin 2) :
    (PureVector.maximallyEntangled (Equiv.refl (Fin 2))).amp (u, v) =
      (PureVector.maximallyEntangled (Equiv.refl (Fin 2))).amp (v, u) := by
  simp only [PureVector.maximallyEntangled_amp, Equiv.refl_apply, eq_comm]
  rfl

private theorem g39b_kron_single {a b c d : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : MatrixMap a c) (Ψ : MatrixMap b d) (i i' : a) (j j' : b) :
    MatrixMap.kron Φ Ψ (Matrix.single (i, j) (i', j') (1 : ℂ)) =
      Matrix.kronecker (Φ (Matrix.single i i' 1)) (Ψ (Matrix.single j j' 1)) := by
  rw [show Matrix.single (i, j) (i', j') (1 : ℂ) =
      Matrix.kronecker (Matrix.single i i' 1) (Matrix.single j j' 1) by
    exact single_prod_eq_kronecker_single _ _ _ _]
  rw [MatrixMap.kron_apply_kronecker]

private theorem g39b_resource_reindex_naturality {a b c d e : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype e] [DecidableEq e] (Φ : Channel a c) (Ψ : Channel b d) :
    ((Φ.prod (Channel.idChannel e)).prod (Ψ.prod (Channel.idChannel e))).comp
        (Channel.reindex (resourceInputEquiv a b e)) =
      (Channel.reindex (resourceInputEquiv c d e)).comp
        (((Φ.prod Ψ).prod (Channel.idChannel (Prod e e)))) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  rw [MatrixMap.map_eq_sum_single _ X, MatrixMap.map_eq_sum_single _ X]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro p' _
  congr 1
  rcases p with ⟨⟨ia, ib⟩, ⟨ea, eb⟩⟩
  rcases p' with ⟨⟨ia', ib'⟩, ⟨ea', eb'⟩⟩
  simp only [Channel.comp, LinearMap.comp_apply, Channel.prod,
    g39b_channel_reindex_map_single, resourceInputEquiv, Equiv.coe_fn_mk]
  simp only [g39b_kron_single]
  rw [g39b_channel_reindex_map]
  ext x y
  simp [Matrix.submatrix_apply, Matrix.kronecker, Matrix.kroneckerMap,
    Channel.idChannel, MatrixMap.ofKraus, Matrix.single, Prod.ext_iff]
  by_cases h₁ : ea = x.1.2 <;> by_cases h₂ : eb = x.2.2 <;>
    by_cases h₃ : ea' = y.1.2 <;> by_cases h₄ : eb' = y.2.2 <;>
    simp [h₁, h₂, h₃, h₄]

private theorem g39b_appendBellResource_naturality {a b c d : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (budget : ℕ) (Φ : Channel a c) (Ψ : Channel b d) :
    ((Φ.prod (Channel.idChannel (BellHalf budget))).prod
      (Ψ.prod (Channel.idChannel (BellHalf budget)))).comp
        (appendBellResource (a := a) (b := b) budget) =
      (appendBellResource (a := c) (b := d) budget).comp (Φ.prod Ψ) := by
  have hfixed : ∀ X : CMatrix (Prod a b),
      (((Φ.prod Ψ).prod (Channel.idChannel (Prod (BellHalf budget) (BellHalf budget)))).comp
        (fqswAppendStateRight (bellResource budget))).map X =
      ((fqswAppendStateRight (bellResource budget)).comp (Φ.prod Ψ)).map X := by
    intro X
    change ((Φ.prod Ψ).prod (Channel.idChannel (Prod (BellHalf budget) (BellHalf budget)))).map
      ((fqswAppendStateRight (bellResource budget)).map X) =
        (fqswAppendStateRight (bellResource budget)).map ((Φ.prod Ψ).map X)
    rw [g39b_fqswAppendStateRight_map, Channel.prod_map_kronecker,
      g39b_fqswAppendStateRight_map]
    congr 1
    ext i j
    simp [Channel.idChannel, MatrixMap.ofKraus]
  unfold appendBellResource
  simp only [g39b_channel_comp_assoc]
  rw [← g39b_channel_comp_assoc, g39b_resource_reindex_naturality,
    g39b_channel_comp_assoc]
  apply congrArg (fun K : Channel (Prod a b)
      (Prod (Prod c d) (Prod (BellHalf budget) (BellHalf budget))) =>
    (Channel.reindex (resourceInputEquiv c d (BellHalf budget))).comp K)
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  exact hfixed

private theorem g39b_bobInput_naturality {c d : Type}
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] (V : Channel c d) :
    (V.prod (Channel.idChannel (Prod (Fin 2) (Fin 2)))).comp
        (Channel.reindex (highAngleBobInputEquiv c)) =
      (Channel.reindex (highAngleBobInputEquiv d)).comp
        (V.prod (Channel.idChannel (BellHalf 2))) := by
  have he (s : Type) : highAngleBobInputEquiv s =
      Equiv.prodCongr (Equiv.refl s) twoBellHalfEquiv := by
    ext x <;> rfl
  rw [he, he, ← g39b_reindex_prod, ← g39b_reindex_prod,
    g39b_reindex_refl (a := c), g39b_reindex_refl (a := d)]
  simp only [g39b_channel_prod_comp, g39b_channel_comp_id, g39b_channel_id_comp]

private theorem highAngleBobPreChannel_eq_recorded {b : Type}
    [Fintype b] [DecidableEq b] (B : CMatrix b) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    highAngleBobPreChannel B hB hB2 =
      (highAngleRecordedBobPreChannel b).comp
        ((Channel.ofReferenceIsometry (eigenLabelIsometry B hB hB2)).prod
          (Channel.idChannel (BellHalf 2))) := by
  unfold highAngleBobPreChannel highAngleRecordedBobPreChannel
  rw [g39b_bobInput_naturality]
  rw [g39b_channel_comp_assoc]

private theorem highAngleRecordedWireChannel_eq_prod (a b : Type)
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    highAngleRecordedWireChannel a b =
      (highAngleAlicePreChannel a).prod (highAngleRecordedBobPreChannel b) := by
  calc
    highAngleRecordedWireChannel a b =
        ((Channel.reindex (highAngleAliceInputEquiv a)).prod
          (Channel.reindex (highAngleBobRecordEquiv b))).comp
        ((Channel.idChannel (Prod a (BellHalf 2))).prod
          (Channel.reindex (highAngleBobInputEquiv (Prod b (Fin 2))))) := by
      unfold highAngleRecordedWireChannel
      rw [← g39b_reindex_refl (a := Prod a (BellHalf 2)),
        g39b_reindex_prod, g39b_reindex_prod, g39b_reindex_comp]
      congr 1
    _ = ((Channel.reindex (highAngleAliceInputEquiv a)).comp
          (Channel.idChannel (Prod a (BellHalf 2)))).prod
        ((Channel.reindex (highAngleBobRecordEquiv b)).comp
          (Channel.reindex (highAngleBobInputEquiv (Prod b (Fin 2))))) := by
      rw [g39b_channel_prod_comp]
    _ = _ := by
      rw [g39b_channel_comp_id]
      rfl

/-- Allocate the second pair and then the first pair, in the exact orders
expected by the two loaded teleportation trees. -/
def highAngleTwoTeleportationAllocationChannel (a b : Type)
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    Channel (Prod (Fin 2) (Prod a b))
      (Prod (Prod (Fin 2) (Prod a (Fin 2)))
        (Prod (Prod (Fin 2) (Fin 2)) (Prod b (Fin 2)))) :=
  (reverseTwoSpectatorTeleportationLoadedChannel (Fin 2) (Prod b (Fin 2))
    (Prod a (Fin 2))).comp
      ((Channel.reindex (highAngleSecondResourceOutputEquiv a b)).comp
        (twoSpectatorTeleportationLoadedChannel (Fin 2) a b))

/-- Two physical Bell pairs are exactly the two canonical teleportation
resources, including every wire permutation. -/
private theorem highAngleTwoBellAllocation {a b : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    (highAngleRecordedWireChannel a b).comp
        (appendBellResource (a := a) (b := Prod b (Fin 2)) 2) =
      (highAngleTwoTeleportationAllocationChannel a b).comp
        (Channel.reindex (highAngleLocalForwardEquiv a b)) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  simp only [highAngleRecordedWireChannel, highAngleTwoTeleportationAllocationChannel,
    reverseTwoSpectatorTeleportationLoadedChannel,
    twoSpectatorTeleportationLoadedChannel, Channel.comp, LinearMap.comp_apply,
    Channel.prod, g39b_channel_reindex_map, g39b_appendBellResource_map]
  rw [g39b_append_prod_id_map, g39b_append_prod_id_map]
  ext p p'
  simp only [Matrix.submatrix_apply, Matrix.kronecker, Matrix.kroneckerMap_apply]
  rw [g39b_bellResource_two_apply]
  simp [Matrix.submatrix, Matrix.kroneckerMap,
    resourceInputEquiv, highAngleRecordedWireEquiv, highAngleLocalForwardEquiv,
    highAngleSecondResourceOutputEquiv, twoSpectatorTeleportationLoadedInputEquiv]
  rw [g39b_maxEnt_amp_swap p.2.1.2 p.1.1,
    g39b_maxEnt_amp_swap p'.2.1.2 p'.1.1]
  ring

/-- The actual local record and physical two-Bell append agree with the two
successive canonical teleportation allocations. -/
private theorem highAnglePreChannel_appendBellResource {a b : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (B : CMatrix b) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    ((highAngleAlicePreChannel a).prod (highAngleBobPreChannel B hB hB2)).comp
        (appendBellResource (a := a) (b := b) 2) =
      (highAngleTwoTeleportationAllocationChannel a b).comp
        (highAngleRecordChannel B hB hB2) := by
  let V := Channel.ofReferenceIsometry (eigenLabelIsometry B hB hB2)
  let R := highAngleRecordedBobPreChannel b
  have hfactor : (highAngleAlicePreChannel a).prod (R.comp
      (V.prod (Channel.idChannel (BellHalf 2)))) =
      ((highAngleAlicePreChannel a).prod R).comp
        ((Channel.idChannel (Prod a (BellHalf 2))).prod
          (V.prod (Channel.idChannel (BellHalf 2)))) := by
    rw [g39b_channel_prod_comp, g39b_channel_comp_id]
  rw [highAngleBobPreChannel_eq_recorded]
  change ((highAngleAlicePreChannel a).prod (R.comp
    (V.prod (Channel.idChannel (BellHalf 2))))).comp _ = _
  rw [hfactor, g39b_channel_comp_assoc]
  rw [← g39b_channel_id_prod (a := a) (b := BellHalf 2)]
  rw [g39b_appendBellResource_naturality]
  rw [← g39b_channel_comp_assoc, ← highAngleRecordedWireChannel_eq_prod]
  rw [highAngleTwoBellAllocation, g39b_channel_comp_assoc]
  rfl

/-- Put the joint recorded wires in Bob's local-record output order. -/
def highAngleJointLocalEquiv (a b : Type) :
    Prod (Prod a (Fin 2)) b ≃ Prod a (Prod b (Fin 2)) where
  toFun x := (x.1.1, (x.2, x.1.2))
  invFun x := ((x.1, x.2.2), x.2.1)
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- Put the joint recorded wires in the abstract return-teleportation order. -/
def highAngleJointForwardEquiv (a b : Type) :
    Prod (Prod a (Fin 2)) b ≃ Prod (Fin 2) (Prod a b) where
  toFun x := (x.1.2, (x.1.1, x.2))
  invFun x := ((x.2.1, x.1), x.2.2)
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

private lemma g39b_jointRecord_eq_localRecord {a b : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (B : CMatrix b) (hB : B.IsHermitian) (hB2 : B * B = 1)
    (X : CMatrix (Prod a b)) :
    (Channel.reindex (highAngleJointLocalEquiv a b)).map
        (jointEigenLabelMatrix B * X * (jointEigenLabelMatrix B)ᴴ) =
      MatrixMap.kron (Channel.idChannel a).map
        (Channel.ofReferenceIsometry (eigenLabelIsometry B hB hB2)).map X := by
  rw [g39b_channel_reindex_map, Channel.ofReferenceIsometry_map,
    MatrixMap.kron_id_ofReferenceIsometry_apply_eq_applyMatrixRight]
  ext x y
  simp [Matrix.submatrix_apply, ReferenceIsometry.applyMatrixRight,
    ReferenceIsometry.rightBlock, Matrix.mul_apply, jointEigenLabelMatrix,
    eigenLabelIsometry, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    highAngleJointLocalEquiv]
  simp_rw [apply_ite (starRingEnd ℂ)]
  simp [mul_ite]

/-- The physical local record is the previously analyzed joint record, up to
its displayed wire permutation. -/
private theorem highAngleRecordChannel_eq_joint {a b : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (B : CMatrix b) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    highAngleRecordChannel B hB hB2 =
      (Channel.reindex (highAngleJointForwardEquiv a b)).comp
        (Channel.ofReferenceIsometry (jointEigenLabelIsometry (a := a) B hB hB2)) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  change (Channel.reindex (highAngleLocalForwardEquiv a b)).map
    (MatrixMap.kron (Channel.idChannel a).map
      (Channel.ofReferenceIsometry (eigenLabelIsometry B hB hB2)).map X) =
    (Channel.reindex (highAngleJointForwardEquiv a b)).map
      ((Channel.ofReferenceIsometry (jointEigenLabelIsometry (a := a) B hB hB2)).map X)
  rw [← g39b_jointRecord_eq_localRecord B hB hB2 X]
  rw [Channel.ofReferenceIsometry_map, MatrixMap.ofReferenceIsometry_apply]
  simp only [g39b_channel_reindex_map]
  rfl

/-! ## The final composition chain -/

private lemma g39b_seq_realization {a b c d e f : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
    [Fintype f] [DecidableEq f] (P : MultiRoundLOCC a b c d)
    (Q : MultiRoundLOCC c d e f) :
    (g39b_seq P Q).realization = Q.realization.comp P.realization := by
  rw [Channel.mk.injEq]
  exact g39b_seq_realization_map P Q

/-- Alice's controlled rotation in the input wire order of the second
teleportation resource: the travelling label and Alice's data are brought into
one factor, rotated, and put back. -/
private def highAngleMiddleRotationChannel {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (x : ℝ) (A : CMatrix a)
    (hA : A.IsHermitian) (hA2 : A * A = 1) :
    Channel (Prod (Fin 2) (Prod a b)) (Prod (Fin 2) (Prod a b)) :=
  (Channel.reindex (highAngleJointForwardEquiv a b)).comp
    (((Channel.ofReferenceIsometry (controlledLocalRotationIsometry x A hA hA2)).prod
      (Channel.idChannel b)).comp (Channel.reindex (highAngleJointForwardEquiv a b).symm))

/-- Alice's wires of the return-teleportation input, regrouped for the middle
local channels. -/
private def highAngleMiddleAliceInputWireEquiv (a : Type) :
    Prod (Prod (Fin 2) (Fin 2)) a ≃ Prod (Fin 2) (Prod a (Fin 2)) where
  toFun x := (x.1.1, (x.2, x.1.2))
  invFun x := ((x.1, x.2.2), x.2.1)
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- Bob's wires of the return-teleportation input, regrouped for the middle
local channels. -/
private def highAngleMiddleBobWireEquiv (b : Type) :
    Prod (Fin 2) b ≃ Prod PUnit.{1} (Prod b (Fin 2)) where
  toFun x := (PUnit.unit, (x.2, x.1))
  invFun x := (x.2.2, x.2.1)
  left_inv := by intro x; rfl
  right_inv := by intro x; cases x.1; rfl

/-- Alice's return-teleportation wires brought into the controlled-rotation
order. -/
private def highAngleMiddleAliceWireEquiv (a : Type) :
    Prod (Prod (Fin 2) (Fin 2)) a ≃ Prod (Prod a (Fin 2)) (Fin 2) where
  toFun x := ((x.2, x.1.1), x.1.2)
  invFun x := ((x.1.2, x.2), x.1.1)
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- The middle local channels, written as Alice's controlled rotation on her
two wires and the identity on Bob's wires. -/
private theorem highAngleMiddle_eq_rotation {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (x : ℝ) (A : CMatrix a)
    (hA : A.IsHermitian) (hA2 : A * A = 1) :
    ((highAngleMiddleAliceChannel x A hA hA2).prod (highAngleMiddleBobChannel b)).comp
        ((Channel.reindex (reverseTwoSpectatorTeleportationLoadedOutputEquiv (Fin 2)
            (Prod b (Fin 2)) (Prod a (Fin 2)))).comp
          (Channel.reindex (highAngleSecondResourceOutputEquiv a b))) =
      ((Channel.reindex (highAngleMiddleAliceOutputEquiv a)).comp
        (((Channel.ofReferenceIsometry (controlledLocalRotationIsometry x A hA hA2)).prod
          (Channel.idChannel (Fin 2))).comp
          (Channel.reindex (highAngleMiddleAliceWireEquiv a)))).prod
        (Channel.idChannel (Prod (Fin 2) b)) := by
  have hπ :
      (Channel.reindex (reverseTwoSpectatorTeleportationLoadedOutputEquiv (Fin 2)
          (Prod b (Fin 2)) (Prod a (Fin 2)))).comp
        (Channel.reindex (highAngleSecondResourceOutputEquiv a b)) =
      (Channel.reindex (highAngleMiddleAliceInputWireEquiv a)).prod
        (Channel.reindex (highAngleMiddleBobWireEquiv b)) := by
    rw [g39b_reindex_comp, g39b_reindex_prod]
    have h : (highAngleSecondResourceOutputEquiv a b).trans
        (reverseTwoSpectatorTeleportationLoadedOutputEquiv (Fin 2)
          (Prod b (Fin 2)) (Prod a (Fin 2))) =
        Equiv.prodCongr (highAngleMiddleAliceInputWireEquiv a)
          (highAngleMiddleBobWireEquiv b) := by
      ext x <;> rfl
    rw [h]
  have hA1 : (highAngleMiddleAliceChannel x A hA hA2).comp
      (Channel.reindex (highAngleMiddleAliceInputWireEquiv a)) =
      (Channel.reindex (highAngleMiddleAliceOutputEquiv a)).comp
        (((Channel.ofReferenceIsometry (controlledLocalRotationIsometry x A hA hA2)).prod
          (Channel.idChannel (Fin 2))).comp
          (Channel.reindex (highAngleMiddleAliceWireEquiv a))) := by
    unfold highAngleMiddleAliceChannel
    rw [g39b_channel_comp_assoc, g39b_channel_comp_assoc, g39b_reindex_comp]
    have h : (highAngleMiddleAliceInputWireEquiv a).trans
        (highAngleMiddleAliceInputEquiv a) = highAngleMiddleAliceWireEquiv a := by
      ext x <;> rfl
    rw [h]
  have hB1 : (highAngleMiddleBobChannel b).comp
      (Channel.reindex (highAngleMiddleBobWireEquiv b)) =
      Channel.idChannel (Prod (Fin 2) b) := by
    unfold highAngleMiddleBobChannel
    rw [g39b_reindex_comp]
    have h : (highAngleMiddleBobWireEquiv b).trans (highAngleMiddleBobEquiv b) =
        Equiv.refl (Prod (Fin 2) b) := by
      ext x <;> rfl
    rw [h, g39b_reindex_refl]
  rw [hπ, g39b_channel_prod_comp, hA1, hB1]

/-- Move an appended Bell pair next to the message wire. -/
private def highAngleAppendPairEquiv (q s : Type) :
    Prod (Prod q s) (Prod q q) ≃ Prod (Prod q (Prod q q)) s where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun x := ((x.1.1, x.2), x.1.2)
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- Appending the canonical teleportation pair to the message wire and keeping
a spectator is the plain state append, up to one wire permutation. -/
private theorem g39b_appendRes_prod_id {q s : Type} [Fintype q] [DecidableEq q] [Nonempty q]
    [Fintype s] [DecidableEq s] :
    (teleportationAppendResourceChannel q).prod (Channel.idChannel s) =
      (Channel.reindex (highAngleAppendPairEquiv q s)).comp
        (fqswAppendStateRight (teleportationEntanglementResource q).state) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  change MatrixMap.kron (teleportationAppendResourceChannel q).map
      (Channel.idChannel s).map X =
    (Channel.reindex (highAngleAppendPairEquiv q s)).map
      ((fqswAppendStateRight (teleportationEntanglementResource q).state).map X)
  rw [g39b_append_prod_id_map, g39b_fqswAppendStateRight_map, g39b_channel_reindex_map]
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    teleportationEntanglementResource_state_eq_maximallyEntangled,
    highAngleAppendPairEquiv]
  rfl

/-- Appending a fixed state on new wires commutes with every channel on the
pre-existing wires. -/
private theorem g39b_append_naturality {S S' E : Type} [Fintype S] [DecidableEq S]
    [Fintype S'] [DecidableEq S'] [Fintype E] [DecidableEq E]
    (Φ : Channel S S') (τ : State E) :
    (Φ.prod (Channel.idChannel E)).comp (fqswAppendStateRight (α := S) τ) =
      (fqswAppendStateRight (α := S') τ).comp Φ := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  change (Φ.prod (Channel.idChannel E)).map ((fqswAppendStateRight τ).map X) =
    (fqswAppendStateRight τ).map (Φ.map X)
  rw [g39b_fqswAppendStateRight_map, Channel.prod_map_kronecker,
    g39b_fqswAppendStateRight_map]
  congr 1
  ext i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

/-- The second teleportation resource is the plain state append of the canonical
Bell pair, up to the displayed wire permutation. -/
private def highAngleForwardLoadedEquiv (a b : Type) :
    Prod (Prod (Fin 2) (Prod a b)) (Prod (Fin 2) (Fin 2)) ≃
      Prod (Prod (Prod (Fin 2) (Fin 2)) a) (Prod (Fin 2) b) where
  toFun x := (((x.1.1, x.2.1), x.1.2.1), (x.2.2, x.1.2.2))
  invFun x := ((x.1.1.1, (x.1.2, x.2.2)), (x.1.1.2, x.2.1))
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

private theorem highAngleForwardLoaded_eq_append {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] :
    twoSpectatorTeleportationLoadedChannel (Fin 2) a b =
      (Channel.reindex (highAngleForwardLoadedEquiv a b)).comp
        (fqswAppendStateRight (teleportationEntanglementResource (Fin 2)).state) := by
  unfold twoSpectatorTeleportationLoadedChannel
  rw [g39b_appendRes_prod_id]
  rw [← g39b_channel_comp_assoc, g39b_reindex_comp]
  have h : (highAngleAppendPairEquiv (Fin 2) (Prod a b)).trans
      (twoSpectatorTeleportationLoadedInputEquiv (Fin 2) a b) =
      highAngleForwardLoadedEquiv a b := by
    ext x <;> rfl
  rw [h]

private lemma g39b_ite_mul_ite {p q : Prop} [Decidable p] [Decidable q] :
    (if p then (1 : ℂ) else 0) * (if q then 1 else 0) = if p ∧ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- The product of two matrix-unit entries is one matrix-unit entry on the
product index type. -/
private lemma g39b_single_mul_single {α β : Type} [DecidableEq α] [DecidableEq β]
    (a a' a'' a''' : α) (b b' b'' b''' : β) :
    (Matrix.single a a' (1 : ℂ)) a'' a''' * (Matrix.single b b' (1 : ℂ)) b'' b''' =
      (Matrix.single (a, b) (a', b') (1 : ℂ)) (a'', b'') (a''', b''') := by
  simp only [Matrix.single_apply, Prod.ext_iff]
  rw [g39b_ite_mul_ite]
  have h : ((a = a'' ∧ a' = a''') ∧ (b = b'' ∧ b' = b''')) ↔
      ((a = a'' ∧ b = b'') ∧ (a' = a''' ∧ b' = b''')) :=
    ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩,
     fun ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩
  simp only [h]

/-- Matrix-unit entries are invariant under a simultaneous bijection of their
four indices. -/
private lemma g39b_single_equiv {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (a a' a'' a''' : α) :
    (Matrix.single a a' (1 : ℂ)) a'' a''' =
      (Matrix.single (e a) (e a') (1 : ℂ)) (e a'') (e a''') := by
  simp only [Matrix.single_apply, e.apply_eq_iff_eq]


private theorem g39b_idChannel_map {a : Type} [Fintype a] [DecidableEq a] (X : CMatrix a) :
    (Channel.idChannel a).map X = X := by
  ext i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

private theorem g39b_prod_map_single {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : Channel a c) (Ψ : Channel b d) (i i' : a) (j j' : b) :
    (Φ.prod Ψ).map (Matrix.single (i, j) (i', j') (1 : ℂ)) =
      Matrix.kronecker (Φ.map (Matrix.single i i' 1)) (Ψ.map (Matrix.single j j' 1)) := by
  rw [single_prod_eq_kronecker_single, Channel.prod_map_kronecker]

private lemma g39b_prod_eta {α β : Type} (x : Prod α β) : (x.1, x.2) = x := rfl

private theorem g39b_prod_comp {a c d e a' b' c' d' : Type} [Fintype a] [DecidableEq a]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype e] [DecidableEq e] [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    [Fintype c'] [DecidableEq c'] [Fintype d'] [DecidableEq d']
    (Φ₁ : Channel c d) (Φ₂ : Channel e c) (Φ₃ : Channel a e)
    (Ψ₁ : Channel c' d') (Ψ₂ : Channel b' c') (Ψ₃ : Channel a' b') :
    (Φ₁.comp (Φ₂.comp Φ₃)).prod (Ψ₁.comp (Ψ₂.comp Ψ₃)) =
      (Φ₁.prod Ψ₁).comp ((Φ₂.prod Ψ₂).comp (Φ₃.prod Ψ₃)) := by
  rw [← g39b_channel_comp_assoc, g39b_channel_prod_comp, g39b_channel_prod_comp]
  rfl

private theorem g39b_prod_comp_id {a c d e s : Type} [Fintype a] [DecidableEq a]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype e] [DecidableEq e] [Fintype s] [DecidableEq s]
    (Φ₁ : Channel c d) (Φ₂ : Channel e c) (Φ₃ : Channel a e) :
    (Φ₁.comp (Φ₂.comp Φ₃)).prod (Channel.idChannel s) =
      (Φ₁.prod (Channel.idChannel s)).comp
        ((Φ₂.prod (Channel.idChannel s)).comp (Φ₃.prod (Channel.idChannel s))) := by
  have h : (Channel.idChannel s : Channel s s) =
      (Channel.idChannel s).comp ((Channel.idChannel s).comp (Channel.idChannel s)) := by
    simp only [g39b_channel_comp_id]
  conv_lhs => rw [h]
  conv_rhs =>
    rw [← g39b_channel_comp_assoc, g39b_channel_prod_comp, g39b_channel_prod_comp,
      g39b_channel_comp_assoc, g39b_channel_comp_assoc]

/-- Swap the two idle factors around a fixed first factor. -/
private def middleSwapEquiv (A B₁ B₂ B₂' B₁' : Type) (θ : Prod B₁ B₂ ≃ Prod B₂' B₁') :
    Prod (Prod A B₁) B₂ ≃ Prod (Prod A B₂') B₁' where
  toFun x := ((x.1.1, (θ (x.1.2, x.2)).1), (θ (x.1.2, x.2)).2)
  invFun x := ((x.1.1, (θ.symm (x.1.2, x.2)).1), (θ.symm (x.1.2, x.2)).2)
  left_inv := by
    intro x
    rcases x with ⟨⟨a, y₁⟩, y₂⟩
    simp [θ.symm_apply_apply]
  right_inv := by
    intro x
    rcases x with ⟨⟨a, y₂'⟩, y₁'⟩
    simp [θ.apply_symm_apply]

private theorem g39b_reindex_middleSwap_kron_entry {A B₁ B₂ B₂' B₁' : Type}
    [Fintype A] [DecidableEq A] [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    [Fintype B₁'] [DecidableEq B₁'] [Fintype B₂'] [DecidableEq B₂']
    (θ : Prod B₁ B₂ ≃ Prod B₂' B₁') (M : CMatrix A) (N : CMatrix B₁) (P : CMatrix B₂)
    (a a' : A) (w w2 : B₂') (w' w3 : B₁') :
    (Channel.reindex (middleSwapEquiv A B₁ B₂ B₂' B₁' θ)).map
      (Matrix.kronecker (Matrix.kronecker M N) P) ((a, w), w') ((a', w2), w3) =
      M a a' * N (θ.symm (w, w')).1 (θ.symm (w2, w3)).1 *
        P (θ.symm (w, w')).2 (θ.symm (w2, w3)).2 := by
  rw [g39b_channel_reindex_map, Matrix.submatrix_apply]
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply]
  rfl

/-- A channel on the first factor commutes with a permutation of the two
remaining factors. -/
private theorem g39b_reindex_kron_swap {A A' B₁ B₂ B₁' B₂' : Type}
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    [Fintype B₁'] [DecidableEq B₁'] [Fintype B₂'] [DecidableEq B₂']
    (θ : Prod B₁ B₂ ≃ Prod B₂' B₁') (Φ : Channel A A') :
    ((Φ.prod (Channel.idChannel B₂')).prod (Channel.idChannel B₁')).comp
        (Channel.reindex (middleSwapEquiv A B₁ B₂ B₂' B₁' θ)) =
      (Channel.reindex (middleSwapEquiv A' B₁ B₂ B₂' B₁' θ)).comp
        ((Φ.prod (Channel.idChannel B₁)).prod (Channel.idChannel B₂)) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  rw [MatrixMap.map_eq_sum_single _ X, MatrixMap.map_eq_sum_single _ X]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rcases i with ⟨⟨a, y₁⟩, y₂⟩
  rcases j with ⟨⟨a', y₁'⟩, y₂'⟩
  change (((Φ.prod (Channel.idChannel B₂')).prod (Channel.idChannel B₁')).map
      ((Channel.reindex (middleSwapEquiv A B₁ B₂ B₂' B₁' θ)).map
        (Matrix.single ((a, y₁), y₂) ((a', y₁'), y₂') (1 : ℂ)))) =
    (Channel.reindex (middleSwapEquiv A' B₁ B₂ B₂' B₁' θ)).map
      (((Φ.prod (Channel.idChannel B₁)).prod (Channel.idChannel B₂)).map
        (Matrix.single ((a, y₁), y₂) ((a', y₁'), y₂') (1 : ℂ)))
  have hL : (((Φ.prod (Channel.idChannel B₂')).prod (Channel.idChannel B₁')).map
      ((Channel.reindex (middleSwapEquiv A B₁ B₂ B₂' B₁' θ)).map
        (Matrix.single ((a, y₁), y₂) ((a', y₁'), y₂') (1 : ℂ)))) =
      Matrix.kronecker (Matrix.kronecker (Φ.map (Matrix.single a a' 1))
        (Matrix.single (θ (y₁, y₂)).1 (θ (y₁', y₂')).1 1))
        (Matrix.single (θ (y₁, y₂)).2 (θ (y₁', y₂')).2 1) := by
    rw [g39b_channel_reindex_map_single]
    simp only [middleSwapEquiv, Equiv.coe_fn_mk]
    rw [g39b_prod_map_single, g39b_prod_map_single]
    simp only [g39b_idChannel_map]
  have hR : (Channel.reindex (middleSwapEquiv A' B₁ B₂ B₂' B₁' θ)).map
      (((Φ.prod (Channel.idChannel B₁)).prod (Channel.idChannel B₂)).map
        (Matrix.single ((a, y₁), y₂) ((a', y₁'), y₂') (1 : ℂ))) =
      (Channel.reindex (middleSwapEquiv A' B₁ B₂ B₂' B₁' θ)).map
        (Matrix.kronecker (Matrix.kronecker (Φ.map (Matrix.single a a' 1))
          (Matrix.single y₁ y₁' 1)) (Matrix.single y₂ y₂' 1)) := by
    rw [g39b_prod_map_single, g39b_prod_map_single]
    simp only [g39b_idChannel_map]
  rw [hL, hR]
  ext ⟨⟨a2, w⟩, w'⟩ ⟨⟨a3, w2⟩, w3⟩
  rw [g39b_reindex_middleSwap_kron_entry θ (Φ.map (Matrix.single a a' 1))
    (Matrix.single y₁ y₁' 1) (Matrix.single y₂ y₂' 1) a2 a3 w w2 w' w3]
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply]
  simp only [mul_assoc]
  rw [g39b_single_mul_single, g39b_single_mul_single]
  rw [g39b_prod_eta (θ (y₁, y₂)), g39b_prod_eta (θ (y₁', y₂')),
    g39b_prod_eta (θ.symm (w, w')), g39b_prod_eta (θ.symm (w2, w3))]
  rw [g39b_single_equiv θ (y₁, y₂) (y₁', y₂') (θ.symm (w, w')) (θ.symm (w2, w3))]
  simp only [θ.apply_symm_apply]

/-- Swap the two idle factors around the rotated wires, in the wire order of the
two teleportation resources. -/
private def highAngleMiddleSwapEquiv (b : Type) :
    Prod (Fin 2) (Prod (Fin 2) b) ≃ Prod b (Prod (Fin 2) (Fin 2)) where
  toFun x := (x.2.2, (x.1, x.2.1))
  invFun x := (x.2.1, (x.2.2, x.1))
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- Alice's middle rotation, written in the input wire order of the second
teleportation resource, is the same channel on the same wires. -/
private theorem highAngleMiddle_transport {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (x : ℝ) (A : CMatrix a)
    (hA : A.IsHermitian) (hA2 : A * A = 1) :
    (((Channel.reindex (highAngleMiddleAliceOutputEquiv a)).comp
        (((Channel.ofReferenceIsometry (controlledLocalRotationIsometry x A hA hA2)).prod
          (Channel.idChannel (Fin 2))).comp
          (Channel.reindex (highAngleMiddleAliceWireEquiv a)))).prod
        (Channel.idChannel (Prod (Fin 2) b))).comp
      (Channel.reindex (highAngleForwardLoadedEquiv a b)) =
    (Channel.reindex (highAngleForwardLoadedEquiv a b)).comp
      ((highAngleMiddleRotationChannel x A hA hA2).prod
        (Channel.idChannel (Prod (Fin 2) (Fin 2)))) := by
  let U := Channel.ofReferenceIsometry (controlledLocalRotationIsometry x A hA hA2)
  let K₂ := (U.prod (Channel.idChannel (Fin 2))).prod (Channel.idChannel (Prod (Fin 2) b))
  let K₁ := (U.prod (Channel.idChannel b)).prod (Channel.idChannel (Prod (Fin 2) (Fin 2)))
  let σ := highAngleForwardLoadedEquiv a b
  let pA_in := Equiv.prodCongr (highAngleMiddleAliceWireEquiv a) (Equiv.refl (Prod (Fin 2) b))
  let pA_out := Equiv.prodCongr (highAngleMiddleAliceOutputEquiv a)
    (Equiv.refl (Prod (Fin 2) b))
  let pN_in := Equiv.prodCongr (highAngleJointForwardEquiv a b).symm
    (Equiv.refl (Prod (Fin 2) (Fin 2)))
  let pN_out := Equiv.prodCongr (highAngleJointForwardEquiv a b)
    (Equiv.refl (Prod (Fin 2) (Fin 2)))
  let Θ := middleSwapEquiv (Prod a (Fin 2)) b (Prod (Fin 2) (Fin 2)) (Fin 2)
    (Prod (Fin 2) b) (highAngleMiddleSwapEquiv b).symm
  have hΛ : ((Channel.reindex (highAngleMiddleAliceOutputEquiv a)).comp
        ((U.prod (Channel.idChannel (Fin 2))).comp
          (Channel.reindex (highAngleMiddleAliceWireEquiv a)))).prod
        (Channel.idChannel (Prod (Fin 2) b)) =
      (Channel.reindex pA_out).comp (K₂.comp (Channel.reindex pA_in)) := by
    rw [g39b_prod_comp_id, ← g39b_reindex_refl (a := Prod (Fin 2) b),
      g39b_reindex_prod, g39b_reindex_prod, g39b_reindex_refl (a := Prod (Fin 2) b)]
  have hN : (highAngleMiddleRotationChannel x A hA hA2).prod
        (Channel.idChannel (Prod (Fin 2) (Fin 2))) =
      (Channel.reindex pN_out).comp (K₁.comp (Channel.reindex pN_in)) := by
    unfold highAngleMiddleRotationChannel
    rw [g39b_prod_comp_id, ← g39b_reindex_refl (a := Prod (Fin 2) (Fin 2)),
      g39b_reindex_prod, g39b_reindex_prod, g39b_reindex_refl (a := Prod (Fin 2) (Fin 2))]
  have hperm1 : σ.trans pA_in = pN_in.trans Θ := by ext x <;> rfl
  have hperm2 : Θ.trans pA_out = pN_out.trans σ := by ext x <;> rfl
  have hswap := g39b_reindex_kron_swap (A := Prod a (Fin 2)) (A' := Prod a (Fin 2))
    (B₁ := b) (B₂ := Prod (Fin 2) (Fin 2)) (B₁' := Prod (Fin 2) b) (B₂' := Fin 2)
    (highAngleMiddleSwapEquiv b).symm U
  rw [hΛ, hN]
  simp only [g39b_channel_comp_assoc]
  calc (Channel.reindex pA_out).comp
        (K₂.comp ((Channel.reindex pA_in).comp (Channel.reindex σ)))
      = (Channel.reindex pA_out).comp (K₂.comp (Channel.reindex (σ.trans pA_in))) := by
        rw [g39b_reindex_comp]
    _ = (Channel.reindex pA_out).comp
          (K₂.comp ((Channel.reindex Θ).comp (Channel.reindex pN_in))) := by
        rw [hperm1, ← g39b_reindex_comp]
    _ = (Channel.reindex pA_out).comp
          ((K₂.comp (Channel.reindex Θ)).comp (Channel.reindex pN_in)) := by
        rw [← g39b_channel_comp_assoc (Φ := Channel.reindex pN_in)
          (Ψ := Channel.reindex Θ) (Χ := K₂)]
    _ = (Channel.reindex pA_out).comp
          (((Channel.reindex Θ).comp K₁).comp (Channel.reindex pN_in)) := by
        rw [hswap]
    _ = ((Channel.reindex pA_out).comp (Channel.reindex Θ)).comp
          (K₁.comp (Channel.reindex pN_in)) := by
        rw [← g39b_channel_comp_assoc (Φ := Channel.reindex pN_in)
          (Ψ := (Channel.reindex Θ).comp K₁) (Χ := Channel.reindex pA_out),
          ← g39b_channel_comp_assoc (Φ := K₁) (Ψ := Channel.reindex Θ)
          (Χ := Channel.reindex pA_out),
          ← g39b_channel_comp_assoc (Φ := Channel.reindex pN_in) (Ψ := K₁)
          (Χ := (Channel.reindex pA_out).comp (Channel.reindex Θ))]
    _ = (Channel.reindex (Θ.trans pA_out)).comp (K₁.comp (Channel.reindex pN_in)) := by
        rw [g39b_reindex_comp]
    _ = (Channel.reindex (pN_out.trans σ)).comp (K₁.comp (Channel.reindex pN_in)) := by
        rw [hperm2]
    _ = ((Channel.reindex σ).comp (Channel.reindex pN_out)).comp
          (K₁.comp (Channel.reindex pN_in)) := by
        rw [← g39b_reindex_comp]
    _ = (Channel.reindex σ).comp
          ((Channel.reindex pN_out).comp (K₁.comp (Channel.reindex pN_in))) := by
        rw [g39b_channel_comp_assoc]

/-- The middle local channels commute with the appended second Bell pair. -/
private theorem highAngleMiddle_naturality {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (x : ℝ) (A : CMatrix a)
    (hA : A.IsHermitian) (hA2 : A * A = 1) :
    (((highAngleMiddleAliceChannel x A hA hA2).prod (highAngleMiddleBobChannel b)).comp
      ((Channel.reindex (reverseTwoSpectatorTeleportationLoadedOutputEquiv (Fin 2)
          (Prod b (Fin 2)) (Prod a (Fin 2)))).comp
        (Channel.reindex (highAngleSecondResourceOutputEquiv a b)))).comp
      (twoSpectatorTeleportationLoadedChannel (Fin 2) a b) =
    (twoSpectatorTeleportationLoadedChannel (Fin 2) a b).comp
      (highAngleMiddleRotationChannel x A hA hA2) := by
  rw [highAngleMiddle_eq_rotation x A hA hA2, highAngleForwardLoaded_eq_append]
  rw [← g39b_channel_comp_assoc]
  rw [highAngleMiddle_transport x A hA hA2]
  rw [g39b_channel_comp_assoc]
  rw [g39b_append_naturality (highAngleMiddleRotationChannel x A hA hA2)
    (teleportationEntanglementResource (Fin 2)).state]
  rw [g39b_channel_comp_assoc]


private theorem g39b_terminal_realization {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : Channel a c) (Ψ : Channel b d) :
    (MultiRoundLOCC.terminal Φ Ψ).realization = Φ.prod Ψ := rfl

/-- The wire permutation from the output of the return teleportation to the
final local channels. -/
private def highAngleFinalWireEquiv (a b : Type) :
    Prod (Fin 2) (Prod a b) ≃ Prod a (Prod b (Fin 2)) where
  toFun x := (x.2.1, (x.2.2, x.1))
  invFun x := (x.2.2, (x.1, x.2.1))
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- The wire permutation from the joint recorded wires to Bob's local
uncomputation order. -/
private def highAngleUncomputeWireEquiv (a b : Type) :
    Prod (Prod a (Fin 2)) b ≃ Prod a (Prod b (Fin 2)) where
  toFun x := (x.1.1, (x.2, x.1.2))
  invFun x := ((x.1, x.2.2), x.2.1)
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- The five trees of the protocol, composed with the physical two-Bell
resource, reduce to the final local channels applied to the coherent record,
the middle rotation and the return-teleportation output reindexing. -/
private theorem highAngleProtocol_realization_appendBellResource {a b : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (x : ℝ) (A : CMatrix a)
    (B : CMatrix b) (hA : A.IsHermitian) (hA2 : A * A = 1)
    (hB : B.IsHermitian) (hB2 : B * B = 1) :
    (highAngleProtocol x A B hA hA2 hB hB2).realization.comp
        (appendBellResource (a := a) (b := b) 2) =
      (MultiRoundLOCC.terminal (Channel.reindex (highAngleFinalAliceEquiv a))
          (highAngleFinalBobChannel B hB hB2)).realization.comp
        ((Channel.reindex (twoSpectatorTeleportationLoadedOutputEquiv (Fin 2) a b)).comp
          ((highAngleMiddleRotationChannel x A hA hA2).comp
            (highAngleRecordChannel B hB hB2))) := by
  let P₀ := MultiRoundLOCC.terminal (highAngleAlicePreChannel a) (highAngleBobPreChannel B hB hB2)
  let P₁ := reverseTwoSpectatorTeleportationProtocol (Fin 2) (Prod b (Fin 2)) (Prod a (Fin 2))
  let P₂ := MultiRoundLOCC.terminal (highAngleMiddleAliceChannel x A hA hA2)
    (highAngleMiddleBobChannel b)
  let P₃ := twoSpectatorTeleportationProtocol (Fin 2) a b
  let P₄ := MultiRoundLOCC.terminal (Channel.reindex (highAngleFinalAliceEquiv a))
    (highAngleFinalBobChannel B hB hB2)
  have hseq : (highAngleProtocol x A B hA hA2 hB hB2).realization =
      P₄.realization.comp (P₃.realization.comp (P₂.realization.comp
        (P₁.realization.comp P₀.realization))) := by
    unfold highAngleProtocol
    rw [g39b_seq_realization, g39b_seq_realization, g39b_seq_realization, g39b_seq_realization]
  have hPre : P₀.realization.comp (appendBellResource (a := a) (b := b) 2) =
      (highAngleTwoTeleportationAllocationChannel a b).comp
        (highAngleRecordChannel B hB hB2) :=
    highAnglePreChannel_appendBellResource B hB hB2
  have h1 : P₁.realization.comp ((highAngleTwoTeleportationAllocationChannel a b).comp
      (highAngleRecordChannel B hB hB2)) =
      (P₁.realization.comp (highAngleTwoTeleportationAllocationChannel a b)).comp
        (highAngleRecordChannel B hB hB2) := (g39b_channel_comp_assoc _ _ _).symm
  have h2 : P₁.realization.comp (highAngleTwoTeleportationAllocationChannel a b) =
      (Channel.reindex (reverseTwoSpectatorTeleportationLoadedOutputEquiv (Fin 2)
          (Prod b (Fin 2)) (Prod a (Fin 2)))).comp
        ((Channel.reindex (highAngleSecondResourceOutputEquiv a b)).comp
          (twoSpectatorTeleportationLoadedChannel (Fin 2) a b)) := by
    unfold highAngleTwoTeleportationAllocationChannel
    rw [← g39b_channel_comp_assoc, reverseTwoSpectatorTeleportationProtocol_loadedChannel]
  have h3 : P₂.realization.comp
      ((Channel.reindex (reverseTwoSpectatorTeleportationLoadedOutputEquiv (Fin 2)
          (Prod b (Fin 2)) (Prod a (Fin 2)))).comp
        ((Channel.reindex (highAngleSecondResourceOutputEquiv a b)).comp
          (twoSpectatorTeleportationLoadedChannel (Fin 2) a b))) =
      (twoSpectatorTeleportationLoadedChannel (Fin 2) a b).comp
        (highAngleMiddleRotationChannel x A hA hA2) :=
    highAngleMiddle_naturality x A hA hA2
  have h5 : P₂.realization.comp
      (((Channel.reindex (reverseTwoSpectatorTeleportationLoadedOutputEquiv (Fin 2)
          (Prod b (Fin 2)) (Prod a (Fin 2)))).comp
        ((Channel.reindex (highAngleSecondResourceOutputEquiv a b)).comp
          (twoSpectatorTeleportationLoadedChannel (Fin 2) a b))).comp
        (highAngleRecordChannel B hB hB2)) =
      (P₂.realization.comp
        ((Channel.reindex (reverseTwoSpectatorTeleportationLoadedOutputEquiv (Fin 2)
            (Prod b (Fin 2)) (Prod a (Fin 2)))).comp
          ((Channel.reindex (highAngleSecondResourceOutputEquiv a b)).comp
            (twoSpectatorTeleportationLoadedChannel (Fin 2) a b)))).comp
        (highAngleRecordChannel B hB hB2) := (g39b_channel_comp_assoc _ _ _).symm
  have h6 : ((twoSpectatorTeleportationLoadedChannel (Fin 2) a b).comp
        (highAngleMiddleRotationChannel x A hA hA2)).comp
      (highAngleRecordChannel B hB hB2) =
      (twoSpectatorTeleportationLoadedChannel (Fin 2) a b).comp
        ((highAngleMiddleRotationChannel x A hA hA2).comp
          (highAngleRecordChannel B hB hB2)) :=
    g39b_channel_comp_assoc _ _ _
  have h7 : P₃.realization.comp ((twoSpectatorTeleportationLoadedChannel (Fin 2) a b).comp
        ((highAngleMiddleRotationChannel x A hA hA2).comp
          (highAngleRecordChannel B hB hB2))) =
      (P₃.realization.comp (twoSpectatorTeleportationLoadedChannel (Fin 2) a b)).comp
        ((highAngleMiddleRotationChannel x A hA hA2).comp
          (highAngleRecordChannel B hB hB2)) :=
    (g39b_channel_comp_assoc _ _ _).symm
  have h4 : P₃.realization.comp (twoSpectatorTeleportationLoadedChannel (Fin 2) a b) =
      Channel.reindex (twoSpectatorTeleportationLoadedOutputEquiv (Fin 2) a b) :=
    twoSpectatorTeleportationProtocol_loadedChannel (Fin 2) a b
  calc (highAngleProtocol x A B hA hA2 hB hB2).realization.comp
        (appendBellResource (a := a) (b := b) 2)
      = P₄.realization.comp (P₃.realization.comp (P₂.realization.comp
          (P₁.realization.comp (P₀.realization.comp
            (appendBellResource (a := a) (b := b) 2))))) := by
        rw [hseq]
        simp only [g39b_channel_comp_assoc]
    _ = P₄.realization.comp (P₃.realization.comp (P₂.realization.comp
          (P₁.realization.comp ((highAngleTwoTeleportationAllocationChannel a b).comp
            (highAngleRecordChannel B hB hB2))))) := by rw [hPre]
    _ = P₄.realization.comp (P₃.realization.comp (P₂.realization.comp
          ((P₁.realization.comp (highAngleTwoTeleportationAllocationChannel a b)).comp
            (highAngleRecordChannel B hB hB2)))) := by rw [h1]
    _ = P₄.realization.comp (P₃.realization.comp (P₂.realization.comp
          (((Channel.reindex (reverseTwoSpectatorTeleportationLoadedOutputEquiv (Fin 2)
              (Prod b (Fin 2)) (Prod a (Fin 2)))).comp
            ((Channel.reindex (highAngleSecondResourceOutputEquiv a b)).comp
              (twoSpectatorTeleportationLoadedChannel (Fin 2) a b))).comp
            (highAngleRecordChannel B hB hB2)))) := by rw [h2]
    _ = P₄.realization.comp (P₃.realization.comp
          ((P₂.realization.comp
            ((Channel.reindex (reverseTwoSpectatorTeleportationLoadedOutputEquiv (Fin 2)
              (Prod b (Fin 2)) (Prod a (Fin 2)))).comp
              ((Channel.reindex (highAngleSecondResourceOutputEquiv a b)).comp
                (twoSpectatorTeleportationLoadedChannel (Fin 2) a b)))).comp
            (highAngleRecordChannel B hB hB2))) := by rw [h5]
    _ = P₄.realization.comp (P₃.realization.comp
          (((twoSpectatorTeleportationLoadedChannel (Fin 2) a b).comp
            (highAngleMiddleRotationChannel x A hA hA2)).comp
            (highAngleRecordChannel B hB hB2))) := by rw [h3]
    _ = P₄.realization.comp (P₃.realization.comp
          ((twoSpectatorTeleportationLoadedChannel (Fin 2) a b).comp
            ((highAngleMiddleRotationChannel x A hA hA2).comp
              (highAngleRecordChannel B hB hB2)))) := by rw [h6]
    _ = P₄.realization.comp
          ((P₃.realization.comp (twoSpectatorTeleportationLoadedChannel (Fin 2) a b)).comp
            ((highAngleMiddleRotationChannel x A hA hA2).comp
              (highAngleRecordChannel B hB hB2))) := by rw [h7]
    _ = P₄.realization.comp
          ((Channel.reindex (twoSpectatorTeleportationLoadedOutputEquiv (Fin 2) a b)).comp
            ((highAngleMiddleRotationChannel x A hA hA2).comp
              (highAngleRecordChannel B hB hB2))) := by rw [h4]

/-- The final local channels, composed with the return-teleportation output
reindexing, are Bob's local uncomputation tensored with Alice's identity, up to
one wire permutation. -/
private theorem highAngleFinal_realization_fwdOut {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (B : CMatrix b) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    (MultiRoundLOCC.terminal (Channel.reindex (highAngleFinalAliceEquiv a))
        (highAngleFinalBobChannel B hB hB2)).realization.comp
      (Channel.reindex (twoSpectatorTeleportationLoadedOutputEquiv (Fin 2) a b)) =
    ((Channel.idChannel a).prod (eigenUncomputeChannel B hB hB2)).comp
      (Channel.reindex (highAngleFinalWireEquiv a b)) := by
  have h1 : (Channel.reindex (highAngleFinalAliceEquiv a)).prod
      ((eigenUncomputeChannel B hB hB2).comp (Channel.reindex (Equiv.prodComm (Fin 2) b))) =
      ((Channel.reindex (highAngleFinalAliceEquiv a)).prod (eigenUncomputeChannel B hB hB2)).comp
        ((Channel.idChannel (Prod PUnit.{1} a)).prod
          (Channel.reindex (Equiv.prodComm (Fin 2) b))) := by
    rw [← g39b_channel_comp_id (Φ := Channel.reindex (highAngleFinalAliceEquiv a)),
      ← g39b_channel_prod_comp, g39b_channel_comp_id]
  have h2 : ((Channel.idChannel (Prod PUnit.{1} a)).prod
      (Channel.reindex (Equiv.prodComm (Fin 2) b))).comp
      (Channel.reindex (twoSpectatorTeleportationLoadedOutputEquiv (Fin 2) a b)) =
      Channel.reindex ((twoSpectatorTeleportationLoadedOutputEquiv (Fin 2) a b).trans
        (Equiv.prodCongr (Equiv.refl (Prod PUnit.{1} a)) (Equiv.prodComm (Fin 2) b))) := by
    rw [← g39b_reindex_refl (a := Prod PUnit.{1} a), g39b_reindex_prod, g39b_reindex_comp]
  have h3 : (Channel.reindex (highAngleFinalAliceEquiv a)).prod
      (eigenUncomputeChannel B hB hB2) =
      ((Channel.idChannel a).prod (eigenUncomputeChannel B hB hB2)).comp
        (Channel.reindex (Equiv.prodCongr (highAngleFinalAliceEquiv a)
          (Equiv.refl (Prod b (Fin 2))))) := by
    rw [← g39b_reindex_prod, g39b_reindex_refl, g39b_channel_prod_comp,
      g39b_channel_id_comp, g39b_channel_comp_id]
  have h4 : ((twoSpectatorTeleportationLoadedOutputEquiv (Fin 2) a b).trans
      (Equiv.prodCongr (Equiv.refl (Prod PUnit.{1} a)) (Equiv.prodComm (Fin 2) b))).trans
      (Equiv.prodCongr (highAngleFinalAliceEquiv a) (Equiv.refl (Prod b (Fin 2)))) =
      highAngleFinalWireEquiv a b := by ext x <;> rfl
  calc (MultiRoundLOCC.terminal (Channel.reindex (highAngleFinalAliceEquiv a))
          (highAngleFinalBobChannel B hB hB2)).realization.comp
        (Channel.reindex (twoSpectatorTeleportationLoadedOutputEquiv (Fin 2) a b))
      = ((Channel.reindex (highAngleFinalAliceEquiv a)).prod
            (eigenUncomputeChannel B hB hB2)).comp
          (((Channel.idChannel (Prod PUnit.{1} a)).prod
            (Channel.reindex (Equiv.prodComm (Fin 2) b))).comp
            (Channel.reindex (twoSpectatorTeleportationLoadedOutputEquiv (Fin 2) a b))) := by
        rw [g39b_terminal_realization]
        unfold highAngleFinalBobChannel
        rw [h1, g39b_channel_comp_assoc]
    _ = ((Channel.reindex (highAngleFinalAliceEquiv a)).prod
            (eigenUncomputeChannel B hB hB2)).comp
          (Channel.reindex ((twoSpectatorTeleportationLoadedOutputEquiv (Fin 2) a b).trans
            (Equiv.prodCongr (Equiv.refl (Prod PUnit.{1} a)) (Equiv.prodComm (Fin 2) b)))) := by
        rw [h2]
    _ = ((Channel.idChannel a).prod (eigenUncomputeChannel B hB hB2)).comp
          ((Channel.reindex (Equiv.prodCongr (highAngleFinalAliceEquiv a)
              (Equiv.refl (Prod b (Fin 2))))).comp
            (Channel.reindex ((twoSpectatorTeleportationLoadedOutputEquiv (Fin 2) a b).trans
              (Equiv.prodCongr (Equiv.refl (Prod PUnit.{1} a)) (Equiv.prodComm (Fin 2) b))))) := by
        rw [h3, g39b_channel_comp_assoc]
    _ = ((Channel.idChannel a).prod (eigenUncomputeChannel B hB hB2)).comp
          (Channel.reindex (highAngleFinalWireEquiv a b)) := by
        rw [g39b_reindex_comp, h4]


private lemma g39b_mul_single_mul {x y z : Type} [Fintype y] [DecidableEq y]
    (A : Matrix x y ℂ) (B : Matrix y z ℂ) (i j : y) (p : x) (q : z) :
    (A * Matrix.single i j (1 : ℂ) * B) p q = A p i * B j q := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  have hinner : ∀ y₁ : y, (∑ y₂ : y, A p y₂ * Matrix.single i j (1 : ℂ) y₂ y₁) =
      if j = y₁ then A p i else 0 := by
    intro y₁
    by_cases hj : j = y₁
    · subst hj
      simp [Matrix.single_apply]
    · simp [hj]
  simp_rw [hinner]
  simp

private lemma g39b_kron_sum_right {a b ι : Type} [Fintype a] [Fintype b] [Fintype ι]
    (M : CMatrix a) (N : ι → CMatrix b) :
    Matrix.kronecker M (∑ s, N s) = ∑ s, Matrix.kronecker M (N s) := by
  ext i j
  simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

private lemma g39b_jointKraus_entry {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (B : CMatrix b) (s : Fin 2) (b₁ b₁'' : a)
    (m : Fin 2) (c c'' : b) :
    jointEigenUncomputeKraus B s (b₁'', c'') ((b₁, m), c) =
      if b₁ = b₁'' then eigenUncomputeKraus B s c'' (c, m) else 0 := by
  fin_cases s
  · simp only [jointEigenUncomputeKraus, eigenUncomputeKraus, Matrix.conjTranspose_apply,
      jointEigenLabelMatrix, eigenLabelMatrix]
    by_cases h : b₁ = b₁'' <;> simp [h]
  · simp only [jointEigenUncomputeKraus, eigenUncomputeKraus, Matrix.conjTranspose_apply,
      jointEigenLabelComplementMatrix, eigenLabelComplementMatrix]
    by_cases h : b₁ = b₁'' <;> simp [h]

private lemma g39b_jointKraus_conjTranspose_entry {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (B : CMatrix b) (s : Fin 2) (b₁' b₁''' : a)
    (m' : Fin 2) (c' c''' : b) :
    (jointEigenUncomputeKraus B s)ᴴ ((b₁', m'), c') (b₁''', c''') =
      if b₁' = b₁''' then (eigenUncomputeKraus B s)ᴴ (c', m') c''' else 0 := by
  fin_cases s
  · simp only [jointEigenUncomputeKraus, eigenUncomputeKraus, Matrix.conjTranspose_conjTranspose,
      jointEigenLabelMatrix, eigenLabelMatrix]
  · simp only [jointEigenUncomputeKraus, eigenUncomputeKraus, Matrix.conjTranspose_conjTranspose,
      jointEigenLabelComplementMatrix, eigenLabelComplementMatrix]

/-- Bob's local uncomputation, tensored with Alice's identity and preceded by the
joint wire permutation, is the joint uncomputation channel. -/
private theorem highAngleUncompute_eq_joint {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (B : CMatrix b) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    ((Channel.idChannel a).prod (eigenUncomputeChannel B hB hB2)).comp
      (Channel.reindex (highAngleUncomputeWireEquiv a b)) =
    jointEigenUncomputeChannel B hB hB2 := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  rw [MatrixMap.map_eq_sum_single _ X, MatrixMap.map_eq_sum_single _ X]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rcases i with ⟨⟨b₁, m⟩, c⟩
  rcases j with ⟨⟨b₁', m'⟩, c'⟩
  change ((Channel.idChannel a).prod (eigenUncomputeChannel B hB hB2)).map
      ((Channel.reindex (highAngleUncomputeWireEquiv a b)).map
        (Matrix.single ((b₁, m), c) ((b₁', m'), c') (1 : ℂ))) =
    (jointEigenUncomputeChannel B hB hB2).map
      (Matrix.single ((b₁, m), c) ((b₁', m'), c') (1 : ℂ))
  rw [g39b_channel_reindex_map_single, g39b_prod_map_single, g39b_idChannel_map]
  change Matrix.kronecker (Matrix.single b₁ b₁' 1)
      (∑ s : Fin 2, eigenUncomputeKraus B s * Matrix.single (c, m) (c', m') 1 *
        (eigenUncomputeKraus B s)ᴴ) =
    ∑ s : Fin 2, jointEigenUncomputeKraus B s *
      Matrix.single ((b₁, m), c) ((b₁', m'), c') 1 * (jointEigenUncomputeKraus B s)ᴴ
  rw [g39b_kron_sum_right]
  apply Finset.sum_congr rfl
  intro s _
  ext ⟨b₁'', c''⟩ ⟨b₁''', c'''⟩
  rw [g39b_mul_single_mul]
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply]
  rw [g39b_mul_single_mul, g39b_jointKraus_entry, g39b_jointKraus_conjTranspose_entry]
  simp only [Matrix.single_apply]
  by_cases h1 : b₁ = b₁'' <;> by_cases h2 : b₁' = b₁'''
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private theorem g39b_applyMatrix_eq_kronecker {r₁ r₂ a : Type} [Fintype r₁] [DecidableEq r₁]
    [Fintype r₂] [DecidableEq r₂] [Fintype a] [DecidableEq a]
    (V : ReferenceIsometry r₁ r₂) (X : CMatrix (Prod r₁ a)) :
    V.applyMatrix X =
      Matrix.kronecker V.matrix (1 : CMatrix a) * X *
        Matrix.conjTranspose (Matrix.kronecker V.matrix (1 : CMatrix a)) := by
  ext x y
  simp [ReferenceIsometry.applyMatrix, ReferenceIsometry.targetBlock,
    Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.conjTranspose_kronecker, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum, Finset.sum_ite_eq', apply_ite,
    mul_assoc, mul_comm]

/-- Alice's controlled rotation tensored with Bob's identity is the middle
isometry channel. -/
private theorem highAngleMiddleRotation_eq_isometry {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (x : ℝ) (A : CMatrix a)
    (hA : A.IsHermitian) (hA2 : A * A = 1) :
    (Channel.ofReferenceIsometry (controlledLocalRotationIsometry x A hA hA2)).prod
      (Channel.idChannel b) =
    Channel.ofReferenceIsometry (middleControlledRotationIsometry (b := b) x A hA hA2) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  change MatrixMap.kron
      (MatrixMap.ofReferenceIsometry (controlledLocalRotationIsometry x A hA hA2))
      (Channel.idChannel b).map X =
    (Channel.ofReferenceIsometry (middleControlledRotationIsometry (b := b) x A hA hA2)).map X
  rw [MatrixMap.kron_ofReferenceIsometry_idChannel_apply_eq_applyMatrixLeft,
    g39b_applyMatrix_eq_kronecker, Channel.ofReferenceIsometry_map,
    MatrixMap.ofReferenceIsometry_apply, middleControlledRotationIsometry_matrix]
  rfl


/-- The remaining composite is the coherent record / controlled-rotation /
uncompute circuit. -/
private theorem highAngleFinal_eq_coherent {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (x : ℝ) (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    (MultiRoundLOCC.terminal (Channel.reindex (highAngleFinalAliceEquiv a))
        (highAngleFinalBobChannel B hB hB2)).realization.comp
      ((Channel.reindex (twoSpectatorTeleportationLoadedOutputEquiv (Fin 2) a b)).comp
        ((highAngleMiddleRotationChannel x A hA hA2).comp
          (highAngleRecordChannel B hB hB2))) =
    coherentRotationCircuit x A B hA hA2 hB hB2 := by
  rw [← g39b_channel_comp_assoc
    (Φ := (highAngleMiddleRotationChannel x A hA hA2).comp (highAngleRecordChannel B hB hB2))
    (Ψ := Channel.reindex (twoSpectatorTeleportationLoadedOutputEquiv (Fin 2) a b))
    (Χ := (MultiRoundLOCC.terminal (Channel.reindex (highAngleFinalAliceEquiv a))
      (highAngleFinalBobChannel B hB hB2)).realization),
    highAngleFinal_realization_fwdOut B hB hB2, highAngleRecordChannel_eq_joint B hB hB2]
  unfold highAngleMiddleRotationChannel
  simp only [g39b_channel_comp_assoc]
  have hJF : (highAngleJointForwardEquiv a b).trans (highAngleJointForwardEquiv a b).symm =
      Equiv.refl (Prod (Prod a (Fin 2)) b) := by ext x <;> rfl
  have hε : (highAngleJointForwardEquiv a b).trans (highAngleFinalWireEquiv a b) =
      highAngleUncomputeWireEquiv a b := by ext x <;> rfl
  rw [← g39b_channel_comp_assoc
    (Φ := Channel.ofReferenceIsometry (jointEigenLabelIsometry (a := a) B hB hB2))
    (Ψ := Channel.reindex (highAngleJointForwardEquiv a b))
    (Χ := Channel.reindex (highAngleJointForwardEquiv a b).symm),
    g39b_reindex_comp, hJF, g39b_reindex_refl, g39b_channel_id_comp]
  rw [← g39b_channel_comp_assoc
    (Φ := ((Channel.ofReferenceIsometry (controlledLocalRotationIsometry x A hA hA2)).prod
      (Channel.idChannel b)).comp
      (Channel.ofReferenceIsometry (jointEigenLabelIsometry (a := a) B hB hB2)))
    (Ψ := Channel.reindex (highAngleJointForwardEquiv a b))
    (Χ := Channel.reindex (highAngleFinalWireEquiv a b)),
    g39b_reindex_comp, hε]
  rw [← g39b_channel_comp_assoc
    (Φ := ((Channel.ofReferenceIsometry (controlledLocalRotationIsometry x A hA hA2)).prod
      (Channel.idChannel b)).comp
      (Channel.ofReferenceIsometry (jointEigenLabelIsometry (a := a) B hB hB2)))
    (Ψ := Channel.reindex (highAngleUncomputeWireEquiv a b))
    (Χ := (Channel.idChannel a).prod (eigenUncomputeChannel B hB hB2)),
    highAngleUncompute_eq_joint B hB hB2,
    highAngleMiddleRotation_eq_isometry x A hA hA2]
  rfl

/-- **The physical two-Bell effective channel of the high-angle protocol is the
target unitary channel.**  Two Bell pairs are supplied physically by
`effectiveChannel`; no additional pair can be generated. -/
theorem highAngleProtocol_effectiveChannel {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (x : ℝ) (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    effectiveChannel 2 (highAngleProtocol x A B hA hA2 hB hB2) =
      unitaryChannel (rotationGate x A B)
        (rotationGate_mem_unitaryGroup x A B hA hA2 hB hB2) := by
  unfold effectiveChannel
  rw [highAngleProtocol_realization_appendBellResource x A B hA hA2 hB hB2,
    highAngleFinal_eq_coherent x A B hA hA2 hB hB2]
  exact coherentRotationCircuit_eq_unitaryChannel x A B hA hA2 hB hB2

/-- The matrix action of the physical two-Bell effective channel. -/
theorem highAngleProtocol_effectiveChannel_map {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (x : ℝ) (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1)
    (X : CMatrix (Prod a b)) :
    (effectiveChannel 2 (highAngleProtocol x A B hA hA2 hB hB2)).map X =
      rotationGate x A B * X * (rotationGate x A B)ᴴ := by
  rw [highAngleProtocol_effectiveChannel x A B hA hA2 hB hB2, unitaryChannel_map]

/-- The induced action on every finite reference system. -/
theorem highAngleProtocol_effectiveChannel_reference {a b r : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype r] [DecidableEq r] (x : ℝ) (A : CMatrix a)
    (B : CMatrix b) (hA : A.IsHermitian) (hA2 : A * A = 1)
    (hB : B.IsHermitian) (hB2 : B * B = 1) (τ : State (Prod r (Prod a b))) :
    ((Channel.idChannel r).prod
        (effectiveChannel 2 (highAngleProtocol x A B hA hA2 hB hB2))).applyState τ =
      ((Channel.idChannel r).prod (unitaryChannel (rotationGate x A B)
        (rotationGate_mem_unitaryGroup x A B hA hA2 hB hB2))).applyState τ := by
  rw [highAngleProtocol_effectiveChannel x A B hA hA2 hB hB2]


end

end Decoupling.LOCC
