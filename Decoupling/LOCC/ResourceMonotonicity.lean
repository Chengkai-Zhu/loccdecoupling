import Decoupling.LOCC.Operational
import QIT.Protocols.FQSW.IIDRates

/-!
# Monotonicity of the physical Bell budget

A protocol supplied with `budget + 1` Bell pairs can locally discard the head
qubit of each laboratory's own register (the two halves of the same Bell pair)
and then run a protocol with `budget` pairs.  The calculation
below proves that this preserves the effective channel on every input state.
Consequently operational error is antitone in the deterministic Bell budget.
-/

open scoped BigOperators ComplexOrder MatrixOrder

open QIT

namespace Decoupling.LOCC

noncomputable section

universe u v w z u₁ u₂

private theorem channelProd_comp
    {a₀ : Type u} {a₁ : Type v} {a₂ : Type w}
    {b₀ : Type z} {b₁ : Type u₁} {b₂ : Type u₂}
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

private theorem channelComp_assoc
    {a b : Type} {c : Type w} {d : Type z}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : Channel a b) (Ψ : Channel b c) (Χ : Channel c d) :
    (Χ.comp Ψ).comp Φ = Χ.comp (Ψ.comp Φ) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  rfl

private theorem comp_id_channel
    {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (Φ : Channel a b) :
    Φ.comp (Channel.idChannel a) = Φ := by
  rw [Channel.mk.injEq]
  ext X i j
  simp [Channel.idChannel, MatrixMap.ofKraus]
  rfl

private theorem id_comp_channel
    {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (Φ : Channel a b) :
    (Channel.idChannel b).comp Φ = Φ := by
  rw [Channel.mk.injEq]
  ext X i j
  simp [Channel.idChannel, MatrixMap.ofKraus]
  rfl

private theorem reindex_prod
    {a b : Type} {c : Type w} {d : Type z}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (e : a ≃ b) (f : c ≃ d) :
    (Channel.reindex e).prod (Channel.reindex f) =
      Channel.reindex (Equiv.prodCongr e f) := by
  change (fqswChannelOfReferenceIsometry (ReferenceIsometry.ofEquiv e)).prod
    (fqswChannelOfReferenceIsometry (ReferenceIsometry.ofEquiv f)) =
    fqswChannelOfReferenceIsometry (ReferenceIsometry.ofEquiv (Equiv.prodCongr e f))
  rw [← fqswChannelOfReferenceIsometry_prod]
  congr 1
  rw [ReferenceIsometry.mk.injEq]
  ext x y
  rcases x with ⟨xb, xd⟩
  rcases y with ⟨ya, yc⟩
  change (if xb = e ya then (1 : ℂ) else 0) * (if xd = f yc then 1 else 0) =
    if (xb, xd) = (e ya, f yc) then 1 else 0
  by_cases hb : xb = e ya <;> by_cases hd : xd = f yc <;>
    simp [hb, hd, Prod.ext_iff]

private theorem prependAlice_realization_channel
    {a₀ a b c d : Type} [Fintype a₀] [DecidableEq a₀]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : Channel a₀ a) (P : MultiRoundLOCC a b c d) :
    (P.prependAlice Φ).realization =
      P.realization.comp (Φ.prod (Channel.idChannel b)) := by
  rw [Channel.mk.injEq]
  exact MultiRoundLOCC.prependAlice_realization_map Φ P

private theorem prependBob_realization_channel
    {a b₀ b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b₀] [DecidableEq b₀] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Ψ : Channel b₀ b) (P : MultiRoundLOCC a b c d) :
    (P.prependBob Ψ).realization =
      P.realization.comp ((Channel.idChannel a).prod Ψ) := by
  rw [Channel.mk.injEq]
  exact MultiRoundLOCC.prependBob_realization_map Ψ P

/-- Move the head Bell qubit to the right so that it can be discarded locally. -/
def discardHeadBellEquiv (a : Type*) (budget : ℕ) :
    Prod a (BellHalf (budget + 1)) ≃ Prod (Prod a (BellHalf budget)) (Fin 2) where
  toFun x := ((x.1, x.2.2), x.2.1)
  invFun y := (y.1.1, (y.2, y.1.2))
  left_inv _x := rfl
  right_inv _y := rfl

/-- Keep the original input and the tail Bell register, discarding the head
qubit by a local partial trace. -/
def discardHeadBellChannel (a : Type*) [Fintype a] [DecidableEq a] (budget : ℕ) :
    Channel (Prod a (BellHalf (budget + 1))) (Prod a (BellHalf budget)) :=
  (Channel.traceOutRight (Prod a (BellHalf budget)) (Fin 2)).comp
    (Channel.reindex (discardHeadBellEquiv a budget))

private theorem discardHeadBellChannel_prod
    {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ) :
    (discardHeadBellChannel a budget).prod (discardHeadBellChannel b budget) =
      ((Channel.traceOutRight (Prod a (BellHalf budget)) (Fin 2)).prod
        (Channel.traceOutRight (Prod b (BellHalf budget)) (Fin 2))).comp
      (Channel.reindex (Equiv.prodCongr (discardHeadBellEquiv a budget)
        (discardHeadBellEquiv b budget))) := by
  calc
    _ = ((Channel.traceOutRight (Prod a (BellHalf budget)) (Fin 2)).prod
          (Channel.traceOutRight (Prod b (BellHalf budget)) (Fin 2))).comp
        ((Channel.reindex (discardHeadBellEquiv a budget)).prod
          (Channel.reindex (discardHeadBellEquiv b budget))) :=
      (channelProd_comp _ _ _ _).symm
    _ = _ := by rw [reindex_prod]

/-- Run a budget-`budget` protocol after locally discarding the extra head Bell
pair from each laboratory. -/
def enlargeProtocolSucc {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b) :
    MultiRoundLOCC (Prod a (BellHalf (budget + 1)))
      (Prod b (BellHalf (budget + 1))) a b :=
  (P.prependAlice (discardHeadBellChannel a budget)).prependBob
    (discardHeadBellChannel b budget)

private theorem enlargeProtocolSucc_realization
    {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b) :
    (enlargeProtocolSucc budget P).realization =
      P.realization.comp ((discardHeadBellChannel a budget).prod
        (discardHeadBellChannel b budget)) := by
  rw [enlargeProtocolSucc, prependBob_realization_channel,
    prependAlice_realization_channel, channelComp_assoc]
  have hcomp :
      ((discardHeadBellChannel a budget).prod
          (Channel.idChannel (Prod b (BellHalf budget)))).comp
        ((Channel.idChannel (Prod a (BellHalf (budget + 1)))).prod
          (discardHeadBellChannel b budget)) =
        (discardHeadBellChannel a budget).prod (discardHeadBellChannel b budget) := by
    rw [channelProd_comp, comp_id_channel, id_comp_channel]
  rw [hcomp]

private theorem id_comp_map_resource
    {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (Φ : MatrixMap a b) : (Channel.idChannel b).map.comp Φ = Φ := by
  ext X i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

private theorem comp_id_map_resource
    {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (Φ : MatrixMap a b) : Φ.comp (Channel.idChannel a).map = Φ := by
  ext X i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

private theorem kron_partialTraceB_resource
    {a b ea eb : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    (X : CMatrix (Prod (Prod a ea) (Prod b eb))) (x y : Prod a b) :
    MatrixMap.kron (MatrixMap.partialTraceB a ea) (MatrixMap.partialTraceB b eb) X x y =
      ∑ u : ea, ∑ v : eb, X ((x.1, u), (x.2, v)) ((y.1, u), (y.2, v)) := by
  calc
    _ = MatrixMap.kron
        ((MatrixMap.partialTraceB a ea).comp (Channel.idChannel (Prod a ea)).map)
        ((Channel.idChannel b).map.comp (MatrixMap.partialTraceB b eb)) X x y := by
      rw [comp_id_map_resource, id_comp_map_resource]
    _ = MatrixMap.kron (MatrixMap.partialTraceB a ea) (Channel.idChannel b).map
        (MatrixMap.kron (Channel.idChannel (Prod a ea)).map
          (MatrixMap.partialTraceB b eb) X) x y :=
      congrFun (congrFun (MatrixMap.kron_comp_apply_general _ _ _ _ X).symm x) y
    _ = (MatrixMap.partialTraceB a ea)
        (fun i i' => MatrixMap.kron (Channel.idChannel (Prod a ea)).map
          (MatrixMap.partialTraceB b eb) X (i, x.2) (i', y.2)) x.1 y.1 :=
      MatrixMap.kron_idChannel_apply_slice _ _ _ _
    _ = ∑ u : ea, MatrixMap.kron (Channel.idChannel (Prod a ea)).map
        (MatrixMap.partialTraceB b eb) X ((x.1, u), x.2) ((y.1, u), y.2) := rfl
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      rw [MatrixMap.kron_idChannel_left_apply_slice]
      rfl

private theorem reindex_map_resource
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
  show (∑ y : a, (∑ x : a, (if i = e x then (1 : ℂ) else 0) * X x y) *
      (starRingEnd ℂ) (if j = e y then 1 else 0)) = X (e.symm i) (e.symm j)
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

private theorem fqswAppendStateRight_map_resource
    {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (τ : State b) (X : CMatrix a) :
    (fqswAppendStateRight τ).map X = X.kronecker τ.matrix := by
  unfold fqswAppendStateRight
  change ((Channel.idChannel a).prod
    (Channel.prepare (fun _ : PUnit.{u + 1} => τ))).map
      ((Channel.reindex (fqswAppendRightUnitEquiv a)).map X) = _
  rw [reindex_map_resource]
  have hunit :
      X.submatrix (fqswAppendRightUnitEquiv a).symm
        (fqswAppendRightUnitEquiv a).symm = X.kronecker (1 : CMatrix PUnit.{u + 1}) := by
    ext i j
    rcases i with ⟨x, ⟨⟩⟩
    rcases j with ⟨y, ⟨⟩⟩
    simp [fqswAppendRightUnitEquiv, Matrix.kronecker, Matrix.kroneckerMap_apply]
  rw [hunit, Channel.prod_map_kronecker]
  have hid : (Channel.idChannel a).map X = X := by
    ext i j
    simp [Channel.idChannel, MatrixMap.ofKraus]
  have hprepare :
      (Channel.prepare (fun _ : PUnit.{u + 1} => τ)).map
        (1 : CMatrix PUnit.{u + 1}) = τ.matrix := by
    rw [Channel.prepare_map]
    simp
  rw [hid, hprepare]

private theorem appendBellResource_map_resource
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (X : CMatrix (Prod a b)) :
    (appendBellResource (a := a) (b := b) budget).map X =
      (X.kronecker (bellResource budget).matrix).submatrix
        (resourceInputEquiv a b (BellHalf budget)).symm
        (resourceInputEquiv a b (BellHalf budget)).symm := by
  unfold appendBellResource
  change (Channel.reindex (resourceInputEquiv a b (BellHalf budget))).map
    ((fqswAppendStateRight (bellResource budget)).map X) = _
  rw [fqswAppendStateRight_map_resource, reindex_map_resource]

private theorem bellResource_succ_matrix_resource (budget : ℕ)
    (x y : Prod (BellHalf (budget + 1)) (BellHalf (budget + 1))) :
    (bellResource (budget + 1)).matrix x y =
      (State.maximallyEntangled (Equiv.refl (Fin 2))).matrix
        (x.1.1, x.2.1) (y.1.1, y.2.1) *
      (bellResource budget).matrix
        (x.1.2, x.2.2) (y.1.2, y.2.2) := by
  rfl

/-- Discarding the two local head Bell qubits reduces the appended physical
resource from `budget + 1` pairs to exactly `budget` pairs on every matrix. -/
theorem discardHeadBellResource_map
    {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ) (X : CMatrix (Prod a b)) :
    ((discardHeadBellChannel a budget).prod
      (discardHeadBellChannel b budget)).map
        ((appendBellResource (a := a) (b := b) (budget + 1)).map X) =
      (appendBellResource (a := a) (b := b) budget).map X := by
  rw [discardHeadBellChannel_prod]
  change (MatrixMap.kron
    (MatrixMap.partialTraceB (Prod a (BellHalf budget)) (Fin 2))
    (MatrixMap.partialTraceB (Prod b (BellHalf budget)) (Fin 2)))
      ((Channel.reindex (Equiv.prodCongr (discardHeadBellEquiv a budget)
        (discardHeadBellEquiv b budget))).map
          ((appendBellResource (a := a) (b := b) (budget + 1)).map X)) = _
  rw [reindex_map_resource, appendBellResource_map_resource,
    appendBellResource_map_resource]
  ext z z'
  rcases z with ⟨⟨xa, u⟩, ⟨yb, v⟩⟩
  rcases z' with ⟨⟨xa', u'⟩, ⟨yb', v'⟩⟩
  rw [kron_partialTraceB_resource]
  change (∑ q : Fin 2, ∑ r : Fin 2,
    X (xa, yb) (xa', yb') *
      (bellResource (budget + 1)).matrix ((q, u), (r, v)) ((q, u'), (r, v'))) =
    X (xa, yb) (xa', yb') * (bellResource budget).matrix (u, v) (u', v')
  simp_rw [bellResource_succ_matrix_resource]
  calc
    (∑ q : Fin 2, ∑ r : Fin 2, X (xa, yb) (xa', yb') *
        ((State.maximallyEntangled (Equiv.refl (Fin 2))).matrix (q, r) (q, r) *
          (bellResource budget).matrix (u, v) (u', v'))) =
        X (xa, yb) (xa', yb') * (bellResource budget).matrix (u, v) (u', v') *
          ∑ q : Fin 2, ∑ r : Fin 2,
            (State.maximallyEntangled (Equiv.refl (Fin 2))).matrix (q, r) (q, r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = _ := by
      have htrace :
          (∑ q : Fin 2, ∑ r : Fin 2,
            (State.maximallyEntangled (Equiv.refl (Fin 2))).matrix (q, r) (q, r)) = 1 := by
        have hsum := Fintype.sum_prod_type
          (fun qr : Prod (Fin 2) (Fin 2) =>
            (State.maximallyEntangled (Equiv.refl (Fin 2))).matrix qr qr)
        exact hsum.symm.trans (State.maximallyEntangled (Equiv.refl (Fin 2))).trace_eq_one
      rw [htrace, mul_one]

/-- Channel-level form of the physical resource-reduction identity. -/
theorem discardHeadBellResource_channel
    {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ) :
    ((discardHeadBellChannel a budget).prod
      (discardHeadBellChannel b budget)).comp
        (appendBellResource (a := a) (b := b) (budget + 1)) =
      appendBellResource (a := a) (b := b) budget := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  exact discardHeadBellResource_map budget X

/-- State-level corollary of the exact resource-reduction channel identity. -/
theorem discardHeadBellResource
    {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ) (τ : State (Prod a b)) :
    ((discardHeadBellChannel a budget).prod
      (discardHeadBellChannel b budget)).applyState
        ((appendBellResource (a := a) (b := b) (budget + 1)).applyState τ) =
      (appendBellResource (a := a) (b := b) budget).applyState τ := by
  rw [← Channel.applyState_comp, discardHeadBellResource_channel]

/-- The enlarged protocol has exactly the original effective channel. -/
theorem enlargeProtocolSucc_effectiveChannel
    {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b) :
    effectiveChannel (budget + 1) (enlargeProtocolSucc budget P) =
      effectiveChannel budget P := by
  unfold effectiveChannel
  rw [enlargeProtocolSucc_realization, channelComp_assoc,
    discardHeadBellResource_channel]

/-- The enlarged protocol has exactly the original effective action. -/
theorem enlargeProtocolSucc_effectiveChannel_applyState
    {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (τ : State (Prod a b)) :
    (effectiveChannel (budget + 1) (enlargeProtocolSucc budget P)).applyState τ =
      (effectiveChannel budget P).applyState τ := by
  rw [enlargeProtocolSucc_effectiveChannel]

/-- Enlarging the supplied resource and discarding its extra pair preserves
single-protocol worst-case error exactly. -/
theorem enlargeProtocolSucc_protocolError
    {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b)) :
    protocolError (budget + 1) (enlargeProtocolSucc budget P) ρ =
      protocolError budget P ρ := by
  unfold protocolError canonicalPurificationError extensionError
  rw [enlargeProtocolSucc_effectiveChannel]

/-- One additional available Bell pair cannot increase the operational optimum. -/
theorem operationalError_succ_le
    {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ) (ρ : State (Prod a b)) :
    operationalError (budget + 1) ρ ≤ operationalError budget ρ := by
  apply le_operationalError budget ρ
  intro P
  rw [← enlargeProtocolSucc_protocolError budget P ρ]
  exact operationalError_le_protocolError (budget + 1) (enlargeProtocolSucc budget P) ρ

/-- Operational distributed-decoupling error is antitone in the deterministic
physical Bell-pair cap. -/
theorem operationalError_antitone
    {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {m n : ℕ} (h : m ≤ n) (ρ : State (Prod a b)) :
    operationalError n ρ ≤ operationalError m ρ := by
  exact Nat.le_induction (P := fun n _ => operationalError n ρ ≤ operationalError m ρ)
    le_rfl (fun n _ ih => (operationalError_succ_le n ρ).trans ih) n h

/-- IID operational error is likewise antitone in its Bell budget. -/
theorem iidOperationalError_antitone
    {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {m n : ℕ} (h : m ≤ n) (copies : ℕ)
    (ρ : State (Prod a b)) :
    iidOperationalError copies n ρ ≤ iidOperationalError copies m ρ := by
  exact operationalError_antitone h (ρ.tensorPowerBipartite copies)

end

end Decoupling.LOCC
