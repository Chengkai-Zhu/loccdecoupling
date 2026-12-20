import Decoupling.LOCC.Operational
import QIT.Protocols.TeleportationLOCC

/-!
# Teleportation with the physical qubit-Bell resource

This module identifies the project's IID qubit-Bell resource with the canonical
maximally entangled resource used by Lean-QIT teleportation.  The identification
is an exact finite matrix calculation, including the zero-budget unit system.
-/

open scoped BigOperators ComplexOrder MatrixOrder

open QIT

namespace Decoupling.LOCC

noncomputable section

instance nonemptyBellHalf (budget : ℕ) : Nonempty (BellHalf budget) := by
  induction budget with
  | zero => exact ⟨PUnit.unit⟩
  | succ budget ih =>
      obtain ⟨w⟩ := ih
      exact ⟨(0, w)⟩

private theorem maximallyEntangled_matrix_apply
    {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype b] [DecidableEq b] (pairing : a ≃ b) (x y : Prod a b) :
    (State.maximallyEntangled pairing).matrix x y =
      if pairing x.1 = x.2 ∧ pairing y.1 = y.2 then
        (Fintype.card a : ℂ)⁻¹
      else 0 := by
  have hcard_pos : 0 < (Fintype.card a : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hsqrt_ne : (Real.sqrt (Fintype.card a : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 hcard_pos))
  have hcoef :
      ((Real.sqrt (Fintype.card a : ℝ) : ℂ)⁻¹) *
          star ((Real.sqrt (Fintype.card a : ℝ) : ℂ)⁻¹) =
        (((Fintype.card a : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [star_inv₀]
    simp
    field_simp [hsqrt_ne]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow]
    exact congrArg Complex.ofReal (Real.sq_sqrt hcard_pos.le).symm
  have hcoef' :
      ((Real.sqrt (Fintype.card a : ℝ) : ℂ)⁻¹) *
          ((Real.sqrt (Fintype.card a : ℝ) : ℂ)⁻¹) =
        (((Fintype.card a : ℝ)⁻¹ : ℝ) : ℂ) := by
    simpa using hcoef
  change (if pairing x.1 = x.2 then
      ((Real.sqrt (Fintype.card a : ℝ) : ℂ)⁻¹) else 0) *
    star (if pairing y.1 = y.2 then
      ((Real.sqrt (Fintype.card a : ℝ) : ℂ)⁻¹) else 0) = _
  by_cases hx : pairing x.1 = x.2 <;>
    by_cases hy : pairing y.1 = y.2 <;>
    simp [hx, hy, hcoef']

@[simp] private theorem bellResource_zero_matrix
    (x y : Prod (BellHalf 0) (BellHalf 0)) :
    (bellResource 0).matrix x y = 1 := by
  rcases x with ⟨⟨⟩, ⟨⟩⟩
  rcases y with ⟨⟨⟩, ⟨⟩⟩
  rfl

private theorem bellResource_succ_matrix (budget : ℕ)
    (x y : Prod (BellHalf (budget + 1)) (BellHalf (budget + 1))) :
    (bellResource (budget + 1)).matrix x y =
      (State.maximallyEntangled (Equiv.refl (Fin 2))).matrix
        (x.1.1, x.2.1) (y.1.1, y.2.1) *
      (bellResource budget).matrix
        (x.1.2, x.2.2) (y.1.2, y.2.2) := by
  rfl

/-- The supplied `budget` qubit Bell pairs are exactly the canonical maximally
entangled state on the two `budget`-qubit tensor-power registers. -/
theorem bellResource_eq_teleportationEntanglementResource (budget : ℕ) :
    bellResource budget =
      (teleportationEntanglementResource (BellHalf budget)).state := by
  rw [teleportationEntanglementResource_state_eq_maximallyEntangled]
  induction budget with
  | zero =>
      apply State.ext
      ext x y
      rw [bellResource_zero_matrix, maximallyEntangled_matrix_apply]
      rcases x with ⟨⟨⟩, ⟨⟩⟩
      rcases y with ⟨⟨⟩, ⟨⟩⟩
      simp only [and_self]
      norm_num [TensorPower]
      rfl
  | succ budget ih =>
      apply State.ext
      ext x y
      rw [bellResource_succ_matrix, ih,
        maximallyEntangled_matrix_apply, maximallyEntangled_matrix_apply,
        maximallyEntangled_matrix_apply]
      have hxpair : x.1 = x.2 ↔
          x.1.1 = x.2.1 ∧ x.1.2 = x.2.2 := by
        constructor
        · intro h
          exact ⟨congrArg (fun z => z.1) h, congrArg (fun z => z.2) h⟩
        · rintro ⟨h0, h1⟩
          exact Prod.ext h0 h1
      have hypair : y.1 = y.2 ↔
          y.1.1 = y.2.1 ∧ y.1.2 = y.2.2 := by
        constructor
        · intro h
          exact ⟨congrArg (fun z => z.1) h, congrArg (fun z => z.2) h⟩
        · rintro ⟨h0, h1⟩
          exact Prod.ext h0 h1
      simp only [Equiv.refl_apply]
      simp only [hxpair, hypair]
      by_cases hx0 : x.1.1 = x.2.1 <;>
        by_cases hx1 : x.1.2 = x.2.2 <;>
        by_cases hy0 : y.1.1 = y.2.1 <;>
        by_cases hy1 : y.1.2 = y.2.2 <;>
        simp [hx0, hx1, hy0, hy1, TensorPower, Fintype.card_prod,
          Nat.cast_mul, mul_comm]

universe u v w u₁ u₂ u₃ u₄ u₅ u₆

/-- Supply the teleportation resource on the left of a right-hand spectator,
then regroup the spectator with Alice for `OneWayLOCC.prodIdRight`. -/
def liftedTeleportationInputEquiv (q : Type u) (ref : Type v) :
    Prod (Prod q (Prod q q)) ref ≃ Prod (Prod (Prod q q) ref) q where
  toFun x := (((x.1.1, x.1.2.1), x.2), x.1.2.2)
  invFun x := ((x.1.1.1, (x.1.1.2, x.2)), x.1.2)
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- Remove Alice's unit output and restore the teleported system on the left of
the untouched right-hand spectator. -/
def liftedTeleportationOutputEquiv (q : Type u) (ref : Type v) :
    Prod (Prod PUnit.{u + 1} ref) q ≃ Prod q ref where
  toFun x := (x.2, x.1.2)
  invFun x := ((PUnit.unit, x.2), x.1)
  left_inv := by intro x; cases x.1.1; rfl
  right_inv := by intro x; rfl

/-- Resource-augmented one-way teleportation with an untouched spectator on the
right.  This is still a finite one-way LOCC protocol, not an arbitrary channel. -/
def liftedTeleportationResourceChannel
    (q : Type u) [Fintype q] [DecidableEq q] [Nonempty q]
    (ref : Type v) [Fintype ref] [DecidableEq ref] :
    Channel (Prod q ref) (Prod q ref) :=
  (Channel.reindex (liftedTeleportationOutputEquiv q ref)).comp <|
    ((teleportationLOCC q).prodIdRight (R := ref)).toChannel.comp <|
      (Channel.reindex (liftedTeleportationInputEquiv q ref)).comp <|
        (teleportationAppendResourceChannel q).prod (Channel.idChannel ref)

private theorem ofEquiv_applyMatrix_eq_submatrix
    {a : Type u} {b : Type v} {r : Type w} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype r] [DecidableEq r]
    (E : a ≃ b) (X : CMatrix (Prod a r)) :
    (ReferenceIsometry.ofEquiv E).applyMatrix X =
      X.submatrix (Equiv.prodCongr E.symm (Equiv.refl r))
        (Equiv.prodCongr E.symm (Equiv.refl r)) := by
  ext x y
  simp [ReferenceIsometry.applyMatrix,
    ReferenceIsometry.ofEquiv, Matrix.mul_apply, Matrix.conjTranspose]
  show (∑ j : a, (∑ w : a, (if x.1 = E w then (1 : ℂ) else 0) *
      X (w, x.2) (j, y.2)) * star (if y.1 = E j then 1 else 0)) =
    X (Prod.map (⇑E.symm) id x) (Prod.map (⇑E.symm) id y)
  rw [Finset.sum_eq_single (E.symm y.1)]
  · rw [Finset.sum_eq_single (E.symm x.1)]
    · simp [Prod.map]
    · intro z _ hz
      have hxz : x.1 ≠ E z := by
        intro hxz
        exact hz (by simp [hxz])
      simp [hxz]
    · simp
  · intro z _ hz
    have hyz : y.1 ≠ E z := by
      intro hyz
      exact hz (by simp [hyz])
    simp [hyz]
  · simp

private theorem reindex_prod_id_applyState
    {a : Type u} {b : Type v} {r : Type w} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype r] [DecidableEq r]
    (E : a ≃ b) (ρ : State (Prod a r)) :
    ((Channel.reindex E).prod (Channel.idChannel r)).applyState ρ =
      ρ.reindex (Equiv.prodCongr E (Equiv.refl r)) := by
  apply State.ext
  change (((Channel.ofReferenceIsometry (ReferenceIsometry.ofEquiv E)).prod
    (Channel.idChannel r)).applyState ρ).matrix = _
  rw [Channel.ofReferenceIsometry_prod_id_applyState_matrix,
    ofEquiv_applyMatrix_eq_submatrix]
  rfl

private theorem idChannel_prod_idChannel_applyState_teleportation
    (q : Type u) [Fintype q] [DecidableEq q]
    (ref : Type v) [Fintype ref] [DecidableEq ref]
    (ρ : State (Prod q ref)) :
    ((Channel.idChannel q).prod (Channel.idChannel ref)).applyState ρ = ρ := by
  apply State.ext
  change MatrixMap.kron (Channel.idChannel q).map
    (Channel.idChannel ref).map ρ.matrix = ρ.matrix
  ext x y
  simp [Channel.idChannel, MatrixMap.ofKraus, MatrixMap.kron, Matrix.single, ite_and]
  rfl

private theorem channel_prod_comp_prod_teleportation
    {a₁ : Type u₁} {b₁ : Type u₂} {c₁ : Type u₃}
    {a₂ : Type u₄} {b₂ : Type u₅} {c₂ : Type u₆}
    [Fintype a₁] [DecidableEq a₁] [Fintype b₁] [DecidableEq b₁]
    [Fintype c₁] [DecidableEq c₁] [Fintype a₂] [DecidableEq a₂]
    [Fintype b₂] [DecidableEq b₂] [Fintype c₂] [DecidableEq c₂]
    (Φ₁ : Channel b₁ c₁) (Φ₂ : Channel b₂ c₂)
    (F₁ : Channel a₁ b₁) (F₂ : Channel a₂ b₂) :
    (Φ₁.prod Φ₂).comp (F₁.prod F₂) =
      (Φ₁.comp F₁).prod (Φ₂.comp F₂) := by
  rw [Channel.mk.injEq]
  ext X i j
  change MatrixMap.kron Φ₁.map Φ₂.map (MatrixMap.kron F₁.map F₂.map X) i j =
    MatrixMap.kron (Φ₁.map.comp F₁.map) (Φ₂.map.comp F₂.map) X i j
  rw [MatrixMap.kron_comp_apply_general]

private theorem channel_id_comp_teleportation
    {a : Type u} {b : Type v} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (Φ : Channel a b) : (Channel.idChannel b).comp Φ = Φ := by
  rw [Channel.mk.injEq]
  ext X i j
  simp [Channel.comp, Channel.idChannel, MatrixMap.ofKraus]

private theorem channel_comp_prod_id_teleportation
    {a : Type u} {b : Type v} {c : Type w} {r : Type u₁}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype r] [DecidableEq r]
    (Φ : Channel b c) (F : Channel a b) :
    (Φ.comp F).prod (Channel.idChannel r) =
      (Φ.prod (Channel.idChannel r)).comp (F.prod (Channel.idChannel r)) := by
  rw [channel_prod_comp_prod_teleportation, channel_id_comp_teleportation]

/-- The explicit lifted LOCC resource channel is exactly the original
resource-augmented teleportation channel tensored with the spectator identity. -/
theorem liftedTeleportationResourceChannel_applyState_eq_resource_prod_id
    (q : Type u) [Fintype q] [DecidableEq q] [Nonempty q]
    (ref : Type v) [Fintype ref] [DecidableEq ref]
    (ρ : State (Prod q ref)) :
    (liftedTeleportationResourceChannel q ref).applyState ρ =
      ((teleportationLOCCResourceChannel q).prod
        (Channel.idChannel ref)).applyState ρ := by
  rw [liftedTeleportationResourceChannel, OneWayLOCC.prodIdRight_toChannel,
    teleportationLOCCResourceChannel]
  rw [channel_comp_prod_id_teleportation, channel_comp_prod_id_teleportation,
    channel_comp_prod_id_teleportation]
  simp only [Channel.applyState_comp, Channel.reindex_applyState]
  rw [reindex_prod_id_applyState, reindex_prod_id_applyState]
  apply State.ext
  ext i j
  rfl

/-- The lifted physical one-way LOCC teleportation preserves every joint state
of the input and its spectator. -/
theorem liftedTeleportationResourceChannel_applyState
    (q : Type u) [Fintype q] [DecidableEq q] [Nonempty q]
    (ref : Type v) [Fintype ref] [DecidableEq ref]
    (ρ : State (Prod q ref)) :
    (liftedTeleportationResourceChannel q ref).applyState ρ = ρ := by
  rw [liftedTeleportationResourceChannel_applyState_eq_resource_prod_id,
    teleportationLOCCResourceChannel_eq_idChannel]
  exact idChannel_prod_idChannel_applyState_teleportation q ref ρ

end

end Decoupling.LOCC
