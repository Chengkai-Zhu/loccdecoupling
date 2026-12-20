import Decoupling.LOCC.Purification
import QIT.Protocols.FQSW.Core
import QIT.Information.Fannes

/-!
# Operational distributed-decoupling error

A protocol with Bell budget `budget` is an adaptive LOCC tree acting on the
original Alice/Bob systems together with the two halves of `budget` explicit
qubit Bell pairs.  Its effective channel is obtained by appending the actual
Bell resource, rearranging the local factors, and applying the tree.  Thus the
budget is enforced by the available physical input, not merely by a numerical
label.  Unused pairs may be discarded, so every run uses at most the supplied
number of pairs.

The error is the full trace-norm error on the canonical purification.  The
preceding purification theorem identifies this with the supremum over every
finite admissible reference extension.  `operationalError` then takes the
infimum over all such adaptive multi-round protocols.  `iidOperationalError`
specializes both systems and the state to the paper's IID tensor powers.
-/

open scoped BigOperators ComplexOrder MatrixOrder

open QIT

namespace Decoupling.LOCC

noncomputable section

/-- One local half of the supplied qubit Bell-pair tensor power. -/
abbrev BellHalf (budget : ℕ) : Type := TensorPower (Fin 2) budget

/-- Exactly `budget` qubit Bell pairs, arranged as Alice halves and Bob halves. -/
def bellResource (budget : ℕ) : State (Prod (BellHalf budget) (BellHalf budget)) :=
  (State.maximallyEntangled (Equiv.refl (Fin 2))).tensorPowerBipartite budget

/-- Move the appended Bell halves into their respective laboratories. -/
def resourceInputEquiv (a b e : Type) :
    Prod (Prod a b) (Prod e e) ≃ Prod (Prod a e) (Prod b e) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun y := ((y.1.1, y.2.1), (y.1.2, y.2.2))
  left_inv := by
    rintro ⟨⟨x, y⟩, ⟨u, v⟩⟩
    rfl
  right_inv := by
    rintro ⟨⟨x, u⟩, ⟨y, v⟩⟩
    rfl

/-- Adjoin the physical Bell resource and distribute its halves locally. -/
def appendBellResource {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ) :
    Channel (Prod a b) (Prod (Prod a (BellHalf budget)) (Prod b (BellHalf budget))) :=
  (Channel.reindex (resourceInputEquiv a b (BellHalf budget))).comp
    (fqswAppendStateRight (bellResource budget))

@[simp] theorem appendBellResource_applyState
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (τ : State (Prod a b)) :
    (appendBellResource (a := a) (b := b) budget).applyState τ =
      (τ.prod (bellResource budget)).reindex (resourceInputEquiv a b (BellHalf budget)) := by
  unfold appendBellResource
  rw [Channel.applyState_comp, fqswAppendStateRight_applyState,
    Channel.reindex_applyState]

/-- The effective CPTP map `ω ↦ Λ(ω ⊗ Φ₂^⊗budget)` of an adaptive LOCC tree. -/
def effectiveChannel {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b) :
    Channel (Prod a b) (Prod a b) :=
  P.realization.comp (appendBellResource budget)

/-- Worst-case full-trace-norm error of one Bell-assisted adaptive protocol. -/
def protocolError {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b)) : ℝ :=
  canonicalPurificationError (effectiveChannel budget P) ρ

/-- The canonical-purification error is exactly the worst-case extension error. -/
theorem protocolError_eq_sSup_extensionErrorSet
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b)) :
    protocolError budget P ρ = sSup (extensionErrorSet (effectiveChannel budget P) ρ) := by
  exact (sSup_extensionErrorSet (effectiveChannel budget P) ρ).symm

theorem protocolError_nonneg
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b)) : 0 ≤ protocolError budget P ρ := by
  unfold protocolError canonicalPurificationError extensionError
  exact traceNorm_nonneg _

/-- The paper uses the full trace norm, whose state distance is at most two. -/
theorem protocolError_le_two
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b)) : protocolError budget P ρ ≤ 2 := by
  unfold protocolError canonicalPurificationError extensionError
  exact State.traceNormDistance_le_two _ _

private lemma id_comp_map_operational
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (Φ : MatrixMap a b) : (Channel.idChannel b).map.comp Φ = Φ := by
  ext X i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

private lemma comp_id_map_operational
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (Φ : MatrixMap a b) : Φ.comp (Channel.idChannel a).map = Φ := by
  ext X i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

private lemma kron_partialTraceB_apply
    {a b ea eb : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    (X : CMatrix (Prod (Prod a ea) (Prod b eb))) (x y : Prod a b) :
    MatrixMap.kron (MatrixMap.partialTraceB a ea) (MatrixMap.partialTraceB b eb) X x y =
      ∑ u : ea, ∑ v : eb, X ((x.1, u), (x.2, v)) ((y.1, u), (y.2, v)) := by
  calc
    _ = MatrixMap.kron
        ((MatrixMap.partialTraceB a ea).comp (Channel.idChannel (Prod a ea)).map)
        ((Channel.idChannel b).map.comp (MatrixMap.partialTraceB b eb)) X x y := by
      rw [comp_id_map_operational, id_comp_map_operational]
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

/-- The zero-communication protocol that discards every supplied Bell half. -/
def identityProtocol {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ) :
    MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b :=
  .terminal (Channel.traceOutRight a (BellHalf budget))
    (Channel.traceOutRight b (BellHalf budget))

@[simp] theorem identityProtocol_effectiveChannel_applyState
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (τ : State (Prod a b)) :
    (effectiveChannel budget (identityProtocol (a := a) (b := b) budget)).applyState τ = τ := by
  unfold effectiveChannel identityProtocol
  rw [Channel.applyState_comp, appendBellResource_applyState]
  apply State.ext
  ext x y
  change MatrixMap.kron (MatrixMap.partialTraceB a (BellHalf budget))
    (MatrixMap.partialTraceB b (BellHalf budget))
    ((τ.prod (bellResource budget)).reindex
      (resourceInputEquiv a b (BellHalf budget))).matrix x y = τ.matrix x y
  rw [kron_partialTraceB_apply]
  simp only [State.reindex, State.prod, Matrix.submatrix_apply,
    Matrix.kronecker, Matrix.kroneckerMap_apply]
  change (∑ u : BellHalf budget, ∑ v : BellHalf budget,
    τ.matrix x y * (bellResource budget).matrix (u, v) (u, v)) = τ.matrix x y
  simp only [← Finset.mul_sum]
  calc
    τ.matrix x y * ∑ u : BellHalf budget, ∑ v : BellHalf budget,
        (bellResource budget).matrix (u, v) (u, v) =
      τ.matrix x y * ∑ uv : Prod (BellHalf budget) (BellHalf budget),
        (bellResource budget).matrix uv uv := by rw [Fintype.sum_prod_type]
    _ = τ.matrix x y * (bellResource budget).matrix.trace := rfl
    _ = τ.matrix x y * 1 := by rw [(bellResource budget).trace_eq_one]
    _ = τ.matrix x y := mul_one _

/-- Errors of all adaptive multi-round LOCC protocols with the physical Bell
budget supplied to every run. -/
def protocolErrorSet {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ) (ρ : State (Prod a b)) : Set ℝ :=
  {e | ∃ P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b,
    e = protocolError budget P ρ}

theorem protocolErrorSet_nonempty
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (ρ : State (Prod a b)) :
    (protocolErrorSet (a := a) (b := b) budget ρ).Nonempty := by
  exact ⟨protocolError budget (identityProtocol budget) ρ,
    ⟨identityProtocol budget, rfl⟩⟩

theorem protocolErrorSet_bddBelow
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (ρ : State (Prod a b)) :
    BddBelow (protocolErrorSet (a := a) (b := b) budget ρ) := by
  refine ⟨0, ?_⟩
  intro e he
  rcases he with ⟨P, rfl⟩
  exact protocolError_nonneg budget P ρ

/-- Operational optimal error at a fixed deterministic Bell-pair cap. -/
def operationalError {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ) (ρ : State (Prod a b)) : ℝ :=
  sInf (protocolErrorSet budget ρ)

theorem operationalError_nonneg
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (ρ : State (Prod a b)) : 0 ≤ operationalError budget ρ := by
  apply le_csInf (protocolErrorSet_nonempty budget ρ)
  intro e he
  rcases he with ⟨P, rfl⟩
  exact protocolError_nonneg budget P ρ

theorem operationalError_le_protocolError
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b)) :
    operationalError budget ρ ≤ protocolError budget P ρ := by
  exact csInf_le (protocolErrorSet_bddBelow budget ρ) ⟨P, rfl⟩

theorem le_operationalError
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (ρ : State (Prod a b)) {e : ℝ}
    (h : ∀ P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b,
      e ≤ protocolError budget P ρ) :
    e ≤ operationalError budget ρ := by
  apply le_csInf (protocolErrorSet_nonempty budget ρ)
  intro x hx
  rcases hx with ⟨P, rfl⟩
  exact h P

theorem operationalError_le_two
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (ρ : State (Prod a b)) : operationalError budget ρ ≤ 2 := by
  exact (operationalError_le_protocolError budget (identityProtocol budget) ρ).trans
    (protocolError_le_two budget (identityProtocol budget) ρ)

/-- The paper's IID distributed-decoupling optimum `e_n(b;ρ)`, with `A^n` and
`B^n` represented by Lean-QIT's recursive finite tensor-power label types. -/
def iidOperationalError {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (n budget : ℕ) (ρ : State (Prod a b)) : ℝ :=
  operationalError (a := TensorPower a n) (b := TensorPower b n)
    budget (ρ.tensorPowerBipartite n)

end

end Decoupling.LOCC
