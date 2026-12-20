import Decoupling.LOCC.Core
import QIT.States.Purification.Uhlmann
import QIT.HypothesisTesting.DPI

/-!
# Worst-case reference error and purification attainment

The reference is the left tensor factor and the channel acts on the right.
`extensionError` is the full Schatten-1 norm, not the normalized trace distance.
Every admissible extension is obtained by a channel on the reference of the
canonical purification.  Consequently its error is the greatest element of the
set of all finite-reference extension errors.
-/

open scoped BigOperators ComplexOrder MatrixOrder

open QIT

namespace Decoupling.LOCC

universe u v w x y z

noncomputable section

private lemma id_map_comp
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (Φ : MatrixMap a b) : (Channel.idChannel b).map.comp Φ = Φ := by
  ext X i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

private lemma comp_id_map
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (Φ : MatrixMap a b) : Φ.comp (Channel.idChannel a).map = Φ := by
  ext X i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

private lemma comp_prod_id_applyState
    {r₁ r₂ r₃ a : Type} [Fintype r₁] [DecidableEq r₁]
    [Fintype r₂] [DecidableEq r₂] [Fintype r₃] [DecidableEq r₃]
    [Fintype a] [DecidableEq a]
    (D₂ : Channel r₂ r₃) (D₁ : Channel r₁ r₂) (ω : State (Prod r₁ a)) :
    (((D₂.comp D₁).prod (Channel.idChannel a)).applyState ω) =
      (D₂.prod (Channel.idChannel a)).applyState
        ((D₁.prod (Channel.idChannel a)).applyState ω) := by
  apply State.ext
  change MatrixMap.kron (D₂.map.comp D₁.map) (Channel.idChannel a).map ω.matrix =
    MatrixMap.kron D₂.map (Channel.idChannel a).map
      (MatrixMap.kron D₁.map (Channel.idChannel a).map ω.matrix)
  rw [MatrixMap.kron_comp_apply_general, id_map_comp]

private lemma ofReferenceIsometry_prod_id_applyState
    {r₁ r₂ a : Type} [Fintype r₁] [DecidableEq r₁]
    [Fintype r₂] [DecidableEq r₂] [Fintype a] [DecidableEq a]
    (V : ReferenceIsometry r₁ r₂) (Ψ : PureVector (Prod r₁ a)) :
    ((Channel.ofReferenceIsometry V).prod (Channel.idChannel a)).applyState Ψ.state =
      (V.applyPureVector Ψ).state := by
  apply State.ext
  change MatrixMap.kron (MatrixMap.ofReferenceIsometry V) (Channel.idChannel a).map
    Ψ.state.matrix = (V.applyPureVector Ψ).state.matrix
  rw [MatrixMap.kron_ofReferenceIsometry_idChannel_apply_eq_applyMatrixLeft]
  simp only [PureVector.state_matrix, ReferenceIsometry.applyPureVector_amp]
  exact (V.rankOne_applyAmp Ψ.amp).symm

private lemma traceOutLeft_prod_id_applyState_eq_marginalBC
    {q r a : Type} [Fintype q] [DecidableEq q] [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] (ω : State (Prod (Prod q r) a)) :
    ((Channel.traceOutLeft q r).prod (Channel.idChannel a)).applyState ω =
      ω.marginalBC := by
  apply State.ext
  ext rx rx'
  change MatrixMap.kron (Channel.traceOutLeft q r).map (Channel.idChannel a).map
    ω.matrix rx rx' = ω.marginalBC.matrix rx rx'
  rw [MatrixMap.kron_idChannel_apply_slice]
  rfl

/-- Reassociate the canonical purification of an extension as a purification of
its second marginal. -/
private def auxiliaryPurification {r a : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] (τ : State (Prod r a)) :
    PureVector (Prod (Prod (Prod r a) r) a) :=
  τ.canonicalPurification.reindex
    (PureVector.marginalBReferenceEquiv (Prod r a) r a)

private lemma auxiliaryPurification_purifies
    {r a : Type} [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]
    (τ : State (Prod r a)) {ρ : State a} (hτ : τ.marginalB = ρ) :
    (auxiliaryPurification τ).Purifies ρ := by
  have h := PureVector.reindex_marginalBReferenceEquiv_purifies_marginalB
    τ.canonicalPurification_purifies
  rw [hτ] at h
  exact h

private lemma auxiliaryPurification_marginalBC
    {r a : Type} [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]
    (τ : State (Prod r a)) : (auxiliaryPurification τ).state.marginalBC = τ := by
  apply State.ext
  have h := τ.canonicalPurification_purifies
  ext rc rc'
  have hentry := congrFun (congrFun h rc) rc'
  simpa [auxiliaryPurification, State.marginalBC, PureVector.reindex_state,
    State.reindex, PureVector.marginalBReferenceEquiv, QIT.partialTraceA,
    PureVector.state_matrix] using hentry

private lemma card_le_auxiliaryReference
    {r a : Type} [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]
    (_ρ : State a) (τ : State (Prod r a)) :
    Fintype.card a ≤ Fintype.card (Prod (Prod r a) r) := by
  have hr : Nonempty r := ⟨(Classical.choice τ.nonempty).1⟩
  have hrpos : 0 < Fintype.card r := Fintype.card_pos_iff.mpr hr
  calc
    Fintype.card a ≤ Fintype.card a * Fintype.card r :=
      Nat.le_mul_of_pos_right _ hrpos
    _ ≤ (Fintype.card a * Fintype.card r) * Fintype.card r :=
      Nat.le_mul_of_pos_right _ hrpos
    _ = Fintype.card (Prod (Prod r a) r) := by
      simp [Fintype.card_prod, Nat.mul_comm]

/-- Every admissible extension is a reference-channel image of the canonical
purification.  This is the constructive content of the paper's purification
reduction. -/
theorem exists_referenceChannel_applyState_canonicalPurification
    {r a : Type} [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]
    (ρ : State a) (τ : State (Prod r a)) (hτ : τ.marginalB = ρ) :
    ∃ D : Channel a r,
      (D.prod (Channel.idChannel a)).applyState ρ.canonicalPurification.state = τ := by
  let Ω := auxiliaryPurification τ
  have hΩ : Ω.Purifies ρ := auxiliaryPurification_purifies τ hτ
  have hcard : Fintype.card a ≤ Fintype.card (Prod (Prod r a) r) :=
    card_le_auxiliaryReference ρ τ
  obtain ⟨V, hV⟩ :=
    PureVector.exists_referenceIsometry_applyPureVector_eq_of_purifies_same_state
      ρ.canonicalPurification_purifies hΩ hcard
  refine ⟨(Channel.traceOutLeft (Prod r a) r).comp (Channel.ofReferenceIsometry V), ?_⟩
  calc
    _ = ((Channel.traceOutLeft (Prod r a) r).prod (Channel.idChannel a)).applyState
        (((Channel.ofReferenceIsometry V).prod (Channel.idChannel a)).applyState
          ρ.canonicalPurification.state) :=
      comp_prod_id_applyState _ _ _
    _ = ((Channel.traceOutLeft (Prod r a) r).prod (Channel.idChannel a)).applyState
        (V.applyPureVector ρ.canonicalPurification).state := by
      rw [ofReferenceIsometry_prod_id_applyState]
    _ = ((Channel.traceOutLeft (Prod r a) r).prod (Channel.idChannel a)).applyState
        Ω.state := by rw [← hV]
    _ = Ω.state.marginalBC := traceOutLeft_prod_id_applyState_eq_marginalBC _
    _ = τ := auxiliaryPurification_marginalBC τ

/-- The replacer channel prepares `ρ` and leaves the arbitrary reference
marginal untouched. -/
private lemma id_prod_replacer_applyState
    {r a : Type} [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]
    (ρ : State a) (τ : State (Prod r a)) :
    ((Channel.idChannel r).prod (Channel.replacer ρ)).applyState τ =
      τ.marginalA.prod ρ := by
  apply State.ext
  ext rx rx'
  change MatrixMap.kron (Channel.idChannel r).map (Channel.replacer ρ).map
    τ.matrix rx rx' = (τ.marginalA.prod ρ).matrix rx rx'
  rw [MatrixMap.kron_idChannel_left_apply_slice]
  change (Channel.replacer ρ).map
      (fun j j' : a => τ.matrix (rx.1, j) (rx'.1, j')) rx.2 rx'.2 =
    (∑ j, τ.matrix (rx.1, j) (rx'.1, j)) * ρ.matrix rx.2 rx'.2
  have hmap := Channel.replacer_map (a := a) ρ
    (fun j j' : a => τ.matrix (rx.1, j) (rx'.1, j'))
  have hentry := congrFun (congrFun hmap rx.2) rx'.2
  calc
    _ = (Matrix.trace (fun j j' : a => τ.matrix (rx.1, j) (rx'.1, j')) • ρ.matrix)
        rx.2 rx'.2 := hentry
    _ = _ := by simp [Matrix.trace, Matrix.diag]

/-- Full trace-norm error on one reference extension. -/
def extensionError {a r : Type} [Fintype a] [DecidableEq a]
    [Fintype r] [DecidableEq r] (R : Channel a a) (ρ : State a)
    (τ : State (Prod r a)) : ℝ :=
  traceNorm ((((Channel.idChannel r).prod R).applyState τ).matrix -
    (τ.marginalA.prod ρ).matrix)

/-- Error on the canonical purification of `ρ`. -/
def canonicalPurificationError {a : Type} [Fintype a] [DecidableEq a]
    (R : Channel a a) (ρ : State a) : ℝ :=
  extensionError R ρ ρ.canonicalPurification.state

/-- Preparing the target state with a replacer decouples every reference exactly. -/
theorem extensionError_replacer {a r : Type} [Fintype a] [DecidableEq a]
    [Fintype r] [DecidableEq r] (ρ : State a) (τ : State (Prod r a)) :
    extensionError (Channel.replacer ρ) ρ τ = 0 := by
  unfold extensionError
  rw [id_prod_replacer_applyState]
  simp

/-- The canonical-purification error of the target replacer is exactly zero. -/
theorem canonicalPurificationError_replacer {a : Type} [Fintype a] [DecidableEq a]
    (ρ : State a) : canonicalPurificationError (Channel.replacer ρ) ρ = 0 := by
  exact extensionError_replacer ρ ρ.canonicalPurification.state

/-- All full-trace-norm errors of admissible finite-reference extensions. -/
def extensionErrorSet {a : Type} [Fintype a] [DecidableEq a]
    (R : Channel a a) (ρ : State a) : Set ℝ :=
  {e | ∃ (r : Type) (_ : Fintype r) (_ : DecidableEq r) (τ : State (Prod r a)),
    τ.marginalB = ρ ∧ e = extensionError R ρ τ}

private lemma extensionError_eq_two_normalizedTraceDistance
    {a r : Type} [Fintype a] [DecidableEq a] [Fintype r] [DecidableEq r]
    (R : Channel a a) (ρ : State a) (τ : State (Prod r a)) :
    extensionError R ρ τ =
      2 * (((Channel.idChannel r).prod R).applyState τ).normalizedTraceDistance
        (((Channel.idChannel r).prod (Channel.replacer ρ)).applyState τ) := by
  rw [id_prod_replacer_applyState]
  simp only [State.normalizedTraceDistance, QIT.normalizedTraceDistance,
    QIT.traceNormDistance, extensionError]
  ring

private lemma referenceChannel_commutes_systemChannel
    {r₁ r₂ a b : Type} [Fintype r₁] [DecidableEq r₁]
    [Fintype r₂] [DecidableEq r₂] [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (D : Channel r₁ r₂) (N : Channel a b)
    (ω : State (Prod r₁ a)) :
    (D.prod (Channel.idChannel b)).applyState
        (((Channel.idChannel r₁).prod N).applyState ω) =
      ((Channel.idChannel r₂).prod N).applyState
        ((D.prod (Channel.idChannel a)).applyState ω) := by
  apply State.ext
  change MatrixMap.kron D.map (Channel.idChannel b).map
      (MatrixMap.kron (Channel.idChannel r₁).map N.map ω.matrix) =
    MatrixMap.kron (Channel.idChannel r₂).map N.map
      (MatrixMap.kron D.map (Channel.idChannel a).map ω.matrix)
  rw [MatrixMap.kron_comp_apply_general, MatrixMap.kron_comp_apply_general,
    comp_id_map, id_map_comp, id_map_comp, comp_id_map]

/-- No extension has larger error than the canonical purification. -/
theorem extensionError_le_canonicalPurificationError
    {a r : Type} [Fintype a] [DecidableEq a] [Fintype r] [DecidableEq r]
    (R : Channel a a) (ρ : State a) (τ : State (Prod r a))
    (hτ : τ.marginalB = ρ) :
    extensionError R ρ τ ≤ canonicalPurificationError R ρ := by
  obtain ⟨D, hD⟩ := exists_referenceChannel_applyState_canonicalPurification ρ τ hτ
  have h := Channel.normalizedTraceDistance_applyState_le
    (D.prod (Channel.idChannel a))
    (((Channel.idChannel a).prod R).applyState ρ.canonicalPurification.state)
    (((Channel.idChannel a).prod (Channel.replacer ρ)).applyState
      ρ.canonicalPurification.state)
  rw [referenceChannel_commutes_systemChannel, referenceChannel_commutes_systemChannel,
    hD] at h
  unfold canonicalPurificationError
  rw [extensionError_eq_two_normalizedTraceDistance,
    extensionError_eq_two_normalizedTraceDistance]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

private lemma canonicalPurification_marginalB
    {a : Type} [Fintype a] [DecidableEq a] (ρ : State a) :
    ρ.canonicalPurification.state.marginalB = ρ := by
  apply State.ext
  exact ρ.canonicalPurification_purifies

/-- The canonical purification attains the supremum over every finite reference
and every admissible extension. -/
theorem isGreatest_extensionErrorSet {a : Type} [Fintype a] [DecidableEq a]
    (R : Channel a a) (ρ : State a) :
    IsGreatest (extensionErrorSet R ρ) (canonicalPurificationError R ρ) := by
  constructor
  · refine ⟨a, inferInstance, inferInstance, ρ.canonicalPurification.state,
      canonicalPurification_marginalB ρ, rfl⟩
  · intro e he
    rcases he with ⟨r, fr, dr, τ, hτ, rfl⟩
    let _ : Fintype r := fr
    let _ : DecidableEq r := dr
    exact extensionError_le_canonicalPurificationError R ρ τ hτ

/-- Supremum form of the worst-case-extension lemma. -/
theorem sSup_extensionErrorSet {a : Type} [Fintype a] [DecidableEq a]
    (R : Channel a a) (ρ : State a) :
    sSup (extensionErrorSet R ρ) = canonicalPurificationError R ρ :=
  (isGreatest_extensionErrorSet R ρ).csSup_eq

private lemma applyMatrix_eq_kron_conj_p
    {r₁ r₂ a : Type} [Fintype r₁] [DecidableEq r₁]
    [Fintype r₂] [DecidableEq r₂] [Fintype a] [DecidableEq a]
    (V : ReferenceIsometry r₁ r₂) (X : CMatrix (Prod r₁ a)) :
    V.applyMatrix X =
      Matrix.kronecker V.matrix (1 : CMatrix a) * X *
        Matrix.conjTranspose (Matrix.kronecker V.matrix (1 : CMatrix a)) := by
  ext i j
  simp [ReferenceIsometry.applyMatrix, ReferenceIsometry.targetBlock,
    Matrix.kronecker, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_apply,
    Matrix.one_apply, Fintype.sum_prod_type, mul_assoc, mul_comm]

private lemma applyMatrix_conjTranspose_p
    {r₁ r₂ a : Type} [Fintype r₁] [DecidableEq r₁]
    [Fintype r₂] [DecidableEq r₂] [Fintype a] [DecidableEq a]
    (V : ReferenceIsometry r₁ r₂) (X : CMatrix (Prod r₁ a)) :
    Matrix.conjTranspose (V.applyMatrix X) =
      V.applyMatrix (Matrix.conjTranspose X) := by
  rw [applyMatrix_eq_kron_conj_p V X, applyMatrix_eq_kron_conj_p V
    (Matrix.conjTranspose X)]
  simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

private lemma psdSqrt_applyMatrix_p
    {r₁ r₂ a : Type} [Fintype r₁] [DecidableEq r₁]
    [Fintype r₂] [DecidableEq r₂] [Fintype a] [DecidableEq a]
    (V : ReferenceIsometry r₁ r₂) {X : CMatrix (Prod r₁ a)} (hX : X.PosSemidef) :
    psdSqrt (V.applyMatrix X) = V.applyMatrix (psdSqrt X) := by
  let S : CMatrix (Prod r₂ a) := V.applyMatrix (psdSqrt X)
  have hSpos : S.PosSemidef := by
    exact V.applyMatrix_posSemidef (psdSqrt_pos X)
  have hSsq : S * S = V.applyMatrix X := by
    dsimp [S]
    rw [V.applyMatrix_mul, psdSqrt_mul_self_of_posSemidef hX]
  simpa [psdSqrt, S] using
    (CFC.sqrt_unique (a := V.applyMatrix X) (b := S) hSsq hSpos.nonneg)

/-- Reproof of the isometric trace-norm identity needed here; the analogous
Lean-QIT theorem in `OneShot.SmoothIsometry` is private and cannot be called. -/
private lemma traceNorm_applyMatrix_p
    {r₁ r₂ a : Type} [Fintype r₁] [DecidableEq r₁]
    [Fintype r₂] [DecidableEq r₂] [Fintype a] [DecidableEq a]
    (V : ReferenceIsometry r₁ r₂) (X : CMatrix (Prod r₁ a)) :
    traceNorm (V.applyMatrix X) = traceNorm X := by
  rw [traceNorm_eq_trace_psdSqrt_mul_conjTranspose,
    traceNorm_eq_trace_psdSqrt_mul_conjTranspose]
  have hconj : Matrix.conjTranspose (V.applyMatrix X) =
      V.applyMatrix (Matrix.conjTranspose X) := applyMatrix_conjTranspose_p V X
  have hmul : V.applyMatrix X * Matrix.conjTranspose (V.applyMatrix X) =
      V.applyMatrix (X * Matrix.conjTranspose X) := by
    rw [hconj, V.applyMatrix_mul]
  rw [hmul, psdSqrt_applyMatrix_p V
    (Matrix.posSemidef_self_mul_conjTranspose X)]
  exact congrArg Complex.re (V.trace_applyMatrix
    (psdSqrt (X * Matrix.conjTranspose X)))

private lemma ofReferenceIsometry_prod_id_matrix
    {r₁ r₂ a : Type} [Fintype r₁] [DecidableEq r₁]
    [Fintype r₂] [DecidableEq r₂] [Fintype a] [DecidableEq a]
    (V : ReferenceIsometry r₁ r₂) (ω : State (Prod r₁ a)) :
    (((Channel.ofReferenceIsometry V).prod (Channel.idChannel a)).applyState ω).matrix =
      V.applyMatrix ω.matrix := by
  change MatrixMap.kron (MatrixMap.ofReferenceIsometry V) (Channel.idChannel a).map
    ω.matrix = V.applyMatrix ω.matrix
  exact MatrixMap.kron_ofReferenceIsometry_idChannel_apply_eq_applyMatrixLeft V ω.matrix

/-- Moving a purification by a reference isometry leaves both the actual output
and the ideal product target under the same isometry, hence preserves error. -/
private lemma extensionError_eq_of_applyPureVector
    {r₁ r₂ a : Type} [Fintype r₁] [DecidableEq r₁]
    [Fintype r₂] [DecidableEq r₂] [Fintype a] [DecidableEq a]
    (V : ReferenceIsometry r₁ r₂) (R : Channel a a) (ρ : State a)
    (Ψ : PureVector (Prod r₁ a)) :
    extensionError R ρ (V.applyPureVector Ψ).state = extensionError R ρ Ψ.state := by
  have hcomm := referenceChannel_commutes_systemChannel
    (Channel.ofReferenceIsometry V) R Ψ.state
  rw [ofReferenceIsometry_prod_id_applyState] at hcomm
  have hout :
      (((Channel.idChannel r₂).prod R).applyState (V.applyPureVector Ψ).state).matrix =
        V.applyMatrix (((Channel.idChannel r₁).prod R).applyState Ψ.state).matrix := by
    calc
      _ = (((Channel.ofReferenceIsometry V).prod (Channel.idChannel a)).applyState
          (((Channel.idChannel r₁).prod R).applyState Ψ.state)).matrix :=
        congrArg State.matrix hcomm.symm
      _ = _ := ofReferenceIsometry_prod_id_matrix _ _
  have hmarg :
      (Channel.ofReferenceIsometry V).applyState Ψ.state.marginalA =
        (V.applyPureVector Ψ).state.marginalA := by
    apply State.ext
    rw [V.marginalA_applyPureVector]
    simp only [Channel.applyState, Channel.ofReferenceIsometry_map,
      MatrixMap.ofReferenceIsometry_apply]
  have htargetState :
      ((Channel.ofReferenceIsometry V).prod (Channel.idChannel a)).applyState
        (Ψ.state.marginalA.prod ρ) = (V.applyPureVector Ψ).state.marginalA.prod ρ := by
    rw [State.applyState_prod_id_prod, hmarg]
  have htarget :
      ((V.applyPureVector Ψ).state.marginalA.prod ρ).matrix =
        V.applyMatrix (Ψ.state.marginalA.prod ρ).matrix := by
    calc
      _ = (((Channel.ofReferenceIsometry V).prod (Channel.idChannel a)).applyState
          (Ψ.state.marginalA.prod ρ)).matrix := congrArg State.matrix htargetState.symm
      _ = _ := ofReferenceIsometry_prod_id_matrix _ _
  unfold extensionError
  rw [hout, htarget, ← V.applyMatrix_sub]
  exact traceNorm_applyMatrix_p V _

/-- Every finite purification, not only the canonical one, gives exactly the
worst-case extension error.  The two dimension cases cover both directions of
the purification-isometry theorem, including rank-deficient `ρ`. -/
theorem extensionError_eq_canonicalPurificationError_of_purifies
    {r a : Type} [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]
    (R : Channel a a) (ρ : State a) (Ψ : PureVector (Prod r a))
    (hΨ : Ψ.Purifies ρ) :
    extensionError R ρ Ψ.state = canonicalPurificationError R ρ := by
  unfold canonicalPurificationError
  rcases le_total (Fintype.card r) (Fintype.card a) with hcard | hcard
  · obtain ⟨V, hV⟩ :=
      PureVector.exists_referenceIsometry_applyPureVector_eq_of_purifies_same_state
        hΨ ρ.canonicalPurification_purifies hcard
    rw [hV]
    exact (extensionError_eq_of_applyPureVector V R ρ Ψ).symm
  · obtain ⟨V, hV⟩ :=
      PureVector.exists_referenceIsometry_applyPureVector_eq_of_purifies_same_state
        ρ.canonicalPurification_purifies hΨ hcard
    rw [hV]
    exact extensionError_eq_of_applyPureVector V R ρ ρ.canonicalPurification

end

end Decoupling.LOCC
