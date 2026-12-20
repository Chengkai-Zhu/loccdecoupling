import Decoupling.LOCC.Operational
import Decoupling.LOCC.BlockTrace
import QIT.Classical.Ensemble

/-!
# Changing the preparation probabilities (Lemma `sm:lem:reweight`)

This module formalizes the reweighting lemma of Supplement S6 of
*Decoupling shared quantum states with sublinear entanglement*.

Let `E : Ensemble ι X` be a finite ensemble of states on `X` with average
`α = E.averageState`.  Given nonnegative weights `W` with `∑ z, p_z W_z = 1`,
define the reweighted state `β = ∑ z, p_z W_z ρ_z` and the second moment
`V = ∑ z, p_z W_z²`.

* `extensionError_ensembleRecordState` and `classicalRecordError_le_sSup`
  record the ensemble index `z` in the reference; additivity of the trace norm
  on orthogonal blocks gives `∑ z, p_z ‖R(ρ_z) − α‖₁ ≤ ε_n(R; α)`.
* `reweighting_inequality` is Eq. `sm:eq:reweight`:
  `‖R(β) − α‖₁² ≤ 2 V ε_n(R; α)`.
* `oneBitExtensionErrorSet` is the error set of classical one-bit extensions
  (reference `Bool`, block diagonal in the computational basis).
  `exists_oneBitExtension_error_ge` states that for each channel `R` there is
  a one-bit extension achieving at least `‖R(β) − α‖₁² / (2 V)`.  The bit is
  built from a Hermitian contraction attaining the trace norm and the sign
  function of `z ↦ Tr(G (R(ρ_z) − α))`; it may depend on `R`, because the
  supremum in Eq. `sm:eq:task` is taken separately for each channel.
-/

open scoped BigOperators ComplexOrder MatrixOrder Kronecker

open QIT
open Matrix
open Decoupling.LOCC

namespace Decoupling.Converse

noncomputable section

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]

/-! ### Finite ensembles and the classical record of the index -/

omit [DecidableEq ι] in
/-- The matrix of the average state of an ensemble, written with real weights. -/
private lemma ensemble_averageState_matrix (E : Ensemble ι X) :
    E.averageState.matrix = ∑ z, (((E.probs z : ℝ)) : ℂ) • (E.states z).matrix := by
  rw [Ensemble.averageState_matrix]
  refine Finset.sum_congr rfl fun z _ => ?_
  ext i i'
  simp [NNReal.smul_def, Complex.real_smul]

omit [DecidableEq ι] in
/-- The probabilities of a finite ensemble sum to one as real numbers. -/
private lemma ensemble_weights_sum_real (E : Ensemble ι X) :
    ∑ z, (E.probs z : ℝ) = 1 := by
  have h := congrArg (fun r : NNReal => (r : ℝ)) E.weights_sum
  simpa [NNReal.coe_sum] using h

/-- Partial trace over the quantum factor of a block-diagonal matrix. -/
private lemma partialTraceA_blockDiagonal (B : ι → CMatrix X) :
    partialTraceA (Decoupling.LOCC.blockDiagonal B) = ∑ z, B z := by
  ext i i'
  simp [partialTraceA, Decoupling.LOCC.blockDiagonal_apply, Matrix.sum_apply]

/-- Partial trace over the classical factor of a block-diagonal matrix. -/
private lemma partialTraceB_blockDiagonal (B : ι → CMatrix X) :
    partialTraceB (Decoupling.LOCC.blockDiagonal B) =
      Matrix.diagonal (fun z => (B z).trace) := by
  ext z z'
  by_cases h : z = z'
  · subst h
    simp [partialTraceB, Decoupling.LOCC.blockDiagonal_apply, Matrix.trace, Matrix.diag]
  · simp [partialTraceB, Decoupling.LOCC.blockDiagonal_apply, Matrix.diagonal, h]

/-- Applying a channel to the quantum factor of a block-diagonal matrix acts
blockwise. -/
private lemma apply_idChannel_prod_blockDiagonal (R : Channel X X) (B : ι → CMatrix X) :
    ((Channel.idChannel ι).prod R).map (Decoupling.LOCC.blockDiagonal B) =
      Decoupling.LOCC.blockDiagonal (fun z => R.map (B z)) := by
  classical
  ext ⟨z, i⟩ ⟨z', i'⟩
  change (MatrixMap.kron (Channel.idChannel ι).map R.map)
      (Decoupling.LOCC.blockDiagonal B) (z, i) (z', i') =
    Decoupling.LOCC.blockDiagonal (fun z => R.map (B z)) (z, i) (z', i')
  rw [MatrixMap.kron_idChannel_left_apply_slice]
  by_cases h : z = z'
  · subst h
    have hslice : (fun j j' : X => Decoupling.LOCC.blockDiagonal B (z, j) (z, j')) = B z := by
      funext j j'
      rw [Decoupling.LOCC.blockDiagonal_apply]
      simp
    rw [hslice, Decoupling.LOCC.blockDiagonal_apply]
    simp
  · have hslice : (fun j j' : X => Decoupling.LOCC.blockDiagonal B (z, j) (z', j')) =
        (0 : CMatrix X) := by
      funext j j'
      rw [Decoupling.LOCC.blockDiagonal_apply]
      simp [h]
    rw [hslice]
    change R.map (0 : CMatrix X) i i' =
      Decoupling.LOCC.blockDiagonal (fun z => R.map (B z)) (z, i) (z', i')
    have hmap0 : R.map (0 : CMatrix X) = 0 := LinearMap.map_zero R.map
    rw [hmap0, Decoupling.LOCC.blockDiagonal_apply]
    simp [h]

/-- State-level form of `apply_idChannel_prod_blockDiagonal`. -/
private lemma apply_idChannel_prod_applyState_eq
    (R : Channel X X) (τ : State (Prod ι X)) (B : ι → CMatrix X)
    (hτ : τ.matrix = Decoupling.LOCC.blockDiagonal B) :
    (((Channel.idChannel ι).prod R).applyState τ).matrix =
      Decoupling.LOCC.blockDiagonal (fun z => R.map (B z)) := by
  change ((Channel.idChannel ι).prod R).map τ.matrix = _
  rw [hτ]
  exact apply_idChannel_prod_blockDiagonal R B

/-- Kronecker product of a diagonal classical matrix with a quantum operator. -/
private lemma kron_diagonal_blockDiagonal (d : ι → ℂ) (A : CMatrix X) :
    Matrix.kronecker (Matrix.diagonal d) A =
      Decoupling.LOCC.blockDiagonal (fun z => d z • A) := by
  ext ⟨z, i⟩ ⟨z', i'⟩
  by_cases h : z = z'
  · subst h
    simp [Matrix.diagonal, Decoupling.LOCC.blockDiagonal_apply,
      Matrix.smul_apply, smul_eq_mul]
  · simp [Matrix.diagonal, Decoupling.LOCC.blockDiagonal_apply,
      h]

/-- The classical record of the ensemble index: `∑ z, p_z |z⟩⟨z| ⊗ ρ_z`. -/
def ensembleRecordState (E : Ensemble ι X) : State (Prod ι X) :=
  blockState (fun z => (E.probs z : ℝ)) E.states (fun z => E.prob_nonneg z)
    (ensemble_weights_sum_real E)

private lemma ensembleRecordState_matrix (E : Ensemble ι X) :
    (ensembleRecordState E).matrix = Decoupling.LOCC.blockDiagonal
      (fun z => (((E.probs z : ℝ)) : ℂ) • (E.states z).matrix) :=
  blockState_matrix_def (fun z => (E.probs z : ℝ)) E.states
    (fun z => E.prob_nonneg z) (ensemble_weights_sum_real E)

/-- Recording the index in the reference preserves the marginal on the system. -/
theorem ensembleRecordState_marginalB (E : Ensemble ι X) :
    (ensembleRecordState E).marginalB = E.averageState := by
  apply State.ext
  ext i i'
  change partialTraceA (ensembleRecordState E).matrix i i' = E.averageState.matrix i i'
  rw [ensembleRecordState_matrix, partialTraceA_blockDiagonal, ensemble_averageState_matrix]

/-- Step 1 of Lemma `sm:lem:reweight`: the extension error of the classical
record of `z` is `∑ z, p_z ‖R(ρ_z) − α‖₁`. -/
theorem extensionError_ensembleRecordState (E : Ensemble ι X) (R : Channel X X) :
    extensionError R E.averageState (ensembleRecordState E) =
      ∑ z, (E.probs z : ℝ) *
        traceNorm ((R.applyState (E.states z)).matrix - E.averageState.matrix) := by
  classical
  let p : ι → ℝ := fun z => (E.probs z : ℝ)
  let B : ι → CMatrix X := fun z => (((p z : ℝ)) : ℂ) • (E.states z).matrix
  have hblock : (ensembleRecordState E).matrix = Decoupling.LOCC.blockDiagonal B :=
    ensembleRecordState_matrix E
  have hBt : ∀ z, (B z).trace = (((p z : ℝ)) : ℂ) := by
    intro z
    dsimp [B]
    rw [Matrix.trace_smul, (E.states z).trace_eq_one]
    simp
  have hmarg : (ensembleRecordState E).marginalA.matrix =
      Matrix.diagonal (fun z => (((p z : ℝ)) : ℂ)) := by
    change partialTraceB (ensembleRecordState E).matrix = _
    rw [hblock, partialTraceB_blockDiagonal]
    congr 1
    funext z
    exact hBt z
  have hout : (((Channel.idChannel ι).prod R).applyState (ensembleRecordState E)).matrix =
      Decoupling.LOCC.blockDiagonal (fun z => R.map (B z)) :=
    apply_idChannel_prod_applyState_eq R (ensembleRecordState E) B hblock
  have hideal : ((ensembleRecordState E).marginalA.prod E.averageState).matrix =
      Decoupling.LOCC.blockDiagonal
        (fun z => (((p z : ℝ)) : ℂ) • E.averageState.matrix) := by
    change Matrix.kronecker (ensembleRecordState E).marginalA.matrix
      E.averageState.matrix = _
    rw [hmarg]
    exact kron_diagonal_blockDiagonal (fun z => (((p z : ℝ)) : ℂ)) E.averageState.matrix
  have hblocks : ∀ z, R.map (B z) - (((p z : ℝ)) : ℂ) • E.averageState.matrix =
      (((p z : ℝ)) : ℂ) •
        ((R.applyState (E.states z)).matrix - E.averageState.matrix) := by
    intro z
    have hlin : R.map (B z) =
        (((p z : ℝ)) : ℂ) • (R.applyState (E.states z)).matrix := by
      dsimp only [B]
      exact R.map.map_smul (((p z : ℝ)) : ℂ) (E.states z).matrix
    rw [hlin, smul_sub]
  unfold extensionError
  rw [hout, hideal, Decoupling.LOCC.blockDiagonal_sub]
  have hfun : (fun z => R.map (B z)) -
        (fun z => (((p z : ℝ)) : ℂ) • E.averageState.matrix) =
      fun z => (((p z : ℝ)) : ℂ) •
        ((R.applyState (E.states z)).matrix - E.averageState.matrix) := by
    funext z
    exact hblocks z
  rw [hfun, traceNorm_blockDiagonal]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [traceNorm_real_smul_eq (E.prob_nonneg z)]

/-- The recorded-index error is bounded by the operational worst-case extension
error `sSup (extensionErrorSet R α)`. -/
theorem classicalRecordError_le_sSup (E : Ensemble ι X) (R : Channel X X) :
    (∑ z, (E.probs z : ℝ) *
        traceNorm ((R.applyState (E.states z)).matrix - E.averageState.matrix)) ≤
      sSup (extensionErrorSet R E.averageState) := by
  have hmem : extensionError R E.averageState (ensembleRecordState E) ∈
      extensionErrorSet R E.averageState :=
    ⟨ι, inferInstance, inferInstance, ensembleRecordState E,
      ensembleRecordState_marginalB E, rfl⟩
  rw [← extensionError_ensembleRecordState E R]
  rw [sSup_extensionErrorSet]
  exact (isGreatest_extensionErrorSet R E.averageState).2 hmem

/-! ### Reweighting and the Cauchy–Schwarz step -/

/-- The second moment `V = ∑ z, p_z W_z²`. -/
def reweightSecondMoment (E : Ensemble ι X) (W : ι → ℝ) : ℝ :=
  ∑ z, (E.probs z : ℝ) * (W z) ^ 2

omit [DecidableEq ι] in
theorem reweightSecondMoment_nonneg (E : Ensemble ι X) (W : ι → ℝ) :
    0 ≤ reweightSecondMoment E W := by
  unfold reweightSecondMoment
  exact Finset.sum_nonneg fun z _ => mul_nonneg (E.prob_nonneg z) (sq_nonneg (W z))

/-- The reweighted state `β = ∑ z, p_z W_z ρ_z`. -/
def reweightedState (E : Ensemble ι X) (W : ι → ℝ)
    (hW : ∀ z, 0 ≤ W z) (hWsum : ∑ z, (E.probs z : ℝ) * W z = 1) : State X where
  matrix := ∑ z, ((((E.probs z : ℝ) * W z : ℝ)) : ℂ) • (E.states z).matrix
  pos := by
    refine Matrix.posSemidef_sum Finset.univ fun z _ => ?_
    exact (E.states z).pos.smul (by
      have h : 0 ≤ (E.probs z : ℝ) * W z := mul_nonneg (E.prob_nonneg z) (hW z)
      exact_mod_cast h)
  trace_eq_one := by
    have hcast : (∑ z, ((((E.probs z : ℝ) * W z : ℝ)) : ℂ)) = (1 : ℂ) := by
      rw [← Complex.ofReal_sum]
      rw [hWsum]
      norm_num
    rw [Matrix.trace_sum]
    have hterm : ∀ z, (((((E.probs z : ℝ) * W z : ℝ)) : ℂ) • (E.states z).matrix).trace =
        ((((E.probs z : ℝ) * W z : ℝ)) : ℂ) := by
      intro z
      rw [Matrix.trace_smul, (E.states z).trace_eq_one]
      simp [smul_eq_mul]
    simp_rw [hterm]
    exact hcast

omit [DecidableEq ι] in
/-- Because `E W = 1` and `E 1 = 1`, the second moment is at least one. -/
theorem one_le_reweightSecondMoment (E : Ensemble ι X) (W : ι → ℝ)
    (_hW : ∀ z, 0 ≤ W z) (hWsum : ∑ z, (E.probs z : ℝ) * W z = 1) :
    1 ≤ reweightSecondMoment E W := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ)
    (r := fun z => (E.probs z : ℝ) * W z)
    (f := fun z => (E.probs z : ℝ) * (W z) ^ 2)
    (g := fun z => (E.probs z : ℝ))
    (by intro z _; exact mul_nonneg (E.prob_nonneg z) (sq_nonneg (W z)))
    (by intro z _; exact E.prob_nonneg z)
    (by
      intro z _
      have h : ((E.probs z : ℝ) * W z) ^ 2 =
          ((E.probs z : ℝ) * (W z) ^ 2) * (E.probs z : ℝ) := by ring
      exact le_of_eq h)
  rw [hWsum, ensemble_weights_sum_real E] at hcs
  simpa [reweightSecondMoment] using hcs

omit [DecidableEq ι] in
/-- The reweighted output difference is the weighted sum of the individual
output differences. -/
private lemma reweighted_difference_eq_sum
    (E : Ensemble ι X) (W : ι → ℝ) (hW : ∀ z, 0 ≤ W z)
    (hWsum : ∑ z, (E.probs z : ℝ) * W z = 1) (R : Channel X X) :
    (R.applyState (reweightedState E W hW hWsum)).matrix - E.averageState.matrix =
      ∑ z, ((((E.probs z : ℝ) * W z : ℝ)) : ℂ) •
        ((R.applyState (E.states z)).matrix - E.averageState.matrix) := by
  classical
  let p : ι → ℝ := fun z => (E.probs z : ℝ)
  have hRlin : (R.applyState (reweightedState E W hW hWsum)).matrix =
      ∑ z, ((((p z * W z : ℝ)) : ℂ)) • (R.applyState (E.states z)).matrix := by
    change R.map (∑ z, ((((p z * W z : ℝ)) : ℂ)) • (E.states z).matrix) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [LinearMap.map_smul]
    rfl
  have hα : E.averageState.matrix =
      ∑ z, ((((p z * W z : ℝ)) : ℂ)) • E.averageState.matrix := by
    have hsumC : (∑ z, ((((p z * W z : ℝ)) : ℂ))) = (1 : ℂ) := by
      rw [← Complex.ofReal_sum]
      have : (∑ z, p z * W z) = 1 := hWsum
      rw [this]
      norm_num
    calc E.averageState.matrix = (1 : ℂ) • E.averageState.matrix := by simp
      _ = (∑ z, ((((p z * W z : ℝ)) : ℂ))) • E.averageState.matrix := by rw [hsumC]
      _ = ∑ z, ((((p z * W z : ℝ)) : ℂ)) • E.averageState.matrix := by
        rw [Finset.sum_smul]
  calc (R.applyState (reweightedState E W hW hWsum)).matrix - E.averageState.matrix
      = (∑ z, ((((p z * W z : ℝ)) : ℂ)) • (R.applyState (E.states z)).matrix) -
          E.averageState.matrix := by rw [hRlin]
    _ = (∑ z, ((((p z * W z : ℝ)) : ℂ)) • (R.applyState (E.states z)).matrix) -
          (∑ z, ((((p z * W z : ℝ)) : ℂ)) • E.averageState.matrix) := by
        exact congrArg (fun M =>
          (∑ z, ((((p z * W z : ℝ)) : ℂ)) • (R.applyState (E.states z)).matrix) - M) hα
    _ = ∑ z, ((((p z * W z : ℝ)) : ℂ)) •
          ((R.applyState (E.states z)).matrix - E.averageState.matrix) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [smul_sub]

/-- Eq. `sm:eq:reweight`: for any channel `R`,
`‖R(β) − α‖₁² ≤ 2 V ε_n(R; α)` where `ε_n(R; α) = sSup (extensionErrorSet R α)`
is the operational worst-case extension error of Eq. `sm:eq:task`. -/
theorem reweighting_inequality
    (E : Ensemble ι X) (W : ι → ℝ) (hW : ∀ z, 0 ≤ W z)
    (hWsum : ∑ z, (E.probs z : ℝ) * W z = 1) (R : Channel X X) :
    (traceNorm ((R.applyState (reweightedState E W hW hWsum)).matrix -
        E.averageState.matrix)) ^ 2
      ≤ 2 * reweightSecondMoment E W * sSup (extensionErrorSet R E.averageState) := by
  classical
  let p : ι → ℝ := fun z => (E.probs z : ℝ)
  let Δ : ι → CMatrix X := fun z =>
    (R.applyState (E.states z)).matrix - E.averageState.matrix
  let V : ℝ := reweightSecondMoment E W
  have hVnonneg : 0 ≤ V := reweightSecondMoment_nonneg E W
  have hdiff : (R.applyState (reweightedState E W hW hWsum)).matrix - E.averageState.matrix =
      ∑ z, ((((p z * W z : ℝ)) : ℂ)) • Δ z := by
    simpa [p, Δ] using reweighted_difference_eq_sum E W hW hWsum R
  have htn : traceNorm ((R.applyState (reweightedState E W hW hWsum)).matrix -
      E.averageState.matrix) ≤ ∑ z, p z * W z * traceNorm (Δ z) := by
    rw [hdiff]
    calc traceNorm (∑ z, ((((p z * W z : ℝ)) : ℂ)) • Δ z)
        ≤ ∑ z, traceNorm ((((((p z * W z : ℝ)) : ℂ)) • Δ z)) := by
          simpa using traceNorm_sum_le_sum_traceNorm (Finset.univ : Finset ι)
            (fun z => ((((p z * W z : ℝ)) : ℂ)) • Δ z)
      _ = ∑ z, (p z * W z) * traceNorm (Δ z) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [traceNorm_real_smul_eq (mul_nonneg (E.prob_nonneg z) (hW z))]
  have hcs : (∑ z, p z * W z * traceNorm (Δ z)) ^ 2 ≤
      V * ∑ z, p z * (traceNorm (Δ z)) ^ 2 := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ)
      (r := fun z => p z * W z * traceNorm (Δ z))
      (f := fun z => p z * (W z) ^ 2)
      (g := fun z => p z * (traceNorm (Δ z)) ^ 2)
      (by intro z _; exact mul_nonneg (E.prob_nonneg z) (sq_nonneg (W z)))
      (by intro z _; exact mul_nonneg (E.prob_nonneg z) (sq_nonneg (traceNorm (Δ z))))
      (by
        intro z _
        have hsq : p z * (W z) ^ 2 * (p z * (traceNorm (Δ z)) ^ 2) =
            (p z * W z * traceNorm (Δ z)) ^ 2 := by ring
        exact le_of_eq hsq.symm)
    simpa [V, reweightSecondMoment, mul_assoc] using h
  have hsq_le : ∑ z, p z * (traceNorm (Δ z)) ^ 2 ≤
      2 * ∑ z, p z * traceNorm (Δ z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have hxnonneg : 0 ≤ traceNorm (Δ z) := traceNorm_nonneg _
    have hxle : traceNorm (Δ z) ≤ 2 := by
      dsimp [Δ]
      exact State.traceNormDistance_le_two (R.applyState (E.states z)) E.averageState
    have hx2 : (traceNorm (Δ z)) ^ 2 ≤ 2 * traceNorm (Δ z) := by
      have hprod : 0 ≤ traceNorm (Δ z) * (2 - traceNorm (Δ z)) :=
        mul_nonneg hxnonneg (sub_nonneg.mpr hxle)
      nlinarith
    calc p z * (traceNorm (Δ z)) ^ 2 ≤ p z * (2 * traceNorm (Δ z)) :=
          mul_le_mul_of_nonneg_left hx2 (E.prob_nonneg z)
      _ = 2 * (p z * traceNorm (Δ z)) := by ring
  have hsum_le : ∑ z, p z * traceNorm (Δ z) ≤ sSup (extensionErrorSet R E.averageState) := by
    simpa only [p, Δ] using classicalRecordError_le_sSup E R
  have hpow : (traceNorm ((R.applyState (reweightedState E W hW hWsum)).matrix -
      E.averageState.matrix)) ^ 2 ≤ (∑ z, p z * W z * traceNorm (Δ z)) ^ 2 :=
    pow_le_pow_left₀ (traceNorm_nonneg _) htn 2
  have hmid : V * ∑ z, p z * (traceNorm (Δ z)) ^ 2 ≤
      2 * V * sSup (extensionErrorSet R E.averageState) := by
    have h1 : V * ∑ z, p z * (traceNorm (Δ z)) ^ 2 ≤
        V * (2 * ∑ z, p z * traceNorm (Δ z)) :=
      mul_le_mul_of_nonneg_left hsq_le hVnonneg
    have h2 : V * (2 * ∑ z, p z * traceNorm (Δ z)) ≤
        2 * V * sSup (extensionErrorSet R E.averageState) := by
      calc V * (2 * ∑ z, p z * traceNorm (Δ z)) =
            2 * V * ∑ z, p z * traceNorm (Δ z) := by ring
        _ ≤ 2 * V * sSup (extensionErrorSet R E.averageState) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
    exact h1.trans h2
  calc (traceNorm ((R.applyState (reweightedState E W hW hWsum)).matrix -
        E.averageState.matrix)) ^ 2
      ≤ (∑ z, p z * W z * traceNorm (Δ z)) ^ 2 := hpow
    _ ≤ V * ∑ z, p z * (traceNorm (Δ z)) ^ 2 := hcs
    _ ≤ 2 * V * sSup (extensionErrorSet R E.averageState) := hmid

/-! ### A Hermitian contraction attaining the trace norm -/

omit [DecidableEq X] in
private lemma trace_conjTranspose_mul_hermitian
    (M u : CMatrix X) (hM : M.IsHermitian) :
    (M * Matrix.conjTranspose u).trace = star ((M * u).trace) := by
  have h := Matrix.trace_conjTranspose (M * Matrix.conjTranspose u)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hM.eq,
    Matrix.trace_mul_comm] at h
  rw [h]
  simp

private lemma exists_hermitian_contraction_trace_eq_traceNorm
    (M : CMatrix X) (hM : M.IsHermitian) :
    ∃ G : CMatrix X, G.IsHermitian ∧ Matrix.conjTranspose G * G ≤ 1 ∧
      ((G * M).trace).re = traceNorm M := by
  classical
  obtain ⟨U, hU⟩ := traceNorm_variational_exists_unitary_abs_trace M
  let u : CMatrix X := (U : CMatrix X)
  have hu1 : u * Matrix.conjTranspose u = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp U.2
    simpa [u, Matrix.star_eq_conjTranspose] using h
  have hu2 : Matrix.conjTranspose u * u = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp U.2
    simpa [u, Matrix.star_eq_conjTranspose] using h
  let c : ℂ := (M * u).trace
  have hcabs : Complex.abs c = traceNorm M := hU
  by_cases hc : c = 0
  · refine ⟨0, ?_, ?_, ?_⟩
    · rw [Matrix.IsHermitian]
      simp
    · simp
    · have htn0 : traceNorm M = 0 := by
        rw [← hcabs, hc]
        simp
      rw [htn0]
      simp
  · let r : ℝ := Complex.abs c
    have hrpos : 0 < r := by
      have hne : Complex.abs c ≠ 0 := by
        intro h0
        apply hc
        have hnorm : ‖c‖ = 0 := h0
        exact Complex.norm_eq_zero_iff.mp hnorm
      exact lt_of_le_of_ne (norm_nonneg c) (Ne.symm hne)
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hrpos.ne'
    let μ : ℂ := ((starRingEnd ℂ) c) / (r : ℂ)
    have hcc : (starRingEnd ℂ) c * c = ((r ^ 2 : ℝ) : ℂ) := by
      simpa [r, ← Complex.ofReal_pow] using Complex.conj_mul' c
    have hμc : μ * c = (r : ℂ) := by
      dsimp only [μ]
      rw [div_mul_eq_mul_div, hcc]
      rw [show ((r ^ 2 : ℝ) : ℂ) = (r : ℂ) * (r : ℂ) by push_cast; ring]
      field_simp [hrC]
    have hμunit : star μ * μ = 1 := by
      have hstarμ : star μ = c / (r : ℂ) := by
        simp [μ]
      have hmul : c * ((starRingEnd ℂ) c) = ((r ^ 2 : ℝ) : ℂ) := by
        simpa [r, ← Complex.ofReal_pow] using Complex.mul_conj' c
      rw [hstarμ]
      dsimp only [μ]
      rw [div_mul_div_comm, hmul]
      rw [show ((r ^ 2 : ℝ) : ℂ) = (r : ℂ) * (r : ℂ) by push_cast; ring]
      field_simp [hrC]
    let W : CMatrix X := μ • u
    have hW1 : Matrix.conjTranspose W * W = 1 := by
      dsimp [W]
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hμunit, one_smul, hu2]
    have hW2 : W * Matrix.conjTranspose W = 1 := by
      dsimp [W]
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hμstar : μ * star μ = 1 := by rw [mul_comm]; exact hμunit
      rw [hμstar, one_smul, hu1]
    let G : CMatrix X := ((2 : ℂ)⁻¹) • (W + Matrix.conjTranspose W)
    have hGherm : G.IsHermitian := by
      rw [Matrix.IsHermitian]
      dsimp only [G]
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_conjTranspose]
      have hstar2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
      rw [hstar2]
      simp [add_comm]
    have hGcontract : Matrix.conjTranspose G * G ≤ 1 := by
      apply sub_nonneg.mp
      rw [Matrix.nonneg_iff_posSemidef]
      have hD : (1 : CMatrix X) - Matrix.conjTranspose G * G =
          ((4 : ℂ)⁻¹) •
            (Matrix.conjTranspose (W - Matrix.conjTranspose W) *
              (W - Matrix.conjTranspose W)) := by
        rw [hGherm.eq]
        dsimp only [G]
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        have hc4 : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ = (4 : ℂ)⁻¹ := by norm_num
        rw [hc4]
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
        rw [show (W + Matrix.conjTranspose W) * (W + Matrix.conjTranspose W) =
            W * W + W * Matrix.conjTranspose W +
              Matrix.conjTranspose W * W +
                Matrix.conjTranspose W * Matrix.conjTranspose W by noncomm_ring]
        rw [show (Matrix.conjTranspose W - W) * (W - Matrix.conjTranspose W) =
            Matrix.conjTranspose W * W -
              Matrix.conjTranspose W * Matrix.conjTranspose W -
                W * W + W * Matrix.conjTranspose W by noncomm_ring]
        rw [hW1, hW2]
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
            smul_eq_mul]
          field_simp
          ring
        · simp [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
            hij, smul_eq_mul]
          field_simp
          ring
      rw [hD]
      have hnonneg4 : (0 : ℂ) ≤ (4 : ℂ)⁻¹ := by
        have hcast : ((1 / 4 : ℝ) : ℂ) = (4 : ℂ)⁻¹ := by norm_num
        rw [← hcast]
        exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 4)
      exact (Matrix.posSemidef_conjTranspose_mul_self _).smul hnonneg4
    have hMuH : (M * Matrix.conjTranspose u).trace = star c :=
      trace_conjTranspose_mul_hermitian M u hM
    have hWtr : (W * M).trace = (r : ℂ) := by
      dsimp [W]
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm u M]
      exact hμc
    have hWHTR : (Matrix.conjTranspose W * M).trace = (r : ℂ) := by
      dsimp [W]
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Matrix.trace_mul_comm (Matrix.conjTranspose u) M, hMuH]
      have hsc : star μ * star c = star (μ * c) := by
        rw [StarMul.star_mul, mul_comm]
      rw [hsc, hμc]
      simp
    have hGM : (G * M).trace = (r : ℂ) := by
      dsimp only [G]
      rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
        hWtr, hWHTR]
      simp only [smul_eq_mul]
      ring
    have hGtr : ((G * M).trace).re = traceNorm M := by
      rw [hGM, Complex.ofReal_re]
      exact hcabs
    exact ⟨G, hGherm, hGcontract, hGtr⟩

private lemma abs_trace_mul_contraction_le
    (G N : CMatrix X) (hG : Matrix.conjTranspose G * G ≤ 1) :
    Complex.abs ((G * N).trace) ≤ traceNorm N := by
  rw [Matrix.trace_mul_comm G N]
  exact traceNorm_variational_contraction_abs_trace_le N G hG

/-! ### Classical one-bit extensions -/

omit [DecidableEq ι]

/-- Sign of a bit: `false ↦ +1`, `true ↦ −1`. -/
def bitSign (b : Bool) : ℝ := if b then (-1 : ℝ) else 1

/-- The classical block of `oneBitExtensionState` at a given bit value. -/
def bitBlock (E : Ensemble ι X) (bit : ι → Bool) (b : Bool) : CMatrix X :=
  ∑ z, if bit z = b then (((E.probs z : ℝ)) : ℂ) • (E.states z).matrix else 0

private lemma bitBlock_pos (E : Ensemble ι X) (bit : ι → Bool) (b : Bool) :
    (bitBlock E bit b).PosSemidef := by
  classical
  refine Matrix.posSemidef_sum Finset.univ fun z _ => ?_
  by_cases h : bit z = b
  · rw [ite_eq_left h]
    exact (E.states z).pos.smul (by exact_mod_cast E.prob_nonneg z)
  · rw [ite_eq_right h]
    exact Matrix.PosSemidef.zero

private lemma bitBlock_apply (E : Ensemble ι X) (bit : ι → Bool) (b : Bool) (i i' : X) :
    bitBlock E bit b i i' =
      ∑ z, if bit z = b then
        (((E.probs z : ℝ)) : ℂ) * (E.states z).matrix i i' else 0 := by
  classical
  unfold bitBlock
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : bit z = b
  · simp [h, Matrix.smul_apply, smul_eq_mul]
  · simp [h]

/-- The probability weight of a bit value. -/
def bitWeight (E : Ensemble ι X) (bit : ι → Bool) (b : Bool) : ℝ :=
  ∑ z, if bit z = b then (E.probs z : ℝ) else 0

private lemma bitBlock_trace (E : Ensemble ι X) (bit : ι → Bool) (b : Bool) :
    (bitBlock E bit b).trace = ((bitWeight E bit b : ℝ) : ℂ) := by
  classical
  unfold bitBlock bitWeight
  rw [Matrix.trace_sum]
  have hterm : ∀ z, (if bit z = b then
        (((E.probs z : ℝ)) : ℂ) • (E.states z).matrix else 0).trace =
      if bit z = b then (((E.probs z : ℝ)) : ℂ) else 0 := by
    intro z
    by_cases h : bit z = b
    · rw [ite_eq_left h, ite_eq_left h, Matrix.trace_smul, (E.states z).trace_eq_one]
      simp [smul_eq_mul]
    · rw [ite_eq_right h, ite_eq_right h]
      simp
  simp_rw [hterm]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : bit z = b <;> simp [h]

/-- A classical one-bit extension: record `bit z` in the reference. -/
def oneBitExtensionState (E : Ensemble ι X) (bit : ι → Bool) : State (Prod Bool X) where
  matrix := Decoupling.LOCC.blockDiagonal (bitBlock E bit)
  pos := by
    change (∑ b : Bool, (Matrix.single b b (1 : ℂ)).kronecker (bitBlock E bit b)).PosSemidef
    refine Matrix.posSemidef_sum Finset.univ fun b _ => ?_
    exact Matrix.PosSemidef.kronecker (posSemidef_single b) (bitBlock_pos E bit b)
  trace_eq_one := by
    rw [Decoupling.LOCC.blockDiagonal_trace]
    simp_rw [bitBlock_trace]
    have hsum : ∑ b : Bool, bitWeight E bit b = 1 := by
      unfold bitWeight
      rw [Finset.sum_comm]
      have hinner : ∀ z : ι,
          ∑ b : Bool, (if bit z = b then (E.probs z : ℝ) else 0) = (E.probs z : ℝ) := by
        intro z
        cases bit z <;> simp
      simp_rw [hinner]
      exact ensemble_weights_sum_real E
    rw [← Complex.ofReal_sum, hsum]
    norm_num

/-- Recording one bit in the reference preserves the marginal on the system. -/
theorem oneBitExtensionState_marginalB (E : Ensemble ι X) (bit : ι → Bool) :
    (oneBitExtensionState E bit).marginalB = E.averageState := by
  apply State.ext
  change partialTraceA (Decoupling.LOCC.blockDiagonal (bitBlock E bit)) = E.averageState.matrix
  rw [partialTraceA_blockDiagonal]
  ext i i'
  rw [ensemble_averageState_matrix]
  calc (∑ b : Bool, bitBlock E bit b i i')
      = ∑ b : Bool, ∑ z,
          (if bit z = b then
            (((E.probs z : ℝ)) : ℂ) * (E.states z).matrix i i' else 0) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        exact bitBlock_apply E bit b i i'
    _ = ∑ z, ∑ b : Bool,
          (if bit z = b then
            (((E.probs z : ℝ)) : ℂ) * (E.states z).matrix i i' else 0) :=
        Finset.sum_comm
    _ = ∑ z, (((E.probs z : ℝ)) : ℂ) * (E.states z).matrix i i' := by
        refine Finset.sum_congr rfl fun z _ => ?_
        cases bit z <;> simp
    _ = (∑ z, (((E.probs z : ℝ)) : ℂ) • (E.states z).matrix) i i' := by
        simp [Matrix.sum_apply, Matrix.smul_apply]

/-- A state on `Bool × X` is block diagonal in the computational bit basis. -/
def IsBlockDiagonalBit (τ : State (Prod Bool X)) : Prop :=
  ∀ i i' : X, τ.matrix (false, i) (true, i') = 0 ∧ τ.matrix (true, i) (false, i') = 0

theorem oneBitExtensionState_isBlockDiagonalBit (E : Ensemble ι X) (bit : ι → Bool) :
    IsBlockDiagonalBit (oneBitExtensionState E bit) := by
  intro i i'
  constructor
  · change Decoupling.LOCC.blockDiagonal (bitBlock E bit) (false, i) (true, i') = 0
    rw [Decoupling.LOCC.blockDiagonal_apply]
    simp
  · change Decoupling.LOCC.blockDiagonal (bitBlock E bit) (true, i) (false, i') = 0
    rw [Decoupling.LOCC.blockDiagonal_apply]
    simp

/-- All full-trace-norm errors of admissible classical one-bit extensions:
the reference is a single bit and the extension is block diagonal in the
computational basis. -/
def oneBitExtensionErrorSet (R : Channel X X) (ρ : State X) : Set ℝ :=
  { e | ∃ τ : State (Prod Bool X),
      IsBlockDiagonalBit τ ∧ τ.marginalB = ρ ∧ e = extensionError R ρ τ }

theorem oneBitExtensionErrorSet_subset (R : Channel X X) (ρ : State X) :
    oneBitExtensionErrorSet R ρ ⊆ extensionErrorSet R ρ := by
  intro e he
  rcases he with ⟨τ, _hbd, hmarg, rfl⟩
  exact ⟨Bool, inferInstance, inferInstance, τ, hmarg, rfl⟩

theorem oneBitExtensionErrorSet_nonempty (E : Ensemble ι X) (R : Channel X X) :
    (oneBitExtensionErrorSet R E.averageState).Nonempty := by
  refine ⟨extensionError R E.averageState (oneBitExtensionState E (fun _ => false)),
    oneBitExtensionState E (fun _ => false),
    oneBitExtensionState_isBlockDiagonalBit E _, oneBitExtensionState_marginalB E _, rfl⟩

theorem oneBitExtensionErrorSet_bddAbove (E : Ensemble ι X) (R : Channel X X) :
    BddAbove (oneBitExtensionErrorSet R E.averageState) := by
  refine ⟨canonicalPurificationError R E.averageState, ?_⟩
  intro e he
  exact (isGreatest_extensionErrorSet R E.averageState).2
    (oneBitExtensionErrorSet_subset R E.averageState he)

/-- The classical block of the output difference of a one-bit extension. -/
def bitDeltaBlock (E : Ensemble ι X) (R : Channel X X) (bit : ι → Bool) (b : Bool) :
    CMatrix X :=
  ∑ z, if bit z = b then
      (((E.probs z : ℝ)) : ℂ) •
        ((R.applyState (E.states z)).matrix - E.averageState.matrix)
    else 0

private lemma bitDeltaBlock_apply (E : Ensemble ι X) (R : Channel X X)
    (bit : ι → Bool) (b : Bool) (i i' : X) :
    bitDeltaBlock E R bit b i i' =
      ∑ z, if bit z = b then
        (((E.probs z : ℝ)) : ℂ) *
          ((R.applyState (E.states z)).matrix i i' - E.averageState.matrix i i')
      else 0 := by
  classical
  unfold bitDeltaBlock
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : bit z = b
  · simp [h, Matrix.smul_apply, smul_eq_mul]
  · simp [h]

private lemma oneBitExtension_difference (E : Ensemble ι X) (R : Channel X X)
    (bit : ι → Bool) :
    (((Channel.idChannel Bool).prod R).applyState (oneBitExtensionState E bit)).matrix -
        ((oneBitExtensionState E bit).marginalA.prod E.averageState).matrix =
      Decoupling.LOCC.blockDiagonal (bitDeltaBlock E R bit) := by
  classical
  have hout : (((Channel.idChannel Bool).prod R).applyState
        (oneBitExtensionState E bit)).matrix =
      Decoupling.LOCC.blockDiagonal (fun b => R.map (bitBlock E bit b)) := by
    change ((Channel.idChannel Bool).prod R).map
        (Decoupling.LOCC.blockDiagonal (bitBlock E bit)) = _
    exact apply_idChannel_prod_blockDiagonal R (bitBlock E bit)
  have hmarg : (oneBitExtensionState E bit).marginalA.matrix =
      Matrix.diagonal (fun b => ((bitWeight E bit b : ℝ) : ℂ)) := by
    change partialTraceB (Decoupling.LOCC.blockDiagonal (bitBlock E bit)) = _
    rw [partialTraceB_blockDiagonal]
    congr 1
    funext b
    exact bitBlock_trace E bit b
  have hideal : ((oneBitExtensionState E bit).marginalA.prod E.averageState).matrix =
      Decoupling.LOCC.blockDiagonal
        (fun b => ((bitWeight E bit b : ℝ) : ℂ) • E.averageState.matrix) := by
    change Matrix.kronecker (oneBitExtensionState E bit).marginalA.matrix
      E.averageState.matrix = _
    rw [hmarg]
    exact kron_diagonal_blockDiagonal (fun b => ((bitWeight E bit b : ℝ) : ℂ))
      E.averageState.matrix
  have hRblock : ∀ b : Bool, R.map (bitBlock E bit b) =
      ∑ z, if bit z = b then
        (((E.probs z : ℝ)) : ℂ) • (R.applyState (E.states z)).matrix else 0 := by
    intro b
    unfold bitBlock
    rw [map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : bit z = b
    · rw [ite_eq_left h, ite_eq_left h, LinearMap.map_smul]
      rfl
    · rw [ite_eq_right h, ite_eq_right h]
      exact LinearMap.map_zero R.map
  have hbw : ∀ b : Bool, ((bitWeight E bit b : ℝ) : ℂ) • E.averageState.matrix =
      ∑ z, if bit z = b then
        (((E.probs z : ℝ)) : ℂ) • E.averageState.matrix else 0 := by
    intro b
    unfold bitWeight
    rw [Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : bit z = b <;> simp [h]
  have hblocks : ∀ b : Bool, R.map (bitBlock E bit b) -
      ((bitWeight E bit b : ℝ) : ℂ) • E.averageState.matrix =
      bitDeltaBlock E R bit b := by
    intro b
    rw [hRblock b, hbw b, ← Finset.sum_sub_distrib]
    unfold bitDeltaBlock
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : bit z = b
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
      exact (smul_sub _ _ _).symm
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
      simp
  rw [hout, hideal, Decoupling.LOCC.blockDiagonal_sub]
  congr 1
  funext b
  exact hblocks b

theorem extensionError_oneBitExtensionState (E : Ensemble ι X) (bit : ι → Bool)
    (R : Channel X X) :
    extensionError R E.averageState (oneBitExtensionState E bit) =
      ∑ b : Bool, traceNorm (bitDeltaBlock E R bit b) := by
  unfold extensionError
  rw [oneBitExtension_difference E R bit, traceNorm_blockDiagonal]

/-! ### Testing with the bit observable -/

/-- The bit observable `|0⟩⟨0| − |1⟩⟨1|` on the classical reference. -/
def bitObservable : CMatrix Bool :=
  Matrix.diagonal (fun b : Bool => ((bitSign b : ℝ) : ℂ))

private lemma bitObservable_diagonal_apply (b b' : Bool) :
    bitObservable b b' = if b = b' then ((bitSign b : ℝ) : ℂ) else 0 := by
  rw [bitObservable, Matrix.diagonal_apply]

private lemma bitObservable_conjTranspose :
    Matrix.conjTranspose bitObservable = bitObservable := by
  ext b b'
  by_cases h : b = b'
  · subst h
    simp [Matrix.conjTranspose_apply, bitObservable_diagonal_apply]
  · simp [Matrix.conjTranspose_apply, bitObservable_diagonal_apply, h, Ne.symm h]

private lemma bitObservable_mul_self : bitObservable * bitObservable = 1 := by
  ext b b'
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases h : b = b'
  · subst h
    rw [ite_eq_left rfl, Finset.sum_eq_single b]
    · simp only [bitObservable_diagonal_apply b b]
      cases b <;> norm_num [bitSign]
    · intro c _ hc
      simp [bitObservable_diagonal_apply, hc]
    · intro hnot
      simp at hnot
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : c = b
    · subst hc
      simp [bitObservable_diagonal_apply, h]
    · have hbc : b ≠ c := fun hbc => hc hbc.symm
      simp [bitObservable_diagonal_apply, hbc]

private lemma bitObservable_trace_single (b : Bool) :
    (bitObservable * Matrix.single b b (1 : ℂ)).trace = ((bitSign b : ℝ) : ℂ) := by
  rw [Matrix.trace_mul_comm, Matrix.trace_single_mul,
    bitObservable_diagonal_apply b b, ite_eq_left rfl]
  simp

private lemma blockDiagonal_bitDeltaBlock_eq_sum (E : Ensemble ι X) (R : Channel X X)
    (bit : ι → Bool) :
    Decoupling.LOCC.blockDiagonal (bitDeltaBlock E R bit) =
      ∑ z, (((E.probs z : ℝ)) : ℂ) •
        Matrix.kronecker (Matrix.single (bit z) (bit z) (1 : ℂ))
          ((R.applyState (E.states z)).matrix - E.averageState.matrix) := by
  classical
  ext ⟨b, i⟩ ⟨b', i'⟩
  rw [Decoupling.LOCC.blockDiagonal_apply, Matrix.sum_apply]
  by_cases hb : b = b'
  · subst hb
    rw [ite_eq_left rfl, bitDeltaBlock_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : bit z = b
    · simp [h, Matrix.smul_apply, smul_eq_mul]
    · simp [h, Matrix.smul_apply, smul_eq_mul]
  · rw [ite_eq_right hb]
    symm
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h : bit z = b
    · simp [h, hb, Matrix.smul_apply,
        smul_eq_mul]
    · simp [h, Matrix.smul_apply,
        smul_eq_mul]

private lemma trace_observable_mul_block (G : CMatrix X) (E : Ensemble ι X)
    (R : Channel X X) (bit : ι → Bool) :
    ((Matrix.kronecker bitObservable G *
        Decoupling.LOCC.blockDiagonal (bitDeltaBlock E R bit)).trace).re =
      ∑ z, (E.probs z : ℝ) *
        (bitSign (bit z) * ((G * ((R.applyState (E.states z)).matrix -
          E.averageState.matrix)).trace).re) := by
  classical
  rw [blockDiagonal_bitDeltaBlock_eq_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul]
  have hmul : Matrix.kronecker bitObservable G *
        Matrix.kronecker (Matrix.single (bit z) (bit z) (1 : ℂ))
          ((R.applyState (E.states z)).matrix - E.averageState.matrix) =
      Matrix.kronecker (bitObservable * Matrix.single (bit z) (bit z) (1 : ℂ))
        (G * ((R.applyState (E.states z)).matrix - E.averageState.matrix)) := by
    simp only [Matrix.kronecker]
    exact (Matrix.mul_kronecker_mul bitObservable (Matrix.single (bit z) (bit z) (1 : ℂ))
      G ((R.applyState (E.states z)).matrix - E.averageState.matrix)).symm
  rw [hmul]
  simp only [Matrix.kronecker]
  rw [Matrix.trace_kronecker, bitObservable_trace_single]
  simp only [smul_eq_mul]
  rw [show (((E.probs z : ℝ)) : ℂ) *
        ((((bitSign (bit z) : ℝ) : ℂ)) *
          (G * ((R.applyState (E.states z)).matrix - E.averageState.matrix)).trace) =
      (((E.probs z : ℝ) * bitSign (bit z) : ℝ) : ℂ) *
        (G * ((R.applyState (E.states z)).matrix - E.averageState.matrix)).trace by
    push_cast; ring]
  rw [Complex.re_ofReal_mul]
  ring

private lemma kronecker_one_one_eq_one (ι X : Type) [Fintype ι] [DecidableEq ι]
    [Fintype X] [DecidableEq X] :
    Matrix.kronecker (1 : CMatrix ι) (1 : CMatrix X) = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : a = b <;> by_cases h2 : i = j <;> simp [h1, h2]

omit [Fintype X] [DecidableEq X] in
private lemma kronecker_sub_right (A : CMatrix Bool) (B C : CMatrix X) :
    Matrix.kronecker A (B - C) =
      Matrix.kronecker A B - Matrix.kronecker A C := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp [Matrix.kroneckerMap_apply, Matrix.sub_apply, mul_sub]

private lemma testObservable_contract (G : CMatrix X)
    (hG : Matrix.conjTranspose G * G ≤ 1) :
    Matrix.conjTranspose (Matrix.kronecker bitObservable G) *
        Matrix.kronecker bitObservable G ≤ 1 := by
  have hB : Matrix.conjTranspose bitObservable * bitObservable = 1 := by
    rw [bitObservable_conjTranspose, bitObservable_mul_self]
  have hK : Matrix.conjTranspose (Matrix.kronecker bitObservable G) *
        Matrix.kronecker bitObservable G =
      Matrix.kronecker (1 : CMatrix Bool) (Matrix.conjTranspose G * G) := by
    simp only [Matrix.kronecker]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hB]
  apply sub_nonneg.mp
  rw [Matrix.nonneg_iff_posSemidef]
  have hsub : (1 : CMatrix (Prod Bool X)) -
        Matrix.conjTranspose (Matrix.kronecker bitObservable G) *
          Matrix.kronecker bitObservable G =
      Matrix.kronecker (1 : CMatrix Bool) ((1 : CMatrix X) - Matrix.conjTranspose G * G) := by
    rw [hK, kronecker_sub_right, kronecker_one_one_eq_one Bool X]
  rw [hsub]
  exact Matrix.PosSemidef.kronecker Matrix.PosSemidef.one
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hG))

/-! ### The per-channel one-bit refinement -/

private lemma exists_oneBitExtension_bit_error_ge
    (E : Ensemble ι X) (W : ι → ℝ) (hW : ∀ z, 0 ≤ W z)
    (hWsum : ∑ z, (E.probs z : ℝ) * W z = 1) (R : Channel X X) :
    ∃ bit : ι → Bool,
      (traceNorm ((R.applyState (reweightedState E W hW hWsum)).matrix -
          E.averageState.matrix)) ^ 2 / (2 * reweightSecondMoment E W)
        ≤ extensionError R E.averageState (oneBitExtensionState E bit) := by
  classical
  let p : ι → ℝ := fun z => (E.probs z : ℝ)
  let Δ : ι → CMatrix X := fun z =>
    (R.applyState (E.states z)).matrix - E.averageState.matrix
  let M : CMatrix X := (R.applyState (reweightedState E W hW hWsum)).matrix -
    E.averageState.matrix
  let V : ℝ := reweightSecondMoment E W
  have hVpos : 0 < V :=
    lt_of_lt_of_le zero_lt_one (one_le_reweightSecondMoment E W hW hWsum)
  have hMherm : M.IsHermitian :=
    (R.applyState (reweightedState E W hW hWsum)).pos.isHermitian.sub
      E.averageState.pos.isHermitian
  obtain ⟨G, hGherm, hGcontract, hGtr⟩ :=
    exists_hermitian_contraction_trace_eq_traceNorm M hMherm
  let phi : ι → ℝ := fun z => ((G * Δ z).trace).re
  let bit : ι → Bool := fun z => decide (phi z < 0)
  refine ⟨bit, ?_⟩
  have hsign : ∀ z, bitSign (bit z) * phi z = |phi z| := by
    intro z
    by_cases h : phi z < 0
    · have hb : bit z = true := by simp [bit, h]
      rw [hb]
      simp [bitSign, abs_of_neg h]
    · have hb : bit z = false := by simp [bit, h]
      rw [hb]
      simp [bitSign, abs_of_nonneg (le_of_not_gt h)]
  have hdiff : M = ∑ z, ((((p z * W z : ℝ)) : ℂ)) • Δ z := by
    dsimp only [M, p, Δ]
    exact reweighted_difference_eq_sum E W hW hWsum R
  have hGM : (G * M).trace =
      ∑ z, ((((p z * W z : ℝ)) : ℂ)) * (G * Δ z).trace := by
    rw [hdiff, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hd_eq : traceNorm M = ∑ z, p z * W z * phi z := by
    rw [← hGtr, hGM, Complex.re_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Complex.re_ofReal_mul]
  have hcs : (traceNorm M) ^ 2 ≤ V * ∑ z, p z * (phi z) ^ 2 := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ)
      (r := fun z => p z * W z * phi z)
      (f := fun z => p z * (W z) ^ 2)
      (g := fun z => p z * (phi z) ^ 2)
      (by intro z _; exact mul_nonneg (E.prob_nonneg z) (sq_nonneg (W z)))
      (by intro z _; exact mul_nonneg (E.prob_nonneg z) (sq_nonneg (phi z)))
      (by
        intro z _
        have hsq : p z * (W z) ^ 2 * (p z * (phi z) ^ 2) =
            (p z * W z * phi z) ^ 2 := by ring
        exact le_of_eq hsq.symm)
    rw [hd_eq]
    simpa [V, reweightSecondMoment, mul_assoc] using h
  have hphi_bound : ∀ z, |phi z| ≤ 2 := by
    intro z
    calc |phi z| ≤ Complex.abs ((G * Δ z).trace) := Complex.abs_re_le_norm _
      _ ≤ traceNorm (Δ z) := abs_trace_mul_contraction_le G (Δ z) hGcontract
      _ ≤ 2 := by
          dsimp [Δ]
          exact State.traceNormDistance_le_two (R.applyState (E.states z)) E.averageState
  have hphi_sq : ∀ z, (phi z) ^ 2 ≤ 2 * |phi z| := by
    intro z
    have h0 : 0 ≤ |phi z| := abs_nonneg _
    have h2 : |phi z| ≤ 2 := hphi_bound z
    have hprod : 0 ≤ |phi z| * (2 - |phi z|) := mul_nonneg h0 (sub_nonneg.mpr h2)
    nlinarith [hprod, sq_abs (phi z)]
  have hsum_sq : ∑ z, p z * (phi z) ^ 2 ≤ 2 * ∑ z, p z * |phi z| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    calc p z * (phi z) ^ 2 ≤ p z * (2 * |phi z|) :=
          mul_le_mul_of_nonneg_left (hphi_sq z) (E.prob_nonneg z)
      _ = 2 * (p z * |phi z|) := by ring
  let K : CMatrix (Prod Bool X) := Matrix.kronecker bitObservable G
  have hKcontract : Matrix.conjTranspose K * K ≤ 1 :=
    testObservable_contract G hGcontract
  let diffC : CMatrix (Prod Bool X) :=
    (((Channel.idChannel Bool).prod R).applyState (oneBitExtensionState E bit)).matrix -
      ((oneBitExtensionState E bit).marginalA.prod E.averageState).matrix
  have hdiff_block : diffC =
      Decoupling.LOCC.blockDiagonal (bitDeltaBlock E R bit) :=
    oneBitExtension_difference E R bit
  have hdiff_le : ((K * diffC).trace).re ≤ traceNorm diffC := by
    calc ((K * diffC).trace).re ≤ ‖(K * diffC).trace‖ := Complex.re_le_norm _
      _ = Complex.abs ((K * diffC).trace) := rfl
      _ = Complex.abs ((diffC * K).trace) := by rw [Matrix.trace_mul_comm K diffC]
      _ ≤ traceNorm diffC := traceNorm_variational_contraction_abs_trace_le diffC K hKcontract
  have htrace_re : ((K * diffC).trace).re = ∑ z, p z * |phi z| := by
    rw [hdiff_block]
    change ((Matrix.kronecker bitObservable G *
        Decoupling.LOCC.blockDiagonal (bitDeltaBlock E R bit)).trace).re = _
    rw [trace_observable_mul_block G E R bit]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hsign z]
  have hdiff_ext : traceNorm diffC =
      extensionError R E.averageState (oneBitExtensionState E bit) := by
    rw [hdiff_block, traceNorm_blockDiagonal, extensionError_oneBitExtensionState E bit R]
  have habs_le : ∑ z, p z * |phi z| ≤
      extensionError R E.averageState (oneBitExtensionState E bit) := by
    rw [← hdiff_ext]
    calc ∑ z, p z * |phi z| = ((K * diffC).trace).re := htrace_re.symm
      _ ≤ traceNorm diffC := hdiff_le
  have h2Vpos : 0 < 2 * V := by linarith
  have hmain : (traceNorm M) ^ 2 ≤
      2 * V * extensionError R E.averageState (oneBitExtensionState E bit) := by
    calc (traceNorm M) ^ 2 ≤ V * ∑ z, p z * (phi z) ^ 2 := hcs
      _ ≤ V * (2 * ∑ z, p z * |phi z|) :=
          mul_le_mul_of_nonneg_left hsum_sq (le_of_lt hVpos)
      _ = 2 * V * ∑ z, p z * |phi z| := by ring
      _ ≤ 2 * V * extensionError R E.averageState (oneBitExtensionState E bit) :=
          mul_le_mul_of_nonneg_left habs_le (le_of_lt h2Vpos)
  rw [div_le_iff₀ h2Vpos]
  calc (traceNorm ((R.applyState (reweightedState E W hW hWsum)).matrix -
        E.averageState.matrix)) ^ 2
      = (traceNorm M) ^ 2 := rfl
    _ ≤ 2 * V * extensionError R E.averageState (oneBitExtensionState E bit) := hmain
    _ = extensionError R E.averageState (oneBitExtensionState E bit) * (2 * V) := by ring

/-- For every channel `R` there is a classical one-bit extension whose error is
at least `‖R(β) − α‖₁² / (2 V)`.  The bit may depend on `R`; this is an
existence statement per channel, not a uniform bound over channels. -/
theorem exists_oneBitExtension_error_ge
    (E : Ensemble ι X) (W : ι → ℝ) (hW : ∀ z, 0 ≤ W z)
    (hWsum : ∑ z, (E.probs z : ℝ) * W z = 1) (R : Channel X X) :
    ∃ τ : State (Prod Bool X),
      IsBlockDiagonalBit τ ∧ τ.marginalB = E.averageState ∧
      (traceNorm ((R.applyState (reweightedState E W hW hWsum)).matrix -
          E.averageState.matrix)) ^ 2 / (2 * reweightSecondMoment E W)
        ≤ extensionError R E.averageState τ := by
  obtain ⟨bit, hbit⟩ := exists_oneBitExtension_bit_error_ge E W hW hWsum R
  exact ⟨oneBitExtensionState E bit,
    oneBitExtensionState_isBlockDiagonalBit E bit,
    oneBitExtensionState_marginalB E bit, hbit⟩

/-- One classical reference bit suffices for Eq. `sm:eq:reweight`: the
supremum in `ε_n` may be taken over classical one-bit extensions. -/
theorem reweighting_inequality_oneBit
    (E : Ensemble ι X) (W : ι → ℝ) (hW : ∀ z, 0 ≤ W z)
    (hWsum : ∑ z, (E.probs z : ℝ) * W z = 1) (R : Channel X X) :
    (traceNorm ((R.applyState (reweightedState E W hW hWsum)).matrix -
        E.averageState.matrix)) ^ 2
      ≤ 2 * reweightSecondMoment E W * sSup (oneBitExtensionErrorSet R E.averageState) := by
  obtain ⟨τ, hbd, hmarg, hle⟩ := exists_oneBitExtension_error_ge E W hW hWsum R
  have h2Vpos : 0 < 2 * reweightSecondMoment E W := by
    have h := one_le_reweightSecondMoment E W hW hWsum
    linarith
  rw [div_le_iff₀ h2Vpos] at hle
  have hmem : extensionError R E.averageState τ ∈ oneBitExtensionErrorSet R E.averageState :=
    ⟨τ, hbd, hmarg, rfl⟩
  have hle_sSup : extensionError R E.averageState τ ≤
      sSup (oneBitExtensionErrorSet R E.averageState) :=
    le_csSup (oneBitExtensionErrorSet_bddAbove E R) hmem
  calc (traceNorm ((R.applyState (reweightedState E W hW hWsum)).matrix -
        E.averageState.matrix)) ^ 2
      ≤ extensionError R E.averageState τ * (2 * reweightSecondMoment E W) := hle
    _ = 2 * reweightSecondMoment E W * extensionError R E.averageState τ := by ring
    _ ≤ 2 * reweightSecondMoment E W * sSup (oneBitExtensionErrorSet R E.averageState) :=
        mul_le_mul_of_nonneg_left hle_sSup (le_of_lt h2Vpos)

theorem oneBitExtension_sSup_le (E : Ensemble ι X) (R : Channel X X) :
    sSup (oneBitExtensionErrorSet R E.averageState) ≤
      sSup (extensionErrorSet R E.averageState) := by
  rw [sSup_extensionErrorSet]
  refine csSup_le (oneBitExtensionErrorSet_nonempty E R) ?_
  intro e he
  exact (isGreatest_extensionErrorSet R E.averageState).2
    (oneBitExtensionErrorSet_subset R E.averageState he)

/-! ### Tensor-power and protocol forms -/

/-- Eq. `sm:eq:reweight` for an arbitrary channel on the `n` pairs. -/
theorem reweighting_inequality_tensorPower
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (n : ℕ)
    (ρ : State (Prod a b))
    (R : Channel (Prod (TensorPower a n) (TensorPower b n))
      (Prod (TensorPower a n) (TensorPower b n)))
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (E : Ensemble ι (Prod (TensorPower a n) (TensorPower b n)))
    (hE : E.averageState = ρ.tensorPowerBipartite n)
    (W : ι → ℝ) (hW : ∀ z, 0 ≤ W z)
    (hWsum : ∑ z, (E.probs z : ℝ) * W z = 1) :
    (traceNorm ((R.applyState (reweightedState E W hW hWsum)).matrix -
        (ρ.tensorPowerBipartite n).matrix)) ^ 2
      ≤ 2 * reweightSecondMoment E W *
          sSup (extensionErrorSet R (ρ.tensorPowerBipartite n)) := by
  have h := reweighting_inequality E W hW hWsum R
  rw [hE] at h
  exact h

/-- Repository form of Eq. `sm:eq:reweight` with the protocol error
`protocolError` of an adaptive multi-round LOCC protocol. -/
theorem reweighting_inequality_protocolError
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n budget : ℕ) (ρ : State (Prod a b))
    (P : MultiRoundLOCC (Prod (TensorPower a n) (BellHalf budget))
      (Prod (TensorPower b n) (BellHalf budget)) (TensorPower a n) (TensorPower b n))
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (E : Ensemble ι (Prod (TensorPower a n) (TensorPower b n)))
    (hE : E.averageState = ρ.tensorPowerBipartite n)
    (W : ι → ℝ) (hW : ∀ z, 0 ≤ W z)
    (hWsum : ∑ z, (E.probs z : ℝ) * W z = 1) :
    (traceNorm (((effectiveChannel budget P).applyState
          (reweightedState E W hW hWsum)).matrix -
        (ρ.tensorPowerBipartite n).matrix)) ^ 2
      ≤ 2 * reweightSecondMoment E W *
          protocolError budget P (ρ.tensorPowerBipartite n) := by
  have h := reweighting_inequality_tensorPower n ρ (effectiveChannel budget P) E hE W hW hWsum
  rw [← protocolError_eq_sSup_extensionErrorSet budget P (ρ.tensorPowerBipartite n)] at h
  exact h

end

end Decoupling.Converse
