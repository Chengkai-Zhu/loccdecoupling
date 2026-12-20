import Decoupling.Converse.AdditiveDefect
import Decoupling.LOCC.GateSimulationLie

/-!
# Additive defect from an approximate rank-one projection

If a pure input has squared overlap at least `η` with the target, the cost
of applying an approximate projection is a factor `2/η` and an additive
positive remainder of trace at most `2ε²/η`. Any channel preserves this
trace bound, giving the positive-part estimate used for smoothing.
-/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open QIT Matrix

namespace Decoupling.Converse

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

private theorem pure_sandwich (θ ψ : PureVector X) :
    θ.state.matrix * ψ.state.matrix * θ.state.matrixᴴ = θ.overlapSq ψ • θ.state.matrix := by
  have hv (i : X) : (θ.state.matrix *ᵥ ψ.amp) i = θ.amp i * θ.overlap ψ := by
    simp only [Matrix.mulVec, dotProduct, PureVector.state_matrix_apply, PureVector.overlap,
      Finset.mul_sum, mul_assoc]
  rw [PureVector.state_matrix ψ, ← rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose]
  ext i j
  simp only [rankOneMatrix_apply, hv, Matrix.smul_apply, PureVector.state_matrix_apply,
    Complex.real_smul, PureVector.overlapSq_eq_normSq, Complex.normSq_eq_conj_mul_self,
    star_mul, Complex.star_def]
  ring

private theorem conjugate_sum_le (ρ : State X) (A B : CMatrix X) :
    (A + B) * ρ.matrix * (A + B)ᴴ ≤
      (2 : ℝ) • (A * ρ.matrix * Aᴴ) + (2 : ℝ) • (B * ρ.matrix * Bᴴ) := by
  rw [Matrix.le_iff]
  convert! ρ.pos.mul_mul_conjTranspose_same (A - B) using 1
  rw [two_smul ℝ, two_smul ℝ, Matrix.conjTranspose_add, Matrix.conjTranspose_sub]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
  abel

private theorem conjugate_trace_le (ρ : State X) (D : CMatrix X) {ε : ℝ} (hD : ‖D‖ ≤ ε) :
    (D * ρ.matrix * Dᴴ).trace.re ≤ ε ^ 2 := by
  have hle := LOCC.conjTranspose_mul_self_le_of_norm_le D ((norm_nonneg _).trans hD) hD
  have ht := trace_mul_posSemidef_re_nonneg (Matrix.le_iff.mp hle) ρ.pos
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    ρ.trace_eq_one, Complex.sub_re, Complex.smul_re, smul_eq_mul, Complex.one_re, mul_one] at ht
  rw [Matrix.trace_mul_cycle]
  exact sub_nonneg.mp ht

/-- The Loewner bound and a positive residual with quadratic trace cost. -/
theorem exists_localization_defect (θ ψ : PureVector X) (K : CMatrix X) {η ε : ℝ}
    (hη : 0 < η) (hov : η ≤ θ.overlapSq ψ) (hK : ‖K - θ.state.matrix‖ ≤ ε) :
    ∃ E : CMatrix X, 0 ≤ E ∧ E.trace.re ≤ 2 * ε ^ 2 / η ∧
      θ.state.matrix ≤ (2 / η) • (K * ψ.state.matrix * Kᴴ) + E := by
  let D := θ.state.matrix - K
  have hD : ‖D‖ ≤ ε := by rwa [norm_sub_rev]
  refine ⟨(2 / η) • (D * ψ.state.matrix * Dᴴ),
    smul_nonneg (by positivity) (ψ.state.pos.mul_mul_conjTranspose_same D).nonneg, ?_, ?_⟩
  · rw [Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (conjugate_trace_le ψ.state D hD)
      (by positivity : 0 ≤ 2 / η)).trans_eq (by ring)
  · have hs := conjugate_sum_le ψ.state K D
    rw [show K + D = θ.state.matrix by unfold D; abel, pure_sandwich] at hs
    have h := (smul_le_smul_of_nonneg_right hov θ.state.pos.nonneg).trans hs
    have h' := smul_le_smul_of_nonneg_left h (inv_nonneg.mpr hη.le)
    rw [inv_smul_smul₀ hη.ne', smul_add, smul_smul, smul_smul, inv_mul_eq_div] at h'
    exact h'

/-- The positive-part estimate after an arbitrary channel, including a partial trace. -/
theorem channel_localization_defect (Φ : Channel X Y) (θ ψ : PureVector X) (K : CMatrix X)
    {η ε : ℝ} (hη : 0 < η) (hov : η ≤ θ.overlapSq ψ) (hK : ‖K - θ.state.matrix‖ ≤ ε) :
    (((Φ.applyState θ.state).matrix - (2 / η) • Φ.map (K * ψ.state.matrix * Kᴴ))⁺).trace.re ≤
      2 * ε ^ 2 / η := by
  obtain ⟨E, hE, htr, hdom⟩ := exists_localization_defect θ ψ K hη hov hK
  have hΦ : Φ.map θ.state.matrix ≤ Φ.map ((2 / η) • (K * ψ.state.matrix * Kᴴ) + E) := by
    rw [Matrix.le_iff, ← map_sub]
    exact Φ.mapsPositive _ (Matrix.le_iff.mp hdom)
  rw [map_add, LinearMap.map_smul_of_tower] at hΦ
  have hΦE := Φ.mapsPositive E (Matrix.nonneg_iff_posSemidef.mp hE)
  have hp := Φ.mapsPositive _ (ψ.state.pos.mul_mul_conjTranspose_same K)
  have hlo : (Φ.applyState θ.state).matrix - (2 / η) • Φ.map (K * ψ.state.matrix * Kᴴ) ≤
      Φ.map E := sub_le_iff_le_add'.mpr hΦ
  have hb := trace_posPart_mono ((Φ.applyState θ.state).pos.isHermitian.sub
    (hp.isHermitian.smul (star_trivial (2 / η)))) hΦE.isHermitian hlo
  rw [(CFC.posPart_eq_self _).mpr hΦE.nonneg, Φ.tracePreserving E] at hb
  exact hb.trans htr

end Decoupling.Converse
