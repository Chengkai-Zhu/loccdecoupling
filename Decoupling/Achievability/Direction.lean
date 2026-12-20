/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Decoupling.Achievability.DirectionCounts
import Decoupling.Achievability.Generator
import Decoupling.Converse.FixedTolerances

/-!
# The one-direction estimate for a polar control

The compatible count law is supplied through its two marginal identities.
All estimates on the rotated direction, the packet and the two tails are
uniform in the direction.
-/

open scoped MatrixOrder ComplexOrder Matrix InnerProductSpace
open QIT MeasureTheory Decoupling.Flagged

namespace Decoupling.Achievability

noncomputable section
section Norm
open scoped Matrix.Norms.L2Operator

variable {r : ℕ}

private theorem unitary_norm (hr : 0 < r) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    ‖(U : Mat r)‖ = 1 := by
  have : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  exact CStarRing.norm_of_mem_unitary U.2

private theorem state_norm_le_one (ρ : State (Fin r)) : ‖ρ.matrix‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg _ ρ.pos.nonneg).mpr (Converse.state_le_one ρ)

private theorem quadratic_le_norm (v : UnitVec r) (M : Mat r) :
    (star v.1.ofLp ⬝ᵥ (M *ᵥ v.1.ofLp)).re ≤ ‖M‖ := by
  let T := (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ)) M
  have h : star v.1.ofLp ⬝ᵥ (M *ᵥ v.1.ofLp) = ⟪v.1, T v.1⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, Matrix.ofLp_toEuclideanCLM]
  rw [h]
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [norm_of_unitVec, one_mul]
  change ‖T v.1‖ ≤ ‖T‖
  simpa only [norm_of_unitVec, mul_one] using T.le_opNorm v.1

private theorem phaseDistance_le_two (hr : 0 < r) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    phaseDistance (U : Mat r) ≤ 2 := by
  have : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  refine (phaseDistance_le (U : Mat r) 1 norm_one).trans ?_
  change ‖(U : Mat r) - (1:ℂ) • (1 : Mat r)‖ ≤ 2
  rw [one_smul]
  refine (norm_sub_le _ _).trans ?_
  rw [unitary_norm hr U, norm_one]
  norm_num

private theorem rotation_bound (hr : 0 < r) (U : Matrix.unitaryGroup (Fin r) ℂ)
    (ρ : State (Fin r)) :
    ‖(U : Mat r) * ρ.matrix * (U : Mat r)ᴴ - ρ.matrix‖ ≤ 2 * phaseDistance (U : Mat r) := by
  have : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  obtain ⟨z,hz,heq⟩ := phaseDistance_attained (U : Mat r)
  let Z := z • (1 : Mat r)
  have hz1 : ‖Z‖ = 1 := by unfold Z; rw [norm_smul, hz, norm_one, mul_one]
  have hU : ‖(U : Mat r)ᴴ‖ = 1 := (norm_star (U : Mat r)).trans (unitary_norm hr U)
  have hZ : Z * ρ.matrix * Zᴴ = ρ.matrix := by
    unfold Z
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      Complex.star_def, Complex.mul_conj', hz]
    simp
  have hsplit : (U : Mat r) * ρ.matrix * (U : Mat r)ᴴ - ρ.matrix =
      ((U : Mat r) - Z) * ρ.matrix * (U : Mat r)ᴴ +
      Z * ρ.matrix * ((U : Mat r) - Z)ᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, hZ]
    abel
  rw [hsplit, heq, two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_mul_le _ _).trans ?_
    rw [hU, mul_one]
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (state_norm_le_one ρ))
  · refine (norm_mul_le _ _).trans ?_
    rw [show ‖((U : Mat r) - Z)ᴴ‖ = ‖(U : Mat r) - Z‖ from norm_star _]
    refine mul_le_of_le_one_left (norm_nonneg _) ((norm_mul_le _ _).trans ?_)
    rw [hz1, one_mul]
    exact state_norm_le_one ρ

/-- Rotation changes a directional probability by at most twice the distance
to the nearest scalar unitary. Only the upper deviation is needed here. -/
theorem pvX_sub_pv_le (hr : 0 < r) (ρ : State (Fin r)) (C : PolarControl r)
    (v : UnitVec r) (A : MatSphere r) :
    pvX (psdSqrt ρ.matrix) C v.1 A - pv (psdSqrt ρ.matrix) v.1 ≤
      2 * phaseDistance (C.control A : Mat r) := by
  have h := (quadratic_le_norm v _).trans (rotation_bound hr (C.control A) ρ)
  simpa only [pvX, pv, psdSqrt_mul_self_of_posSemidef ρ.pos,
    Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] using h

theorem pv_bounds (hr : 0 < r) (ρ : State (Fin r)) (v : UnitVec r) :
    stateLeastEigenvalue ρ hr ≤ pv (psdSqrt ρ.matrix) v.1 ∧ pv (psdSqrt ρ.matrix) v.1 ≤ 1 := by
  rw [pv, psdSqrt_mul_self_of_posSemidef ρ.pos]
  refine ⟨?_, (quadratic_le_norm v _).trans (state_norm_le_one ρ)⟩
  have h := ((Matrix.le_iff.mp (smul_one_le_state_matrix ρ hr)).dotProduct_mulVec_nonneg
    v.1.ofLp).1
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, star_dotProduct_self_eq_norm_sq, norm_of_unitVec] at h
  simpa using h

theorem pvX_bounds (hr : 0 < r) (ρ : State (Fin r)) (C : PolarControl r)
    (v : UnitVec r) (A : MatSphere r) :
    0 ≤ pvX (psdSqrt ρ.matrix) C v.1 A ∧ pvX (psdSqrt ρ.matrix) C v.1 A ≤ 1 := by
  let U := (C.control A : Mat r)
  rw [pvX, psdSqrt_mul_self_of_posSemidef ρ.pos]
  refine ⟨((ρ.pos.mul_mul_conjTranspose_same U).dotProduct_mulVec_nonneg v.1.ofLp).1,
    (quadratic_le_norm v _).trans ((norm_mul_le _ _).trans ?_)⟩
  have hU : ‖Uᴴ‖ = 1 := (norm_star U).trans (unitary_norm hr (C.control A))
  rw [hU, mul_one]
  refine (norm_mul_le _ _).trans ?_
  rw [unitary_norm hr, one_mul]
  exact state_norm_le_one ρ

end Norm

open scoped Matrix.Norms.Frobenius

theorem measurable_pvX {r : ℕ} (D : Mat r) (C : PolarControl r) (v : UnitVec r) :
    Measurable (pvX D C v.1) := by
  have hc : Continuous (fun U : Mat r =>
      (star v.1.ofLp ⬝ᵥ ((U * (D * D) * Uᴴ) *ᵥ v.1.ofLp)).re) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply]
    fun_prop
  exact hc.measurable.comp C.hmeas

/-- Integrability of the packet moment, using the uniform bound on the
distance of a unitary from the scalar unitaries. -/
theorem integrable_packet_exp {r : ℕ} (hr : 0 < r) (ρ : State (Fin r)) (C : PolarControl r)
    (n : ℕ) {p : ℝ} (hp : 0 < p) :
    Integrable (fun A => Real.exp (n * p * phaseDistance (C.control A : Mat r)^2 / 16))
      (packetMeasure n (psdSqrt ρ.matrix)) := by
  have hD := (psdSqrt_pos ρ.matrix).isHermitian
  have := isProbabilityMeasure_packetMeasure n hr (psdSqrt ρ.matrix) hD
    (by rw [psdSqrt_mul_self_of_posSemidef ρ.pos, ρ.trace_eq_one])
  have hm : Measurable (fun A => phaseDistance (C.control A : Mat r)) :=
    (continuous_phaseDistance r).measurable.comp C.hmeas
  refine Integrable.of_bound (by apply Measurable.aestronglyMeasurable; fun_prop) (Real.exp (n*p*2^2/16))
    (Filter.Eventually.of_forall fun A => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (phaseDistance_nonneg _) (phaseDistance_le_two hr (C.control A)) 2)
      (by positivity)) (by norm_num)

/-- Lemma `sm:lem:direction` in terms of the two marginal count formulas.
The bound is independent of the joint coupling and of the direction. -/
theorem direction_bound {r n s h : ℕ} (hr : 0 < r) (hn : 1 ≤ n) (hsize : n = s + h)
    (ρ : State (Fin r)) (hp : 0 < stateLeastEigenvalue ρ hr) (C : PolarControl r)
    (v : UnitVec r) {w : Fin (n+1) → Fin (s+1) → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (hN : ∀ i, (∑ j, w i j) = binomialWeight n (pv (psdSqrt ρ.matrix) v.1) i)
    (hK : ∀ j, (∑ i, w i j) = ∫ A,
      binomialWeight s (pvX (psdSqrt ρ.matrix) C v.1 A) j ∂packetMeasure n (psdSqrt ρ.matrix)) :
    directionMass w (stateLeastEigenvalue ρ hr / 2 * h) ≤
      (1 + 2^(r*r - 1)) * directionRate (stateLeastEigenvalue ρ hr) h n := by
  let D := psdSqrt ρ.matrix
  have hD := psdSqrt_pos ρ.matrix
  have htr : (D * D).trace = 1 := by
    unfold D
    rw [psdSqrt_mul_self_of_posSemidef ρ.pos, ρ.trace_eq_one]
  have := isProbabilityMeasure_packetMeasure n hr D hD.isHermitian htr
  have hpacket := concentration_modulo_phase_of_control n hr hn D hD htr _ hp
    (sqrt_smul_one_le_psdSqrt_state_matrix ρ hr hp) C.control C.hmax C.hmeas.aemeasurable
  obtain ⟨hpq,hq⟩ := pv_bounds hr ρ v
  exact direction_counts_bound (s := s) (n := n) (h := (h:ℝ)) (by omega) hn hp hpq hq
    (by positivity) (by exact_mod_cast hsize) (measurable_pvX D C v)
    (fun A => (pvX_bounds hr ρ C v A).1) (fun A => (pvX_bounds hr ρ C v A).2)
    (fun A => phaseDistance_nonneg (C.control A : Mat r))
    (pvX_sub_pv_le hr ρ C v) (integrable_packet_exp hr ρ C n hp) hpacket hw hN hK

end

end Decoupling.Achievability
