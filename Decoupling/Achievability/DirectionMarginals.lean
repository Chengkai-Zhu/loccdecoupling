/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Decoupling.Achievability.Direction
import Decoupling.Achievability.Cancellation

/-!
# Count marginals in the controlled state

This file connects the occupied-register cancellation identity and the
retained-site marginal to the scalar binomial laws.
-/

open scoped MatrixOrder ComplexOrder Matrix Matrix.Norms.L2Operator
open Decoupling.Representation MeasureTheory QIT QIT.TensorPower Decoupling.Flagged

namespace Decoupling.Achievability

noncomputable section

variable {r s h : ℕ}

private theorem trace_projMat_mul (v : UnitVec r) (M : Mat r) (hM : M.PosSemidef) :
    (M * projMat v.1).trace = ((star v.1.ofLp ⬝ᵥ (M *ᵥ v.1.ofLp)).re : ℂ) := by
  have h : (M * projMat v.1).trace = star v.1.ofLp ⬝ᵥ (M *ᵥ v.1.ofLp) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, projMat_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  exact Complex.ext rfl (hM.dotProduct_mulVec_nonneg v.1.ofLp).2.symm

/-- Trace a single word pattern of successes and failures in an IID state. -/
theorem trace_wordProjHS (v : UnitVec r) (M : Mat r) (hM : M.PosSemidef)
    (htr : M.trace = 1) (T : Finset (Fin s)) :
    let p := (star v.1.ofLp ⬝ᵥ (M *ᵥ v.1.ofLp)).re
    (tensorPowMatrixPi M s * wordProjHS r s (projMat v.1) T).trace =
      (p : ℂ)^T.card * (1 - (p : ℂ))^(s-T.card) := by
  let P := projMat v.1
  let B (i : Fin s) := if i ∈ T then P else 1 - P
  have hprod : (tensorPowMatrixPi M s * wordProjHS r s (projMat v.1) T).trace =
      ∏ i : Fin s, (M * B i).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, wordProjHS, Matrix.of_apply,
      tensorPowMatrixPi_apply]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← Finset.prod_mul_distrib]
  rw [hprod]
  have hB (i : Fin s) : (M * B i).trace =
      if i ∈ T then (M * P).trace else 1 - (M * P).trace := by
    unfold B
    split <;> simp [Matrix.mul_sub, htr]
  have hf : Finset.univ.filter (fun i : Fin s => i ∈ T) = T := by ext; simp
  have hg : Finset.univ.filter (fun i : Fin s => i ∉ T) = Tᶜ := by ext; simp
  simp_rw [hB]
  rw [Finset.prod_ite, hf, hg, Finset.prod_const, Finset.prod_const, Finset.card_compl,
    Fintype.card_fin, trace_projMat_mul v M hM]

/-- The bare retained-count projectors in an IID state have binomial weights. -/
theorem trace_bidegMatHS (s : ℕ) (v : UnitVec r) (M : Mat r) (hM : M.PosSemidef)
    (htr : M.trace = 1) (j : ℕ) :
    (tensorPowMatrixPi M s * bidegMatHS r s (projMat v.1) j).trace =
      (binomialWeight s (star v.1.ofLp ⬝ᵥ (M *ᵥ v.1.ofLp)).re j : ℂ) := by
  rw [bidegMatHS, Finset.mul_sum, Matrix.trace_sum]
  have h := trace_wordProjHS (s := s) v M hM htr
  dsimp only at h
  simp_rw [h]
  rw [Finset.sum_congr rfl (fun T hT => by
    rw [(Finset.mem_powersetCard.mp hT).2]), Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp [binomialWeight, mul_assoc]

/-- The total-count characteristic function in the actual controlled state.
Only the retained input marginal is fixed, with arbitrary extension. -/
theorem total_characteristic (hr : 2 ≤ r) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (D : Mat r) (hD : D.PosSemidef) (htr : (D * D).trace = 1) (C : PolarControl r)
    {R : Type} [Fintype R] [DecidableEq R] (ω : State (Word r s × R))
    (hω : ω.marginalA.matrix = tensorPowMatrixPi (D * D) s)
    (v : UnitVec r) (t : ℝ) :
    let V := expUnitary v t
    let U := Matrix.kronecker (shiftMatE r (s+h) s D C V) (diagUnitaryMatrix r s V)
    (Matrix.kronecker U (1 : CMatrix R) * omegaMat r s h D C ω).trace =
      (1 - (pv D v.1 : ℂ) + (pv D v.1 : ℂ) * Complex.exp (t * Complex.I))^(s+h) := by
  dsimp only
  have hDD : (D * D).PosSemidef := by
    simpa only [hD.isHermitian.eq] using Matrix.posSemidef_self_mul_conjTranspose D
  rw [← partialTraceA_trace, cancellation hr hh hs D hD htr C ω hω,
    Matrix.trace_smul, ω.marginalB.trace_eq_one, smul_eq_mul, mul_one, expUnitary_val,
    Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    htr, trace_projMat_mul v _ hDD]
  unfold pv
  congr 1
  simp only [smul_eq_mul]
  ring

private theorem integrable_rotated_entry (hr : 0 < r) (M : Mat r) (C : PolarControl r)
    (μ : Measure (MatSphere r)) [IsFiniteMeasure μ] (α β : Word r s) :
    Integrable (fun A => tensorPowMatrixPi
      ((C.control A : Mat r) * M * (C.control A : Mat r)ᴴ) s α β) μ := by
  have : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  let f := fun U : Mat r => tensorPowMatrixPi (U * M * Uᴴ) s α β
  have hf : Continuous f := by
    simp only [f, tensorPowMatrixPi_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    fun_prop
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Mat r) 1).exists_bound_of_continuousOn
    hf.continuousOn
  refine Integrable.of_bound (hf.measurable.comp C.hmeas).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun A => hB _ ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (CStarRing.norm_of_mem_unitary (C.control A).2).le

private theorem trace_integral_mul {X Y : Type} [Fintype X] [MeasurableSpace Y]
    {μ : Measure Y} (M : Y → CMatrix X) (B : CMatrix X)
    (h : ∀ i j, Integrable (fun a => M a i j) μ) :
    (Matrix.of (fun i j => ∫ a, M a i j ∂μ) * B).trace =
      ∫ a, (M a * B).trace ∂μ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  have hI (i j : X) : Integrable (fun a => M a i j * B j i) μ :=
    (h i j).mul_const _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hI i j)]
  simp_rw [integral_mul_const]

/-- The actual controlled-state marginal on retained sites tested by the
bare count projectors is precisely the binomial mixture in the paper. -/
theorem retained_marginal (hr : 0 < r) (D : Mat r) (hD : D.PosSemidef)
    (htr : (D * D).trace = 1) (C : PolarControl r)
    {R : Type} [Fintype R] [DecidableEq R] (ω : State (Word r s × R))
    (hω : ω.marginalA.matrix = tensorPowMatrixPi (D * D) s)
    (v : UnitVec r) (j : ℕ) :
    (partialTraceA (partialTraceB (omegaMat r s h D C ω)) *
      bidegMatHS r s (projMat v.1) j).trace =
      Complex.ofReal (∫ A, binomialWeight s (pvX D C v.1 A) j ∂packetMeasure (s+h) D) := by
  have := isProbabilityMeasure_packetMeasure (s+h) hr D hD.isHermitian htr
  have hDD : (D * D).PosSemidef := by
    simpa only [hD.isHermitian.eq] using Matrix.posSemidef_self_mul_conjTranspose D
  let M := fun A => (C.control A : Mat r) * (D * D) * (C.control A : Mat r)ᴴ
  have htrace (A : MatSphere r) : (M A).trace = 1 := by
    unfold M
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      show (C.control A : Mat r)ᴴ * (C.control A : Mat r) = 1 from (C.control A).2.1,
      Matrix.one_mul, htr]
  rw [omegaMat_marginal_sites hr D hD.isHermitian htr C ω hω,
    trace_integral_mul (fun A => tensorPowMatrixPi (M A) s) _
      (integrable_rotated_entry hr (D*D) C _), ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
  exact trace_bidegMatHS s v (M A) (hDD.mul_mul_conjTranspose_same _) (htrace A) j

end

end Decoupling.Achievability
