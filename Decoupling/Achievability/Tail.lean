/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Decoupling.Achievability.Direction

/-!
# Haar detection and the failure tail

For each inadmissible representation the witness is the spectral law in
one highest-weight vector. Its lower support and first moment are the
representation-theoretic inputs. This module proves the cap estimate,
Markov step, Haar integration, and summation over blocks with constants
independent of their number and dimensions.
-/

open scoped MatrixOrder ComplexOrder Matrix Matrix.Norms.L2Operator
open MeasureTheory QIT

namespace Decoupling.Achievability

noncomputable section


/-- Markov's inequality for the shift by the least weight `m`. -/
theorem tail_markov (I : Finset ℤ) (w : ℤ → ℝ) {m b : ℝ} (hmb : m < b)
    (hw : ∀ k ∈ I, 0 ≤ w k) (hnorm : ∑ k ∈ I, w k = 1)
    (hsupp : ∀ k ∈ I, (k : ℝ) < m → w k = 0)
    (hmean : (∑ k ∈ I, ((k : ℝ)-m) * w k) ≤ (b-m)/2) :
    1/2 ≤ ∑ k ∈ I.filter (fun k : ℤ => (k : ℝ) ≤ b), w k := by
  have h : (b-m) * (1 - ∑ k ∈ I.filter (fun k : ℤ => (k : ℝ) ≤ b), w k) ≤
      ∑ k ∈ I, ((k : ℝ)-m) * w k := by
    rw [← hnorm, Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    split
    · rw [sub_self, mul_zero]
      rcases lt_or_ge (k:ℝ) m with hl|hl
      · rw [hsupp k hk hl, mul_zero]
      · exact mul_nonneg (sub_nonneg.mpr hl) (hw k hk)
    · rename_i h
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_right (by linarith) (hw k hk)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hmb)
  linarith

/-- In a highest-weight vector, the expectation of the shifted generator
is a weighted sum of the squared moduli. -/
theorem tail_weightcap {r : ℕ} (i : Fin r) (v : UnitVec r)
    (ν : Fin r → ℝ) (hmin : ∀ j, ν i ≤ ν j) {h : ℝ} (hsum : ∑ j, ν j = h) :
    ∑ j, (ν j - ν i) * ‖v.1.ofLp j‖^2 ≤
      (h - r * ν i) * (1 - ‖v.1.ofLp i‖^2) := by
  have hnorm : ∑ j, ‖v.1.ofLp j‖^2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, norm_of_unitVec, one_pow]
  have hmass : ∑ j, (ν j - ν i) = h - r * ν i := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [← hmass, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases he : j = i
  · simp [he]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hmin j))
  have hj : ‖v.1.ofLp j‖ ^ 2 ≤ ∑ j ∈ Finset.univ.erase i, ‖v.1.ofLp j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖v.1.ofLp j‖^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_erase.mpr ⟨he, Finset.mem_univ j⟩)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hnorm] at hj
  exact hj

/-- Data from one inadmissible block. The support is the finite Fourier
window for the generator. The weights are probabilities on this window. -/
structure TailWitness {r : ℕ} (hr : 2 ≤ r) (n s h : ℕ) where
  ν : Fin r → ℤ
  hsum : ∑ j, (ν j : ℝ) = h
  hmin : ∀ j, ν ⟨r-1, by omega⟩ ≤ ν j
  hneg : ν ⟨r-1, by omega⟩ < 0
  w : UnitVec r → ℤ → ℝ
  hmeas : ∀ k, Measurable (fun v => w v k)
  hpos : ∀ v k, 0 ≤ w v k
  hnorm : ∀ v, ∑ k ∈ Finset.Icc (-(s:ℤ)) n, w v k = 1
  hsupp : ∀ v k, k < ν ⟨r-1, by omega⟩ → w v k = 0
  hmean : ∀ v, (∑ k ∈ Finset.Icc (-(s:ℤ)) n,
    ((k:ℝ) - ν ⟨r-1, by omega⟩) * w v k) =
    ∑ j, ((ν j:ℝ) - ν ⟨r-1, by omega⟩) * ‖v.1.ofLp j‖^2

variable {r n s h : ℕ} {hr : 2 ≤ r}

/-- Spectral mass below the detection threshold. -/
def TailWitness.detect (W : TailWitness hr n s h) (a : ℝ) (v : UnitVec r) : ℝ :=
  ∑ k ∈ (Finset.Icc (-(s:ℤ)) n).filter (fun k : ℤ => (k:ℝ) ≤ a*h), W.w v k

theorem TailWitness.cap (W : TailWitness hr n s h) {a : ℝ} (ha : 0 ≤ a) (hra : r*a ≤ 1)
    (v : UnitVec r) (hv : 1 - ‖v.1.ofLp ⟨r-1, by omega⟩‖^2 ≤ a/2) :
    1/2 ≤ W.detect a v := by
  let i : Fin r := ⟨r-1, by omega⟩
  let m : ℝ := W.ν i
  have hm : m < 0 := by unfold m i; exact_mod_cast W.hneg
  have hmh : m < a*h := hm.trans_le (by positivity)
  refine tail_markov _ _ hmh (fun k _ => W.hpos v k) (W.hnorm v)
    (fun k _ hk => W.hsupp v k (by unfold m i at hk; exact_mod_cast hk)) ?_
  rw [W.hmean]
  refine (tail_weightcap i v (fun j => W.ν j) (fun j => by exact_mod_cast W.hmin j)
    W.hsum).trans ?_
  have hnonneg : 0 ≤ (h:ℝ) - r*m :=
    sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hm.le).trans
      (Nat.cast_nonneg _))
  refine (mul_le_mul_of_nonneg_left hv hnonneg).trans ?_
  change ((h:ℝ) - r*m) * (a/2) ≤ (a*h-m)/2
  nlinarith [mul_le_mul_of_nonpos_right hra hm.le]

theorem TailWitness.integrable (W : TailWitness hr n s h) (a : ℝ) :
    Integrable (W.detect a) (haarVec r) := by
  have := isProbabilityMeasure_haarVec (by omega : 0 < r)
  have hm : Measurable (W.detect a) := by
    unfold TailWitness.detect
    exact Finset.measurable_fun_sum _ (fun k _ => W.hmeas k)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun v => ?_)
  unfold TailWitness.detect
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ => W.hpos v k)]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun k _ _ => W.hpos v k)).trans_eq (W.hnorm v)

/-- The Haar average in a single bad block is uniformly bounded below. -/
theorem TailWitness.average (W : TailWitness hr n s h) {a : ℝ}
    (ha : 0 ≤ a) (hra : r*a ≤ 1) :
    (1/2)*(a/2)^(r-1) ≤ ∫ v, W.detect a v ∂haarVec r := by
  let i : Fin r := ⟨r-1, by omega⟩
  let S := {v : UnitVec r | 1 - ‖v.1.ofLp i‖^2 ≤ a/2}
  have hS : MeasurableSet S := by
    have hc : Continuous (fun v : UnitVec r => ‖v.1.ofLp i‖^2) :=
      (((continuous_apply i).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin r => ℂ))).norm.pow 2).comp continuous_subtype_val
    exact (isClosed_le (continuous_const.sub hc) continuous_const).measurableSet
  have hcap : (haarVec r).real S = (a/2)^(r-1) :=
    haarVec_cap hr (by positivity) (by nlinarith [show (2:ℝ) ≤ r by exact_mod_cast hr])
  rw [← hcap, mul_comm, ← smul_eq_mul, ← integral_indicator_const _ hS]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => ?_) (W.integrable a)
    (Filter.Eventually.of_forall fun v => ?_)
  · simp only [Set.indicator]
    split <;> norm_num
  · by_cases hv : v ∈ S
    · rw [Set.indicator_of_mem hv]
      exact W.cap ha hra v hv
    · rw [Set.indicator_of_notMem hv]
      exact Finset.sum_nonneg (fun k _ => W.hpos v k)

/-- Detection on the full space given the scalar Schur decomposition of
the Haar average. The residual operator is the contribution of good blocks. -/
theorem tail_detect {X ι : Type} [Fintype X] [DecidableEq X] [Fintype ι]
    (W : ι → TailWitness hr n s h) {a : ℝ} (ha : 0 ≤ a) (hra : r*a ≤ 1)
    (P : ι → CMatrix X) (hP : ∀ i, 0 ≤ P i) (T : UnitVec r → CMatrix X)
    {R : CMatrix X} (hR : 0 ≤ R)
    (hSchur : (∫ v, T v ∂haarVec r) =
      R + ∑ i, (∫ v, (W i).detect a v ∂haarVec r) • P i) :
    ((1/2:ℝ)*(a/2)^(r-1)) • ∑ i, P i ≤ ∫ v, T v ∂haarVec r := by
  rw [hSchur, Finset.smul_sum]
  refine le_add_of_nonneg_of_le hR (Finset.sum_le_sum fun i _ => ?_)
  exact smul_le_smul_of_nonneg_right ((W i).average ha hra) (hP i)

/-- The trace against a state carries the detection comparison to a
probability bound. No dimension factor is introduced in this step. -/
theorem tail_trace_bound {X : Type} [Fintype X] [DecidableEq X] (hr' : 0 < r)
    (σ : State X) (P : CMatrix X) (T : UnitVec r → CMatrix X)
    (hT : Integrable T (haarVec r)) {c B : ℝ} (hc : 0 < c)
    (hdetect : c • P ≤ ∫ v, T v ∂haarVec r)
    (hdir : ∀ v, (σ.matrix * T v).trace.re ≤ B) :
    (σ.matrix * P).trace.re ≤ B / c := by
  have := isProbabilityMeasure_haarVec hr'
  let L : CMatrix X →ₗ[ℝ] ℝ :=
    { toFun := fun A => (σ.matrix * A).trace.re
      map_add' := by intro A B; simp [Matrix.mul_add]
      map_smul' := by intro t A; simp [Complex.real_smul] }
  let F := L.toContinuousLinearMap
  have hmono := trace_mul_posSemidef_re_nonneg σ.pos (Matrix.le_iff.mp hdetect)
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] at hmono
  change F (c • P) ≤ F (∫ v, T v ∂haarVec r) at hmono
  rw [map_smul, smul_eq_mul] at hmono
  rw [le_div_iff₀ hc, mul_comm]
  refine (hmono.trans_eq (F.integral_comp_comm hT).symm).trans ?_
  have h := integral_mono (F.integrable_comp hT) (integrable_const B) (fun v => hdir v)
  simpa only [integral_const, probReal_univ, one_smul] using h

/-- Combine the two marginal identities with detection by averaging.
The hypotheses separate the remaining representation and counting
identities from the estimates, which have explicit uniform constants. -/
theorem tail_bound {ι X : Type} [Fintype ι] [Fintype X] [DecidableEq X]
    (hr : 2 ≤ r) (hn : 1 ≤ n) (hsize : n = s+h)
    (ρ : State (Fin r)) (hp : 0 < stateLeastEigenvalue ρ (by omega))
    (C : PolarControl r) (σ : State X) (T : UnitVec r → CMatrix X)
    (hT : Integrable T (haarVec r)) (W : ι → TailWitness hr n s h)
    (P : ι → CMatrix X) (hP : ∀ i, 0 ≤ P i) {R : CMatrix X} (hR : 0 ≤ R)
    (hSchur : (∫ v, T v ∂haarVec r) = R + ∑ i,
      (∫ v, (W i).detect (stateLeastEigenvalue ρ (by omega) / 2) v ∂haarVec r) • P i)
    (w : UnitVec r → Fin (n+1) → Fin (s+1) → ℝ) (hw : ∀ v i j, 0 ≤ w v i j)
    (hN : ∀ v i, (∑ j, w v i j) = Flagged.binomialWeight n (pv (psdSqrt ρ.matrix) v.1) i)
    (hK : ∀ v j, (∑ i, w v i j) = ∫ A,
      Flagged.binomialWeight s (pvX (psdSqrt ρ.matrix) C v.1 A) j
      ∂packetMeasure n (psdSqrt ρ.matrix))
    (hJ : ∀ v, (σ.matrix * T v).trace.re =
      directionMass (w v) (stateLeastEigenvalue ρ (by omega) / 2 * h)) :
    let p := stateLeastEigenvalue ρ (by omega)
    (σ.matrix * ∑ i, P i).trace.re ≤
      ((1 + 2^(r*r - 1)) / ((1/2)*(p/4)^(r-1))) * directionRate p h n := by
  have hr' : 0 < r := by omega
  let p := stateLeastEigenvalue ρ hr'
  have hpr : (r:ℝ) * (p/2) ≤ 1 := by
    have h := p_le_one_div_r hr' (psdSqrt ρ.matrix) (psdSqrt_pos _)
      (by rw [psdSqrt_mul_self_of_posSemidef ρ.pos, ρ.trace_eq_one]) p hp
      (sqrt_smul_one_le_psdSqrt_state_matrix ρ hr' hp)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hd := tail_detect W (by positivity) hpr P hP T hR hSchur
  rw [show p/2/2 = p/4 by ring] at hd
  dsimp only
  rw [div_mul_eq_mul_div]
  refine tail_trace_bound hr' σ _ T hT (by positivity) hd fun v => ?_
  rw [hJ]
  exact direction_bound hr' hn hsize ρ hp C v (hw v) (hN v) (hK v)

end

end Decoupling.Achievability
