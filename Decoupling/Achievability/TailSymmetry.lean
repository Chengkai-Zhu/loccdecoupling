/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Decoupling.Achievability.TailControlled

/-!
# Measurability and symmetry of the averaged direction test

The shift representation is specified by matrix coefficients of translated
`L²` functions. Joint measurability of evaluation and integration provides
measurability of the test, without a regularity assumption on the choice
of occupied-register basis.
-/

open scoped MatrixOrder ComplexOrder Matrix InnerProductSpace
open QIT MeasureTheory Decoupling.Representation

namespace Decoupling.Achievability

noncomputable section

variable {r n s h : ℕ}

section MeasurableShift
open scoped Matrix.Norms.Frobenius

private theorem measurable_shift_entry (x y : Register r) (t : ℝ) :
    Measurable (fun v : UnitVec r => ⟪x, regShift r (expUnitary v t) y⟫_ℂ) := by
  let F (z : UnitVec r × MatSphere r) := mulLeft r (expUnitary z.1 t)⁻¹ z.2
  have hc : Continuous F := by
    apply Continuous.subtype_mk
    change Continuous (fun z : UnitVec r × MatSphere r =>
      ((expUnitary z.1 t : Mat r)ᴴ * z.2.1))
    apply continuous_matrix
    intro i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, expUnitary_apply]
    have hv (i : Fin r) : Continuous (fun z : UnitVec r × MatSphere r => z.1.1.ofLp i) :=
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin r => ℂ))).comp
        (continuous_subtype_val.comp continuous_fst)
    have hA (i j : Fin r) : Continuous (fun z : UnitVec r × MatSphere r => z.2.1 i j) := by
      have hv : Continuous (fun z : UnitVec r × MatSphere r => z.2.1) :=
        continuous_subtype_val.comp continuous_snd
      exact (continuous_apply j).comp ((continuous_apply i).comp hv)
    exact continuous_finsetSum _ (fun k _ => Continuous.mul
      (Continuous.star (continuous_const.add (continuous_const.mul ((hv k).mul (hv i).star))))
      (hA k j))
  let g := fun z : UnitVec r × MatSphere r => ⟪x z.2, y (F z)⟫_ℂ
  have hg : StronglyMeasurable g := by
    have h₁ : StronglyMeasurable (fun z : UnitVec r × MatSphere r => x z.2) :=
      (Lp.stronglyMeasurable x).comp_measurable measurable_snd
    have h₂ := (Lp.stronglyMeasurable y).comp_measurable hc.measurable
    exact h₁.inner h₂
  have he : (fun v : UnitVec r => ⟪x, regShift r (expUnitary v t) y⟫_ℂ) =
      fun v => ∫ A, g (v,A) ∂sphereMeasure r := by
    ext v
    rw [L2.inner_def]
    have hy : regShift r (expUnitary v t) y =ᵐ[sphereMeasure r]
        y ∘ mulLeft r (expUnitary v t)⁻¹ :=
      Lp.coeFn_compMeasurePreserving y (measurePreserving_mulLeft r (expUnitary v t)⁻¹)
    refine integral_congr_ae ?_
    filter_upwards [hy] with A hA
    rw [hA]
    rfl
  rw [he]
  exact hg.integral_prod_right'.measurable

theorem measurable_shiftMatE (n s : ℕ) (D : Mat r) (C : PolarControl r) (t : ℝ) :
    Measurable (fun v : UnitVec r => shiftMatE r n s D C (expUnitary v t)) := by
  let X := EIndex r n s D C
  have hc : Continuous (fun f : X → X → ℂ => (Matrix.of f : CMatrix (EIndex r n s D C))) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  refine hc.measurable.comp (f := fun v => fun i j => shiftMatE r n s D C (expUnitary v t) i j) ?_
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact measurable_shift_entry (bE r n s D C i).1 (bE r n s D C j).1 t

end MeasurableShift

open scoped Matrix.Norms.L2Operator

theorem measurable_genProjE (n s : ℕ) (D : Mat r) (C : PolarControl r) (k : ℤ) :
    Measurable (fun v : UnitVec r => genProjE r n s D C v k) := by
  have hsm (z : ℂ) (f : UnitVec r → CMatrix (EIndex r n s D C)) (hf : Measurable f) :
      Measurable (fun v => z • f v) := hf.const_smul z
  unfold genProjE
  apply hsm
  apply Finset.measurable_fun_sum
  intro l _
  apply hsm
  exact measurable_shiftMatE n s D C _

theorem measurable_genProjE_le (n s : ℕ) (D : Mat r) (C : PolarControl r) (a : ℝ) :
    Measurable (fun v : UnitVec r => genProjE_le r n s D C v a) := by
  unfold genProjE_le
  exact Finset.measurable_fun_sum _ fun k _ => measurable_genProjE n s D C k

theorem genProjE_le_bounds (n s : ℕ) (D : Mat r) (C : PolarControl r) (v : UnitVec r) (a : ℝ) :
    0 ≤ genProjE_le r n s D C v a ∧ genProjE_le r n s D C v a ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun k _ => (genProjE_pos D C v k).nonneg
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun k _ _ => (genProjE_pos D C v k).nonneg)).trans_eq (sum_genProjE D C v)

theorem integrable_genProjE_le (hr : 0 < r) (n s : ℕ) (D : Mat r) (C : PolarControl r) (a : ℝ) :
    Integrable (fun v => genProjE_le r n s D C v a) (haarVec r) := by
  have := isProbabilityMeasure_haarVec hr
  refine Integrable.of_bound (measurable_genProjE_le n s D C a).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun v => ?_)
  obtain ⟨h0,h1⟩ := genProjE_le_bounds n s D C v a
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ h0).mpr h1

theorem genProjE_le_equivariant (n s : ℕ) (D : Mat r) (C : PolarControl r)
    (v : UnitVec r) (U : Matrix.unitaryGroup (Fin r) ℂ) (a : ℝ) :
    shiftMatE r n s D C U * genProjE_le r n s D C v a =
      genProjE_le r n s D C (unitVecMul U v) a * shiftMatE r n s D C U := by
  unfold genProjE_le
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold genProjE
  rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← shiftMatE_mul, ← shiftMatE_mul,
    ← expUnitary_conj, mul_assoc _ U⁻¹ U, inv_mul_cancel, mul_one]

private theorem commute_average {X : Type} [Fintype X] [DecidableEq X]
    (T : UnitVec r → CMatrix X) (L : CMatrix X) (U : Matrix.unitaryGroup (Fin r) ℂ)
    (hT : Integrable T (haarVec r)) (hm : Measurable T)
    (hc : ∀ v, L * T v = T (unitVecMul U v) * L) :
    Commute (∫ v, T v ∂haarVec r) L := by
  have hp : MeasurePreserving (unitVecMul U) (haarVec r) (haarVec r) := measurePreserving_haarVec_unitary U
  have he : ∫ v, T (unitVecMul U v) ∂haarVec r = ∫ v, T v ∂haarVec r := by
    rw [← integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable, hp.map_eq]
  have hi : Integrable (fun v => T (unitVecMul U v)) (haarVec r) :=
    hp.integrable_comp_of_integrable hT
  symm
  change L * (∫ v, T v ∂haarVec r) = (∫ v, T v ∂haarVec r) * L
  rw [← integral_const_mul_of_integrable hT]
  exact (integral_congr_ae (Filter.Eventually.of_forall hc)).trans (by
    rw [integral_mul_const_of_integrable hi, he])

/-- The Haar average belongs to the commutant of the occupied shift. -/
theorem tailAverage_commute_shift (hr : 0 < r) (s h : ℕ) (D : Mat r) (C : PolarControl r)
    (a : ℝ) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    Commute (tailAverage s h D C a) (occupiedShift s h D C U).1 := by
  exact commute_average (fun v => genProjE_le r (s+h) s D C v (a*h))
    (shiftMatE r (s+h) s D C U) U (integrable_genProjE_le hr _ _ _ _ _)
    (measurable_genProjE_le _ _ _ _ _) (fun v => genProjE_le_equivariant _ _ _ _ v _ _)

/-- Every invariant block reduces the averaged test. -/
theorem tailAverage_commute (hr : 0 < r) (s h : ℕ) (D : Mat r) (C : PolarControl r)
    (a : ℝ) (P : CMatrix (EIndex r (s+h) s D C))
    (hc : ∀ U, Commute P (occupiedShift s h D C U).1) :
    Commute P (tailAverage s h D C a) := by
  have hT := integrable_genProjE_le hr (s+h) s D C (a*h)
  unfold tailAverage
  rw [Commute, SemiconjBy, ← integral_const_mul_of_integrable hT,
    ← integral_mul_const_of_integrable hT]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  exact Commute.sum_right _ _ _ fun k _ => Commute.smul_right
    (Commute.sum_right _ _ _ fun l _ => (hc _).smul_right _) _

theorem tailAverage_nonneg (s h : ℕ) (D : Mat r) (C : PolarControl r) (a : ℝ) :
    0 ≤ tailAverage s h D C a :=
  integral_nonneg (fun v => (genProjE_le_bounds _ _ _ _ v _).1)

end

end Decoupling.Achievability
