import Decoupling.Achievability.DetectionByAveraging

open QIT Decoupling.Representation
open scoped MatrixOrder ComplexOrder

namespace Decoupling.Achievability

/-- For r = 3 and p = 1/3, the cap has measure 1/144. -/
example : (haarVec 3 {v : UnitVec 3 | 1 - ‖v.1.ofLp 2‖ ^ 2 ≤ (1/3)/4}).toReal = 1/144 := by
  have hc := haarVec_cap (r := 3) (by decide) (b := (1/3)/4) (by norm_num) (by norm_num)
  norm_num at hc ⊢
  simpa using hc

/-- At the same parameters the failure projection has coefficient 1/288. -/
example (s h : ℕ) (D : Mat 3) (C : PolarControl 3) :
    (1/288:ℝ) • (1 - occupiedProjection s h D C) ≤ tailAverage s h D C (1/6) := by
  have hd := detectionByAveraging (by decide) s h D C (a := 1/6) (by norm_num) (by norm_num)
  norm_num at hd
  exact hd

example (s h : ℕ) (D : Mat 2) (C : PolarControl 2) :
    (1/16:ℝ) • (1 - occupiedProjection s h D C) ≤ tailAverage s h D C (1/4) := by
  have hd := detectionByAveraging (by decide) s h D C (a := 1/4) (by norm_num) (by norm_num)
  norm_num at hd
  exact hd

#print axioms detectionByAveraging
#print axioms detect_leastEigenvalue
#print axioms detectsFailure
#print axioms occupiedFailure_exp_le
#print axioms occupiedFailure_uniform

/-! Joint Dirichlet law, including a two-coordinate probability on the triangle. -/

open MeasureTheory Set
open scoped ENNReal

example : Measure.map (fun z : EuclideanSpace ℂ (Fin 0) ↦ fun i ↦ ‖z i‖ ^ 2) volume =
    (volume : Measure (Fin 0 → ℝ)) := by
  rw [volume_map_sqNorm]
  simp

example :
    (Measure.map (fun z : ℂ ↦ ‖z‖ ^ 2) volume) (Iio 1) = ENNReal.ofReal Real.pi := by
  rw [volume_map_complex_sqNorm, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Iio, Iio_inter_Ici, Real.volume_Ico]
  simp

example :
    (Measure.map (fun z : EuclideanSpace ℂ (Fin 2) ↦ fun i ↦ ‖z i‖ ^ 2) volume)
      (univ.pi (fun _ ↦ Ico (0 : ℝ) 1)) = ENNReal.ofReal Real.pi ^ 2 := by
  have h : univ.pi (fun _ : Fin 2 ↦ Ico (0 : ℝ) 1) ⊆
      {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i} := fun _ hx i ↦ (hx i (mem_univ i)).1
  rw [volume_map_sqNorm, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico),
    inter_eq_self_of_subset_left h, volume_pi_pi]
  simp [Real.volume_Ico]

example : (volume : Measure (Fin 0 → ℝ)) {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} = 1 := by
  rw [volume_coordinateSimplex]
  norm_num

example : (volume : Measure (Fin 2 → ℝ)) {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} = 2⁻¹ := by
  rw [volume_coordinateSimplex]
  norm_num [Nat.factorial]

example : (volume : Measure (Fin 3 → ℝ)) {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} = 6⁻¹ := by
  rw [volume_coordinateSimplex]
  norm_num [Nat.factorial]

example :
    Measure.map (fun v : UnitVec 2 ↦ fun i : Fin 1 ↦ ‖v.1 i.castSucc‖ ^ 2) (haarVec 2) =
      (volume : Measure (Fin 1 → ℝ)).restrict {x | x 0 ∈ Icc (0 : ℝ) 1} := by
  simpa [Fin.forall_fin_one, Fin.sum_univ_one, Set.mem_Icc] using haarVec_sqNorm_chart 1

example : Measure.map (fun v : UnitVec 1 ↦ fun i ↦ ‖v.1 i‖ ^ 2) (haarVec 1) =
    uniformDirichlet 0 := haarVec_sqNorm_dirichlet 0

example {S : Set (Fin 3 → ℝ)} (hS : MeasurableSet S) :
    haarVec 3 {v | (fun i ↦ ‖v.1 i‖ ^ 2) ∈ S} =
      2 * volume (completeSimplex ⁻¹' S ∩
        {x : Fin 2 → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}) := by
  simpa [Nat.factorial] using haarVec_sqNorm_event (n := 2) hS

/-- Both of the first two squared moduli are at most 1/4 with probability 1/8. -/
example : haarVec 3 {v | ‖v.1 0‖ ^ 2 ≤ 1/4 ∧ ‖v.1 1‖ ^ 2 ≤ 1/4} = 1/8 := by
  let S := (univ : Set (Fin 2)).pi (fun _ ↦ Icc (0 : ℝ) (1/4))
  have hs : MeasurableSet S := MeasurableSet.univ_pi (fun _ ↦ measurableSet_Icc)
  have hsub : S ⊆ {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} := by
    intro x hx
    refine ⟨fun i ↦ (hx i (mem_univ i)).1, ?_⟩
    rw [Fin.sum_univ_two]
    exact (add_le_add (hx 0 (mem_univ _)).2 (hx 1 (mem_univ _)).2).trans (by norm_num)
  have hm : Measurable (fun v : UnitVec 3 ↦ fun i : Fin 2 ↦ ‖v.1 i.castSucc‖ ^ 2) :=
    (by fun_prop : Continuous _).measurable
  have he : {v : UnitVec 3 | ‖v.1 0‖ ^ 2 ≤ 1/4 ∧ ‖v.1 1‖ ^ 2 ≤ 1/4} =
      (fun v : UnitVec 3 ↦ fun i : Fin 2 ↦ ‖v.1 i.castSucc‖ ^ 2) ⁻¹' S := by
    ext v
    simp [S, Pi.le_def, Fin.forall_fin_two]
  rw [he, ← Measure.map_apply hm hs, haarVec_sqNorm_chart, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply hs, inter_eq_self_of_subset_left hsub]
  unfold S
  rw [volume_pi_pi]
  norm_num [Real.volume_Icc, Nat.factorial, ENNReal.ofReal_div_of_pos]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num

#print axioms volume_preserving_complex_ofLp
#print axioms volume_map_complex_sqNorm
#print axioms volume_map_sqNorm
#print axioms haarVec_map_cone
#print axioms volume_map_normalizedSimplex
#print axioms volume_coordinateSimplex
#print axioms haarVec_sqNorm_chart
#print axioms completeSimplex
#print axioms measurable_completeSimplex
#print axioms completeSimplex_sqNorm
#print axioms uniformDirichlet
#print axioms haarVec_sqNorm_dirichlet
#print axioms uniformDirichlet_probability
#print axioms uniformDirichlet_simplex
#print axioms haarVec_sqNorm_event

end Decoupling.Achievability
