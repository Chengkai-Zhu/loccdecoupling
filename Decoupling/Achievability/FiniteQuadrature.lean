import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic

/-!
# Exact finite quadrature with support constraints

For a finite family of continuous complex observables on a compact set, one
finite convex combination matches their integrals simultaneously. The support
constraint may be an almost-sure identity on the original probability space.
-/

open MeasureTheory Set

namespace Decoupling.Achievability

private theorem compact_hull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  let mix (m : ℕ) (p : (Fin m → ℝ) × (Fin m → E)) := ∑ i, p.1 i • p.2 i
  let W (m : ℕ) := {w : Fin m → ℝ | 0 ≤ w ∧ ∑ i, w i = 1}
  have hwc (m : ℕ) : IsCompact (W m) := by
    refine (isCompact_Icc (a := (0 : Fin m → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_id).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)
    · intro w hw
      exact ⟨hw.1, fun i ↦ (Finset.single_le_sum (fun j _ ↦ hw.1 j)
        (Finset.mem_univ i)).trans_eq hw.2⟩
  let A (m : ℕ) := W m ×ˢ Set.univ.pi (fun _ : Fin m ↦ S)
  have hc (m : ℕ) : IsCompact (mix m '' A m) := by
    apply ((hwc m).prod (isCompact_univ_pi fun _ ↦ hS)).image
    exact continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp continuous_fst).smul
      ((continuous_apply i).comp continuous_snd)
  let k := Module.finrank ℝ E + 2
  have he : convexHull ℝ S = ⋃ m ∈ Finset.range k, mix m '' A m := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨ι, _, y, w, hy, ha, hw, ho, he⟩ := eq_pos_convex_span_of_mem_convexHull hz
      have hc' : Fintype.card ι ≤ Module.finrank ℝ E + 1 :=
        ha.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let e := (Fintype.equivFin ι).symm
      have hm : Fintype.card ι ∈ Finset.range k := Finset.mem_range.mpr (Nat.lt_succ_of_le hc')
      refine mem_iUnion₂.mpr ⟨_, hm, (w ∘ e, y ∘ e), ⟨⟨fun i ↦ (hw (e i)).le, ?_⟩,
        fun i _ ↦ hy ⟨e i, rfl⟩⟩, ?_⟩
      · exact (Fintype.sum_equiv e _ w fun _ ↦ rfl).trans ho
      · exact (Fintype.sum_equiv e _ (fun i ↦ w i • y i) fun _ ↦ rfl).trans he
    · intro z hz
      obtain ⟨m, _, ⟨w, y⟩, ⟨⟨hw, ho⟩, hy⟩, rfl⟩ := mem_iUnion₂.mp hz
      exact Convex.sum_mem (convex_convexHull ℝ S) (fun i _ ↦ hw i) ho
        (fun i _ ↦ subset_convexHull ℝ S (hy i (mem_univ i)))
  rw [he]
  exact Set.Finite.isCompact_biUnion (Finset.finite_toSet _) (fun m _ ↦ hc m)

/-- Positive-weight quadrature on a compact set containing almost all samples.
Real convexity matches real and imaginary parts with the same weights. -/
theorem exists_finite_quadrature {Ω X ι : Type} [MeasurableSpace Ω] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → X) (hu : AEMeasurable u μ)
    {K : Set X} (hK : IsCompact K) (hs : ∀ᵐ x ∂μ, u x ∈ K)
    (f : X → ι → ℂ) (hf : Continuous f) :
    ∃ (M : ℕ) (y : Fin M → K) (w : Fin M → ℝ), (∀ l, 0 < w l) ∧ ∑ l, w l = 1 ∧
      ∀ i, ∑ l, w l • f (y l) i = ∫ x, f (u x) i ∂μ := by
  let g := f ∘ u
  have hi : Integrable g μ := by
    obtain ⟨B, hb⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
    refine Integrable.of_bound (hf.measurable.comp_aemeasurable hu).aestronglyMeasurable B ?_
    exact hs.mono fun x hx ↦ hb (u x) hx
  have hm : (∫ x, g x ∂μ) ∈ convexHull ℝ (f '' K) :=
    (convex_convexHull ℝ _).integral_mem (compact_hull (hK.image hf)).isClosed
      (hs.mono fun x hx ↦ subset_convexHull ℝ _ ⟨u x, hx, rfl⟩) hi
  obtain ⟨J, _, z, w, hz, _, hw, ho, he⟩ := eq_pos_convex_span_of_mem_convexHull hm
  choose y hy hfy using fun j ↦ hz (mem_range_self j)
  let e := (Fintype.equivFin J).symm
  refine ⟨_, fun l ↦ ⟨y (e l), hy (e l)⟩, w ∘ e, fun l ↦ hw (e l),
    (Fintype.sum_equiv e _ w fun _ ↦ rfl).trans ho, fun i ↦ ?_⟩
  have hp := congrFun he i
  rw [Finset.sum_apply] at hp
  let L : (ι → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj i
  refine (Fintype.sum_equiv e _ (fun j ↦ (w j • z j) i) ?_).trans
    (hp.trans (L.integral_comp_comm hi).symm)
  intro l
  simp only [Function.comp_apply, hfy, Pi.smul_apply]

end Decoupling.Achievability
