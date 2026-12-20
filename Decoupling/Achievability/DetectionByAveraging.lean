import Decoupling.Achievability.Universal
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Detection by averaging, the failure tail and the joint Haar law

The comparison holds for all lengths and every polar control. The estimate
on the occupied state only needs the prescribed marginal of the retained
sites and a strictly positive least eigenvalue on the compressed support.

The second part proves the joint Dirichlet law used in the manuscript.
The operator estimate above it needs only the cap measure from HaarCap.
-/

open QIT QIT.TensorPower Decoupling.Representation
open scoped MatrixOrder ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Decoupling.Achievability
noncomputable section

variable {r s h : ℕ}

/-- Equation sm:eq:detect with the exact spherical cap constant. -/
theorem detectionByAveraging (hr : 2 ≤ r) (s h : ℕ) (D : Mat r) (C : PolarControl r)
    {a : ℝ} (ha : 0 ≤ a) (hra : r*a ≤ 1) :
    ((1/2:ℝ)*(a/2)^(r-1)) • (1 - occupiedProjection s h D C) ≤ tailAverage s h D C a := by
  obtain ⟨m,⟨B⟩⟩ := occupiedTailBlocks_nonempty hr s h D C a (by
    intro P hp hi hn hf hc hir
    obtain ⟨σ,hσ,⟨W⟩⟩ := badBlockWeights hr s h D C P hp hi hn hf hc hir
    exact ⟨σ,hσ,W.witness,W.witness_eq⟩)
  rw [← B.resolution]
  exact tail_detect B.witness ha hra B.block B.nonneg
    (fun v => genProjE_le r (s+h) s D C v (a*h)) B.good_nonneg B.schur

theorem detect_leastEigenvalue (hr : 2 ≤ r) (s h : ℕ) (ρ : State (Fin r))
    (hp : 0 < stateLeastEigenvalue ρ (by omega)) (C : PolarControl r) :
    let p := stateLeastEigenvalue ρ (by omega)
    ((1/2:ℝ)*(p/4)^(r-1)) • (1 - occupiedProjection s h (psdSqrt ρ.matrix) C) ≤
      tailAverage s h (psdSqrt ρ.matrix) C (p/2) := by
  let p := stateLeastEigenvalue ρ (by omega)
  have hr' : 0 < r := by omega
  have hle := p_le_one_div_r hr' (psdSqrt ρ.matrix) (psdSqrt_pos _)
    (by rw [psdSqrt_mul_self_of_posSemidef ρ.pos, ρ.trace_eq_one]) p hp
    (sqrt_smul_one_le_psdSqrt_state_matrix ρ hr' hp)
  rw [le_div_iff₀ (by positivity)] at hle
  have hpr : (r:ℝ) * (p/2) ≤ 1 := by nlinarith
  have hd := detectionByAveraging hr s h (psdSqrt ρ.matrix) C (by positivity) hpr
  rw [show p/2/2 = p/4 by ring] at hd
  exact hd

theorem detectsFailure (hr : 2 ≤ r) (ρ : State (Fin r))
    (hp : 0 < stateLeastEigenvalue ρ (by omega)) (C : PolarControl r) :
    DetectsFailure hr ρ C :=
  fun s h _ _ _ => detect_leastEigenvalue hr s h ρ hp C

/-- The tail estimate with constants independent of s, h, the reference,
the extension and the polar control. Here n = s+h, so 1 ≤ h < n. -/
theorem occupiedFailure_exp_le {R : Type} [Fintype R] [DecidableEq R]
    (hr : 2 ≤ r) (hh : 1 ≤ h) (hs : 1 ≤ s) (ρ : State (Fin r))
    (hp : 0 < stateLeastEigenvalue ρ (by omega)) (C : PolarControl r)
    (ω : State (Word r s × R)) (hω : ω.marginalA.matrix = tensorPowMatrixPi ρ.matrix s) :
    let p := stateLeastEigenvalue ρ (by omega)
    occupiedFailure h (psdSqrt ρ.matrix) C ω ≤
      tailPrefactor r p * Real.exp (-(p^3 * (h:ℝ)^2 / (4096 * ((s+h:ℕ):ℝ)))) :=
  tail_controlled_of_detect hr hh hs ρ hp C ω hω _ (detect_leastEigenvalue hr s h ρ hp C)

/-- Uniform constants for the failure probability. The constants precede
all length, control and extension choices. -/
theorem occupiedFailure_uniform (hr : 2 ≤ r) (ρ : State (Fin r))
    (hp : 0 < stateLeastEigenvalue ρ (by omega)) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ s h : ℕ, 1 ≤ s → 1 ≤ h →
      ∀ (C : PolarControl r) (R : Type) [Fintype R] [DecidableEq R]
        (ω : State (Word r s × R)), ω.marginalA.matrix = tensorPowMatrixPi ρ.matrix s →
        occupiedFailure h (psdSqrt ρ.matrix) C ω ≤
          A * Real.exp (-c * (h:ℝ)^2 / ((s+h:ℕ):ℝ)) := by
  let p := stateLeastEigenvalue ρ (by omega)
  refine ⟨tailPrefactor r p, p^3/4096, tailPrefactor_pos r hp, ?_, ?_⟩
  · unfold p
    positivity
  intro s h hs hh C R _ _ ω hω
  have he : -(p^3/4096) * (h:ℝ)^2 / ((s+h:ℕ):ℝ) =
      -(p^3 * (h:ℝ)^2 / (4096 * ((s+h:ℕ):ℝ))) := by ring
  rw [he]
  exact occupiedFailure_exp_le hr hh hs ρ hp C ω hω

end
end Decoupling.Achievability

open MeasureTheory Metric Set
open scoped ENNReal Pointwise

namespace Decoupling.Achievability
noncomputable section

/-!
## Squared complex coordinates and Lebesgue measure

A disk of squared radius `t` has area `πt`. Applying this identity in all
coordinates sends volume to a constant multiple of Lebesgue measure on
the positive orthant. The constant is explicit even in dimension zero.
-/

private def splitRealImag (r : ℕ) :
    EuclideanSpace ℂ (Fin r) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) where
  toFun z := WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ (z i).re), WithLp.toLp 2 (fun i ↦ (z i).im))
  invFun p := WithLp.toLp 2 (fun i ↦ ⟨p.ofLp.1 i, p.ofLp.2 i⟩)
  map_add' x y := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;> ext i <;> simp
  map_smul' c x := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;> ext i <;> simp
  left_inv z := by ext i; rfl
  right_inv p := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;> ext i <;> rfl
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Real.norm_eq_abs, ← pow_two]

/-- Complex Euclidean volume agrees with the product of planar volumes. -/
theorem volume_preserving_complex_ofLp (r : ℕ) :
    MeasurePreserving (@WithLp.ofLp 2 (Fin r → ℂ)) volume volume := by
  have h₁ := (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin r))
    (EuclideanSpace ℝ (Fin r))).comp (splitRealImag r).measurePreserving
  have h₂ := ((PiLp.volume_preserving_ofLp (Fin r)).prod
    (PiLp.volume_preserving_ofLp (Fin r))).comp h₁
  have h₃ := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin r)).symm.comp h₂
  exact (volume_preserving_pi (fun _ : Fin r ↦
    Complex.volume_preserving_equiv_real_prod.symm)).comp h₃

private lemma area_sqNorm (t : ℝ) :
    (Measure.map (fun z : ℂ ↦ ‖z‖ ^ 2) volume) (Iio t) =
      ENNReal.ofReal Real.pi * ENNReal.ofReal t := by
  have h : (fun z : ℂ ↦ ‖z‖ ^ 2) ⁻¹' Iio t = ball 0 (Real.sqrt t) := by
    ext z
    simp only [mem_preimage, mem_Iio, mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg z)]
  rw [Measure.map_apply (by fun_prop) measurableSet_Iio, h, Complex.volume_ball,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), mul_comm, ← NNReal.coe_real_pi,
    ENNReal.ofReal_coe_nnreal]
  rcases le_total 0 t with ht | ht
  · rw [Real.sq_sqrt ht]
  · simp [Real.sqrt_eq_zero_of_nonpos ht, ENNReal.ofReal_of_nonpos ht]

/-- The squared radius of planar volume has constant density on the half-line. -/
theorem volume_map_complex_sqNorm :
    Measure.map (fun z : ℂ ↦ ‖z‖ ^ 2) volume =
      ENNReal.ofReal Real.pi • (volume : Measure ℝ).restrict (Ici 0) := by
  have h (t : ℝ) :
      (ENNReal.ofReal Real.pi • (volume : Measure ℝ).restrict (Ici 0)) (Iio t) =
        ENNReal.ofReal Real.pi * ENNReal.ofReal t := by
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iio,
      Iio_inter_Ici, Real.volume_Ico, sub_zero]
  apply Measure.ext_of_Ico'
  · intro a b _
    refine ne_top_of_le_ne_top ?_ (measure_mono Ico_subset_Iio_self)
    rw [area_sqNorm]
    finiteness
  intro a b hab
  have hsub := Iio_subset_Iio hab.le
  rw [← Iio_sdiff_Iio, measure_sdiff hsub nullMeasurableSet_Iio,
    measure_sdiff hsub nullMeasurableSet_Iio, area_sqNorm, area_sqNorm, h, h]
  · rw [h]
    finiteness
  · rw [area_sqNorm]
    finiteness

/-- The joint pushforward of complex Euclidean volume by the squared moduli. -/
theorem volume_map_sqNorm (r : ℕ) :
    Measure.map (fun z : EuclideanSpace ℂ (Fin r) ↦ fun i ↦ ‖z i‖ ^ 2) volume =
      (ENNReal.ofReal Real.pi ^ r) •
        (volume : Measure (Fin r → ℝ)).restrict {x | ∀ i, 0 ≤ x i} := by
  let f := fun z : ℂ ↦ ‖z‖ ^ 2
  have hf : Measurable f := by unfold f; fun_prop
  have hp := volume_preserving_complex_ofLp r
  have hm : Measurable (fun x : Fin r → ℂ ↦ fun i ↦ f (x i)) :=
    Measurable.of_eval fun i ↦ hf.comp (measurable_pi_apply i)
  have hh : {x : Fin r → ℝ | ∀ i, 0 ≤ x i} = univ.pi (fun _ ↦ Ici 0) := by
    ext x
    simp [Pi.le_def]
  have hs : SigmaFinite (Measure.map f volume) := by
    unfold f
    rw [volume_map_complex_sqNorm, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    change SigmaFinite (NNReal.pi • (volume : Measure ℝ).restrict (Ici 0))
    infer_instance
  change Measure.map ((fun x : Fin r → ℂ ↦ fun i ↦ f (x i)) ∘ WithLp.ofLp) volume = _
  rw [← Measure.map_map hm hp.measurable, hp.map_eq, volume_pi, volume_pi,
    Measure.pi_map_pi (f := fun _ ↦ f) (fun _ ↦ hf.aemeasurable), hh, Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [f, volume_map_complex_sqNorm, Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-!
## Spherical coordinates from a truncated cone

For the squared moduli of the first coordinates, the direction of a point
sampled from the unit ball has the same law as a Haar unit vector. The
exceptional point at the origin has zero volume.
-/

private lemma cone_sqNorm {n : ℕ} (S : Set (Fin n → ℝ)) :
    volume (Ioo (0 : ℝ) 1 • (Subtype.val ''
      ((fun v : UnitVec (n+1) ↦ fun i : Fin n ↦ ‖v.1 i.castSucc‖ ^ 2) ⁻¹' S))) =
      volume (((fun z : EuclideanSpace ℂ (Fin (n+1)) ↦ fun i : Fin n ↦
        ‖z i.castSucc‖ ^ 2 / ∑ j, ‖z j‖ ^ 2) ⁻¹' S) ∩ ball 0 1) := by
  apply measure_congr
  filter_upwards [show ∀ᵐ z : EuclideanSpace ℂ (Fin (n+1)) ∂volume, z ≠ 0 from
    ae_iff.mpr (by simp)] with z hz
  apply propext
  simp only [Set.mem_inter_iff, Set.mem_preimage, Metric.mem_ball, dist_zero_right,
    ← PiLp.norm_sq_eq_of_L2]
  constructor
  · rintro ⟨t, ht, _, ⟨v, hv, rfl⟩, rfl⟩
    have he : ‖t • v.val‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, mem_sphere_zero_iff_norm.mp v.2, mul_one]
    rw [he]
    refine ⟨?_, ht.2⟩
    have eq : (fun i : Fin n ↦ ‖(t • v.val) i.castSucc‖ ^ 2 / t ^ 2) =
        (fun i : Fin n ↦ ‖v.val i.castSucc‖ ^ 2) := by
      funext i
      change ‖t • (v.val i.castSucc)‖ ^ 2 / t ^ 2 = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, mul_pow,
        mul_div_cancel_left₀ _ (pow_ne_zero _ ht.1.ne')]
    rw [eq]
    exact hv
  · rintro ⟨hzS, hlt⟩
    have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hmem : ‖z‖⁻¹ • z ∈ sphere (0 : EuclideanSpace ℂ (Fin (n+1))) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp,
        inv_mul_cancel₀ hp.ne']
    refine ⟨‖z‖, ⟨hp, hlt⟩, _, ⟨⟨_, hmem⟩, ?_, rfl⟩, smul_inv_smul₀ hp.ne' z⟩
    change (fun i : Fin n ↦ ‖(‖z‖⁻¹ • z) i.castSucc‖ ^ 2) ∈ S
    have eq : (fun i : Fin n ↦ ‖(‖z‖⁻¹ • z) i.castSucc‖ ^ 2) =
        (fun i : Fin n ↦ ‖z i.castSucc‖ ^ 2 / ‖z‖ ^ 2) := by
      funext i
      change ‖‖z‖⁻¹ • (z i.castSucc)‖ ^ 2 = _
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp, mul_pow, inv_pow,
        mul_comm, div_eq_mul_inv]
    rw [eq]
    exact hzS

/-- Project the first `n` squared moduli to a simplex chart via the unit ball. -/
theorem haarVec_map_cone (n : ℕ) :
    ∃ c : ℝ≥0∞, Measure.map (fun v : UnitVec (n+1) ↦ fun i : Fin n ↦ ‖v.1 i.castSucc‖ ^ 2)
      (haarVec (n+1)) = c • Measure.map
        (fun z : EuclideanSpace ℂ (Fin (n+1)) ↦ fun i : Fin n ↦
          ‖z i.castSucc‖ ^ 2 / ∑ j, ‖z j‖ ^ 2) (volume.restrict (ball 0 1)) := by
  refine ⟨((volume : Measure (EuclideanSpace ℂ (Fin (n+1)))).toSphere univ)⁻¹ *
    ↑(Module.finrank ℝ (EuclideanSpace ℂ (Fin (n+1)))), ?_⟩
  have hm : Measurable (fun v : UnitVec (n+1) ↦ fun i : Fin n ↦ ‖v.1 i.castSucc‖ ^ 2) :=
    (by fun_prop : Continuous _).measurable
  have hg : Measurable (fun z : EuclideanSpace ℂ (Fin (n+1)) ↦ fun i : Fin n ↦
      ‖z i.castSucc‖ ^ 2 / ∑ j, ‖z j‖ ^ 2) := by fun_prop
  ext S hS
  rw [Measure.map_apply hm hS, haarVec, Measure.smul_apply, smul_eq_mul,
    Measure.toSphere_apply' volume (hm hS), cone_sqNorm, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply hg hS, Measure.restrict_apply (hg hS), mul_assoc]

/-!
## Normalizing Lebesgue volume on the positive simplex

Changing the last coordinate to the sum of the coordinates preserves volume.
At a fixed positive sum `t`, the slice is a dilation by `t` of the coordinate
simplex. The slice at zero has measure zero in the outer integral.
-/

private theorem volume_preserving_sumCoordinates (n : ℕ) :
    MeasurePreserving
      (fun x : Fin (n+1) → ℝ ↦ (∑ i, x i, fun i : Fin n ↦ x i.castSucc))
      volume (volume.prod volume) := by
  have hsplit : MeasurePreserving
      (fun x : Fin (n+1) → ℝ ↦ (x (Fin.last n), fun i : Fin n ↦ x i.castSucc))
      volume (volume.prod volume) := by
    have h := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) (Fin.last n)
    rw [MeasurableEquiv.piFinSuccAbove_apply, Measure.volume_eq_prod] at h
    exact h.congr (by fun_prop) (ae_of_all _ fun x ↦ by
      change (x (Fin.last n), (Fin.last n).removeNth x) = _
      rw [Fin.removeNth_last]
      rfl)
  have hshift : MeasurePreserving
      (fun p : (Fin n → ℝ) × ℝ ↦ (p.1, (∑ i, p.1 i) + p.2))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product
      (g := fun x : Fin n → ℝ ↦ fun t : ℝ ↦ (∑ i, x i) + t)
      (by unfold Function.uncurry; fun_prop)
      (ae_of_all _ fun x ↦ (measurePreserving_add_left volume (∑ i, x i)).map_eq)
  refine (Measure.measurePreserving_swap.comp
    (hshift.comp (Measure.measurePreserving_swap.comp hsplit))).congr (by fun_prop) ?_
  refine ae_of_all _ fun x ↦ ?_
  change _ = (∑ i, x i, fun i : Fin n ↦ x i.castSucc)
  rw [Fin.sum_univ_castSucc x]
  rfl

private def simplexSection {n : ℕ} (S : Set (Fin n → ℝ)) : Set (ℝ × (Fin n → ℝ)) :=
  {p | (fun i ↦ p.2 i / p.1) ∈ S ∧ ((∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i ≤ p.1) ∧ p.1 < 1}

private theorem simplexSection_measurable {n : ℕ} {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    MeasurableSet (simplexSection S) := by
  have h : MeasurableSet {p : ℝ × (Fin n → ℝ) | ∀ i, 0 ≤ p.2 i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (by fun_prop)
  exact (hS.preimage (show Measurable (fun p : ℝ × (Fin n → ℝ) ↦ fun i ↦ p.2 i / p.1)
    by fun_prop)).inter ((h.inter (measurableSet_le (by fun_prop) measurable_fst)).inter
      (measurableSet_lt measurable_fst measurable_const))

private theorem simplexSection_slice {n : ℕ} (S : Set (Fin n → ℝ)) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    Prod.mk t ⁻¹' simplexSection S =
      t • (S ∩ {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}) := by
  obtain ⟨ht, hu⟩ := ht
  ext x
  rw [mem_smul_set]
  constructor
  · rintro ⟨hs, ⟨hx, hsum⟩, _⟩
    refine ⟨fun i ↦ x i / t, ⟨hs, fun i ↦ div_nonneg (hx i) ht.le, ?_⟩, ?_⟩
    · rw [← Finset.sum_div, div_le_iff₀ ht, one_mul]
      exact hsum
    · ext i
      exact mul_div_cancel₀ _ ht.ne'
  · rintro ⟨y, ⟨hs, hy, hsum⟩, rfl⟩
    refine ⟨?_, ⟨fun i ↦ mul_nonneg ht.le (hy i), ?_⟩, hu⟩
    · simpa only [Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ ht.ne'] using hs
    · change ∑ i, t * y i ≤ t
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right ht.le hsum

private theorem volume_simplexSection {n : ℕ} {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    (volume.prod volume) (simplexSection S) =
      (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ n)) *
        volume (S ∩ {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}) := by
  rw [Measure.prod_apply (simplexSection_measurable hS), ← lintegral_mul_const _ (by fun_prop),
    ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr_ae
  filter_upwards [volume.ae_ne (0 : ℝ)] with t ht
  by_cases h : t ∈ Ioo (0 : ℝ) 1
  · rw [simplexSection_slice S h, Set.indicator_of_mem h, Measure.addHaar_smul,
      Module.finrank_pi, Fintype.card_fin, abs_of_nonneg (pow_nonneg h.1.le n)]
  · have he : Prod.mk t ⁻¹' simplexSection S = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨_, ⟨hx, hsum⟩, hu⟩
      exact h ⟨lt_of_le_of_ne ((Finset.sum_nonneg fun i _ ↦ hx i).trans hsum) ht.symm, hu⟩
    rw [he, measure_empty, Set.indicator_of_notMem h]

private theorem simplexSlice_integral (n : ℕ) :
    (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ n)) = (↑(n+1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hi : IntegrableOn (fun t : ℝ ↦ t ^ n) (Ioc 0 1) volume :=
    (continuous_id.pow n).integrableOn_Ioc
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] (fun t ↦ t ^ n) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact pow_nonneg ht.1.le n
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow, one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, one_div,
    ENNReal.ofReal_inv_of_pos (by positivity), ← Nat.cast_succ, ENNReal.ofReal_natCast]

/-- Dividing the coordinates of the positive volume simplex by their sum gives
constant density in the first `n` barycentric coordinates. -/
theorem volume_map_normalizedSimplex (n : ℕ) :
    Measure.map (fun x : Fin (n+1) → ℝ ↦ fun i : Fin n ↦ x i.castSucc / ∑ j, x j)
        (volume.restrict {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i < 1}) =
      (↑(n+1 : ℕ) : ℝ≥0∞)⁻¹ • (volume : Measure (Fin n → ℝ)).restrict
        {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} := by
  have hm : Measurable (fun x : Fin (n+1) → ℝ ↦ fun i : Fin n ↦ x i.castSucc / ∑ j, x j) :=
    by fun_prop
  ext S hS
  rw [Measure.map_apply hm hS, Measure.restrict_apply (hm hS), Measure.smul_apply,
    Measure.restrict_apply hS, smul_eq_mul, ← simplexSlice_integral,
    ← restrict_Ioo_eq_restrict_Ioc, ← volume_simplexSection hS,
    ← (volume_preserving_sumCoordinates n).measure_preimage
      (simplexSection_measurable hS).nullMeasurableSet]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, simplexSection,
    Fin.forall_fin_succ', Fin.sum_univ_castSucc, le_add_iff_nonneg_right]

/-- The coordinate simplex has volume 1/n!. Apply the same slicing formula
to the whole space. Changing the top face from open to closed adds no volume. -/
theorem volume_coordinateSimplex (n : ℕ) :
    (volume : Measure (Fin n → ℝ)) {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} =
      (↑(n.factorial) : ℝ≥0∞)⁻¹ := by
  induction n with
  | zero => simp [volume_pi]
  | succ n ih =>
    have hb : ∀ᵐ x : Fin (n+1) → ℝ ∂volume, ∑ i, x i ≠ 1 := by
      have h := volume_preserving_sumCoordinates n
      have hp : (volume.prod (volume : Measure (Fin n → ℝ))) ({(1 : ℝ)} ×ˢ univ) = 0 := by
        rw [Measure.prod_prod, measure_singleton, zero_mul]
      rw [← h.measure_preimage
        ((measurableSet_singleton _).prod .univ).nullMeasurableSet] at hp
      rw [ae_iff, ← hp]
      congr 1
      ext x
      simp
    have hm : Measurable (fun x : Fin (n+1) → ℝ ↦ fun i : Fin n ↦ x i.castSucc / ∑ j, x j) :=
      by fun_prop
    have h := congrArg (fun μ : Measure (Fin n → ℝ) ↦ μ univ)
      (volume_map_normalizedSimplex n)
    rw [Measure.map_apply hm .univ, preimage_univ, Measure.restrict_apply_univ,
      Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, ih] at h
    rw [Nat.factorial_succ, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by positivity))
      (Or.inl (by finiteness)), ← h]
    apply measure_congr
    filter_upwards [hb] with x hx
    exact propext (and_congr_right fun _ ↦ ⟨fun hle ↦ lt_of_le_of_ne hle hx, le_of_lt⟩)

/-!
## Joint law of the squared coordinates of a complex Haar vector

We use the first n barycentric coordinates as a chart on the probability
simplex in dimension n+1. Ordinary Lebesgue measure in this chart has
constant density after normalization. The last coordinate is recovered
exactly, so the pushforward formula also determines all joint events.
-/

private theorem ball_sqNorm_map (r : ℕ) :
    Measure.map (fun z : EuclideanSpace ℂ (Fin r) ↦ fun i ↦ ‖z i‖ ^ 2)
      (volume.restrict (ball 0 1)) =
      (ENNReal.ofReal Real.pi ^ r) • (volume : Measure (Fin r → ℝ)).restrict
        {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i < 1} := by
  let f := fun z : EuclideanSpace ℂ (Fin r) ↦ fun i ↦ ‖z i‖ ^ 2
  let S := {x : Fin r → ℝ | ∑ i, x i < 1}
  have hs : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  have hf : Measurable f := by unfold f; fun_prop
  have he : ball 0 1 = f ⁻¹' S := by
    ext z
    simp only [mem_ball, dist_zero_right, mem_preimage, S, f, mem_ofPred_eq,
      ← EuclideanSpace.norm_sq_eq]
    constructor <;> intro hz <;> nlinarith [norm_nonneg z]
  rw [he, ← Measure.restrict_map hf hs, volume_map_sqNorm, Measure.restrict_smul,
    Measure.restrict_restrict hs, inter_comm]
  rfl

private theorem haarVec_chart_proportional (n : ℕ) :
    ∃ c : ℝ≥0∞, Measure.map (fun v : UnitVec (n+1) ↦ fun i : Fin n ↦ ‖v.1 i.castSucc‖ ^ 2)
      (haarVec (n+1)) = c •
        (volume : Measure (Fin n → ℝ)).restrict {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} := by
  obtain ⟨c,hc⟩ := haarVec_map_cone n
  have hd := volume_map_normalizedSimplex n
  have hf : Measurable (fun z : EuclideanSpace ℂ (Fin (n+1)) ↦ fun i ↦ ‖z i‖ ^ 2) := by
    fun_prop
  have hg : Measurable (fun x : Fin (n+1) → ℝ ↦ fun i : Fin n ↦ x i.castSucc / ∑ j, x j) :=
    by fun_prop
  refine ⟨c * (ENNReal.ofReal Real.pi ^ (n+1) * (↑(n+1 : ℕ) : ℝ≥0∞)⁻¹), ?_⟩
  rw [hc]
  change c • Measure.map ((fun x : Fin (n+1) → ℝ ↦
    fun i : Fin n ↦ x i.castSucc / ∑ j, x j) ∘
    (fun z : EuclideanSpace ℂ (Fin (n+1)) ↦ fun i ↦ ‖z i‖ ^ 2))
      (volume.restrict (ball 0 1)) = _
  rw [← Measure.map_map hg hf, ball_sqNorm_map, Measure.map_smul, hd, smul_smul, smul_smul,
    mul_assoc]
  exact hg.aemeasurable

/-- The first n squared moduli have density n! on the solid coordinate
simplex and zero density off it, including the case n = 0. -/
theorem haarVec_sqNorm_chart (n : ℕ) :
    Measure.map (fun v : UnitVec (n+1) ↦ fun i : Fin n ↦ ‖v.1 i.castSucc‖ ^ 2)
      (haarVec (n+1)) = (n.factorial : ℝ≥0∞) •
        (volume : Measure (Fin n → ℝ)).restrict {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} := by
  obtain ⟨c,hc⟩ := haarVec_chart_proportional n
  have : IsProbabilityMeasure (haarVec (n+1)) := isProbabilityMeasure_haarVec (by omega)
  have hm : Measurable (fun v : UnitVec (n+1) ↦ fun i : Fin n ↦ ‖v.1 i.castSucc‖ ^ 2) :=
    (by fun_prop : Continuous _).measurable
  have h := congrArg (fun μ : Measure (Fin n → ℝ) ↦ μ univ) hc
  dsimp only at h
  rw [Measure.map_apply hm .univ, preimage_univ, measure_univ, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ, volume_coordinateSimplex] at h
  have he := congrArg (· * (n.factorial : ℝ≥0∞)) h
  rw [one_mul, ENNReal.inv_mul_cancel_right
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (ENNReal.natCast_ne_top _)] at he
  rw [hc, he]

/-- Recover the missing barycentric coordinate of a point in the simplex chart. -/
def completeSimplex {n : ℕ} (x : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.snoc x (1 - ∑ i, x i)

theorem measurable_completeSimplex (n : ℕ) :
    Measurable (@completeSimplex n) := by
  refine Measurable.of_eval fun i ↦ ?_
  induction i using Fin.lastCases with
  | last => simp only [completeSimplex, Fin.snoc_last]; fun_prop
  | cast i => simp only [completeSimplex, Fin.snoc_castSucc]; fun_prop

theorem completeSimplex_sqNorm {n : ℕ} (v : UnitVec (n+1)) :
    completeSimplex (fun i : Fin n ↦ ‖v.1 i.castSucc‖ ^ 2) = fun i ↦ ‖v.1 i‖ ^ 2 := by
  have h : ∑ i, ‖v.1 i‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, mem_sphere_zero_iff_norm.mp v.property, one_pow]
  rw [Fin.sum_univ_castSucc] at h
  funext i
  induction i using Fin.lastCases with
  | last => simp only [completeSimplex, Fin.snoc_last]; linarith
  | cast i => simp only [completeSimplex, Fin.snoc_castSucc]

/-- The Dirichlet law with every shape parameter equal to one, in all
n+1 barycentric coordinates. The chart uses n-dimensional Lebesgue measure. -/
def uniformDirichlet (n : ℕ) : Measure (Fin (n+1) → ℝ) :=
  Measure.map completeSimplex ((n.factorial : ℝ≥0∞) •
    (volume : Measure (Fin n → ℝ)).restrict {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1})

/-- The squared moduli of a complex Haar unit vector are jointly uniform
on the probability simplex. This is an equality of Borel measures. -/
theorem haarVec_sqNorm_dirichlet (n : ℕ) :
    Measure.map (fun v : UnitVec (n+1) ↦ fun i ↦ ‖v.1 i‖ ^ 2) (haarVec (n+1)) =
      uniformDirichlet n := by
  have hm : Measurable (fun v : UnitVec (n+1) ↦ fun i : Fin n ↦ ‖v.1 i.castSucc‖ ^ 2) :=
    (by fun_prop : Continuous _).measurable
  rw [uniformDirichlet, ← haarVec_sqNorm_chart, Measure.map_map (measurable_completeSimplex n) hm]
  exact congrArg (fun f ↦ Measure.map f (haarVec (n+1)))
    (funext fun v ↦ (completeSimplex_sqNorm v).symm)

theorem uniformDirichlet_probability (n : ℕ) : IsProbabilityMeasure (uniformDirichlet n) := by
  have : IsProbabilityMeasure (haarVec (n+1)) := isProbabilityMeasure_haarVec (by omega)
  rw [← haarVec_sqNorm_dirichlet]
  have hm : Measurable (fun v : UnitVec (n+1) ↦ fun i ↦ ‖v.1 i‖ ^ 2) :=
    (by fun_prop : Continuous _).measurable
  exact ⟨by rw [Measure.map_apply hm .univ, preimage_univ, measure_univ]⟩

/-- The joint law lives on the probability simplex, including its last coordinate. -/
theorem uniformDirichlet_simplex (n : ℕ) :
    ∀ᵐ x ∂uniformDirichlet n, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := by
  rw [← haarVec_sqNorm_dirichlet]
  have hm : Measurable (fun v : UnitVec (n+1) ↦ fun i ↦ ‖v.1 i‖ ^ 2) :=
    (by fun_prop : Continuous _).measurable
  refine (ae_map_iff hm.aemeasurable ?_).mpr ?_
  · rw [Set.ofPred_and, Set.ofPred_forall]
    exact (MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const
      (measurable_pi_apply i)).inter (measurableSet_eq_fun (by fun_prop) measurable_const)
  · refine ae_of_all _ fun v ↦ ⟨fun i ↦ sq_nonneg _, ?_⟩
    rw [← EuclideanSpace.norm_sq_eq, mem_sphere_zero_iff_norm.mp v.property, one_pow]

/-- A Borel event can involve every coordinate at once. Its probability is
n! times the volume of its preimage in the coordinate simplex. -/
theorem haarVec_sqNorm_event {n : ℕ} {S : Set (Fin (n+1) → ℝ)} (hS : MeasurableSet S) :
    haarVec (n+1) {v | (fun i ↦ ‖v.1 i‖ ^ 2) ∈ S} =
      (n.factorial : ℝ≥0∞) * volume (completeSimplex ⁻¹' S ∩
        {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}) := by
  have hm : Measurable (fun v : UnitVec (n+1) ↦ fun i ↦ ‖v.1 i‖ ^ 2) :=
    (by fun_prop : Continuous _).measurable
  change haarVec (n+1) ((fun v : UnitVec (n+1) ↦ fun i ↦ ‖v.1 i‖ ^ 2) ⁻¹' S) = _
  rw [← Measure.map_apply hm hS,
    haarVec_sqNorm_dirichlet, uniformDirichlet, Measure.map_apply (measurable_completeSimplex n) hS,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (measurable_completeSimplex n hS)]

end
end Decoupling.Achievability
