import Decoupling.Achievability.OccupiedRegister
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Counterexample to equal dimensions of the occupied register spaces

This module formalizes the counterexample of task T4b of the A3–A5 design:
for `r = 2`, `n = 0`, `s = 1` and the canonical polar control
`sphereControl_polarControl 2`, the occupied spaces `F` and `E` have different
dimensions, so the transport matrix `Wmat` cannot satisfy `Wmat * Wmatᴴ = 1`.

Contents.

* §1 Compactness of the unitary group in the Frobenius topology of the matrix
  sphere, the positive compact `unitaryPositiveCompacts r`, the normalized Haar
  measure `unitaryHaar r`, and `isProbabilityMeasure_unitaryHaar`.
* §2 The register vector at `n = 0` is the constant `1`; the collective shift
  fixes it, and `finrank_regF_two_zero` shows `dim F = 1`.
* §3 `sphereControl_diagonal_independent`: the two diagonal entries of the
  canonical polar factor are linearly independent in `L²(sphereMeasure 2)`.
* §4 `two_le_finrank_regE_two_zero_one` (`dim E ≥ 2`), the strict inequality
  `finrank_regF_lt_finrank_regE`, and the failure of the converse isometry
  `Wmat_mul_conjTranspose_ne_one_two_zero_one`.
-/

open scoped Matrix.Norms.Frobenius MatrixOrder BigOperators ComplexOrder Matrix
  InnerProductSpace

open Decoupling.Representation MeasureTheory Metric Set QIT

namespace Decoupling.Achievability

noncomputable section

/-! ## §1 The unitary group and its Haar measure -/

/-- The unitary group is compact in the Frobenius norm topology of `Mat r`.
The proof is the closedness of `{U | U * Uᴴ = 1}` and the Frobenius bound
`‖U‖² = ∑_{i,j} |U_{ij}|² = r`. -/
private lemma unitaryGroup_isCompact_frobenius (r : ℕ) [Nonempty (Fin r)] :
    IsCompact {U : Mat r | U ∈ Matrix.unitaryGroup (Fin r) ℂ} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have hset : {U : Mat r | U ∈ Matrix.unitaryGroup (Fin r) ℂ} = {U | U * Uᴴ = 1} := by
      ext U
      exact Matrix.mem_unitaryGroup_iff
    rw [hset]
    exact isClosed_eq (by fun_prop) continuous_const
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨(r : ℝ), ?_⟩
    intro U hU
    have hsq : ‖U‖ ^ 2 ≤ (r : ℝ) ^ 2 := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
      simp only [Real.rpow_two]
      calc
        (∑ i, ∑ j, ‖U i j‖ ^ 2) ≤ ∑ _i : Fin r, ∑ _j : Fin r, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          have he := entry_norm_bound_of_unitary hU i j
          nlinarith [norm_nonneg (U i j)]
        _ = (r : ℝ) ^ 2 := by simp; ring
    have hr : (0 : ℝ) ≤ r := by positivity
    nlinarith [norm_nonneg U]

/-- The positive compact set which is the whole unitary group, in the Frobenius
topology. -/
noncomputable def unitaryPositiveCompacts (r : ℕ) [Nonempty (Fin r)] :
    TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin r) ℂ) :=
  letI : CompactSpace (Matrix.unitaryGroup (Fin r) ℂ) :=
    isCompact_iff_compactSpace.mp (unitaryGroup_isCompact_frobenius r)
  ⟨⟨Set.univ, isCompact_univ⟩, ⟨1, by simp⟩⟩

/-- The normalized Haar measure on the unitary group. -/
noncomputable def unitaryHaar (r : ℕ) [Nonempty (Fin r)] :
    MeasureTheory.Measure (Matrix.unitaryGroup (Fin r) ℂ) :=
  MeasureTheory.Measure.haarMeasure (unitaryPositiveCompacts r)

/-- The Haar measure `unitaryHaar r` is a probability measure. -/
instance isProbabilityMeasure_unitaryHaar (r : ℕ) [Nonempty (Fin r)] :
    MeasureTheory.IsProbabilityMeasure (unitaryHaar r) where
  measure_univ := by
    change MeasureTheory.Measure.haarMeasure (unitaryPositiveCompacts r)
      (unitaryPositiveCompacts r) = 1
    exact MeasureTheory.Measure.haarMeasure_self

/-! ## §2 The dimension of `F` at `n = 0` -/

/-- At `n = 0` the register vector is the constant `1`. -/
private lemma regVec_two_zero_eq_one (D : Mat 2) :
    regVec 2 0 D =ᵐ[sphereMeasure 2] fun _ : MatSphere 2 => (1 : ℂ) := by
  have h : regVec 2 0 D =ᵐ[sphereMeasure 2] regFun 2 0 D :=
    MemLp.coeFn_toLp (memLp_regFun 2 0 D)
  filter_upwards [h] with A hA
  rw [hA]
  unfold regFun
  simp [symDim]

/-- The constant function `1` on the sphere is not almost everywhere zero. -/
private lemma not_ae_one_eq_zero :
    ¬ ((fun _ : MatSphere 2 => (1 : ℂ)) =ᵐ[sphereMeasure 2] 0) := by
  intro h
  have : IsProbabilityMeasure (sphereMeasure 2) :=
    isProbabilityMeasure_sphereMeasure (by norm_num)
  have hnull : sphereMeasure 2
      {A : MatSphere 2 | ¬ (fun _ : MatSphere 2 => (1 : ℂ)) A = (0 : MatSphere 2 → ℂ) A} = 0 :=
    ae_iff.mp h
  have hset : {A : MatSphere 2 |
      ¬ (fun _ : MatSphere 2 => (1 : ℂ)) A = (0 : MatSphere 2 → ℂ) A} = Set.univ := by
    ext A
    simp
  rw [hset, measure_univ] at hnull
  exact one_ne_zero hnull

/-- The register vector at `n = 0` is nonzero. -/
private lemma regVec_two_zero_ne_zero (D : Mat 2) : regVec 2 0 D ≠ 0 := by
  intro h0
  apply not_ae_one_eq_zero
  have hz : regVec 2 0 D =ᵐ[sphereMeasure 2] (0 : MatSphere 2 → ℂ) := by
    rw [h0]
    exact Lp.coeFn_zero ℂ 2 (sphereMeasure 2)
  exact (regVec_two_zero_eq_one D).symm.trans hz

/-- Every collective shift fixes the register vector at `n = 0`. -/
private lemma regShift_two_zero_regVec (D : Mat 2) (V : Matrix.unitaryGroup (Fin 2) ℂ) :
    regShift 2 V (regVec 2 0 D) = regVec 2 0 D := by
  apply Lp.ext
  have hshift := coeFn_regShift_regVec 2 0 D V
  have hfun : regFun 2 0 D = fun _ : MatSphere 2 => (1 : ℂ) := by
    funext A
    unfold regFun
    simp [symDim]
  filter_upwards [hshift, regVec_two_zero_eq_one D] with A hA hB
  rw [hA, hfun]
  exact hB.symm

/-- At `n = 0`, `F` is the span of the single vector `regVec 2 0 D`. -/
private lemma regF_two_zero_eq_span (D : Mat 2) :
    regF 2 0 D = Submodule.span ℂ ({regVec 2 0 D} : Set (Register 2)) := by
  apply le_antisymm
  · rw [regF]
    refine Submodule.span_le.mpr ?_
    rintro u ⟨V, rfl⟩
    dsimp only
    rw [regShift_two_zero_regVec D V]
    exact Submodule.subset_span (by simp)
  · refine Submodule.span_le.mpr ?_
    intro u hu
    rw [Set.mem_singleton_iff] at hu
    rw [hu]
    exact regVec_mem_regF 2 0 D

/-- At `n = 0`, `F` is the one-dimensional span of the constant vector. -/
theorem finrank_regF_two_zero (D : Mat 2) :
    Module.finrank ℂ (regF 2 0 D) = 1 := by
  rw [regF_two_zero_eq_span]
  exact finrank_span_singleton (regVec_two_zero_ne_zero D)

/-! ## §3 Independence of the two diagonal entries of the polar factor -/

private def diagZMat : Mat 2 := !![1, 0; 0, -1]
private def swapXMat : Mat 2 := !![0, 1; 1, 0]
private def rotJMat : Mat 2 := !![0, -1; 1, 0]

private lemma diagZMat_mem_unitary : diagZMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagZMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma swapXMat_mem_unitary : swapXMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapXMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma rotJMat_mem_unitary : rotJMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotJMat, Matrix.mul_apply, Fin.sum_univ_two]

private def diagZUnitary : Matrix.unitaryGroup (Fin 2) ℂ := ⟨diagZMat, diagZMat_mem_unitary⟩
private def swapXUnitary : Matrix.unitaryGroup (Fin 2) ℂ := ⟨swapXMat, swapXMat_mem_unitary⟩
private def rotJUnitary : Matrix.unitaryGroup (Fin 2) ℂ := ⟨rotJMat, rotJMat_mem_unitary⟩

private lemma diagZUnitary_mul_zero_zero (x : Mat 2) :
    ((diagZUnitary : Mat 2) * x) 0 0 = x 0 0 := by
  simp [diagZUnitary, diagZMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma diagZUnitary_mul_one_one (x : Mat 2) :
    ((diagZUnitary : Mat 2) * x) 1 1 = - x 1 1 := by
  simp [diagZUnitary, diagZMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma swapXUnitary_mul_zero_zero (x : Mat 2) :
    ((swapXUnitary : Mat 2) * x) 0 0 = x 1 0 := by
  simp [swapXUnitary, swapXMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma swapXUnitary_mul_one_one (x : Mat 2) :
    ((swapXUnitary : Mat 2) * x) 1 1 = x 0 1 := by
  simp [swapXUnitary, swapXMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma rotJUnitary_mul_zero_zero (x : Mat 2) :
    ((rotJUnitary : Mat 2) * x) 0 0 = - x 1 0 := by
  simp [rotJUnitary, rotJMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma rotJUnitary_mul_one_one (x : Mat 2) :
    ((rotJUnitary : Mat 2) * x) 1 1 = x 0 1 := by
  simp [rotJUnitary, rotJMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- If a diagonal linear functional of the control vanishes almost everywhere,
left multiplication by a fixed unitary `W` gives the corresponding functional
of `W * control` almost everywhere, by equivariance and invariance of the
sphere measure under left multiplication. -/
private lemma ae_diag_mul_of_unitary (C : PolarControl 2) (c₀ c₁ : ℂ)
    (hdiag : (fun A : MatSphere 2 =>
      c₀ * ((C.control A : Mat 2) 0 0) + c₁ * ((C.control A : Mat 2) 1 1)) =ᵐ[sphereMeasure 2] 0)
    (W : Matrix.unitaryGroup (Fin 2) ℂ) :
    (fun A : MatSphere 2 =>
      c₀ * (((W : Mat 2) * (C.control A : Mat 2)) 0 0) +
      c₁ * (((W : Mat 2) * (C.control A : Mat 2)) 1 1)) =ᵐ[sphereMeasure 2] 0 := by
  let V : Matrix.unitaryGroup (Fin 2) ℂ := W⁻¹
  have hcomp : (fun A : MatSphere 2 =>
      c₀ * ((C.control (mulLeft 2 V⁻¹ A) : Mat 2) 0 0) +
      c₁ * ((C.control (mulLeft 2 V⁻¹ A) : Mat 2) 1 1)) =ᵐ[sphereMeasure 2] 0 := by
    have hpull := (measurePreserving_mulLeft 2 V⁻¹).quasiMeasurePreserving.ae_eq_comp hdiag
    filter_upwards [hpull] with A hA
    simpa [Function.comp_def] using hA
  filter_upwards [hcomp, C.hequiv V] with A hA hEq
  have hVW : V⁻¹ = W := by simp [V]
  have heq' : (C.control (mulLeft 2 V⁻¹ A) : Mat 2) =
      (W : Mat 2) * (C.control A : Mat 2) := by
    have := congrArg (fun U : Matrix.unitaryGroup (Fin 2) ℂ => (U : Mat 2)) hEq
    simpa [hVW] using this
  rwa [heq'] at hA

/-- The two diagonal entries of the canonical polar factor are linearly
independent in `L²(sphereMeasure 2)`: no nonzero linear combination vanishes
almost everywhere. -/
theorem sphereControl_diagonal_independent (c₀ c₁ : ℂ)
    (h : (fun A : MatSphere 2 =>
      c₀ * mulEntry 2 1 (sphereControl_polarControl 2) (fun _ : Fin 1 => (0 : Fin 2))
        (fun _ : Fin 1 => (0 : Fin 2)) A +
      c₁ * mulEntry 2 1 (sphereControl_polarControl 2) (fun _ : Fin 1 => (1 : Fin 2))
        (fun _ : Fin 1 => (1 : Fin 2)) A) =ᵐ[sphereMeasure 2] 0) :
    c₀ = 0 ∧ c₁ = 0 := by
  let C : PolarControl 2 := sphereControl_polarControl 2
  have hdiag : (fun A : MatSphere 2 =>
      c₀ * ((C.control A : Mat 2) 0 0) + c₁ * ((C.control A : Mat 2) 1 1)) =ᵐ[sphereMeasure 2] 0 := by
    filter_upwards [h] with A hA
    simpa [C, mulEntry, Fin.prod_univ_one] using hA
  have hI := ae_diag_mul_of_unitary C c₀ c₁ hdiag 1
  have hZ := ae_diag_mul_of_unitary C c₀ c₁ hdiag diagZUnitary
  have hX := ae_diag_mul_of_unitary C c₀ c₁ hdiag swapXUnitary
  have hJ := ae_diag_mul_of_unitary C c₀ c₁ hdiag rotJUnitary
  have hfour : ∀ᵐ A ∂sphereMeasure 2,
      c₀ * ((C.control A : Mat 2) 0 0) = 0 ∧
      c₀ * ((C.control A : Mat 2) 1 0) = 0 ∧
      c₁ * ((C.control A : Mat 2) 0 1) = 0 ∧
      c₁ * ((C.control A : Mat 2) 1 1) = 0 := by
    filter_upwards [hI, hZ, hX, hJ] with A hI hZ hX hJ
    have hI' : c₀ * ((C.control A : Mat 2) 0 0) + c₁ * ((C.control A : Mat 2) 1 1) = 0 := by
      simpa only [Matrix.UnitaryGroup.one_val, Matrix.one_mul, Pi.zero_apply] using hI
    have hZ' : c₀ * ((C.control A : Mat 2) 0 0) - c₁ * ((C.control A : Mat 2) 1 1) = 0 := by
      have hZ0 := hZ
      rw [diagZUnitary_mul_zero_zero, diagZUnitary_mul_one_one] at hZ0
      simpa [Pi.zero_apply, sub_eq_add_neg] using hZ0
    have hX' : c₀ * ((C.control A : Mat 2) 1 0) + c₁ * ((C.control A : Mat 2) 0 1) = 0 := by
      have hX0 := hX
      rw [swapXUnitary_mul_zero_zero, swapXUnitary_mul_one_one] at hX0
      simpa [Pi.zero_apply] using hX0
    have hJ' : -(c₀ * ((C.control A : Mat 2) 1 0)) +
        c₁ * ((C.control A : Mat 2) 0 1) = 0 := by
      have hJ0 := hJ
      rw [rotJUnitary_mul_zero_zero, rotJUnitary_mul_one_one] at hJ0
      simpa [Pi.zero_apply] using hJ0
    have h00 : c₀ * ((C.control A : Mat 2) 0 0) = 0 := by
      have h2 : (2 : ℂ) * (c₀ * ((C.control A : Mat 2) 0 0)) = 0 := by
        linear_combination hI' + hZ'
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have h11 : c₁ * ((C.control A : Mat 2) 1 1) = 0 := by
      have h2 : (2 : ℂ) * (c₁ * ((C.control A : Mat 2) 1 1)) = 0 := by
        linear_combination hI' - hZ'
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have h10 : c₀ * ((C.control A : Mat 2) 1 0) = 0 := by
      have h2 : (2 : ℂ) * (c₀ * ((C.control A : Mat 2) 1 0)) = 0 := by
        linear_combination hX' - hJ'
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have h01 : c₁ * ((C.control A : Mat 2) 0 1) = 0 := by
      have h2 : (2 : ℂ) * (c₁ * ((C.control A : Mat 2) 0 1)) = 0 := by
        linear_combination hX' + hJ'
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    exact ⟨h00, h10, h01, h11⟩
  have h00_ae : ∀ᵐ A ∂sphereMeasure 2, c₀ * ((C.control A : Mat 2) 0 0) = 0 :=
    hfour.mono fun _ h => h.1
  have h10_ae : ∀ᵐ A ∂sphereMeasure 2, c₀ * ((C.control A : Mat 2) 1 0) = 0 :=
    hfour.mono fun _ h => h.2.1
  have h01_ae : ∀ᵐ A ∂sphereMeasure 2, c₁ * ((C.control A : Mat 2) 0 1) = 0 :=
    hfour.mono fun _ h => h.2.2.1
  have h11_ae : ∀ᵐ A ∂sphereMeasure 2, c₁ * ((C.control A : Mat 2) 1 1) = 0 :=
    hfour.mono fun _ h => h.2.2.2
  have hc₀ : c₀ = 0 := by
    by_contra hne
    apply not_ae_one_eq_zero
    filter_upwards [h00_ae, h10_ae] with A h00 h10
    have hx00 : ((C.control A : Mat 2) 0 0) = 0 := (mul_eq_zero.mp h00).resolve_left hne
    have hx10 : ((C.control A : Mat 2) 1 0) = 0 := (mul_eq_zero.mp h10).resolve_left hne
    have hmem : ((C.control A : Mat 2)) ∈ Matrix.unitaryGroup (Fin 2) ℂ := (C.control A).2
    have hunit : ((C.control A : Mat 2))ᴴ * ((C.control A : Mat 2)) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hmem)
    have hdiag : (((C.control A : Mat 2))ᴴ * ((C.control A : Mat 2))) 0 0 = 1 := by
      rw [hunit]
      simp
    rw [← hdiag]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hx00, hx10]
  have hc₁ : c₁ = 0 := by
    by_contra hne
    apply not_ae_one_eq_zero
    filter_upwards [h01_ae, h11_ae] with A h01 h11
    have hx01 : ((C.control A : Mat 2) 0 1) = 0 := (mul_eq_zero.mp h01).resolve_left hne
    have hx11 : ((C.control A : Mat 2) 1 1) = 0 := (mul_eq_zero.mp h11).resolve_left hne
    have hmem : ((C.control A : Mat 2)) ∈ Matrix.unitaryGroup (Fin 2) ℂ := (C.control A).2
    have hunit : ((C.control A : Mat 2))ᴴ * ((C.control A : Mat 2)) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hmem)
    have hdiag : (((C.control A : Mat 2))ᴴ * ((C.control A : Mat 2))) 1 1 = 1 := by
      rw [hunit]
      simp
    rw [← hdiag]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hx01, hx11]
  exact ⟨hc₀, hc₁⟩

/-! ## §4 The counterexample: `dim F < dim E` -/

/-- At `n = 0` and `s = 1`, the two diagonal control multipliers applied to
`regVec 2 0 D` are linearly independent, so `dim E ≥ 2`. -/
theorem two_le_finrank_regE_two_zero_one (D : Mat 2) :
    2 ≤ Module.finrank ℂ (regE 2 0 1 D (sphereControl_polarControl 2)) := by
  let C : PolarControl 2 := sphereControl_polarControl 2
  let e0 : Word 2 1 := fun _ : Fin 1 => (0 : Fin 2)
  let e1 : Word 2 1 := fun _ : Fin 1 => (1 : Fin 2)
  let m0 : MatSphere 2 → ℂ := mulEntry 2 1 C e0 e0
  let m1 : MatSphere 2 → ℂ := mulEntry 2 1 C e1 e1
  have hm0 : Measurable m0 := measurable_mulEntry 2 1 C e0 e0
  have hm1 : Measurable m1 := measurable_mulEntry 2 1 C e1 e1
  have hb0 : ∀ A, ‖m0 A‖ ≤ 1 := norm_mulEntry_le 2 1 C e0 e0
  have hb1 : ∀ A, ‖m1 A‖ ≤ 1 := norm_mulEntry_le 2 1 C e1 e1
  let f : Register 2 := regVec 2 0 D
  let v0 : Register 2 := regMul m0 hm0 1 hb0 f
  let v1 : Register 2 := regMul m1 hm1 1 hb1 f
  have hv0 : v0 ∈ regE 2 0 1 D C :=
    Submodule.subset_span ⟨e0, e0, f, regVec_mem_regF 2 0 D, rfl⟩
  have hv1 : v1 ∈ regE 2 0 1 D C :=
    Submodule.subset_span ⟨e1, e1, f, regVec_mem_regF 2 0 D, rfl⟩
  let w0 : regE 2 0 1 D C := ⟨v0, hv0⟩
  let w1 : regE 2 0 1 D C := ⟨v1, hv1⟩
  have hli : LinearIndependent ℂ ![w0, w1] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hval : (s • v0 + t • v1 : Register 2) = 0 := by
      have h := congrArg (fun u : regE 2 0 1 D C => (u : Register 2)) hst
      simpa [w0, w1] using h
    have hcomb : (s • v0 + t • v1 : Register 2) =ᵐ[sphereMeasure 2]
        fun A : MatSphere 2 => (s * m0 A + t * m1 A) * f A := by
      filter_upwards [Lp.coeFn_add (s • v0) (t • v1),
        Lp.coeFn_smul s v0, Lp.coeFn_smul t v1,
        coeFn_regMul m0 hm0 1 hb0 f, coeFn_regMul m1 hm1 1 hb1 f] with A hadd hs ht h0 h1
      rw [hadd, Pi.add_apply, hs, ht]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [h0, h1]
      ring
    have hfun : (fun A : MatSphere 2 => (s * m0 A + t * m1 A) * f A) =ᵐ[sphereMeasure 2] 0 := by
      have hz : (s • v0 + t • v1 : Register 2) =ᵐ[sphereMeasure 2] (0 : MatSphere 2 → ℂ) := by
        rw [hval]
        exact Lp.coeFn_zero ℂ 2 (sphereMeasure 2)
      exact hcomb.symm.trans hz
    have hmul : (fun A : MatSphere 2 => s * m0 A + t * m1 A) =ᵐ[sphereMeasure 2] 0 := by
      filter_upwards [hfun, regVec_two_zero_eq_one D] with A hA hf
      have hA' : (s * m0 A + t * m1 A) * f A = 0 := by
        simpa [Pi.zero_apply] using hA
      have hf' : f A = 1 := by
        simpa [f] using hf
      rw [hf'] at hA'
      simpa using hA'
    have hsin : (fun A : MatSphere 2 =>
        s * mulEntry 2 1 (sphereControl_polarControl 2) (fun _ : Fin 1 => (0 : Fin 2))
          (fun _ : Fin 1 => (0 : Fin 2)) A +
        t * mulEntry 2 1 (sphereControl_polarControl 2) (fun _ : Fin 1 => (1 : Fin 2))
          (fun _ : Fin 1 => (1 : Fin 2)) A) =ᵐ[sphereMeasure 2] 0 := by
      filter_upwards [hmul] with A hA
      simpa [C, m0, m1, e0, e1, Pi.zero_apply] using hA
    exact sphereControl_diagonal_independent s t hsin
  have hle := hli.fintype_card_le_finrank
  have hfin : 2 ≤ Module.finrank ℂ (regE 2 0 1 D C) := by
    simpa using hle
  simpa [C] using hfin

/-- The strict dimension inequality `dim F < dim E` at `n = 0`, `s = 1`. -/
theorem finrank_regF_lt_finrank_regE (D : Mat 2) :
    Module.finrank ℂ (regF 2 0 D) <
      Module.finrank ℂ (regE 2 0 1 D (sphereControl_polarControl 2)) := by
  have hF := finrank_regF_two_zero D
  have hE := two_le_finrank_regE_two_zero_one D
  omega

/-- The converse isometry `Wmat * Wmatᴴ = 1` fails at `n = 0`, `s = 1`. -/
theorem Wmat_mul_conjTranspose_ne_one_two_zero_one (D : Mat 2) :
    Wmat 2 0 1 D (sphereControl_polarControl 2) *
      (Wmat 2 0 1 D (sphereControl_polarControl 2))ᴴ ≠ 1 := by
  intro h
  have heq := (Wmat_mul_conjTranspose_iff_finrank_regE 2 0 1 D
    (sphereControl_polarControl 2)).mp h
  have hlt := finrank_regF_lt_finrank_regE D
  rw [heq] at hlt
  exact (lt_irrefl _ hlt)

end

end Decoupling.Achievability
