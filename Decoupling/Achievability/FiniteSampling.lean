import Decoupling.Achievability.FiniteQuadrature
import Decoupling.Achievability.PairCoordinates

/-!
# Sampling the input and occupied registers

Use the compact pair space for continuous representatives. At a singular
sphere point the selected polar unitary need only be measurable. All
pointwise equations between representatives are imposed on a closed set of
full measure before taking the quadrature.
-/

open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder Matrix InnerProductSpace
open Decoupling.Representation MeasureTheory Set QIT

namespace Decoupling.Achievability.FiniteSampling
noncomputable section

variable {r n s : ℕ}

/-- The measurable random variable in the compact pair space. -/
def sample (C : PolarControl r) (A : MatSphere r) : PairCompact r :=
  ⟨polarPair C.control A, polarPair_mem_pairCompact C A⟩

private theorem measurable_sample (C : PolarControl r) : Measurable (sample C) := by
  let _ : TopologicalSpace.PseudoMetrizableSpace (Mat r) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin r → Fin r → ℂ))
  let _ : SecondCountableTopology (Mat r) :=
    inferInstanceAs (SecondCountableTopology (Fin r → Fin r → ℂ))
  have ha := continuous_id.matrix_conjTranspose.measurable.comp C.hmeas
  have hb : Measurable (fun A : MatSphere r ↦ (C.control A : Mat r)ᴴ * A.1) :=
    (continuous_fst.matrix_mul continuous_snd).measurable.comp
      (ha.prodMk measurable_subtype_coe)
  exact (C.hmeas.prodMk hb).subtype_mk

/-- Continuous realization of an occupied-register vector. -/
def Represents (C : PolarControl r) (v : Register r) (f : PairCompact r → ℂ) : Prop :=
  Continuous f ∧ (fun A ↦ f (sample C A)) =ᵐ[sphereMeasure r] (v : MatSphere r → ℂ)

theorem represents_E (D : Mat r) (C : PolarControl r) (v : regE r n s D C) :
    ∃ f, Represents C v f := by
  obtain ⟨f, _, hc, _, he⟩ := exists_continuous_pair_representative D C _ v.property
  exact ⟨fun x ↦ f x.val, continuousOn_iff_continuous_domRestrict.mp hc, he⟩

theorem represents_F (D : Mat r) (C : PolarControl r) (v : regF r n D) :
    ∃ f, Represents C v f := by
  let α : Word r 0 := Fin.elim0
  have hm : regMul (mulEntry r 0 C α α) (measurable_mulEntry r 0 C α α) 1
      (norm_mulEntry_le r 0 C α α) v.val = v.val := by
    apply Lp.ext
    simpa only [mulEntry, Fintype.prod_empty, one_mul] using
      coeFn_regMul (mulEntry r 0 C α α) (measurable_mulEntry r 0 C α α) 1
        (norm_mulEntry_le r 0 C α α) v.val
  have hv : v.val ∈ regE r n 0 D C :=
    Submodule.subset_span ⟨α, α, v.val, v.property, hm.symm⟩
  exact represents_E D C ⟨v.val, hv⟩

theorem represents_sum {I : Type} [Fintype I] {C : PolarControl r}
    {v : I → Register r} {f : I → PairCompact r → ℂ}
    (hf : ∀ i, Represents C (v i) (f i)) (c : I → ℂ) :
    Represents C (∑ i, c i • v i) (fun y ↦ ∑ i, f i y * c i) := by
  refine ⟨continuous_finsetSum _ fun i _ ↦ (hf i).1.mul continuous_const, ?_⟩
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_fun_finsetSum Finset.univ
    (fun i ↦ c i • v i)).symm
  filter_upwards [Filter.eventually_all.mpr (fun i ↦ (hf i).2),
    Filter.eventually_all.mpr (fun i ↦ Lp.coeFn_smul (c i) (v i))] with A hA hB
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [hA i, hB i, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem represents_packet (D : Mat r) (C : PolarControl r)
    {f : FIndex r n D → PairCompact r → ℂ}
    (hf : ∀ i, Represents C (bF r n D i) (f i)) :
    Represents C (regVec r n D) (fun y ↦ ∑ i, f i y * fCoeff r n D i) := by
  have h := (bF r n D).sum_repr' (𝕜 := ℂ) ⟨regVec r n D, regVec_mem_regF r n D⟩
  have he : ∑ i, fCoeff r n D i • ((bF r n D i : regF r n D) : Register r) =
      regVec r n D := by
    simpa [fCoeff, Submodule.coe_inner] using congrArg (fun v : regF r n D ↦ v.val) h
  exact he ▸ represents_sum hf (fCoeff r n D)

/-- Pointwise multiplication in the chosen representatives holds almost everywhere. -/
theorem interpolation (D : Mat r) (C : PolarControl r)
    {f : FIndex r n D → PairCompact r → ℂ} {g : EIndex r n s D C → PairCompact r → ℂ}
    (hf : ∀ i, Represents C (bF r n D i) (f i))
    (hg : ∀ j, Represents C (bE r n s D C j) (g j))
    (α β : Word r s) (i : FIndex r n D) :
    ∀ᵐ A ∂sphereMeasure r, ∑ j, g j (sample C A) * Wmat r n s D C (j, α) (i, β) =
      mulEntry r s C α β A * f i (sample C A) := by
  let v := regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
    (norm_mulEntry_le r s C α β) (bF r n D i).val
  have hv : v ∈ regE r n s D C :=
    Submodule.subset_span ⟨α, β, _, (bF r n D i).property, rfl⟩
  let c (j : EIndex r n s D C) := Wmat r n s D C (j, α) (i, β)
  have he : ∑ j, c j • (bE r n s D C j).val = v := by
    have h := (bE r n s D C).sum_repr' (𝕜 := ℂ) ⟨v, hv⟩
    simpa [c, Wmat, v, Submodule.coe_inner] using
      congrArg (fun x : regE r n s D C ↦ x.val) h
  have he' := (represents_sum hg c).2
  rw [he] at he'
  filter_upwards [he', (hf i).2, coeFn_regMul (mulEntry r s C α β)
    (measurable_mulEntry r s C α β) 1 (norm_mulEntry_le r s C α β) (bF r n D i).val]
    with A hA hB hV
  exact hA.trans (hV.trans (congrArg (mulEntry r s C α β A * ·) hB.symm))

private theorem packet_weight (D : Mat r) (C : PolarControl r)
    {f : PairCompact r → ℂ} (hf : Represents C (regVec r n D) f) :
    ∀ᵐ A ∂sphereMeasure r, ‖f (sample C A)‖ ^ 2 = packetWeightReal n D A := by
  filter_upwards [hf.2, MemLp.coeFn_toLp (memLp_regFun r n D)] with A h1 h2
  change regVec r n D A = regFun r n D A at h2
  rw [h1, h2, regFun, norm_mul, mul_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), pow_right_comm]
  rfl

private theorem measurable_weight (n : ℕ) (D : Mat r) : Measurable (packetWeight n D) := by
  have h : Continuous (fun A : MatSphere r ↦ ((A.1)ᴴ * D).trace) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    exact (((matEntryCLM j i).continuous.comp continuous_subtype_val).star).mul continuous_const
  exact (continuous_const.mul ((h.norm.pow 2).pow n)).measurable.subtype_mk

/-- The norm-square and exponential moment are matched along with the Gram matrix. -/
theorem exists_sampling {I : Type} [Fintype I] (hr : 0 < r)
    (D : Mat r) (C : PolarControl r) {K : Set (PairCompact r)}
    (hK : IsClosed K) (hs : ∀ᵐ A ∂sphereMeasure r, sample C A ∈ K)
    {v : I → Register r} {f : I → PairCompact r → ℂ}
    (hf : ∀ i, Represents C (v i) (f i))
    {u : PairCompact r → ℂ} (hu : Represents C (regVec r n D) u)
    (L : PairCompact r → ℝ) (hL : Continuous L) :
    ∃ (M : ℕ) (y : Fin M → K) (w : Fin M → ℝ), (∀ l, 0 < w l) ∧
      (∀ i j, ∑ l, w l • (star (f i (y l)) * f j (y l)) = ⟪v i, v j⟫_ℂ) ∧
      (∑ l, w l * ‖u (y l)‖ ^ 2 = ∫ A, packetWeightReal n D A ∂sphereMeasure r) ∧
      ∑ l, w l * ‖u (y l)‖ ^ 2 * L (y l) = ∫ A, L (sample C A) ∂packetMeasure n D := by
  let _ : TopologicalSpace.PseudoMetrizableSpace (Mat r) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin r → Fin r → ℂ))
  let _ : SecondCountableTopology (Mat r) :=
    inferInstanceAs (SecondCountableTopology (Fin r → Fin r → ℂ))
  let _ : CompactSpace (PairCompact r) := isCompact_iff_compactSpace.mp (isCompact_pairCompact r)
  let _ := isProbabilityMeasure_sphereMeasure hr
  let F (x : PairCompact r) : (I × I) ⊕ Bool → ℂ
    | .inl ij => star (f ij.1 x) * f ij.2 x
    | .inr false => ↑(‖u x‖ ^ 2)
    | .inr true => ↑(‖u x‖ ^ 2 * L x)
  have hc : Continuous F := by
    apply continuous_pi
    rintro (⟨i, j⟩ | (_ | _))
    · exact (hf i).1.star.mul (hf j).1
    · exact Complex.continuous_ofReal.comp (hu.1.norm.pow 2)
    · exact Complex.continuous_ofReal.comp ((hu.1.norm.pow 2).mul hL)
  obtain ⟨M, y, w, hw, _, hq⟩ := exists_finite_quadrature (sphereMeasure r)
    (sample C) (measurable_sample C).aemeasurable hK.isCompact hs F hc
  refine ⟨M, y, w, hw, fun i j ↦ ?_, ?_, ?_⟩
  · refine (hq (.inl (i, j))).trans ?_
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hf i).2, (hf j).2] with A hi hj
    simp only [F, hi, hj, RCLike.inner_apply, starRingEnd_apply, mul_comm]
  · have he := hq (.inr false)
    simp only [F, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      integral_complex_ofReal, Complex.ofReal_inj] at he
    exact he.trans (integral_congr_ae (packet_weight D C hu))
  · have he := hq (.inr true)
    simp only [F, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      integral_complex_ofReal, Complex.ofReal_inj, ← mul_assoc] at he
    rw [packetMeasure, integral_withDensity_eq_integral_smul (measurable_weight n D)]
    refine he.trans (integral_congr_ae ?_)
    filter_upwards [packet_weight D C hu] with A h
    rw [h]
    rfl

end
end Decoupling.Achievability.FiniteSampling
