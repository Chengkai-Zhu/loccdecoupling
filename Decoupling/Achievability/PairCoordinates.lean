import Decoupling.Achievability.PolarControl
import Decoupling.Achievability.OccupiedRegister
import Mathlib.Analysis.Matrix.Order

/-!
# Pair coordinates on the compact unitary–positive space (T19)

Issue #18 interface, task T19 of the A3–A5 design (§2.6).  On the matrix sphere
`MatSphere r` the polar pair of a control `C` is

`polarPair C.control A = (x(A), Q(A))`,  `Q(A) = x(A)ᴴ A`,

which lies in the compact set

`PairCompact r = { (x, Q) : x ∈ U(r), Q ⪰ 0, ‖Q‖_F = 1 }`

because `A = x Q` (`polarPair_mul_eq`), `Q ⪰ 0` (`polar_factor_posSemidef`) and
`‖Q‖ = ‖xᴴ A‖ = ‖A‖ = 1`.  The main declarations are:

* `PairCompact`, `isCompact_pairCompact`: compactness of the pair space, using
  the compactness of the unitary group and of the Frobenius unit sphere;
* `pairMeasure`, `isProbabilityMeasure_pairMeasure`, `integral_pairMeasure`: the
  pushforward of `sphereMeasure r` along `polarPair C.control` is a probability
  measure and transfers integrals to the sphere;
* `exists_continuous_pair_representative`: every register vector in `regE`
  admits a representative that is continuous (and bounded) on `PairCompact r`,
  built as a finite sum of products of the multiplier polynomial in the first
  coordinate and the register polynomial evaluated at `x Q` in the pair
  coordinates.  In particular the representative is a polynomial expression in
  `(x, Q)` because `A = x Q` holds for every sphere point.

What stays in #18.  This file provides only the interface of pair coordinates.
It does **not** deliver the basis of `D = F + E`, the Carathéodory step on the
vector of integrals, the finite decoder, or the continuity of the particular
functions `Re(ū_i u_j)`, `Im(ū_i u_j)` and `|f|² exp[n p_* Δ(x)²/16]`
(which follow from the representative above, `continuous_phaseDistance` and the
compactness of `PairCompact r`, but are statements of issue #18).  The
concentration bound in pair coordinates is already #12's
`concentration_modulo_phase`.
-/

open scoped Matrix.Norms.Frobenius MatrixOrder BigOperators ComplexOrder Matrix
  InnerProductSpace

open Decoupling.Representation MeasureTheory Metric Set QIT QIT.TensorPower

namespace Decoupling.Achievability

noncomputable section

/-! ## The compact pair space -/

/-- The compact pair space `G × {Q ⪰ 0, ‖Q‖_F = 1}` of unitary and positive
semidefinite matrices of Frobenius norm one. -/
def PairCompact (r : ℕ) : Set (Mat r × Mat r) :=
  {xQ | xQ.1 ∈ Matrix.unitaryGroup (Fin r) ℂ ∧ xQ.2.PosSemidef ∧ ‖xQ.2‖ = 1}

private lemma frobenius_norm_sq_eq_sum' {r : ℕ} (A : Mat r) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two]

private lemma unitaryGroup_isCompact_pair {r : ℕ} :
    IsCompact {U : Mat r | U ∈ Matrix.unitaryGroup (Fin r) ℂ} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have hset : {U : Mat r | U ∈ Matrix.unitaryGroup (Fin r) ℂ} =
        {U | U * Uᴴ = 1} := by
      ext U
      exact Matrix.mem_unitaryGroup_iff
    rw [hset]
    exact isClosed_eq (by fun_prop) continuous_const
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨(r : ℝ), ?_⟩
    intro U hU
    have hsq : ‖U‖ ^ 2 ≤ (r : ℝ) ^ 2 := by
      rw [frobenius_norm_sq_eq_sum']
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

/-- The pair space is compact: product of the compact unitary group and the
compact intersection of the positive semidefinite cone with the unit sphere. -/
theorem isCompact_pairCompact (r : ℕ) : IsCompact (PairCompact r) := by
  have hU : IsCompact {U : Mat r | U ∈ Matrix.unitaryGroup (Fin r) ℂ} :=
    unitaryGroup_isCompact_pair
  have hQ : IsCompact {Q : Mat r | Q.PosSemidef ∧ ‖Q‖ = 1} := by
    have hsphere : IsCompact (sphere (0 : Mat r) 1) := isCompact_sphere 0 1
    have hclosed : IsClosed {Q : Mat r | Q.PosSemidef ∧ ‖Q‖ = 1} := by
      have h1 : IsClosed {Q : Mat r | Q.PosSemidef} := Matrix.posSemidef_is_closed
      have h2 : IsClosed {Q : Mat r | ‖Q‖ = 1} :=
        isClosed_eq continuous_norm continuous_const
      exact h1.inter h2
    refine hsphere.of_isClosed_subset hclosed ?_
    intro Q hQ
    rw [mem_sphere_zero_iff_norm]
    exact hQ.2
  have hpair : PairCompact r =
      Set.prod {U : Mat r | U ∈ Matrix.unitaryGroup (Fin r) ℂ}
        {Q : Mat r | Q.PosSemidef ∧ ‖Q‖ = 1} := by
    ext xQ
    rfl
  rw [hpair]
  exact hU.prod hQ

private lemma re_star_mul_self' (z : ℂ) : (star z * z).re = ‖z‖ ^ (2 : ℝ) := by
  rw [Real.rpow_two, ← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm, Complex.mul_conj,
    Complex.ofReal_re]

private lemma frobenius_norm_sq_eq_trace_re' {r : ℕ} (A : Mat r) :
    ‖A‖ ^ 2 = ((Aᴴ * A).trace).re := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, re_star_mul_self']
  exact Finset.sum_comm

private lemma norm_mul_left_of_conjTranspose_mul' {r : ℕ} (V A : Mat r) (hV : Vᴴ * V = 1) :
    ‖V * A‖ = ‖A‖ := by
  have hsq : ‖V * A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_re', frobenius_norm_sq_eq_trace_re']
    have h : (V * A)ᴴ * (V * A) = Aᴴ * A := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
    rw [h]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The polar pair of any sphere point lies in `PairCompact r`: the first
coordinate is the control unitary, the second is positive semidefinite
(`polar_factor_posSemidef`) and has norm `‖xᴴ A‖ = ‖A‖ = 1`. -/
theorem polarPair_mem_pairCompact {r : ℕ} (C : PolarControl r) (A : MatSphere r) :
    polarPair C.control A ∈ PairCompact r := by
  refine ⟨(C.control A).2, ?_, ?_⟩
  · exact polar_factor_posSemidef A.1 (C.control A) (C.hmax A)
  · have hx : (C.control A : Mat r) * (C.control A : Mat r)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (C.control A).2
    have hV : ((C.control A : Mat r)ᴴ)ᴴ * (C.control A : Mat r)ᴴ = 1 := by
      rw [Matrix.conjTranspose_conjTranspose]
      exact hx
    calc
      ‖(polarPair C.control A).2‖ = ‖(C.control A : Mat r)ᴴ * A.1‖ := rfl
      _ = ‖A.1‖ := norm_mul_left_of_conjTranspose_mul' _ _ hV
      _ = 1 := mem_sphere_zero_iff_norm.mp A.2

/-! ## The pushforward pair measure -/

/-- The pushforward of the sphere measure along the polar pair. -/
def pairMeasure (r : ℕ) (C : PolarControl r) : Measure (Mat r × Mat r) :=
  (sphereMeasure r).map (polarPair C.control)

private lemma aemeasurable_polarPair {r : ℕ} (C : PolarControl r) :
    AEMeasurable (polarPair C.control) (sphereMeasure r) := by
  let _ : TopologicalSpace.PseudoMetrizableSpace (Mat r) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin r → Fin r → ℂ))
  let _ : SecondCountableTopology (Mat r) :=
    inferInstanceAs (SecondCountableTopology (Fin r → Fin r → ℂ))
  have hX : AEMeasurable (fun A : MatSphere r => (C.control A : Mat r)) (sphereMeasure r) :=
    C.hmeas.aemeasurable
  have hXadj : AEMeasurable (fun A : MatSphere r => (C.control A : Mat r)ᴴ) (sphereMeasure r) := by
    have h := continuous_id.matrix_conjTranspose.measurable.comp_aemeasurable hX
    simpa [Function.comp_def] using h
  have hQ : AEMeasurable (fun A : MatSphere r => (C.control A : Mat r)ᴴ * A.1)
      (sphereMeasure r) := by
    have h := hXadj.aestronglyMeasurable.mul measurable_subtype_coe.aestronglyMeasurable
    exact h.aemeasurable
  exact hX.prodMk hQ

/-- The pushforward pair measure is a probability measure for `r ≥ 1`. -/
theorem isProbabilityMeasure_pairMeasure {r : ℕ} (hr : 0 < r) (C : PolarControl r) :
    IsProbabilityMeasure (pairMeasure r C) := by
  unfold pairMeasure
  exact (Measure.isProbabilityMeasure_map_iff (aemeasurable_polarPair C)).mpr
    (isProbabilityMeasure_sphereMeasure hr)

/-- Integral transfer to pair coordinates. -/
theorem integral_pairMeasure {r : ℕ} (C : PolarControl r) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E]
    (g : Mat r × Mat r → E) (hg : Measurable g) :
    ∫ xQ, g xQ ∂(pairMeasure r C) =
      ∫ A : MatSphere r, g (polarPair C.control A) ∂(sphereMeasure r) := by
  unfold pairMeasure
  exact MeasureTheory.integral_map (aemeasurable_polarPair C) hg.aestronglyMeasurable

/-! ## Continuous representatives in pair coordinates -/

/-- The multiplier `(x^{⊗s})_{αβ}` read on an arbitrary pair `(x, Q)`. -/
private def mulEntryPair {r s : ℕ} (α β : Word r s) (xQ : Mat r × Mat r) : ℂ :=
  ∏ i, xQ.1 (α i) (β i)

/-- The polynomial `polyFun` read at the product `x Q` of a pair. -/
private def polyFunPair {r n : ℕ} (c : PolyWord r n → ℂ) (xQ : Mat r × Mat r) : ℂ :=
  ∑ w, c w * ∏ i, star (matWordEquiv r (xQ.1 * xQ.2) (w i))

private lemma continuous_mulEntryPair {r s : ℕ} (α β : Word r s) :
    Continuous (mulEntryPair (r := r) α β) := by
  unfold mulEntryPair
  refine continuous_finsetProd _ fun i _ => ?_
  exact continuous_fst.matrix_elem (α i) (β i)

private lemma continuous_polyFunPair {r n : ℕ} (c : PolyWord r n → ℂ) :
    Continuous (polyFunPair (r := r) (n := n) c) := by
  unfold polyFunPair
  refine continuous_finsetSum _ fun w _ => continuous_const.mul ?_
  refine continuous_finsetProd _ fun i _ => ?_
  have hmul : Continuous (fun xQ : Mat r × Mat r => xQ.1 * xQ.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hword : Continuous (fun xQ : Mat r × Mat r => matWordEquiv r (xQ.1 * xQ.2)) :=
    (continuous_matWordEquiv r).comp hmul
  exact ((continuous_apply (w i)).comp hword).star

private lemma mulEntryPair_polarPair {r s : ℕ} (C : PolarControl r) (α β : Word r s)
    (A : MatSphere r) :
    mulEntryPair α β (polarPair C.control A) = mulEntry r s C α β A := rfl

private lemma polyFunPair_polarPair {r n : ℕ} (C : PolarControl r)
    (c : PolyWord r n → ℂ) (A : MatSphere r) :
    polyFunPair c (polarPair C.control A) = polyFun r n c A := by
  unfold polyFunPair polyFun
  rw [polarPair_mul_eq C.control A]

/-- Every vector of the occupied register subspace `E` has a continuous
representative on the pair space; boundedness on `PairCompact r` follows from
compactness. -/
private lemma exists_continuous_pair_representative_aux {r n s : ℕ} (D : Mat r) (C : PolarControl r)
    {u : Register r} (hu : u ∈ regE r n s D C) :
    ∃ g : Mat r × Mat r → ℂ, Continuous g ∧
      g ∘ polarPair C.control =ᵐ[sphereMeasure r] (u : MatSphere r → ℂ) := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨α, β, f, hf, rfl⟩
      obtain ⟨c, hc⟩ := regF_le_polySym r n D hf
      refine ⟨fun xQ => mulEntryPair α β xQ * polyFunPair (c : PolyWord r n → ℂ) xQ, ?_, ?_⟩
      · exact (continuous_mulEntryPair α β).mul (continuous_polyFunPair _)
      · have hf_eq : (f : MatSphere r → ℂ) =ᵐ[sphereMeasure r]
            polyFun r n (c : PolyWord r n → ℂ) := by
          have hc' : polyToLp r n (c : PolyWord r n → ℂ) = f := hc
          have hpc : ((polyToLp r n (c : PolyWord r n → ℂ) : Register r) : MatSphere r → ℂ) =
              (f : MatSphere r → ℂ) :=
            congrArg (fun x : Register r => (x : MatSphere r → ℂ)) hc'
          have hcoef : ((polyToLp r n (c : PolyWord r n → ℂ) : Register r) : MatSphere r → ℂ) =ᵐ[sphereMeasure r]
              polyFun r n (c : PolyWord r n → ℂ) := by
            unfold polyToLp
            exact MemLp.coeFn_toLp (memLp_polyFun r n (c : PolyWord r n → ℂ))
          rw [← hpc]
          exact hcoef
        filter_upwards [coeFn_regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
            (norm_mulEntry_le r s C α β) f, hf_eq] with A h1 h2
        simp only [Function.comp_apply]
        rw [mulEntryPair_polarPair C α β A, polyFunPair_polarPair C (c : PolyWord r n → ℂ) A, h1, h2]
  | zero =>
      refine ⟨fun _ => 0, continuous_const, ?_⟩
      filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := sphereMeasure r)] with A hA
      show (0 : ℂ) = ((0 : Register r) : MatSphere r → ℂ) A
      exact hA.symm
  | add x y _ _ ihx ihy =>
      rcases ihx with ⟨gx, hgxcont, hgxeq⟩
      rcases ihy with ⟨gy, hgycont, hgyeq⟩
      refine ⟨fun xQ => gx xQ + gy xQ, hgxcont.add hgycont, ?_⟩
      filter_upwards [hgxeq, hgyeq, Lp.coeFn_add x y] with A h1 h2 h3
      simp only [Function.comp_apply, Pi.add_apply] at h1 h2 h3 ⊢
      rw [h1, h2, h3]
  | smul c x _ ih =>
      rcases ih with ⟨gx, hgxcont, hgxeq⟩
      refine ⟨fun xQ => c * gx xQ, continuous_const.mul hgxcont, ?_⟩
      filter_upwards [hgxeq, Lp.coeFn_smul c x] with A h1 h2
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
      rw [h1, h2]

/-- Every vector of `regE` admits a continuous (and bounded) representative on
the compact pair space `PairCompact r`.  The representative is continuous on
all of `Mat r × Mat r`; only its restriction to `PairCompact r` is asserted,
together with the uniform bound obtained from compactness. -/
theorem exists_continuous_pair_representative {r n s : ℕ} (D : Mat r) (C : PolarControl r)
    (u : Register r) (hu : u ∈ regE r n s D C) :
    ∃ (g : Mat r × Mat r → ℂ) (B : ℝ), ContinuousOn g (PairCompact r) ∧
      (∀ xQ ∈ PairCompact r, ‖g xQ‖ ≤ B) ∧
      g ∘ polarPair C.control =ᵐ[sphereMeasure r] (u : MatSphere r → ℂ) := by
  obtain ⟨g, hgcont, hgae⟩ := exists_continuous_pair_representative_aux D C hu
  obtain ⟨B, hB⟩ := (isCompact_pairCompact r).exists_bound_of_continuousOn hgcont.continuousOn
  exact ⟨g, B, hgcont.continuousOn, hB, hgae⟩

end

end Decoupling.Achievability
