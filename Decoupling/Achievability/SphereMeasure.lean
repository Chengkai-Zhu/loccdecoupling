import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Matrix.Normed
import Decoupling.LOCC.FlaggedOperational

/-!
# E1: the uniform probability measure on the complex unit sphere of `End(H)`

Piece A of issue #11.  It constructs the uniform probability measure
`sphereMeasure r` on `MatSphere r`, the unit sphere of `Mat r` for the
Hilbert–Schmidt (Frobenius) norm, and proves its invariance under the five
sphere maps that pieces B (`E2`) and C (`E3`) need.

Construction.  The entries of a matrix give a real linear isometry
`matWordIsometry r : Mat r ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (r * r))`, hence a
measurable equivalence `matSphereEquiv r` between `MatSphere r` and the unit
sphere of that Euclidean space.  `sphereMeasure r` is the normalized pushforward
of the standard `volume.toSphere` of the Euclidean space along that equivalence.
Invariance under a linear isometry `f` of `Mat r` is obtained by conjugating `f`
with `matWordIsometry r` and using `LinearIsometryEquiv.measurePreserving`
together with `measurePreserving_sphereMap`, which shows that `μ.toSphere` is
invariant under every measure-preserving linear isometry.

Interface note.  `MatSphere 0` is empty, so no measure on it is a probability
measure: the instance `instIsProbabilityMeasureSphereMeasure` carries the
hypothesis `[NeZero r]`, and `isProbabilityMeasure_sphereMeasure` is the
`0 < r` form for the downstream pieces.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix Topology Classical Pointwise

open MeasureTheory Metric Set

namespace Decoupling.Achievability

noncomputable section

open scoped Matrix.Norms.Frobenius

/-- Matrices on the support space, with the Hilbert–Schmidt (Frobenius) norm. -/
abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ

/-- The Borel measurable space of `Mat r` for the Hilbert–Schmidt topology. -/
instance instMeasurableSpaceMat (r : ℕ) : MeasurableSpace (Mat r) := borel (Mat r)

instance instBorelSpaceMat (r : ℕ) : BorelSpace (Mat r) := ⟨rfl⟩

/-- The complex unit sphere of `Mat r` for the Hilbert–Schmidt norm. -/
abbrev MatSphere (r : ℕ) := sphere (0 : Mat r) 1

/-! ### The word model of `Mat r` -/

/-- The word model of `Mat r` as a `ℂ`-linear equivalence: its `r²` entries,
listed through `finProdFinEquiv : Fin r × Fin r ≃ Fin (r * r)`. -/
def matWordLinearEquiv (r : ℕ) : Mat r ≃ₗ[ℂ] (Fin (r * r) → ℂ) where
  toFun A k := A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun v := Matrix.of fun i j => v (finProdFinEquiv (i, j))
  map_add' A B := by ext k; simp
  map_smul' c A := by ext k; simp
  left_inv A := by ext i j; simp only [Matrix.of_apply, Equiv.symm_apply_apply]
  right_inv v := by ext k; simp only [Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- The word model of `Mat r`: its `r²` complex entries. -/
def matWordEquiv (r : ℕ) : Mat r ≃ (Fin (r * r) → ℂ) := (matWordLinearEquiv r).toEquiv

@[simp]
theorem matWordEquiv_apply (r : ℕ) (A : Mat r) (k : Fin (r * r)) :
    matWordEquiv r A k = A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

@[simp]
theorem matWordEquiv_symm_apply (r : ℕ) (v : Fin (r * r) → ℂ) (i j : Fin r) :
    (matWordEquiv r).symm v i j = v (finProdFinEquiv (i, j)) := rfl

private lemma norm_toLp_matWordLinearEquiv (r : ℕ) (A : Mat r) :
    ‖WithLp.toLp 2 (matWordLinearEquiv r A)‖ = ‖A‖ := by
  rw [PiLp.norm_eq_of_L2, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  simp only [Real.rpow_two]
  calc ∑ i, ‖(WithLp.toLp 2 (matWordLinearEquiv r A)).ofLp i‖ ^ 2
      = ∑ p : Fin r × Fin r, ‖A p.1 p.2‖ ^ 2 :=
        Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl
    _ = ∑ i, ∑ j, ‖A i j‖ ^ 2 := Fintype.sum_prod_type _

/-- The word model of `Mat r` as a real linear isometry onto the Euclidean space of its
entries. -/
def matWordIsometry (r : ℕ) : Mat r ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (r * r)) where
  toFun A := WithLp.toLp 2 (matWordLinearEquiv r A)
  invFun v := (matWordLinearEquiv r).symm v.ofLp
  map_add' A B := by ext k; simp [matWordLinearEquiv]
  map_smul' c A := by ext k; simp [matWordLinearEquiv, Complex.real_smul]
  left_inv A := (matWordLinearEquiv r).symm_apply_apply A
  right_inv v := congrArg (WithLp.toLp 2) ((matWordLinearEquiv r).apply_symm_apply v.ofLp)
  norm_map' A := norm_toLp_matWordLinearEquiv r A

@[simp]
theorem matWordIsometry_apply_ofLp (r : ℕ) (A : Mat r) :
    (matWordIsometry r A).ofLp = matWordEquiv r A := rfl

@[simp]
theorem matWordIsometry_symm_apply_toLp (r : ℕ) (v : Fin (r * r) → ℂ) :
    (matWordIsometry r).symm (WithLp.toLp 2 v) = (matWordEquiv r).symm v := rfl

/-! ### The measurable equivalence with the Euclidean unit sphere -/

/-- The equivalence between `MatSphere r` and the unit sphere of the Euclidean word space. -/
def matSphereHomeo (r : ℕ) :
    MatSphere r ≃ sphere (0 : EuclideanSpace ℂ (Fin (r * r))) 1 where
  toFun A := ⟨matWordIsometry r A.1, by
    rw [mem_sphere_zero_iff_norm, (matWordIsometry r).norm_map, ← mem_sphere_zero_iff_norm]
    exact A.2⟩
  invFun v := ⟨(matWordIsometry r).symm v.1, by
    rw [mem_sphere_zero_iff_norm, (matWordIsometry r).symm.norm_map, ← mem_sphere_zero_iff_norm]
    exact v.2⟩
  left_inv A := Subtype.ext ((matWordIsometry r).symm_apply_apply A.1)
  right_inv v := Subtype.ext ((matWordIsometry r).apply_symm_apply v.1)

/-- The measurable equivalence between `MatSphere r` and the Euclidean unit sphere. -/
def matSphereEquiv (r : ℕ) :
    MatSphere r ≃ᵐ sphere (0 : EuclideanSpace ℂ (Fin (r * r))) 1 where
  toEquiv := matSphereHomeo r
  measurable_toFun := by
    have hcont : Continuous (fun A : Mat r => matWordIsometry r A) := (matWordIsometry r).continuous
    have h1 : Measurable (fun A : MatSphere r => matWordIsometry r A.1) :=
      hcont.measurable.comp measurable_subtype_coe
    exact Measurable.subtype_mk h1
  measurable_invFun := by
    have hcont : Continuous (fun v : EuclideanSpace ℂ (Fin (r * r)) => (matWordIsometry r).symm v) :=
      (matWordIsometry r).symm.continuous
    have h1 : Measurable (fun v : sphere (0 : EuclideanSpace ℂ (Fin (r * r))) 1 =>
        (matWordIsometry r).symm v.1) :=
      hcont.measurable.comp measurable_subtype_coe
    exact Measurable.subtype_mk h1

/-- The standard (unnormalized) measure of the unit sphere of the Euclidean word space. -/
private abbrev euclidSphereMeasure (r : ℕ) :
    Measure (sphere (0 : EuclideanSpace ℂ (Fin (r * r))) 1) :=
  (volume : Measure (EuclideanSpace ℂ (Fin (r * r)))).toSphere

/-- The uniform probability measure on `MatSphere r`. -/
def sphereMeasure (r : ℕ) : Measure (MatSphere r) :=
  (euclidSphereMeasure r univ)⁻¹ • (euclidSphereMeasure r).map (matSphereEquiv r).symm

private lemma euclidSphereMeasure_univ_ne_zero (r : ℕ) [NeZero r] :
    euclidSphereMeasure r univ ≠ 0 := by
  have : NeZero (r * r) := ⟨Nat.mul_ne_zero (NeZero.ne r) (NeZero.ne r)⟩
  have h : euclidSphereMeasure r ≠ 0 := Measure.toSphere_ne_zero _
  exact fun h0 => h (Measure.measure_univ_eq_zero.mp h0)

/-- The uniform sphere measure is finite for every `r`. -/
instance instIsFiniteMeasureSphereMeasure (r : ℕ) : IsFiniteMeasure (sphereMeasure r) := by
  refine ⟨?_⟩
  rw [sphereMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (matSphereEquiv r).symm.measurable .univ, preimage_univ]
  by_cases h : euclidSphereMeasure r univ = 0
  · simp [h]
  · refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr ?_) (measure_lt_top _ _)
    exact lt_of_le_of_ne zero_le (Ne.symm h)

/-- The uniform sphere measure is a probability measure for `r ≠ 0`; `MatSphere 0` is empty, so no
measure on it can be a probability measure. -/
instance instIsProbabilityMeasureSphereMeasure (r : ℕ) [NeZero r] :
    IsProbabilityMeasure (sphereMeasure r) := by
  refine ⟨?_⟩
  rw [sphereMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (matSphereEquiv r).symm.measurable .univ, preimage_univ]
  exact ENNReal.inv_mul_cancel (euclidSphereMeasure_univ_ne_zero r) (measure_ne_top _ _)

/-- The uniform sphere measure is a probability measure for `0 < r`. -/
theorem isProbabilityMeasure_sphereMeasure {r : ℕ} (hr : 0 < r) :
    IsProbabilityMeasure (sphereMeasure r) := by
  have : NeZero r := ⟨hr.ne'⟩
  infer_instance

/-! ### Invariance of the sphere measure under linear isometries -/

/-- The sphere map induced by a linear isometry. -/
private def sphereMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E ≃ₗᵢ[ℝ] E)
    (x : sphere (0 : E) 1) : sphere (0 : E) 1 :=
  ⟨f x.1, by
    rw [mem_sphere_zero_iff_norm, f.norm_map, ← mem_sphere_zero_iff_norm]
    exact x.2⟩

private lemma smul_set_preimage_isometry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E ≃ₗᵢ[ℝ] E) (S : Set E) :
    Ioo (0 : ℝ) 1 • f ⁻¹' S = f ⁻¹' (Ioo (0 : ℝ) 1 • S) := by
  ext x
  simp only [Set.mem_smul, Set.mem_preimage]
  constructor
  · rintro ⟨c, hc, y, hy, hxy⟩
    exact ⟨c, hc, f y, hy, (map_smul f c y).symm.trans (congrArg f hxy)⟩
  · rintro ⟨c, hc, y, hy, hxy⟩
    refine ⟨c, hc, f.symm y, ?_, ?_⟩
    · rw [f.apply_symm_apply]
      exact hy
    · exact (map_smul f.symm c y).symm.trans
        ((congrArg f.symm hxy).trans (f.symm_apply_apply x))

/-- `μ.toSphere` is invariant under a measure-preserving linear isometry. -/
private lemma measurePreserving_sphereMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (f : E ≃ₗᵢ[ℝ] E)
    (hf : MeasurePreserving f μ μ) :
    MeasurePreserving (sphereMap f) μ.toSphere μ.toSphere := by
  have hcont : Continuous (sphereMap f) :=
    Continuous.subtype_mk (f.continuous.comp continuous_subtype_val) _
  let e : E ≃ᵐ E :=
    { toEquiv := f.toEquiv
      measurable_toFun := f.continuous.measurable
      measurable_invFun := f.symm.continuous.measurable }
  refine ⟨hcont.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hcont.measurable hs, μ.toSphere_apply' (hcont.measurable hs),
    μ.toSphere_apply' hs]
  congr 1
  have himg : Subtype.val '' (sphereMap f ⁻¹' s) = f ⁻¹' (Subtype.val '' s) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨sphereMap f y, hy, rfl⟩
    · rintro ⟨z, hz, hzx⟩
      have hx : x ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, ← f.norm_map, ← hzx, ← mem_sphere_zero_iff_norm]
        exact z.2
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      have heq : sphereMap f ⟨x, hx⟩ = z := Subtype.ext hzx.symm
      rw [mem_preimage, heq]
      exact hz
  have hpre : ∀ S : Set E, μ (f ⁻¹' S) = μ S := fun S =>
    (e.measurableEmbedding.map_apply μ S).symm.trans
      (congrArg (fun ν : Measure E => ν S) hf.map_eq)
  rw [himg, smul_set_preimage_isometry, hpre]

/-- The sphere measure is invariant under every linear isometry of `Mat r`. -/
private lemma measurePreserving_sphereMap_conj (r : ℕ) (f : Mat r ≃ₗᵢ[ℝ] Mat r) :
    MeasurePreserving (sphereMap f) (sphereMeasure r) (sphereMeasure r) := by
  let e := matWordIsometry r
  let g : EuclideanSpace ℂ (Fin (r * r)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (r * r)) :=
    e.symm.trans (f.trans e)
  have hg : MeasurePreserving (sphereMap g) (euclidSphereMeasure r) (euclidSphereMeasure r) :=
    measurePreserving_sphereMap volume g (LinearIsometryEquiv.measurePreserving g)
  have hfun : sphereMap f ∘ (matSphereEquiv r).symm = (matSphereEquiv r).symm ∘ sphereMap g := by
    ext v
    simp [matSphereEquiv, matSphereHomeo, sphereMap, g, e]
  have hfun' : sphereMap f = ((matSphereEquiv r).symm ∘ sphereMap g) ∘ (matSphereEquiv r) := by
    ext A
    simp [matSphereEquiv, matSphereHomeo, sphereMap, g, e]
  have hmeas : Measurable (sphereMap f) := by
    rw [hfun']
    exact ((matSphereEquiv r).symm.measurable.comp hg.measurable).comp (matSphereEquiv r).measurable
  refine ⟨hmeas, ?_⟩
  rw [sphereMeasure, Measure.map_smul _ hmeas.aemeasurable]
  congr 1
  rw [Measure.map_map hmeas (matSphereEquiv r).symm.measurable, hfun,
    ← Measure.map_map (matSphereEquiv r).symm.measurable hg.measurable, hg.map_eq]

/-! ### Frobenius norm identities for unitary matrices -/

private lemma unitary_conjTranspose_mul_self (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    (U : Mat r)ᴴ * (U : Mat r) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp U.2)

private lemma unitary_mul_conjTranspose_self (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    (U : Mat r) * (U : Mat r)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp U.2)

private lemma re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ (2 : ℝ) := by
  rw [Real.rpow_two, ← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm, Complex.mul_conj,
    Complex.ofReal_re]

private lemma frobenius_norm_sq_eq_trace_re (r : ℕ) (A : Mat r) :
    ‖A‖ ^ 2 = ((Aᴴ * A).trace).re := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, re_star_mul_self]
  exact Finset.sum_comm

private lemma norm_mul_left_of_conjTranspose_mul (r : ℕ) (V : Mat r) (hV : Vᴴ * V = 1)
    (A : Mat r) : ‖V * A‖ = ‖A‖ := by
  have hsq : ‖V * A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_re, frobenius_norm_sq_eq_trace_re]
    have h : (V * A)ᴴ * (V * A) = Aᴴ * A := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
    rw [h]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_mul_right_of_mul_conjTranspose (r : ℕ) (V : Mat r) (hV : V * Vᴴ = 1)
    (A : Mat r) : ‖A * V‖ = ‖A‖ := by
  have hsq : ‖A * V‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_re, frobenius_norm_sq_eq_trace_re]
    have h : (A * V)ᴴ * (A * V) = Vᴴ * (Aᴴ * A) * V := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_mul_left_unitary (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) (A : Mat r) :
    ‖(U : Mat r) * A‖ = ‖A‖ :=
  norm_mul_left_of_conjTranspose_mul r (U : Mat r) (unitary_conjTranspose_mul_self r U) A

private lemma norm_mul_right_unitary (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) (A : Mat r) :
    ‖A * (U : Mat r)‖ = ‖A‖ :=
  norm_mul_right_of_mul_conjTranspose r (U : Mat r) (unitary_mul_conjTranspose_self r U) A

private lemma norm_conj_unitary (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) (A : Mat r) :
    ‖(U : Mat r) * A * (U : Mat r)ᴴ‖ = ‖A‖ := by
  rw [norm_mul_right_of_mul_conjTranspose r ((U : Mat r)ᴴ)
        (by rw [Matrix.conjTranspose_conjTranspose]; exact unitary_conjTranspose_mul_self r U)
        ((U : Mat r) * A),
      norm_mul_left_unitary]

private lemma norm_conjTranspose (r : ℕ) (A : Mat r) : ‖Aᴴ‖ = ‖A‖ :=
  Matrix.frobenius_norm_conjTranspose A

/-! ### The linear isometries behind the sphere maps -/

private def mulLeftIsometry (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) : Mat r ≃ₗᵢ[ℝ] Mat r where
  toFun A := (U : Mat r) * A
  invFun A := (U : Mat r)ᴴ * A
  map_add' A B := Matrix.mul_add (U : Mat r) A B
  map_smul' c A := Matrix.mul_smul (U : Mat r) c A
  left_inv A := by
    dsimp only
    rw [← Matrix.mul_assoc, unitary_conjTranspose_mul_self, Matrix.one_mul]
  right_inv A := by
    dsimp only
    rw [← Matrix.mul_assoc, unitary_mul_conjTranspose_self, Matrix.one_mul]
  norm_map' A := norm_mul_left_unitary r U A

private def mulRightIsometry (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) : Mat r ≃ₗᵢ[ℝ] Mat r where
  toFun A := A * (U : Mat r)
  invFun A := A * (U : Mat r)ᴴ
  map_add' A B := Matrix.add_mul A B (U : Mat r)
  map_smul' c A := Matrix.smul_mul c A (U : Mat r)
  left_inv A := by
    dsimp only
    rw [Matrix.mul_assoc, unitary_mul_conjTranspose_self, Matrix.mul_one]
  right_inv A := by
    dsimp only
    rw [Matrix.mul_assoc, unitary_conjTranspose_mul_self, Matrix.mul_one]
  norm_map' A := norm_mul_right_unitary r U A

private def conjIsometry (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) : Mat r ≃ₗᵢ[ℝ] Mat r where
  toFun A := (U : Mat r) * A * (U : Mat r)ᴴ
  invFun A := (U : Mat r)ᴴ * A * (U : Mat r)
  map_add' A B := by
    simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  left_inv A := by
    calc (U : Mat r)ᴴ * ((U : Mat r) * A * (U : Mat r)ᴴ) * (U : Mat r)
        = (U : Mat r)ᴴ * ((U : Mat r) * A * ((U : Mat r)ᴴ * (U : Mat r))) := by
          simp only [Matrix.mul_assoc]
      _ = (U : Mat r)ᴴ * ((U : Mat r) * A) := by
          rw [unitary_conjTranspose_mul_self, Matrix.mul_one]
      _ = A := by rw [← Matrix.mul_assoc, unitary_conjTranspose_mul_self, Matrix.one_mul]
  right_inv A := by
    calc (U : Mat r) * ((U : Mat r)ᴴ * A * (U : Mat r)) * (U : Mat r)ᴴ
        = (U : Mat r) * ((U : Mat r)ᴴ * A * ((U : Mat r) * (U : Mat r)ᴴ)) := by
          simp only [Matrix.mul_assoc]
      _ = (U : Mat r) * ((U : Mat r)ᴴ * A) := by
          rw [unitary_mul_conjTranspose_self, Matrix.mul_one]
      _ = A := by rw [← Matrix.mul_assoc, unitary_mul_conjTranspose_self, Matrix.one_mul]
  norm_map' A := norm_conj_unitary r U A

private def adjointIsometry (r : ℕ) : Mat r ≃ₗᵢ[ℝ] Mat r where
  toFun A := Aᴴ
  invFun A := Aᴴ
  map_add' A B := Matrix.conjTranspose_add A B
  map_smul' c A := by
    ext i j
    simp [Complex.real_smul]
  left_inv A := Matrix.conjTranspose_conjTranspose A
  right_inv A := Matrix.conjTranspose_conjTranspose A
  norm_map' A := norm_conjTranspose r A

private lemma sum_norm_sq_eq_re_star_dotProduct (n : ℕ) (v : Fin n → ℂ) :
    ∑ i, ‖v i‖ ^ 2 = (star v ⬝ᵥ v).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, re_star_mul_self, Real.rpow_two]

private lemma norm_toLp_mulVec_unitary (n : ℕ) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (v : Fin n → ℂ) :
    ‖WithLp.toLp 2 ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1
  rw [sum_norm_sq_eq_re_star_dotProduct, sum_norm_sq_eq_re_star_dotProduct, Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, unitary_conjTranspose_mul_self,
    Matrix.one_mulVec]

private def wordIsometry (r : ℕ) (U : Matrix.unitaryGroup (Fin (r * r)) ℂ) :
    EuclideanSpace ℂ (Fin (r * r)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (r * r)) where
  toFun v := WithLp.toLp 2 ((U : Matrix (Fin (r * r)) (Fin (r * r)) ℂ) *ᵥ v.ofLp)
  invFun v := WithLp.toLp 2 ((U : Matrix (Fin (r * r)) (Fin (r * r)) ℂ)ᴴ *ᵥ v.ofLp)
  map_add' v w := by ext k; simp [Matrix.mulVec_add]
  map_smul' c v := by ext k; simp [Matrix.mulVec_smul]
  left_inv v := by
    ext k
    simp [Matrix.mulVec_mulVec, unitary_conjTranspose_mul_self]
  right_inv v := by
    ext k
    simp [Matrix.mulVec_mulVec, unitary_mul_conjTranspose_self]
  norm_map' v := norm_toLp_mulVec_unitary (r * r) U v.ofLp

private def wordLinearIsometry (r : ℕ) (U : Matrix.unitaryGroup (Fin (r * r)) ℂ) :
    Mat r ≃ₗᵢ[ℝ] Mat r :=
  (matWordIsometry r).trans ((wordIsometry r U).trans (matWordIsometry r).symm)

/-! ### The sphere maps -/

/-- Left multiplication by a unitary preserves the sphere. -/
def mulLeft (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) (A : MatSphere r) : MatSphere r :=
  sphereMap (mulLeftIsometry r U) A

/-- Right multiplication by a unitary preserves the sphere. -/
def mulRight (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) (A : MatSphere r) : MatSphere r :=
  sphereMap (mulRightIsometry r U) A

/-- Conjugation by a unitary preserves the sphere. -/
def conjUnitary (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) (A : MatSphere r) : MatSphere r :=
  sphereMap (conjIsometry r U) A

/-- The adjoint preserves the sphere. -/
def adjointSphere (r : ℕ) (A : MatSphere r) : MatSphere r :=
  sphereMap (adjointIsometry r) A

/-- Any unitary of the word space `ℂ^{r²}` acts on the sphere. -/
def wordUnitary (r : ℕ) (U : Matrix.unitaryGroup (Fin (r * r)) ℂ)
    (A : MatSphere r) : MatSphere r :=
  sphereMap (wordLinearIsometry r U) A

@[simp]
theorem mulLeft_apply (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) (A : MatSphere r) :
    (mulLeft r U A).1 = (U : Mat r) * A.1 := rfl

@[simp]
theorem mulRight_apply (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) (A : MatSphere r) :
    (mulRight r U A).1 = A.1 * (U : Mat r) := rfl

@[simp]
theorem conjUnitary_apply (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) (A : MatSphere r) :
    (conjUnitary r U A).1 = (U : Mat r) * A.1 * (U : Mat r)ᴴ := rfl

@[simp]
theorem adjointSphere_apply (r : ℕ) (A : MatSphere r) :
    (adjointSphere r A).1 = A.1ᴴ := rfl

@[simp]
theorem wordUnitary_apply (r : ℕ) (U : Matrix.unitaryGroup (Fin (r * r)) ℂ) (A : MatSphere r) :
    (wordUnitary r U A).1 =
      (matWordEquiv r).symm ((U : Matrix (Fin (r * r)) (Fin (r * r)) ℂ) *ᵥ matWordEquiv r A.1) := rfl

/-! ### Measure preservation -/

theorem measurePreserving_mulLeft (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    MeasurePreserving (mulLeft r U) (sphereMeasure r) (sphereMeasure r) :=
  measurePreserving_sphereMap_conj r (mulLeftIsometry r U)

theorem measurePreserving_mulRight (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    MeasurePreserving (mulRight r U) (sphereMeasure r) (sphereMeasure r) :=
  measurePreserving_sphereMap_conj r (mulRightIsometry r U)

theorem measurePreserving_conjUnitary (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    MeasurePreserving (conjUnitary r U) (sphereMeasure r) (sphereMeasure r) :=
  measurePreserving_sphereMap_conj r (conjIsometry r U)

theorem measurePreserving_adjointSphere (r : ℕ) :
    MeasurePreserving (adjointSphere r) (sphereMeasure r) (sphereMeasure r) :=
  measurePreserving_sphereMap_conj r (adjointIsometry r)

theorem measurePreserving_wordUnitary (r : ℕ) (U : Matrix.unitaryGroup (Fin (r * r)) ℂ) :
    MeasurePreserving (wordUnitary r U) (sphereMeasure r) (sphereMeasure r) :=
  measurePreserving_sphereMap_conj r (wordLinearIsometry r U)

/-! ### Measurability and continuity -/

theorem measurable_val (r : ℕ) : Measurable (Subtype.val : MatSphere r → Mat r) :=
  measurable_subtype_coe

theorem continuous_mulLeft (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    Continuous (mulLeft r U) :=
  Continuous.subtype_mk ((mulLeftIsometry r U).continuous.comp continuous_subtype_val) _

theorem continuous_mulRight (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    Continuous (mulRight r U) :=
  Continuous.subtype_mk ((mulRightIsometry r U).continuous.comp continuous_subtype_val) _

theorem continuous_adjointSphere (r : ℕ) : Continuous (adjointSphere r) :=
  Continuous.subtype_mk ((adjointIsometry r).continuous.comp continuous_subtype_val) _

theorem continuous_wordUnitary (r : ℕ) (U : Matrix.unitaryGroup (Fin (r * r)) ℂ) :
    Continuous (wordUnitary r U) :=
  Continuous.subtype_mk ((wordLinearIsometry r U).continuous.comp continuous_subtype_val) _

/-- Conjugation by a unitary is continuous on the sphere. -/
theorem continuous_conjUnitary (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    Continuous (conjUnitary r U) :=
  Continuous.subtype_mk ((conjIsometry r U).continuous.comp continuous_subtype_val) _

/-- The word model is a continuous map. -/
theorem continuous_matWordEquiv (r : ℕ) : Continuous (matWordEquiv r) := by
  have hcont : Continuous (fun A : Mat r => matWordIsometry r A) := (matWordIsometry r).continuous
  exact (PiLp.continuous_ofLp 2 (fun _ : Fin (r * r) => ℂ)).comp hcont

/-- The word model turns the Hilbert–Schmidt norm into the `ℓ²` norm of the entries. -/
theorem matWordEquiv_norm (r : ℕ) (A : Mat r) :
    ∑ k, ‖matWordEquiv r A k‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two, matWordEquiv_apply]
  calc ∑ k, ‖A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2‖ ^ 2
      = ∑ p : Fin r × Fin r, ‖A p.1 p.2‖ ^ 2 :=
        Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl
    _ = ∑ i, ∑ j, ‖A i j‖ ^ 2 := Fintype.sum_prod_type _

/-- `wordUnitary` is the action of the unitary on the word model. -/
theorem matWordEquiv_wordUnitary (r : ℕ) (U : Matrix.unitaryGroup (Fin (r * r)) ℂ)
    (A : MatSphere r) :
    matWordEquiv r (wordUnitary r U A).1 = Matrix.mulVec U (matWordEquiv r A.1) := by
  rw [wordUnitary_apply]
  exact (matWordEquiv r).apply_symm_apply _

/-- Every continuous function on the compact sphere is integrable. -/
theorem integrable_of_continuous {r : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : MatSphere r → E} (hf : Continuous f) : Integrable f (sphereMeasure r) := by
  have : CompactSpace (MatSphere r) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Mat r) 1)
  have h : IntegrableOn f univ (sphereMeasure r) :=
    hf.continuousOn.integrableOn_compact isCompact_univ
  rwa [integrableOn_univ] at h

end

end Decoupling.Achievability
