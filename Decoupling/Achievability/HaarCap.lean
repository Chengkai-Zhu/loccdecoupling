import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Matrix.Normed

/-!
# Normalized Haar measure on unit vectors and the cap measure

Contents.

* `haarVec r`, the normalized Haar (uniform) probability measure on the unit sphere of
  `EuclideanSpace ℂ (Fin r)`, i.e. on the unit vectors of `H = ℂ^r`.
* `isProbabilityMeasure_haarVec`: it is a probability measure for `0 < r`.
* `measurePreserving_haarVec_unitary`: it is invariant under the action of
  `Matrix.unitaryGroup (Fin r) ℂ` (`unitaryVec`).
* `haarVec_cap`: the cap `1 − |v_r|² ≤ b` has Haar measure `b^{r−1}` for every `r ≥ 2`
  and `0 ≤ b ≤ 1`.

Route of `haarVec_cap` (deviation from the design's suggested route, see the report).  The cone
formula `Measure.toSphere_apply'` turns the sphere measure of the cap into the Lebesgue measure
of the cone over it inside the unit ball; the Lebesgue measure of the cone is computed by a
Fubini decomposition `EuclideanSpace ℂ (Fin (n+1)) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℂ (Fin n) × ℂ)`
(the last coordinate split off), the scaling of the area of disks in `ℂ`
(`Measure.addHaar_smul`) and the scaling of Lebesgue measure in the remaining `2n` real
dimensions (`Measure.map_addHaar_smul`).  No Gaussian, no Dirichlet law, no polar coordinates.
-/

open scoped BigOperators ComplexOrder Matrix Topology Classical Pointwise ENNReal

open MeasureTheory Metric Set

namespace Decoupling.Achievability

noncomputable section

/-- The unit vectors of `H = ℂ^r`. -/
abbrev UnitVec (r : ℕ) := sphere (0 : EuclideanSpace ℂ (Fin r)) 1

/-- Normalized Haar measure on the unit vectors of `H`. -/
noncomputable def haarVec (r : ℕ) : Measure (UnitVec r) :=
  ((volume : Measure (EuclideanSpace ℂ (Fin r))).toSphere univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℂ (Fin r))).toSphere

/-! ### The probability-measure statement -/

/-- `haarVec r` is a probability measure for `0 < r`. -/
theorem isProbabilityMeasure_haarVec {r : ℕ} (hr : 0 < r) : IsProbabilityMeasure (haarVec r) := by
  have : NeZero r := ⟨hr.ne'⟩
  refine ⟨?_⟩
  rw [haarVec, Measure.smul_apply, smul_eq_mul]
  have hne : (volume : Measure (EuclideanSpace ℂ (Fin r))).toSphere ≠ 0 :=
    Measure.toSphere_ne_zero _
  have huniv : (volume : Measure (EuclideanSpace ℂ (Fin r))).toSphere univ ≠ 0 :=
    fun h => hne (Measure.measure_univ_eq_zero.mp h)
  exact ENNReal.inv_mul_cancel huniv (measure_ne_top _ _)

/-! ### Unitary invariance -/

private lemma re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ (2 : ℝ) := by
  rw [Real.rpow_two, ← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm, Complex.mul_conj,
    Complex.ofReal_re]

private lemma sum_norm_sq_eq_re_star_dotProduct (n : ℕ) (v : Fin n → ℂ) :
    ∑ i, ‖v i‖ ^ 2 = (star v ⬝ᵥ v).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, re_star_mul_self, Real.rpow_two]

private lemma unitary_conjTranspose_mul_self (n : ℕ) (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp U.2)

private lemma unitary_mul_conjTranspose_self (n : ℕ) (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp U.2)

theorem norm_toLp_mulVec_unitary' (n : ℕ) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (v : Fin n → ℂ) :
    ‖WithLp.toLp 2 ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1
  rw [sum_norm_sq_eq_re_star_dotProduct, sum_norm_sq_eq_re_star_dotProduct, Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, unitary_conjTranspose_mul_self,
    Matrix.one_mulVec]

/-- The real linear isometry of `EuclideanSpace ℂ (Fin r)` induced by a unitary matrix. -/
private def unitaryIsometry (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    EuclideanSpace ℂ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin r) where
  toFun x := WithLp.toLp 2 ((U : Matrix (Fin r) (Fin r) ℂ) *ᵥ x.ofLp)
  invFun x := WithLp.toLp 2 ((U : Matrix (Fin r) (Fin r) ℂ)ᴴ *ᵥ x.ofLp)
  map_add' x y := by ext i; simp [Matrix.mulVec_add]
  map_smul' c x := by ext i; simp [Matrix.mulVec_smul]
  left_inv x := by
    ext i
    simp [Matrix.mulVec_mulVec, unitary_conjTranspose_mul_self]
  right_inv x := by
    ext i
    simp [Matrix.mulVec_mulVec, unitary_mul_conjTranspose_self]
  norm_map' x := norm_toLp_mulVec_unitary' r U x.ofLp

/-- Multiplication by a unitary preserves the unit sphere. -/
lemma mem_sphere_toLp_mulVec_unitary {r : ℕ} (U : Matrix.unitaryGroup (Fin r) ℂ)
    {v : EuclideanSpace ℂ (Fin r)} (hv : v ∈ sphere (0 : EuclideanSpace ℂ (Fin r)) 1) :
    WithLp.toLp 2 ((U : Matrix (Fin r) (Fin r) ℂ) *ᵥ v.ofLp) ∈
      sphere (0 : EuclideanSpace ℂ (Fin r)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_toLp_mulVec_unitary']
  exact mem_sphere_zero_iff_norm.mp hv

/-- The action of a unitary matrix on unit vectors. -/
def unitaryVec (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) (v : UnitVec r) : UnitVec r :=
  ⟨WithLp.toLp 2 ((U : Matrix (Fin r) (Fin r) ℂ) *ᵥ v.1.ofLp),
    mem_sphere_toLp_mulVec_unitary U v.2⟩

/-- The same action under the name used by the later tasks of the A3–A5 design. -/
abbrev unitVecMul {r : ℕ} (U : Matrix.unitaryGroup (Fin r) ℂ) (v : UnitVec r) : UnitVec r :=
  unitaryVec r U v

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

/-- The sphere map of a linear isometry. -/
private def sphereMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E ≃ₗᵢ[ℝ] E)
    (x : sphere (0 : E) 1) : sphere (0 : E) 1 :=
  ⟨f x.1, by
    rw [mem_sphere_zero_iff_norm, f.norm_map, ← mem_sphere_zero_iff_norm]
    exact x.2⟩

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

private lemma measurePreserving_unitaryVec (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    MeasurePreserving (unitaryVec r U) (haarVec r) (haarVec r) := by
  have hfun : unitaryVec r U = sphereMap (unitaryIsometry r U) := by
    ext v
    rfl
  have hmp : MeasurePreserving (sphereMap (unitaryIsometry r U))
      (volume : Measure (EuclideanSpace ℂ (Fin r))).toSphere
      (volume : Measure (EuclideanSpace ℂ (Fin r))).toSphere :=
    measurePreserving_sphereMap volume (unitaryIsometry r U)
      (LinearIsometryEquiv.measurePreserving (unitaryIsometry r U))
  rw [hfun]
  refine ⟨hmp.measurable, ?_⟩
  rw [haarVec, Measure.map_smul _ hmp.measurable.aemeasurable, hmp.map_eq]

/-- `haarVec r` is invariant under the action of a unitary matrix on unit vectors. -/
theorem measurePreserving_haarVec_unitary {r : ℕ} (U : Matrix.unitaryGroup (Fin r) ℂ) :
    MeasurePreserving (fun v : UnitVec r =>
      ⟨WithLp.toLp 2 ((U : Matrix (Fin r) (Fin r) ℂ) *ᵥ v.1.ofLp),
        mem_sphere_toLp_mulVec_unitary U v.2⟩) (haarVec r) (haarVec r) :=
  measurePreserving_unitaryVec r U

/-! ### Splitting off the last coordinate -/

/-- The real linear isometry that splits `EuclideanSpace ℂ (Fin (n+1))` into its first `n`
coordinates and its last coordinate. -/
private def splitIsometry (n : ℕ) :
    EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℂ (Fin n) × ℂ) where
  toFun x := WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin n => x.ofLp i.castSucc),
    x.ofLp (Fin.last n))
  invFun p := WithLp.toLp 2 (Fin.snoc (fun i : Fin n => p.ofLp.1.ofLp i) p.ofLp.2)
  map_add' x y := by
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ ?_
    · apply WithLp.ofLp_injective
      ext i
      simp
    · simp
  map_smul' c x := by
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ ?_
    · apply WithLp.ofLp_injective
      ext i
      simp
    · simp
  left_inv x := by
    apply WithLp.ofLp_injective
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j
      simp
  right_inv p := by
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ ?_
    · apply WithLp.ofLp_injective
      ext i
      simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin n => x.ofLp i.castSucc),
        x.ofLp (Fin.last n))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
        Fin.sum_univ_castSucc]
      rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma splitIsometry_ofLp_fst (n : ℕ) (x : EuclideanSpace ℂ (Fin (n + 1))) :
    (splitIsometry n x).ofLp.1 = WithLp.toLp 2 (fun i : Fin n => x.ofLp i.castSucc) := rfl

private lemma splitIsometry_ofLp_snd (n : ℕ) (x : EuclideanSpace ℂ (Fin (n + 1))) :
    (splitIsometry n x).ofLp.2 = x.ofLp (Fin.last n) := rfl

private lemma norm_sq_split (n : ℕ) (x : EuclideanSpace ℂ (Fin (n + 1))) :
    ‖x‖ ^ 2 = ‖(splitIsometry n x).ofLp.1‖ ^ 2 + ‖(splitIsometry n x).ofLp.2‖ ^ 2 := by
  rw [← (splitIsometry n).norm_map x]
  exact WithLp.prod_norm_sq_eq_of_L2 (splitIsometry n x)

/-- The splitting map is measure preserving. -/
private lemma measurePreserving_split (n : ℕ) :
    MeasurePreserving (fun x : EuclideanSpace ℂ (Fin (n + 1)) => (splitIsometry n x).ofLp)
      volume volume :=
  (WithLp.volume_preserving_ofLp (EuclideanSpace ℂ (Fin n)) ℂ).comp
    (LinearIsometryEquiv.measurePreserving (splitIsometry n))

/-! ### Disks in `ℂ` and the fiber of the cone over a cap -/

/-- The area of the disk of radius `R ≥ 0` in `ℂ` is `R²` times the area of the unit disk. -/
private lemma volume_ball_complex {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure ℂ) (ball 0 R) =
      ENNReal.ofReal (R ^ 2) * (volume : Measure ℂ) (ball 0 1) := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp
  · have h1 : ball (0 : ℂ) R = R • ball (0 : ℂ) 1 := by
      rw [smul_ball hRpos.ne' 0 1, smul_zero, Real.norm_eq_abs, abs_of_pos hRpos, mul_one]
    rw [h1, Measure.addHaar_smul volume R (ball (0 : ℂ) 1), Complex.finrank_real_complex,
      abs_of_nonneg (pow_nonneg hR 2)]

/-- The measure of the fiber over `a = ‖y‖²` of the set
`{(y, z) : ‖y‖² + ‖z‖² < 1, (1 - b)(‖y‖² + ‖z‖²) ≤ ‖z‖²}`: an annulus of area
`(1 - a/b)·` (unit disk) when `a < b`, empty otherwise. -/
private lemma volume_fiber {b a : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (ha : 0 ≤ a) :
    (volume : Measure ℂ)
      {z : ℂ | a + ‖z‖ ^ 2 < 1 ∧ (1 - b) * (a + ‖z‖ ^ 2) ≤ ‖z‖ ^ 2} =
    if a < b then ENNReal.ofReal (1 - a / b) * (volume : Measure ℂ) (ball 0 1) else 0 := by
  have hkey : ∀ z : ℂ, (1 - b) * (a + ‖z‖ ^ 2) ≤ ‖z‖ ^ 2 ↔ (1 - b) * a ≤ b * ‖z‖ ^ 2 := by
    intro z
    have : (1 - b) * (a + ‖z‖ ^ 2) = (1 - b) * a + ‖z‖ ^ 2 - b * ‖z‖ ^ 2 := by ring
    constructor <;> intro h <;> linarith
  have hset : {z : ℂ | a + ‖z‖ ^ 2 < 1 ∧ (1 - b) * (a + ‖z‖ ^ 2) ≤ ‖z‖ ^ 2} =
      ball (0 : ℂ) (Real.sqrt (1 - a)) \ ball (0 : ℂ) (Real.sqrt ((1 - b) * a / b)) := by
    ext z
    have hz1 : ‖z‖ < Real.sqrt (1 - a) ↔ ‖z‖ ^ 2 < 1 - a := by
      constructor
      · intro h
        have hpos : 0 < Real.sqrt (1 - a) := lt_of_le_of_lt (norm_nonneg z) h
        have hsq : ‖z‖ ^ 2 < Real.sqrt (1 - a) ^ 2 := by nlinarith [norm_nonneg z]
        rwa [Real.sq_sqrt (by linarith [Real.sqrt_pos.mp hpos])] at hsq
      · intro h
        have h1 : 0 ≤ 1 - a := by linarith [sq_nonneg ‖z‖]
        rw [← Real.sqrt_sq (norm_nonneg z)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) h
    have hz2 : ‖z‖ < Real.sqrt ((1 - b) * a / b) ↔ ‖z‖ ^ 2 < (1 - b) * a / b := by
      have hnn : 0 ≤ (1 - b) * a / b := div_nonneg (mul_nonneg (by linarith) ha) hb0.le
      constructor
      · intro h
        have hpos : 0 < Real.sqrt ((1 - b) * a / b) := lt_of_le_of_lt (norm_nonneg z) h
        have hsq : ‖z‖ ^ 2 < Real.sqrt ((1 - b) * a / b) ^ 2 := by nlinarith [norm_nonneg z]
        rwa [Real.sq_sqrt hnn] at hsq
      · intro h
        rw [← Real.sqrt_sq (norm_nonneg z)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) h
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Metric.mem_ball, dist_zero_right, hz1, hz2]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by linarith, fun h3 => ?_⟩
      have h4 : (1 - b) * a ≤ b * ‖z‖ ^ 2 := (hkey z).mp h2
      have h5 : (1 - b) * a / b ≤ ‖z‖ ^ 2 := by
        rw [div_le_iff₀ hb0]
        linarith
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨by linarith, (hkey z).mpr ?_⟩
      have h3 : (1 - b) * a / b ≤ ‖z‖ ^ 2 := not_lt.mp h2
      rw [div_le_iff₀ hb0] at h3
      linarith
  by_cases hab : a < b
  · rw [ite_eq_left hab, hset]
    have hR : Real.sqrt ((1 - b) * a / b) ≤ Real.sqrt (1 - a) := by
      apply Real.sqrt_le_sqrt
      rw [div_le_iff₀ hb0]
      nlinarith
    have hsub : ball (0 : ℂ) (Real.sqrt ((1 - b) * a / b)) ⊆
        ball (0 : ℂ) (Real.sqrt (1 - a)) := Metric.ball_subset_ball hR
    have hnn : 0 ≤ (1 - b) * a / b := div_nonneg (mul_nonneg (by linarith) ha) hb0.le
    have hfin : (volume : Measure ℂ) (ball 0 (Real.sqrt ((1 - b) * a / b))) ≠ ⊤ :=
      measure_ball_lt_top.ne
    rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet hfin]
    have h1a : 0 ≤ 1 - a := by linarith
    have hsq1 : Real.sqrt (1 - a) ^ 2 = 1 - a := Real.sq_sqrt h1a
    have hsq2 : Real.sqrt ((1 - b) * a / b) ^ 2 = (1 - b) * a / b := Real.sq_sqrt hnn
    have h1b : 0 ≤ 1 - a / b := by
      rw [sub_nonneg, div_le_one hb0]
      exact hab.le
    have hEq : (1 - a / b) + (1 - b) * a / b = 1 - a := by
      field_simp
      ring
    have hadd : ENNReal.ofReal (1 - a / b) * (volume : Measure ℂ) (ball 0 1) +
        (volume : Measure ℂ) (ball 0 (Real.sqrt ((1 - b) * a / b))) =
        (volume : Measure ℂ) (ball 0 (Real.sqrt (1 - a))) := by
      rw [volume_ball_complex (Real.sqrt_nonneg _), volume_ball_complex (Real.sqrt_nonneg _),
        hsq1, hsq2, ← add_mul, ← ENNReal.ofReal_add h1b hnn, hEq]
    exact (ENNReal.eq_sub_of_add_eq hfin hadd).symm
  · rw [ite_eq_right hab]
    have hempty : {z : ℂ | a + ‖z‖ ^ 2 < 1 ∧ (1 - b) * (a + ‖z‖ ^ 2) ≤ ‖z‖ ^ 2} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      have h3 : (1 - b) * a ≤ b * ‖z‖ ^ 2 := (hkey z).mp h2
      have h4 : ‖z‖ ^ 2 < 1 - a := by linarith
      nlinarith
    rw [hempty, measure_empty]

/-! ### The cone over the cap inside the unit ball -/

private lemma finrank_euclid_complex (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ (Fin n → ℂ)), Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, Complex.finrank_real_complex, smul_eq_mul]
  ring

/-- The measure of the fiber over `y` of the unit ball of `EuclideanSpace ℂ (Fin n) × ℂ`. -/
private def ballFiber (n : ℕ) (y : EuclideanSpace ℂ (Fin n)) : ℝ≥0∞ :=
  if ‖y‖ ^ 2 < 1 then ENNReal.ofReal (1 - ‖y‖ ^ 2) * (volume : Measure ℂ) (ball 0 1) else 0

private lemma measurable_ballFiber (n : ℕ) : Measurable (ballFiber n) := by
  unfold ballFiber
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (isOpen_lt (continuous_norm.pow 2) continuous_const).measurableSet
  · exact (ENNReal.measurable_ofReal.comp
      (continuous_const.sub (continuous_norm.pow 2)).measurable).mul measurable_const

private lemma volume_fiber_eq_ballFiber (n : ℕ) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    (y : EuclideanSpace ℂ (Fin n)) :
    (volume : Measure ℂ)
      {z : ℂ | ‖y‖ ^ 2 + ‖z‖ ^ 2 < 1 ∧ (1 - b) * (‖y‖ ^ 2 + ‖z‖ ^ 2) ≤ ‖z‖ ^ 2} =
    ballFiber n ((Real.sqrt b)⁻¹ • y) := by
  rw [volume_fiber hb0 hb1 (sq_nonneg _)]
  have hnorm : ‖(Real.sqrt b)⁻¹ • y‖ ^ 2 = ‖y‖ ^ 2 / b := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hb0), mul_pow,
      inv_pow, Real.sq_sqrt hb0.le, div_eq_mul_inv, mul_comm]
  have hlt : ‖y‖ ^ 2 / b < 1 ↔ ‖y‖ ^ 2 < b := by
    rw [div_lt_iff₀ hb0, one_mul]
  simp only [ballFiber, hnorm, hlt]

/-- The Lebesgue measure of the truncated cone
`{x : ‖x‖² < 1, (1 - b)‖x‖² ≤ |x_last|²}` is `bⁿ` times the volume of the unit ball. -/
private lemma volume_capCone (n : ℕ) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    (volume : Measure (EuclideanSpace ℂ (Fin (n + 1))))
      {x | ‖x‖ ^ 2 < 1 ∧ (1 - b) * ‖x‖ ^ 2 ≤ ‖x.ofLp (Fin.last n)‖ ^ 2} =
    ENNReal.ofReal (b ^ n) *
      (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))) (ball 0 1) := by
  let g := fun x : EuclideanSpace ℂ (Fin (n + 1)) => (splitIsometry n x).ofLp
  have hmp : MeasurePreserving g volume volume := measurePreserving_split n
  let P : Set (EuclideanSpace ℂ (Fin n) × ℂ) :=
    {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1 ∧ (1 - b) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ≤ ‖p.2‖ ^ 2}
  have hP : MeasurableSet P := by
    have h1 : Continuous (fun p : EuclideanSpace ℂ (Fin n) × ℂ => ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) :=
      (continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)
    have h2 : Continuous (fun p : EuclideanSpace ℂ (Fin n) × ℂ => ‖p.2‖ ^ 2) :=
      continuous_snd.norm.pow 2
    exact (isOpen_lt h1 continuous_const).measurableSet.inter
      (isClosed_le (continuous_const.mul h1) h2).measurableSet
  have hpre : {x : EuclideanSpace ℂ (Fin (n + 1)) |
      ‖x‖ ^ 2 < 1 ∧ (1 - b) * ‖x‖ ^ 2 ≤ ‖x.ofLp (Fin.last n)‖ ^ 2} = g ⁻¹' P := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, P]
    rw [norm_sq_split]
    rfl
  have h1 : (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))) (g ⁻¹' P) =
      (volume.prod volume) P := by
    rw [← Measure.map_apply hmp.measurable hP, hmp.map_eq]
    rfl
  rw [hpre, h1, Measure.prod_apply hP]
  have hfib : ∀ y : EuclideanSpace ℂ (Fin n),
      (volume : Measure ℂ) (Prod.mk y ⁻¹' P) = ballFiber n ((Real.sqrt b)⁻¹ • y) := by
    intro y
    have hset : Prod.mk y ⁻¹' P =
        {z : ℂ | ‖y‖ ^ 2 + ‖z‖ ^ 2 < 1 ∧ (1 - b) * (‖y‖ ^ 2 + ‖z‖ ^ 2) ≤ ‖z‖ ^ 2} := rfl
    rw [hset]
    exact volume_fiber_eq_ballFiber n hb0 hb1 y
  simp_rw [hfib]
  have hscale : ∫⁻ y, ballFiber n ((Real.sqrt b)⁻¹ • y)
      ∂(volume : Measure (EuclideanSpace ℂ (Fin n))) =
      ENNReal.ofReal (b ^ n) *
        ∫⁻ y, ballFiber n y ∂(volume : Measure (EuclideanSpace ℂ (Fin n))) := by
    have hmap : Measure.map (fun y : EuclideanSpace ℂ (Fin n) => (Real.sqrt b)⁻¹ • y) volume =
        ENNReal.ofReal |((Real.sqrt b)⁻¹ ^ Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))⁻¹| •
          volume :=
      Measure.map_addHaar_smul volume (inv_ne_zero (Real.sqrt_pos.mpr hb0).ne')
    rw [← lintegral_map (measurable_ballFiber n) (measurable_const_smul _), hmap,
      lintegral_smul_measure, smul_eq_mul, finrank_euclid_complex]
    congr 1
    have h1 : (Real.sqrt b)⁻¹ ^ (2 * n) = b⁻¹ ^ n := by
      rw [pow_mul, inv_pow, Real.sq_sqrt hb0.le]
    rw [h1, inv_pow, inv_inv, abs_of_pos (pow_pos hb0 n)]
  have hball : ∫⁻ y, ballFiber n y ∂(volume : Measure (EuclideanSpace ℂ (Fin n))) =
      (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))) (ball 0 1) := by
    let Q : Set (EuclideanSpace ℂ (Fin n) × ℂ) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1}
    have hQ : MeasurableSet Q :=
      (isOpen_lt ((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2))
        continuous_const).measurableSet
    have hq1 : (volume.prod volume) Q =
        ∫⁻ y, (volume : Measure ℂ) (Prod.mk y ⁻¹' Q)
          ∂(volume : Measure (EuclideanSpace ℂ (Fin n))) := Measure.prod_apply hQ
    have hq2 : ∀ y : EuclideanSpace ℂ (Fin n),
        (volume : Measure ℂ) (Prod.mk y ⁻¹' Q) = ballFiber n y := by
      intro y
      have hset : Prod.mk y ⁻¹' Q =
          {z : ℂ | ‖y‖ ^ 2 + ‖z‖ ^ 2 < 1 ∧ (1 - 1) * (‖y‖ ^ 2 + ‖z‖ ^ 2) ≤ ‖z‖ ^ 2} := by
        ext z
        simp [Q]
      rw [hset, volume_fiber zero_lt_one le_rfl (sq_nonneg _)]
      simp only [ballFiber, div_one]
    have hq3 : (volume.prod volume) Q =
        (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))) (ball 0 1) := by
      have hpreQ : g ⁻¹' Q = ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 := by
        ext x
        simp only [Set.mem_preimage, Q, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
        rw [← norm_sq_split]
        constructor <;> intro h <;> nlinarith [norm_nonneg x]
      rw [← hpreQ, ← Measure.map_apply hmp.measurable hQ, hmp.map_eq]
      rfl
    rw [← hq3, hq1]
    simp_rw [hq2]
  rw [hscale, hball]

/-- The truncated cone is null when `b = 0`. -/
private lemma volume_capCone_zero (n : ℕ) (hn : 1 ≤ n) :
    (volume : Measure (EuclideanSpace ℂ (Fin (n + 1))))
      {x | ‖x‖ ^ 2 < 1 ∧ ‖x‖ ^ 2 ≤ ‖x.ofLp (Fin.last n)‖ ^ 2} = 0 := by
  have : NeZero n := ⟨by omega⟩
  let g := fun x : EuclideanSpace ℂ (Fin (n + 1)) => (splitIsometry n x).ofLp
  have hmp : MeasurePreserving g volume volume := measurePreserving_split n
  have hsub : {x : EuclideanSpace ℂ (Fin (n + 1)) |
      ‖x‖ ^ 2 < 1 ∧ ‖x‖ ^ 2 ≤ ‖x.ofLp (Fin.last n)‖ ^ 2} ⊆
      g ⁻¹' ({(0 : EuclideanSpace ℂ (Fin n))} ×ˢ (univ : Set ℂ)) := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
    rcases hx with ⟨_, hx2⟩
    have hsq := norm_sq_split n x
    have h2 : ‖x.ofLp (Fin.last n)‖ ^ 2 = ‖(g x).2‖ ^ 2 := rfl
    have h0 : ‖(g x).1‖ ^ 2 = 0 := by linarith [hx2, hsq, h2, sq_nonneg ‖(g x).1‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply hmp.measurable (MeasurableSet.prod (measurableSet_singleton 0)
    MeasurableSet.univ), hmp.map_eq]
  change (volume.prod volume) ({(0 : EuclideanSpace ℂ (Fin n))} ×ˢ (univ : Set ℂ)) = 0
  rw [Measure.prod_prod, measure_singleton, zero_mul]

/-! ### The cap measure -/

/-- The cap `1 − |v_r|² ≤ b` has Haar measure `b^{r−1}`. -/
theorem haarVec_cap {r : ℕ} (hr : 2 ≤ r) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (haarVec r {v : UnitVec r |
      1 - ‖v.1.ofLp ⟨r - 1, by omega⟩‖ ^ 2 ≤ b}).toReal = b ^ (r - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  let S : Set (UnitVec (n + 1)) := {v | 1 - ‖v.1.ofLp (Fin.last n)‖ ^ 2 ≤ b}
  have hS : MeasurableSet S := by
    have hcont : Continuous (fun v : UnitVec (n + 1) => ‖v.1.ofLp (Fin.last n)‖ ^ 2) :=
      (((continuous_apply (Fin.last n)).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin (n + 1) => ℂ))).norm.pow 2).comp
        continuous_subtype_val
    exact (isClosed_le (continuous_const.sub hcont) continuous_const).measurableSet
  have hset : {v : UnitVec (n + 1) | 1 - ‖v.1.ofLp ⟨n + 1 - 1, by omega⟩‖ ^ 2 ≤ b} = S := rfl
  let T' : Set (EuclideanSpace ℂ (Fin (n + 1))) :=
    {x | ‖x‖ ^ 2 < 1 ∧ (1 - b) * ‖x‖ ^ 2 ≤ ‖x.ofLp (Fin.last n)‖ ^ 2}
  have hsub1 : Ioo (0 : ℝ) 1 • (Subtype.val '' S) ⊆ T' := by
    rintro x ⟨t, ht, y, hy, rfl⟩
    rcases hy with ⟨v, hv, rfl⟩
    have hnorm : ‖t • v.1‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, mem_sphere_zero_iff_norm.mp v.2, mul_one]
    simp only [T', Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rw [hnorm]
      calc t ^ 2 = t * t := by ring
        _ < t * 1 := mul_lt_mul_of_pos_left ht.2 ht.1
        _ = t := mul_one t
        _ < 1 := ht.2
    · rw [hnorm]
      have hlast : (t • v.1).ofLp (Fin.last n) = t * v.1.ofLp (Fin.last n) := rfl
      rw [hlast, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      have hvS : 1 - ‖v.1.ofLp (Fin.last n)‖ ^ 2 ≤ b := hv
      calc (1 - b) * t ^ 2 ≤ ‖v.1.ofLp (Fin.last n)‖ ^ 2 * t ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)
        _ = (t * ‖v.1.ofLp (Fin.last n)‖) ^ 2 := by ring
  have hsub2 : T' ⊆ (Ioo (0 : ℝ) 1 • (Subtype.val '' S)) ∪ {0} := by
    intro x hx
    by_cases hx0 : x = 0
    · right
      exact hx0
    · left
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hvS : 1 - ‖(‖x‖⁻¹ • x).ofLp (Fin.last n)‖ ^ 2 ≤ b := by
        have hlast : (‖x‖⁻¹ • x).ofLp (Fin.last n) = ‖x‖⁻¹ * x.ofLp (Fin.last n) := rfl
        rw [hlast, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hxpos]
        have h4 : ‖x‖ ^ 2 * ‖x‖⁻¹ ^ 2 = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hxpos.ne', one_pow]
        have h3 : (1 - b) * (‖x‖ ^ 2 * ‖x‖⁻¹ ^ 2) ≤ (‖x‖⁻¹ * ‖x.ofLp (Fin.last n)‖) ^ 2 := by
          calc (1 - b) * (‖x‖ ^ 2 * ‖x‖⁻¹ ^ 2)
              = (1 - b) * ‖x‖ ^ 2 * ‖x‖⁻¹ ^ 2 := by ring
            _ ≤ ‖x.ofLp (Fin.last n)‖ ^ 2 * ‖x‖⁻¹ ^ 2 :=
                mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)
            _ = (‖x‖⁻¹ * ‖x.ofLp (Fin.last n)‖) ^ 2 := by ring
        rw [h4, mul_one] at h3
        linarith
      have hmem : ‖x‖⁻¹ • x ∈ sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hxpos,
          inv_mul_cancel₀ hxpos.ne']
      refine ⟨‖x‖, ⟨hxpos, ?_⟩, ‖x‖⁻¹ • x, ⟨⟨‖x‖⁻¹ • x, hmem⟩, hvS, rfl⟩, ?_⟩
      · nlinarith [hx.1, norm_nonneg x]
      · simp only [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
  have hcone : (volume : Measure (EuclideanSpace ℂ (Fin (n + 1))))
      (Ioo (0 : ℝ) 1 • (Subtype.val '' S)) = volume T' := by
    refine le_antisymm (measure_mono hsub1) ?_
    calc volume T' ≤ volume ((Ioo (0 : ℝ) 1 • (Subtype.val '' S)) ∪ {0}) := measure_mono hsub2
      _ ≤ volume (Ioo (0 : ℝ) 1 • (Subtype.val '' S)) + volume {0} := measure_union_le _ _
      _ = volume (Ioo (0 : ℝ) 1 • (Subtype.val '' S)) := by rw [measure_singleton, add_zero]
  rw [hset, haarVec, Measure.smul_apply, smul_eq_mul, Measure.toSphere_apply' volume hS,
    Measure.toSphere_apply_univ, hcone]
  rcases eq_or_lt_of_le hb0 with rfl | hb0'
  · have hT0 : volume T' = 0 := by
      have hTeq : T' = {x | ‖x‖ ^ 2 < 1 ∧ ‖x‖ ^ 2 ≤ ‖x.ofLp (Fin.last n)‖ ^ 2} := by
        ext x
        simp [T']
      rw [hTeq]
      exact volume_capCone_zero n hn
    rw [hT0, mul_zero, mul_zero, ENNReal.toReal_zero]
    exact (zero_pow (by omega)).symm
  · rw [volume_capCone n hb0' hb1]
    have hEq : (↑(Module.finrank ℝ (EuclideanSpace ℂ (Fin (n + 1)))) *
          (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))) (ball 0 1))⁻¹ *
        (↑(Module.finrank ℝ (EuclideanSpace ℂ (Fin (n + 1)))) *
          (ENNReal.ofReal (b ^ n) *
            (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))) (ball 0 1))) =
        ENNReal.ofReal (b ^ n) := by
      let d : ℝ≥0∞ := ↑(Module.finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))))
      let volB : ℝ≥0∞ := (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))) (ball 0 1)
      have hvolB0 : volB ≠ 0 := (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      have hvolBtop : volB ≠ ⊤ := measure_ball_lt_top.ne
      have hd0 : d ≠ 0 := by
        change (↑(Module.finrank ℝ (EuclideanSpace ℂ (Fin (n + 1)))) : ℝ≥0∞) ≠ 0
        rw [Nat.cast_ne_zero, finrank_euclid_complex]
        omega
      have hdtop : d ≠ ⊤ := ENNReal.natCast_ne_top _
      change (d * volB)⁻¹ * (d * (ENNReal.ofReal (b ^ n) * volB)) = ENNReal.ofReal (b ^ n)
      calc (d * volB)⁻¹ * (d * (ENNReal.ofReal (b ^ n) * volB))
          = ENNReal.ofReal (b ^ n) * ((d * volB)⁻¹ * (d * volB)) := by ring
        _ = ENNReal.ofReal (b ^ n) := by
          rw [ENNReal.inv_mul_cancel (mul_ne_zero hd0 hvolB0) (ENNReal.mul_ne_top hdtop hvolBtop),
            mul_one]
    rw [hEq, ENNReal.toReal_ofReal (pow_nonneg hb0 n)]
    rfl

end

end Decoupling.Achievability
