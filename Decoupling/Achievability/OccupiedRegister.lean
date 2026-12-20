import Decoupling.Achievability.PolynomialModel
import Decoupling.Achievability.PolarControl

/-!
# The occupied register: multipliers, `F`, `E`, the polynomial surjection, the bases,
# `Wmat`, `omegaMat`

Issues #13–#16, steps A3–A5, tasks T3 and T4 of the A3–A5 design (revision 4).

Contents.

* §1 Bounded measurable multipliers on the `L²` register: `regMul` with
  `coeFn_regMul`, `mulReg_add`, `mulReg_smul`, `mulReg_star` and
  `norm_regMul_le`.
* §2 The entries of the tensor power of the polar control: `mulEntry` with
  `measurable_mulEntry` and `norm_mulEntry_le`.
* §3 The occupied subspace `F` in polynomial coordinates: `regF`,
  `regVec_mem_regF`, `regF_le_polySym`, `polyToLp_symm`, `range_polyToLp_symm`,
  `finiteDimensional_regF`, `finrank_regF_le`, `regShift_mem_regF`.
* §4 The occupied subspace `E`: `regE`, `finiteDimensional_regE`,
  `regShift_mem_regE`, and the index types `FIndex`, `EIndex`.
* §5 The lower bound on the least eigenvalue: `p_le_one_div_r`.
* §6 The orthonormal bases `bF` of `F` and `bE` of `E`, the coordinates `fCoeff` of
  `f`, and the matrices `shiftMatF` and `shiftMatE` of the shift on `F` and on `E`,
  unitary, with their composition laws.
* §7 The transport matrix `Wmat : F ⊗ H^{⊗s} → E ⊗ H^{⊗s}` with its isometry law
  `Wmatᴴ * Wmat = 1`, the dimension bounds `dim F ≤ dim E ≤ r^{2s} · dim F`, the
  projection `Wmat * Wmatᴴ` onto the image of `Wmat` (equal to `1` exactly when
  `dim E = dim F`), the compression identity, and the intertwining
  `PiE_mul_Wmat` (Eq. `sm:eq:intertwine`).
* §8 The states `omegaMat` and `omegaMat'`.

Nothing here imports `Generator.lean`, `Cancellation.lean` or `WeightVectors.lean`.
-/

open scoped Matrix.Norms.Frobenius MatrixOrder BigOperators ComplexOrder Matrix
  InnerProductSpace

open Decoupling.Representation MeasureTheory Metric Set QIT QIT.TensorPower

namespace Decoupling.Achievability

noncomputable section

/-! ## §1 Bounded measurable multipliers on the register -/

private lemma memLp_regMul {r : ℕ} (m : MatSphere r → ℂ) (hm : Measurable m) (B : ℝ)
    (hb : ∀ A, ‖m A‖ ≤ B) (u : Register r) :
    MemLp (fun A => m A * u A) 2 (sphereMeasure r) :=
  MemLp.of_le ((Lp.memLp u).const_smul B) (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
    (Filter.Eventually.of_forall fun A => by
      rw [norm_mul, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hb A).trans (le_abs_self B)) (norm_nonneg _))

/-- The multiplier by `m` as a function on the register. -/
private def regMulFun {r : ℕ} (m : MatSphere r → ℂ) (hm : Measurable m) (B : ℝ)
    (hb : ∀ A, ‖m A‖ ≤ B) (u : Register r) : Register r :=
  (memLp_regMul m hm B hb u).toLp (fun A => m A * u A)

private lemma coeFn_regMulFun {r : ℕ} (m : MatSphere r → ℂ) (hm : Measurable m) (B : ℝ)
    (hb : ∀ A, ‖m A‖ ≤ B) (u : Register r) :
    regMulFun m hm B hb u =ᵐ[sphereMeasure r] fun A => m A * u A :=
  MemLp.coeFn_toLp _

private lemma regMulFun_add {r : ℕ} (m : MatSphere r → ℂ) (hm : Measurable m) (B : ℝ)
    (hb : ∀ A, ‖m A‖ ≤ B) (u v : Register r) :
    regMulFun m hm B hb (u + v) = regMulFun m hm B hb u + regMulFun m hm B hb v := by
  apply Lp.ext
  filter_upwards [coeFn_regMulFun m hm B hb (u + v),
    Lp.coeFn_add (regMulFun m hm B hb u) (regMulFun m hm B hb v),
    coeFn_regMulFun m hm B hb u, coeFn_regMulFun m hm B hb v, Lp.coeFn_add u v] with A h1 h2 h3 h4 h5
  rw [h1, h2, h5]
  simp only [Pi.add_apply]
  rw [h3, h4, mul_add]

private lemma regMulFun_smul {r : ℕ} (m : MatSphere r → ℂ) (hm : Measurable m) (B : ℝ)
    (hb : ∀ A, ‖m A‖ ≤ B) (c : ℂ) (u : Register r) :
    regMulFun m hm B hb (c • u) = c • regMulFun m hm B hb u := by
  apply Lp.ext
  filter_upwards [coeFn_regMulFun m hm B hb (c • u),
    Lp.coeFn_smul c (regMulFun m hm B hb u), coeFn_regMulFun m hm B hb u,
    Lp.coeFn_smul c u] with A h1 h2 h3 h4
  rw [h1, h2, h4]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [h3]
  ring

private lemma norm_regMulFun_le {r : ℕ} (m : MatSphere r → ℂ) (hm : Measurable m) (B : ℝ)
    (hb : ∀ A, ‖m A‖ ≤ B) (u : Register r) :
    ‖regMulFun m hm B hb u‖ ≤ ‖B‖ * ‖u‖ := by
  have h1 : eLpNorm (regMulFun m hm B hb u) 2 (sphereMeasure r) =
      eLpNorm (fun A => m A * u A) 2 (sphereMeasure r) :=
    eLpNorm_congr_ae (coeFn_regMulFun m hm B hb u)
  have h2 : eLpNorm (fun A => m A * u A) 2 (sphereMeasure r) ≤
      eLpNorm ((B : ℝ) • ⇑u) 2 (sphereMeasure r) :=
    eLpNorm_mono_ae (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
      (Filter.Eventually.of_forall fun A => by
        rw [norm_mul, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hb A).trans (le_abs_self B)) (norm_nonneg _))
  have h3 : eLpNorm ((B : ℝ) • ⇑u) 2 (sphereMeasure r) = ‖B‖ₑ * eLpNorm u 2 (sphereMeasure r) :=
    eLpNorm_const_smul B u 2 (sphereMeasure r)
  have h23 : eLpNorm (regMulFun m hm B hb u) 2 (sphereMeasure r) ≤
      ‖B‖ₑ * eLpNorm u 2 (sphereMeasure r) := by
    rw [h1]
    exact h2.trans_eq h3
  rw [Lp.norm_def, Lp.norm_def]
  calc ENNReal.toReal (eLpNorm (regMulFun m hm B hb u) 2 (sphereMeasure r))
      ≤ ENNReal.toReal (‖B‖ₑ * eLpNorm u 2 (sphereMeasure r)) :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top (Lp.eLpNorm_ne_top u)) h23
    _ = ‖B‖ * ENNReal.toReal (eLpNorm u 2 (sphereMeasure r)) := by
        rw [ENNReal.toReal_mul, toReal_enorm]

private def regMulₗ {r : ℕ} (m : MatSphere r → ℂ) (hm : Measurable m) (B : ℝ)
    (hb : ∀ A, ‖m A‖ ≤ B) : Register r →ₗ[ℂ] Register r where
  toFun := regMulFun m hm B hb
  map_add' := regMulFun_add m hm B hb
  map_smul' := regMulFun_smul m hm B hb

/-- Bounded measurable multipliers act on the `L²` register.  The bound is a
parameter: the first design fixed it to `1`, which made `rotVec_mem_regE`
unprovable for a general amplitude `ψ`. -/
def regMul {r : ℕ} (m : MatSphere r → ℂ) (hm : Measurable m) (B : ℝ)
    (hb : ∀ A, ‖m A‖ ≤ B) : Register r →L[ℂ] Register r :=
  (regMulₗ m hm B hb).mkContinuous ‖B‖ (norm_regMulFun_le m hm B hb)

/-- The multiplier acts pointwise almost everywhere. -/
theorem coeFn_regMul {r : ℕ} (m : MatSphere r → ℂ) (hm : Measurable m) (B : ℝ)
    (hb : ∀ A, ‖m A‖ ≤ B) (u : Register r) :
    regMul m hm B hb u =ᵐ[sphereMeasure r] fun A => m A * u A :=
  coeFn_regMulFun m hm B hb u

/-- The norm bound of the multiplier. -/
theorem norm_regMul_le {r : ℕ} (m : MatSphere r → ℂ) (hm : Measurable m) (B : ℝ)
    (hb : ∀ A, ‖m A‖ ≤ B) (u : Register r) :
    ‖regMul m hm B hb u‖ ≤ ‖B‖ * ‖u‖ :=
  norm_regMulFun_le m hm B hb u

theorem mulReg_add {r : ℕ} (m : MatSphere r → ℂ) (hm : Measurable m) (B : ℝ)
    (hb : ∀ A, ‖m A‖ ≤ B) (u v : Register r) :
    regMul m hm B hb (u + v) = regMul m hm B hb u + regMul m hm B hb v :=
  map_add (regMul m hm B hb) u v

theorem mulReg_smul {r : ℕ} (m : MatSphere r → ℂ) (hm : Measurable m) (B : ℝ)
    (hb : ∀ A, ‖m A‖ ≤ B) (c : ℂ) (u : Register r) :
    regMul m hm B hb (c • u) = c • regMul m hm B hb u :=
  map_smul (regMul m hm B hb) c u

/-- The multiplier by `star ∘ m` is the star of `regMul m` (`Star (Register r)` is
`Lp.instStarSubtypeAEEqFunMemAddSubgroup`). -/
theorem mulReg_star {r : ℕ} (m : MatSphere r → ℂ) (hm : Measurable m) (B : ℝ)
    (hb : ∀ A, ‖m A‖ ≤ B) (u : Register r) :
    star (regMul m hm B hb u) =
      regMul (fun A => star (m A)) (Complex.continuous_conj.measurable.comp hm) B
        (fun A => (norm_star (m A)).le.trans (hb A)) (star u) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (regMul m hm B hb u), coeFn_regMul m hm B hb u,
    coeFn_regMul (fun A => star (m A)) (Complex.continuous_conj.measurable.comp hm) B
      (fun A => (norm_star (m A)).le.trans (hb A)) (star u), Lp.coeFn_star u] with A h1 h2 h3 h4
  rw [h1, h3, h4]
  simp only [Pi.star_apply]
  rw [h2, star_mul, mul_comm]

/-! ## §2 The entries of the tensor power of the polar control -/

/-- `(x(A)^{⊗s})_{αβ}` as a function of the sphere point. -/
def mulEntry (r s : ℕ) (C : PolarControl r) (α β : Word r s) (A : MatSphere r) : ℂ :=
  ∏ i, (C.control A : Mat r) (α i) (β i)

private lemma measurable_finset_prod {α ι : Type*} [MeasurableSpace α] (t : Finset ι)
    (f : ι → α → ℂ)
    (hf : ∀ i ∈ t, Measurable (f i)) : Measurable (fun a => ∏ i ∈ t, f i a) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact measurable_const
  | insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_matEntry {r : ℕ} (C : PolarControl r) (a b : Fin r) :
    Measurable (fun A : MatSphere r => (C.control A : Mat r) a b) :=
  (matEntryCLM a b).continuous.measurable.comp C.hmeas

theorem measurable_mulEntry (r s : ℕ) (C : PolarControl r) (α β : Word r s) :
    Measurable (mulEntry r s C α β) :=
  measurable_finset_prod Finset.univ (fun i A => (C.control A : Mat r) (α i) (β i))
    fun i _ => measurable_matEntry C (α i) (β i)

private lemma norm_entry_le_one {r : ℕ} (U : Matrix.unitaryGroup (Fin r) ℂ) (a b : Fin r) :
    ‖(U : Mat r) a b‖ ≤ 1 := by
  have hU : (U : Mat r) * (U : Mat r)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hrow : ∑ x, ‖(U : Mat r) a x‖ ^ 2 = 1 := by
    have h1 : ((U : Mat r) * (U : Mat r)ᴴ) a a = 1 := by
      rw [hU]
      simp
    rw [Matrix.mul_apply] at h1
    simp only [Matrix.conjTranspose_apply] at h1
    have h2 : ∀ x, (U : Mat r) a x * star ((U : Mat r) a x) = ((‖(U : Mat r) a x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [h2] at h1
    exact_mod_cast h1
  have hle : ‖(U : Mat r) a b‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun x => ‖(U : Mat r) a x‖ ^ 2) (fun x _ => sq_nonneg _)
      (Finset.mem_univ b)).trans_eq hrow
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp hle

private lemma norm_finset_prod_le {ι : Type*} (t : Finset ι) (f : ι → ℂ) :
    ‖∏ i ∈ t, f i‖ ≤ ∏ i ∈ t, ‖f i‖ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

theorem norm_mulEntry_le (r s : ℕ) (C : PolarControl r) (α β : Word r s) (A : MatSphere r) :
    ‖mulEntry r s C α β A‖ ≤ 1 := by
  unfold mulEntry
  refine (norm_finset_prod_le Finset.univ (fun i : Fin s => (C.control A : Mat r) (α i) (β i))).trans ?_
  have h1 : (∏ i : Fin s, ‖(C.control A : Mat r) (α i) (β i)‖) ≤ ∏ _i : Fin s, (1 : ℝ) :=
    Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ =>
      norm_entry_le_one (C.control A) (α i) (β i)
  exact h1.trans_eq Finset.prod_const_one

/-! ## §3 The occupied subspace `F` in polynomial coordinates -/

/-- The shifts compose on vectors.  (`DFunLike.congr_fun` on `regShift_mul` is
unusable here: the definitional check on `LinearIsometry.comp` over the `L²`
register exceeds the default elaboration budget.) -/
private lemma regShift_mul_apply {r : ℕ} (V W : Matrix.unitaryGroup (Fin r) ℂ)
    (u : Register r) :
    regShift r V (regShift r W u) = regShift r (V * W) u := by
  have h := congrArg LinearIsometry.toLinearMap (regShift_mul r V W)
  have h' := LinearMap.congr_fun h u
  exact h'.symm

/-- `F = span{L(V)f}` (Eq. `sm:eq:spaces`). -/
def regF (r n : ℕ) (D : Mat r) : Submodule ℂ (Register r) :=
  Submodule.span ℂ (Set.range fun V : Matrix.unitaryGroup (Fin r) ℂ => regShift r V (regVec r n D))

theorem regVec_mem_regF (r n : ℕ) (D : Mat r) : regVec r n D ∈ regF r n D := by
  have h : regVec r n D = regShift r 1 (regVec r n D) := by
    rw [regShift_one, LinearIsometry.id_apply]
  rw [h]
  exact Submodule.subset_span ⟨1, rfl⟩

theorem regF_le_polySym (r n : ℕ) (D : Mat r) :
    regF r n D ≤ LinearMap.range ((polyToLp r n).comp (polySym r n).subtype) := by
  refine Submodule.span_le.mpr ?_
  rintro u ⟨V, rfl⟩
  refine ⟨⟨shiftMat r n V *ᵥ fPoly r n D, ?_⟩, ?_⟩
  · exact cyclicPoly_le_polySym r n D (Submodule.subset_span ⟨V, rfl⟩)
  · change polyToLp r n (shiftMat r n V *ᵥ fPoly r n D) = regShift r V (regVec r n D)
    rw [polyToLp_shiftMat, polyToLp_fPoly]

/-- Every cyclic coefficient vector is sent by `polyToLp` into `F`: the
generators `shiftMat V *ᵥ fPoly` go to `regShift V (regVec)` by
`polyToLp_shiftMat` and `polyToLp_fPoly`.  This is the well-definedness of
`polyToLp_symm`. -/
theorem cyclicPoly_le_comap_regF (r n : ℕ) (D : Mat r) :
    cyclicPoly r n D ≤ (regF r n D).comap (polyToLp r n) := by
  refine Submodule.span_le.mpr ?_
  rintro c ⟨V, rfl⟩
  change polyToLp r n (shiftMat r n V *ᵥ fPoly r n D) ∈ regF r n D
  rw [polyToLp_shiftMat, polyToLp_fPoly]
  exact Submodule.subset_span ⟨V, rfl⟩

/-- `polyToLp` as a surjection from the cyclic polynomial span onto `F` (T3). The
domain is `cyclicPoly r n D`, **not** `polySym r n` (§0, item 6). -/
def polyToLp_symm (r n : ℕ) (D : Mat r) : cyclicPoly r n D →ₗ[ℂ] regF r n D :=
  ((polyToLp r n).comp (cyclicPoly r n D).subtype).codRestrict (regF r n D) fun c =>
    cyclicPoly_le_comap_regF r n D c.2

/-- `polyToLp_symm` is onto `F`. Stated as a surjection: no injectivity, no
uniqueness of polynomials on the sphere (R15). -/
theorem range_polyToLp_symm (r n : ℕ) (D : Mat r) :
    LinearMap.range (polyToLp_symm r n D) = ⊤ := by
  have hgen : regF r n D ≤
      LinearMap.range ((regF r n D).subtype.comp (polyToLp_symm r n D)) := by
    refine Submodule.span_le.mpr ?_
    rintro u ⟨V, rfl⟩
    refine ⟨⟨shiftMat r n V *ᵥ fPoly r n D, Submodule.subset_span ⟨V, rfl⟩⟩, ?_⟩
    change polyToLp r n (shiftMat r n V *ᵥ fPoly r n D) = regShift r V (regVec r n D)
    rw [polyToLp_shiftMat, polyToLp_fPoly]
  apply eq_top_iff.mpr
  intro u _
  have hu : (u : Register r) ∈
      LinearMap.range ((regF r n D).subtype.comp (polyToLp_symm r n D)) := hgen u.2
  rcases hu with ⟨c, hc⟩
  exact ⟨c, Subtype.ext hc⟩

instance finiteDimensional_regF (r n : ℕ) (D : Mat r) : FiniteDimensional ℂ (regF r n D) := by
  have : FiniteDimensional ℂ (polySym r n) := by
    rw [polySym_eq_wordSymmetricSubspace]
    exact finiteDimensional_wordSymmetricSubspace (r * r) n
  have h : FiniteDimensional ℂ (LinearMap.range ((polyToLp r n).comp (polySym r n).subtype)) :=
    LinearMap.finiteDimensional_range _
  exact Submodule.finiteDimensional_of_le (regF_le_polySym r n D)

theorem finrank_regF_le (r n : ℕ) (hr : 0 < r) (D : Mat r) :
    Module.finrank ℂ (regF r n D) ≤ symDim r n := by
  have h1 : Module.finrank ℂ (regF r n D) ≤
      Module.finrank ℂ (LinearMap.range ((polyToLp r n).comp (polySym r n).subtype)) :=
    Submodule.finrank_mono (regF_le_polySym r n D)
  have h2 : Module.finrank ℂ (LinearMap.range ((polyToLp r n).comp (polySym r n).subtype)) ≤
      Module.finrank ℂ (polySym r n) := LinearMap.finrank_range_le _
  rw [finrank_polySym r n hr] at h2
  exact h1.trans h2

theorem regShift_mem_regF (r n : ℕ) (D : Mat r) (V : Matrix.unitaryGroup (Fin r) ℂ) :
    ∀ u ∈ regF r n D, regShift r V u ∈ regF r n D := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨W, rfl⟩
    rw [regShift_mul_apply V W (regVec r n D)]
    exact Submodule.subset_span ⟨V * W, rfl⟩
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
    rw [map_add (regShift r V) x y]
    exact add_mem ihx ihy
  | smul c x _ ih =>
    rw [map_smul (regShift r V) c x]
    exact Submodule.smul_mem _ c ih

/-! ## §4 The occupied subspace `E` -/

/-- `E = span{ A ↦ (x(A)^{⊗s})_{αβ} u(A) : u ∈ F }` (Eq. `sm:eq:spaces`). -/
def regE (r n s : ℕ) (D : Mat r) (C : PolarControl r) : Submodule ℂ (Register r) :=
  Submodule.span ℂ {u | ∃ (α β : Word r s) (f : Register r), f ∈ regF r n D ∧
    u = regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1 (norm_mulEntry_le r s C α β) f}

/-- The index type of a basis of `F`. -/
abbrev FIndex (r n : ℕ) (D : Mat r) := Fin (Module.finrank ℂ (regF r n D))

/-- The index type of a basis of `E`. -/
abbrev EIndex (r n s : ℕ) (D : Mat r) (C : PolarControl r) :=
  Fin (Module.finrank ℂ (regE r n s D C))

/-- Under the a.e. equivariance of the control, the multiplier `(x^{⊗s})_{αβ}`
becomes the linear combination of the multipliers `(x^{⊗s})_{γβ}` with the
coefficients `∏_i conj(V_{γ_i α_i})`. -/
private lemma mulEntry_mulLeft {r s : ℕ} (C : PolarControl r)
    (V : Matrix.unitaryGroup (Fin r) ℂ) (α β : Word r s) (A : MatSphere r)
    (hA : C.control (mulLeft r V⁻¹ A) = V⁻¹ * C.control A) :
    mulEntry r s C α β (mulLeft r V⁻¹ A) =
      ∑ γ : Word r s, (∏ i, star ((V : Mat r) (γ i) (α i))) * mulEntry r s C γ β A := by
  unfold mulEntry
  rw [hA, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.inv_val]
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun γ _ => Finset.prod_mul_distrib

private lemma coeFn_finset_smul_sum {r : ℕ} {ι : Type*} [Finite ι] (t : Finset ι) (c : ι → ℂ)
    (g : ι → Register r) :
    (∑ i ∈ t, c i • g i : Register r) =ᵐ[sphereMeasure r] fun A => ∑ i ∈ t, c i * g i A := by
  refine (Lp.coeFn_fun_finsetSum t (fun i => c i • g i)).trans ?_
  filter_upwards [Filter.eventually_all.mpr (fun i => Lp.coeFn_smul (c i) (g i))] with A hA
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [Pi.smul_apply, smul_eq_mul] using hA i

private lemma regShift_regMul_mulEntry {r s : ℕ} (C : PolarControl r)
    (V : Matrix.unitaryGroup (Fin r) ℂ) (α β : Word r s) (f : Register r) :
    regShift r V (regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
        (norm_mulEntry_le r s C α β) f) =
      ∑ γ : Word r s, (∏ i, star ((V : Mat r) (γ i) (α i))) •
        regMul (mulEntry r s C γ β) (measurable_mulEntry r s C γ β) 1
          (norm_mulEntry_le r s C γ β) (regShift r V f) := by
  apply Lp.ext
  have hF : regShift r V f =ᵐ[sphereMeasure r] f ∘ mulLeft r V⁻¹ :=
    Lp.coeFn_compMeasurePreserving f (measurePreserving_mulLeft r V⁻¹)
  have hL : regShift r V (regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
      (norm_mulEntry_le r s C α β) f) =ᵐ[sphereMeasure r]
      fun A => mulEntry r s C α β (mulLeft r V⁻¹ A) * f (mulLeft r V⁻¹ A) := by
    have h1 : regShift r V (regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
        (norm_mulEntry_le r s C α β) f) =ᵐ[sphereMeasure r]
        (regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
          (norm_mulEntry_le r s C α β) f) ∘ mulLeft r V⁻¹ :=
      Lp.coeFn_compMeasurePreserving (regMul (mulEntry r s C α β)
        (measurable_mulEntry r s C α β) 1 (norm_mulEntry_le r s C α β) f)
        (measurePreserving_mulLeft r V⁻¹)
    have h2 : (regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
        (norm_mulEntry_le r s C α β) f) ∘ mulLeft r V⁻¹ =ᵐ[sphereMeasure r]
        (fun A => mulEntry r s C α β A * f A) ∘ mulLeft r V⁻¹ :=
      (measurePreserving_mulLeft r V⁻¹).quasiMeasurePreserving.ae_eq_comp
        (coeFn_regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
          (norm_mulEntry_le r s C α β) f)
    exact h1.trans h2
  have hR : (∑ γ : Word r s, (∏ i, star ((V : Mat r) (γ i) (α i))) •
        regMul (mulEntry r s C γ β) (measurable_mulEntry r s C γ β) 1
          (norm_mulEntry_le r s C γ β) (regShift r V f)) =ᵐ[sphereMeasure r]
      fun A => ∑ γ : Word r s, (∏ i, star ((V : Mat r) (γ i) (α i))) *
        (mulEntry r s C γ β A * f (mulLeft r V⁻¹ A)) := by
    refine (coeFn_finset_smul_sum Finset.univ _ _).trans ?_
    filter_upwards [Filter.eventually_all.mpr (fun γ => coeFn_regMul (mulEntry r s C γ β)
        (measurable_mulEntry r s C γ β) 1 (norm_mulEntry_le r s C γ β) (regShift r V f)), hF]
      with A h1 h2
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [h1 γ, h2]
    rfl
  filter_upwards [hL, hR, C.hequiv V] with A hA hB hC
  rw [hA, hB, mulEntry_mulLeft C V α β A hC, Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ _ => by ring

theorem regShift_mem_regE (r n s : ℕ) (D : Mat r) (C : PolarControl r)
    (V : Matrix.unitaryGroup (Fin r) ℂ) :
    ∀ u ∈ regE r n s D C, regShift r V u ∈ regE r n s D C := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨α, β, f, hf, rfl⟩
    rw [regShift_regMul_mulEntry C V α β f]
    refine Submodule.sum_mem _ fun γ _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨γ, β, regShift r V f, regShift_mem_regF r n D V f hf, rfl⟩
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
    rw [map_add (regShift r V) x y]
    exact add_mem ihx ihy
  | smul c x _ ih =>
    rw [map_smul (regShift r V) c x]
    exact Submodule.smul_mem _ c ih

instance finiteDimensional_regE (r n s : ℕ) (D : Mat r) (C : PolarControl r) :
    FiniteDimensional ℂ (regE r n s D C) := by
  have h : regE r n s D C = ⨆ p : Word r s × Word r s,
      LinearMap.range ((regMul (mulEntry r s C p.1 p.2) (measurable_mulEntry r s C p.1 p.2) 1
        (norm_mulEntry_le r s C p.1 p.2)).toLinearMap.comp (regF r n D).subtype) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro u ⟨α, β, f, hf, rfl⟩
      exact Submodule.mem_iSup_of_mem (α, β) ⟨⟨f, hf⟩, rfl⟩
    · refine iSup_le fun p => ?_
      rintro u ⟨⟨f, hf⟩, rfl⟩
      exact Submodule.subset_span ⟨p.1, p.2, f, hf, rfl⟩
  rw [h]
  have : ∀ p : Word r s × Word r s, FiniteDimensional ℂ (LinearMap.range
      ((regMul (mulEntry r s C p.1 p.2) (measurable_mulEntry r s C p.1 p.2) 1
        (norm_mulEntry_le r s C p.1 p.2)).toLinearMap.comp (regF r n D).subtype)) :=
    fun _ => LinearMap.finiteDimensional_range _
  exact Submodule.finiteDimensional_iSup _

/-! ## §5 The lower bound on the least eigenvalue -/

/-- `r·a ≤ 1` is derived, not assumed (deliverable of T3).  The proof is the
identity `D² − p𝕀 = (D − √p·𝕀)² + 2√p·(D − √p·𝕀)`: the two summands on the
right are positive semidefinite, so `p·𝕀 ≤ D²`, and `Tr(D²) = 1` gives
`p·r ≤ 1`. -/
theorem p_le_one_div_r {r : ℕ} (hr : 0 < r) (D : Mat r) (hD : D.PosSemidef)
    (htr : (D * D).trace = 1) (p : ℝ) (hp : 0 < p)
    (hpD : ((Real.sqrt p : ℝ) : ℂ) • (1 : Mat r) ≤ D) : p ≤ 1 / (r : ℝ) := by
  -- `hD` is the hypothesis of the design's statement; the argument below does
  -- not need it, since `√p·𝕀 ≤ D` already makes `D − √p·𝕀` positive semidefinite.
  have _ : D.IsHermitian := hD.isHermitian
  set c : ℂ := ((Real.sqrt p : ℝ) : ℂ)
  let A : Mat r := D - c • 1
  have hA : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hpD)
  have hc : c * c = (p : ℂ) := by
    dsimp only [c]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp.le]
  have hsq : (A * A).PosSemidef := by
    have h1 := (Matrix.PosSemidef.one (n := Fin r) (R := ℂ)).conjTranspose_mul_mul_same A
    rw [Matrix.mul_one, hA.isHermitian.eq] at h1
    exact h1
  have hsmul : ((2 * c) • A).PosSemidef := hA.smul (by simp [Complex.le_def, c])
  have hid : D * D - (p : ℂ) • (1 : Mat r) = A * A + (2 * c) • A := by
    have hD' : D = A + c • 1 := by simp [A]
    rw [← hc, hD']
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, one_mul, mul_one, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hpsd : (D * D - (p : ℂ) • (1 : Mat r)).PosSemidef := by
    rw [hid]
    exact hsq.add hsmul
  have hnn : 0 ≤ ((D * D - (p : ℂ) • (1 : Mat r)).trace).re :=
    (Complex.le_def.mp hpsd.trace_nonneg).1
  have htrace : ((D * D - (p : ℂ) • (1 : Mat r)).trace).re = 1 - p * (r : ℝ) := by
    simp [Matrix.trace_sub, Matrix.trace_smul, htr, Matrix.trace_one]
  rw [htrace] at hnn
  have hpr : p * (r : ℝ) ≤ 1 := by linarith
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < (r : ℝ))).mpr hpr

/-! ## §1 The bases of `F` and of `E` -/

/-- The standard orthonormal basis of `F`. -/
noncomputable def bF (r n : ℕ) (D : Mat r) : OrthonormalBasis (FIndex r n D) ℂ (regF r n D) :=
  stdOrthonormalBasis ℂ (regF r n D)

/-- The standard orthonormal basis of `E`. -/
noncomputable def bE (r n s : ℕ) (D : Mat r) (C : PolarControl r) :
    OrthonormalBasis (EIndex r n s D C) ℂ (regE r n s D C) :=
  stdOrthonormalBasis ℂ (regE r n s D C)

/-- `f` in the basis of `F`. -/
def fCoeff (r n : ℕ) (D : Mat r) : FIndex r n D → ℂ :=
  fun ι => ⟪(((bF r n D ι : regF r n D) : Register r)), regVec r n D⟫_ℂ

/-! ## §2 The matrices of `L(V)` on `F` and on `E` -/

/-- Matrix of `L(V)` on `F` (well defined by `regShift_mem_regF`). -/
def shiftMatF (r n : ℕ) (D : Mat r) (V : Matrix.unitaryGroup (Fin r) ℂ) : CMatrix (FIndex r n D) :=
  Matrix.of fun ι ι' => ⟪(((bF r n D ι : regF r n D) : Register r)),
    regShift r V (((bF r n D ι' : regF r n D) : Register r))⟫_ℂ

/-- Matrix of `L(V)` on `E` (well defined by `regShift_mem_regE`). -/
def shiftMatE (r n s : ℕ) (D : Mat r) (C : PolarControl r)
    (V : Matrix.unitaryGroup (Fin r) ℂ) : CMatrix (EIndex r n s D C) :=
  Matrix.of fun κ κ' => ⟪(((bE r n s D C κ : regE r n s D C) : Register r)),
    regShift r V (((bE r n s D C κ' : regE r n s D C) : Register r))⟫_ℂ


private lemma regShift_one_apply {r : ℕ} (u : Register r) : regShift r 1 u = u := by
  rw [regShift_one]
  rfl

/-- The shift restricted to an invariant subspace `p`. -/
private def shiftLin (r : ℕ) (V : Matrix.unitaryGroup (Fin r) ℂ) (p : Submodule ℂ (Register r))
    (hp : ∀ u ∈ p, regShift r V u ∈ p) : p →ₗ[ℂ] p :=
  LinearMap.codRestrict p (LinearMap.domRestrict (regShift r V).toLinearMap p)
    (fun u => hp u u.2)

private lemma shiftLin_apply (r : ℕ) (V : Matrix.unitaryGroup (Fin r) ℂ)
    (p : Submodule ℂ (Register r)) (hp : ∀ u ∈ p, regShift r V u ∈ p) (u : p) :
    (shiftLin r V p hp u : Register r) = regShift r V (u : Register r) := rfl

/-- The shift on an invariant subspace, as a linear isometry equiv. -/
private def shiftEquiv (r : ℕ) (V : Matrix.unitaryGroup (Fin r) ℂ) (p : Submodule ℂ (Register r))
    (hp : ∀ u ∈ p, regShift r V u ∈ p) (hpV : ∀ u ∈ p, regShift r V⁻¹ u ∈ p) :
    p ≃ₗᵢ[ℂ] p :=
  LinearIsometryEquiv.ofSurjective
    (LinearMap.isometryOfInner (shiftLin r V p hp) (fun x y => by
      rw [Submodule.coe_inner, Submodule.coe_inner, shiftLin_apply, shiftLin_apply,
        LinearIsometry.inner_map_map]))
    (fun y => ⟨⟨regShift r V⁻¹ (y : Register r), hpV y y.2⟩, by
      apply Subtype.ext
      rw [LinearMap.coe_isometryOfInner, shiftLin_apply, regShift_mul_apply, mul_inv_cancel,
        regShift_one_apply]⟩)

private lemma shiftEquiv_apply (r : ℕ) (V : Matrix.unitaryGroup (Fin r) ℂ)
    (p : Submodule ℂ (Register r)) (hp : ∀ u ∈ p, regShift r V u ∈ p)
    (hpV : ∀ u ∈ p, regShift r V⁻¹ u ∈ p) (u : p) :
    (shiftEquiv r V p hp hpV u : Register r) = regShift r V (u : Register r) := rfl

/-- The two invariance hypotheses of `shiftEquiv` for `F`. -/
private lemma regF_invariant (r n : ℕ) (D : Mat r) (V : Matrix.unitaryGroup (Fin r) ℂ) :
    (∀ u ∈ regF r n D, regShift r V u ∈ regF r n D) ∧
      (∀ u ∈ regF r n D, regShift r V⁻¹ u ∈ regF r n D) :=
  ⟨regShift_mem_regF r n D V, regShift_mem_regF r n D V⁻¹⟩

/-- The two invariance hypotheses of `shiftEquiv` for `E`. -/
private lemma regE_invariant (r n s : ℕ) (D : Mat r) (C : PolarControl r)
    (V : Matrix.unitaryGroup (Fin r) ℂ) :
    (∀ u ∈ regE r n s D C, regShift r V u ∈ regE r n s D C) ∧
      (∀ u ∈ regE r n s D C, regShift r V⁻¹ u ∈ regE r n s D C) :=
  ⟨regShift_mem_regE r n s D C V, regShift_mem_regE r n s D C V⁻¹⟩

/-- `shiftMatF` is the matrix of the restricted shift in the basis `bF`. -/
private lemma shiftMatF_eq_toMatrix (r n : ℕ) (D : Mat r) (V : Matrix.unitaryGroup (Fin r) ℂ) :
    shiftMatF r n D V = LinearMap.toMatrix (bF r n D).toBasis (bF r n D).toBasis
      ((shiftEquiv r V (regF r n D) (regF_invariant r n D V).1 (regF_invariant r n D V).2).toLinearMap) := by
  ext ι ι'
  rw [shiftMatF, Matrix.of_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, Submodule.coe_inner]
  rfl

/-- `shiftMatE` is the matrix of the restricted shift in the basis `bE`. -/
private lemma shiftMatE_eq_toMatrix (r n s : ℕ) (D : Mat r) (C : PolarControl r)
    (V : Matrix.unitaryGroup (Fin r) ℂ) :
    shiftMatE r n s D C V = LinearMap.toMatrix (bE r n s D C).toBasis (bE r n s D C).toBasis
      ((shiftEquiv r V (regE r n s D C) (regE_invariant r n s D C V).1
        (regE_invariant r n s D C V).2).toLinearMap) := by
  ext κ κ'
  rw [shiftMatE, Matrix.of_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, Submodule.coe_inner]
  rfl

/-- `shiftMatF V` is unitary: it is the matrix of a linear isometry of `F`. -/
theorem shiftMatF_mem_unitaryGroup (r n : ℕ) (D : Mat r) (V : Matrix.unitaryGroup (Fin r) ℂ) :
    shiftMatF r n D V ∈ Matrix.unitaryGroup (FIndex r n D) ℂ := by
  rw [shiftMatF_eq_toMatrix]
  exact LinearIsometryEquiv.toMatrix_mem_unitaryGroup _ _ _

/-- `shiftMatE V` is unitary: it is the matrix of a linear isometry of `E`. -/
theorem shiftMatE_mem_unitaryGroup (r n s : ℕ) (D : Mat r) (C : PolarControl r)
    (V : Matrix.unitaryGroup (Fin r) ℂ) :
    shiftMatE r n s D C V ∈ Matrix.unitaryGroup (EIndex r n s D C) ℂ := by
  rw [shiftMatE_eq_toMatrix]
  exact LinearIsometryEquiv.toMatrix_mem_unitaryGroup _ _ _

/-- The restricted shifts compose. -/
private lemma shiftEquiv_comp (r : ℕ) (V W : Matrix.unitaryGroup (Fin r) ℂ)
    (p : Submodule ℂ (Register r)) (hpV : ∀ u ∈ p, regShift r V u ∈ p)
    (hpW : ∀ u ∈ p, regShift r W u ∈ p) (hpVW : ∀ u ∈ p, regShift r (V * W) u ∈ p)
    (hpVi : ∀ u ∈ p, regShift r V⁻¹ u ∈ p) (hpWi : ∀ u ∈ p, regShift r W⁻¹ u ∈ p)
    (hpVWi : ∀ u ∈ p, regShift r (V * W)⁻¹ u ∈ p) :
    ((shiftEquiv r V p hpV hpVi).toLinearMap).comp ((shiftEquiv r W p hpW hpWi).toLinearMap) =
      (shiftEquiv r (V * W) p hpVW hpVWi).toLinearMap := by
  refine LinearMap.ext fun u => Subtype.ext ?_
  show (regShift r V (regShift r W (u : Register r)) : Register r) = regShift r (V * W) (u : Register r)
  exact regShift_mul_apply V W u

/-- The composition law of `shiftMatF`. -/
theorem shiftMatF_mul (r n : ℕ) (D : Mat r) (V W : Matrix.unitaryGroup (Fin r) ℂ) :
    shiftMatF r n D (V * W) = shiftMatF r n D V * shiftMatF r n D W := by
  rw [shiftMatF_eq_toMatrix, shiftMatF_eq_toMatrix, shiftMatF_eq_toMatrix,
    ← LinearMap.toMatrix_comp]
  rw [shiftEquiv_comp]

/-- The composition law of `shiftMatE`. -/
theorem shiftMatE_mul (r n s : ℕ) (D : Mat r) (C : PolarControl r)
    (V W : Matrix.unitaryGroup (Fin r) ℂ) :
    shiftMatE r n s D C (V * W) = shiftMatE r n s D C V * shiftMatE r n s D C W := by
  rw [shiftMatE_eq_toMatrix, shiftMatE_eq_toMatrix, shiftMatE_eq_toMatrix,
    ← LinearMap.toMatrix_comp]
  rw [shiftEquiv_comp]

/-! ## §3 The transport matrix `Wmat` -/

/-- `W : F ⊗ H^{⊗s} → E ⊗ H^{⊗s}`, `W(u ⊗ e_β) = Σ_α ((x^{⊗s})_{αβ} · u) ⊗ e_α`. -/
def Wmat (r n s : ℕ) (D : Mat r) (C : PolarControl r) :
    Matrix (EIndex r n s D C × Word r s) (FIndex r n D × Word r s) ℂ :=
  Matrix.of fun q p =>
    ⟪(((bE r n s D C q.1 : regE r n s D C) : Register r)),
      regMul (mulEntry r s C q.2 p.2) (measurable_mulEntry r s C q.2 p.2) 1
        (norm_mulEntry_le r s C q.2 p.2) (((bF r n D p.1 : regF r n D) : Register r))⟫_ℂ

/-- The multiplier `(x^{⊗s})_{αβ} ·` of `Wmat`. -/
private abbrev mulE (r s : ℕ) (C : PolarControl r) (α β : Word r s) : Register r →L[ℂ] Register r :=
  regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1 (norm_mulEntry_le r s C α β)

private lemma mulEntry_eq_diagUnitaryMatrix (r s : ℕ) (C : PolarControl r) (α β : Word r s)
    (A : MatSphere r) :
    mulEntry r s C α β A = diagUnitaryMatrix r s (C.control A) α β := rfl

/-- Pointwise unitarity of the tensor power of the control. -/
private lemma sum_star_mulEntry_mulEntry (r s : ℕ) (C : PolarControl r) (β β' : Word r s)
    (A : MatSphere r) :
    ∑ α : Word r s, star (mulEntry r s C α β A) * mulEntry r s C α β' A =
      if β = β' then 1 else 0 := by
  have h := diagUnitaryMatrix_star_mul_self r s (C.control A)
  rw [Matrix.star_eq_conjTranspose] at h
  have h' := congrFun (congrFun h β) β'
  simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply] at h'
  simp only [mulEntry_eq_diagUnitaryMatrix]
  exact h'

/-- The inner product of two multipliers, as an integral. -/
private lemma inner_mulE (r s : ℕ) (C : PolarControl r) (α β β' : Word r s) (f g : Register r) :
    ⟪mulE r s C α β f, mulE r s C α β' g⟫_ℂ =
      ∫ A : MatSphere r, star ((f : MatSphere r → ℂ) A) * (g : MatSphere r → ℂ) A *
        (star (mulEntry r s C α β A) * mulEntry r s C α β' A) ∂sphereMeasure r := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
      (norm_mulEntry_le r s C α β) f, coeFn_regMul (mulEntry r s C α β') (measurable_mulEntry r s C α β') 1
      (norm_mulEntry_le r s C α β') g] with A h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_mul]
  ring

private lemma star_inner_flip {r : ℕ} (x y : Register r) : star ⟪x, y⟫_ℂ = ⟪y, x⟫_ℂ := by
  have h : (starRingEnd ℂ) ⟪x, y⟫_ℂ = ⟪y, x⟫_ℂ := inner_conj_symm y x
  rwa [starRingEnd_apply] at h

/-- Parseval's identity in `E`. -/
private lemma sum_inner_bE (r n s : ℕ) (D : Mat r) (C : PolarControl r) (x y : Register r)
    (hx : x ∈ regE r n s D C) (hy : y ∈ regE r n s D C) :
    ∑ κ, ⟪x, ((bE r n s D C κ : regE r n s D C) : Register r)⟫_ℂ *
        ⟪((bE r n s D C κ : regE r n s D C) : Register r), y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have h := OrthonormalBasis.sum_inner_mul_inner (bE r n s D C) ⟨x, hx⟩ ⟨y, hy⟩
  simpa [Submodule.coe_inner] using h

/-- The multipliers of `Wmat` map `F` into `E`, by the definition of `E`. -/
private lemma mulE_mem_regE (r n s : ℕ) (D : Mat r) (C : PolarControl r) (α β : Word r s)
    {f : Register r} (hf : f ∈ regF r n D) : mulE r s C α β f ∈ regE r n s D C :=
  Submodule.subset_span ⟨α, β, f, hf, rfl⟩

/-- `W` is an isometry: `Wᴴ W = 1`. -/
theorem Wmat_conjTranspose_mul_self (r n s : ℕ) (D : Mat r) (C : PolarControl r) :
    (Wmat r n s D C)ᴴ * Wmat r n s D C = 1 := by
  ext p p'
  show ∑ q, (Wmat r n s D C)ᴴ p q * Wmat r n s D C q p' = if p = p' then 1 else 0
  simp only [Matrix.conjTranspose_apply, Wmat, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  set f : Register r := ((bF r n D p.1 : regF r n D) : Register r) with hf
  set g : Register r := ((bF r n D p'.1 : regF r n D) : Register r) with hg
  set F : Word r s → MatSphere r → ℂ := fun α A =>
    star (f A) * (g A) * (star (mulEntry r s C α p.2 A) * mulEntry r s C α p'.2 A) with hF
  have hmem : ∀ α : Word r s,
      mulE r s C α p.2 f ∈ regE r n s D C ∧ mulE r s C α p'.2 g ∈ regE r n s D C :=
    fun α => ⟨mulE_mem_regE r n s D C α p.2 (bF r n D p.1 : regF r n D).2,
      mulE_mem_regE r n s D C α p'.2 (bF r n D p'.1 : regF r n D).2⟩
  have hpar : ∀ α : Word r s,
      (∑ κ, star ⟪((bE r n s D C κ : regE r n s D C) : Register r),
          mulE r s C α p.2 f⟫_ℂ *
        ⟪((bE r n s D C κ : regE r n s D C) : Register r), mulE r s C α p'.2 g⟫_ℂ) =
      ∫ A : MatSphere r, F α A ∂sphereMeasure r := by
    intro α
    simp only [star_inner_flip]
    rw [sum_inner_bE r n s D C _ _ (hmem α).1 (hmem α).2, inner_mulE]
  have hint : ∀ α : Word r s, Integrable (F α) (sphereMeasure r) := by
    intro α
    have h1 := L2.integrable_inner (𝕜 := ℂ) (E := ℂ) (mulE r s C α p.2 f) (mulE r s C α p'.2 g)
    refine Integrable.congr h1 ?_
    filter_upwards [coeFn_regMul (mulEntry r s C α p.2) (measurable_mulEntry r s C α p.2) 1
        (norm_mulEntry_le r s C α p.2) f, coeFn_regMul (mulEntry r s C α p'.2)
        (measurable_mulEntry r s C α p'.2) 1 (norm_mulEntry_le r s C α p'.2) g] with A h2 h3
    rw [h2, h3]
    simp only [RCLike.inner_apply', RCLike.star_def, map_mul (starRingEnd ℂ), hF]
    ring
  have hsum : ∀ A : MatSphere r, ∑ α : Word r s, F α A =
      (if p.2 = p'.2 then 1 else 0) * (star (f A) * (g A)) := by
    intro A
    simp only [hF]
    rw [← Finset.mul_sum, sum_star_mulEntry_mulEntry r s C p.2 p'.2 A]
    ring
  simp_rw [hpar]
  rw [← integral_finsetSum _ (fun α _ => hint α), integral_congr_ae (Filter.Eventually.of_forall hsum),
    integral_const_mul]
  have hinner : ∫ A : MatSphere r, star (f A) * (g A) ∂sphereMeasure r = ⟪f, g⟫_ℂ := by
    rw [L2.inner_def]
    simp only [RCLike.inner_apply', RCLike.star_def]
  rw [hinner]
  have hb : ⟪f, g⟫_ℂ = if p.1 = p'.1 then 1 else 0 := by
    rw [hf, hg, ← Submodule.coe_inner, OrthonormalBasis.inner_eq_ite]
  rw [hb]
  by_cases hp : p = p'
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hp
    simp [hp]
  · by_cases h1 : p.1 = p'.1
    · have h2 : p.2 ≠ p'.2 := fun h2 => hp (Prod.ext_iff.mpr ⟨h1, h2⟩)
      simp [h2, hp]
    · simp [h1, hp]

/-- A matrix whose `mulVec` is injective has at most as many columns as rows. -/
private lemma card_le_of_mulVec_injective {m n : Type} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) (hM : ∀ x, M *ᵥ x = 0 → x = 0) :
    Fintype.card n ≤ Fintype.card m := by
  have hinj : Function.Injective (M.mulVecLin : (n → ℂ) →ₗ[ℂ] (m → ℂ)) := by
    intro x y hxy
    have hx : M *ᵥ (x - y) = 0 := by
      simp only [Matrix.mulVec_sub, Matrix.mulVecLin_apply] at hxy ⊢
      simp only [hxy, sub_self]
    exact sub_eq_zero.mp (hM _ hx)
  have hle := LinearMap.finrank_le_finrank_of_injective (f := M.mulVecLin) hinj
  simpa using hle

/-- A matrix whose `mulVec` is surjective has at most as many rows as columns. -/
private lemma card_le_of_mulVec_surjective {m n : Type} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) (hM : ∀ y, ∃ x, M *ᵥ x = y) :
    Fintype.card m ≤ Fintype.card n := by
  have hsurj : Function.Surjective (M.mulVecLin : (n → ℂ) →ₗ[ℂ] (m → ℂ)) := by
    intro y
    obtain ⟨x, hx⟩ := hM y
    exact ⟨x, hx⟩
  have hle := LinearMap.finrank_le_finrank_of_surjective (f := M.mulVecLin) hsurj
  simpa using hle

/-- A matrix with a left inverse over equal index types has a right inverse. -/
private lemma mul_conjTranspose_of_conjTranspose_mul {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix m n ℂ) (hcard : Fintype.card m = Fintype.card n)
    (hM : Mᴴ * M = 1) : M * Mᴴ = 1 := by
  have hinj : Function.Injective (M.mulVecLin : (n → ℂ) →ₗ[ℂ] (m → ℂ)) := by
    intro x y hxy
    have hx : M *ᵥ (x - y) = 0 := by
      simp only [Matrix.mulVec_sub, Matrix.mulVecLin_apply] at hxy ⊢
      simp only [hxy, sub_self]
    have h2 : Mᴴ *ᵥ (M *ᵥ (x - y)) = x - y := by rw [Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
    rw [hx, Matrix.mulVec_zero] at h2
    exact sub_eq_zero.mp h2.symm
  have hfr : Module.finrank ℂ (n → ℂ) = Module.finrank ℂ (m → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, hcard]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj
  have key : ∀ y, (M * Mᴴ) *ᵥ y = y := by
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    simp only [Matrix.mulVecLin_apply] at hx
    rw [← hx, Matrix.mulVec_mulVec, Matrix.mul_assoc, hM, Matrix.mul_one]
  refine Matrix.mulVec_injective (funext fun y => ?_)
  show (M * Mᴴ) *ᵥ y = (1 : Matrix m m ℂ) *ᵥ y
  rw [key y, Matrix.one_mulVec]

/-- The register is trivial when `r = 0` (the sphere `MatSphere 0` is empty). -/
private lemma subsingleton_register_zero : Subsingleton (Register 0) :=
  ⟨fun _ _ => Lp.ext (Filter.Eventually.of_forall fun A => isEmptyElim A)⟩

private lemma finrank_regF_zero (n : ℕ) (D : Mat 0) : Module.finrank ℂ (regF 0 n D) = 0 := by
  have h : regF 0 n D = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun x _ => subsingleton_register_zero.allEq (x : Register 0) 0
  rw [h]
  simp

private lemma finrank_regE_zero (n s : ℕ) (D : Mat 0) (C : PolarControl 0) :
    Module.finrank ℂ (regE 0 n s D C) = 0 := by
  have h : regE 0 n s D C = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun x _ => subsingleton_register_zero.allEq (x : Register 0) 0
  rw [h]
  simp

private lemma card_word (r s : ℕ) : Fintype.card (Word r s) = r ^ s := by
  simp

/-- The dimension bound that the isometry `Wᴴ W = 1` gives: `dim F ≤ dim E`. -/
theorem finrank_regF_le_finrank_regE (r n s : ℕ) (D : Mat r) (C : PolarControl r) :
    Module.finrank ℂ (regF r n D) ≤ Module.finrank ℂ (regE r n s D C) := by
  have hinj : ∀ x : FIndex r n D × Word r s → ℂ, Wmat r n s D C *ᵥ x = 0 → x = 0 := by
    intro x hx
    have h : (Wmat r n s D C)ᴴ *ᵥ (Wmat r n s D C *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, Wmat_conjTranspose_mul_self, Matrix.one_mulVec]
    rw [hx, Matrix.mulVec_zero] at h
    exact h.symm
  have hle := card_le_of_mulVec_injective (Wmat r n s D C) hinj
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_word] at hle
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    rw [finrank_regF_zero, finrank_regE_zero]
  · exact Nat.le_of_mul_le_mul_right hle (by positivity : 0 < r ^ s)

/-- The dimension count that the definition of `E` gives: `E` is spanned by the
`r^{2s} · dim F` vectors `mulEntry α β • f`, so `dim E ≤ r^{2s} · dim F`.  Together
with `finrank_regF_le_finrank_regE`: `dim F ≤ dim E ≤ r^{2s} · dim F`. -/
theorem finrank_regE_le (r n s : ℕ) (D : Mat r) (C : PolarControl r) :
    Module.finrank ℂ (regE r n s D C) ≤
      Fintype.card (Word r s × Word r s) * Module.finrank ℂ (regF r n D) := by
  -- the summation map `(f_p)_p ↦ ∑_p mulEntry p.1 p.2 • f_p`, whose range is `E`
  let T : (Word r s × Word r s → regF r n D) →ₗ[ℂ] Register r :=
    { toFun := fun g => ∑ p : Word r s × Word r s, mulE r s C p.1 p.2 (g p)
      map_add' := fun g h => by
        simp only [Pi.add_apply, Submodule.coe_add, map_add, Finset.sum_add_distrib]
      map_smul' := fun c g => by
        simp only [Pi.smul_apply, Submodule.coe_smul, map_smul, Finset.smul_sum, RingHom.id_apply] }
  have hrange : LinearMap.range T = regE r n s D C := by
    apply le_antisymm
    · rintro u ⟨g, rfl⟩
      exact Submodule.sum_mem _ fun p _ => mulE_mem_regE r n s D C p.1 p.2 (g p).2
    · rw [regE]
      refine Submodule.span_le.mpr ?_
      rintro u ⟨α, β, f, hf, rfl⟩
      refine ⟨fun p => if p = (α, β) then ⟨f, hf⟩ else 0, ?_⟩
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single (α, β)]
      · simp
      · intro b _ hb
        rw [ite_eq_right hb]
        simp
      · simp
  have hle := LinearMap.finrank_range_le T
  rw [hrange, Module.finrank_pi_fintype] at hle
  simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hle

/-- The dimension bounds on `E` and `F`: `dim F ≤ dim E ≤ r^{2s} · dim F`, the
conjunction of `finrank_regF_le_finrank_regE` and `finrank_regE_le`.  The two
dimensions are equal exactly when `Wmat * Wmatᴴ = 1`
(`Wmat_mul_conjTranspose_iff_finrank_regE`); no equality is asserted here. -/
theorem finrank_regE (r n s : ℕ) (D : Mat r) (C : PolarControl r) :
    Module.finrank ℂ (regF r n D) ≤ Module.finrank ℂ (regE r n s D C) ∧
      Module.finrank ℂ (regE r n s D C) ≤
        Fintype.card (Word r s × Word r s) * Module.finrank ℂ (regF r n D) :=
  ⟨finrank_regF_le_finrank_regE r n s D C, finrank_regE_le r n s D C⟩

/-- The converse isometry law `W Wᴴ = 1` holds exactly when `dim E = dim F`. -/
theorem Wmat_mul_conjTranspose_iff_finrank_regE (r n s : ℕ) (D : Mat r) (C : PolarControl r) :
    Wmat r n s D C * (Wmat r n s D C)ᴴ = 1 ↔
      Module.finrank ℂ (regE r n s D C) = Module.finrank ℂ (regF r n D) := by
  constructor
  · intro h
    have hsurj : ∀ y : EIndex r n s D C × Word r s → ℂ, ∃ x, Wmat r n s D C *ᵥ x = y := by
      intro y
      refine ⟨(Wmat r n s D C)ᴴ *ᵥ y, ?_⟩
      rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
    have hle := card_le_of_mulVec_surjective (Wmat r n s D C) hsurj
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_word] at hle
    have hge := finrank_regF_le_finrank_regE r n s D C
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      rw [finrank_regF_zero, finrank_regE_zero]
    · exact le_antisymm (Nat.le_of_mul_le_mul_right hle (by positivity : 0 < r ^ s)) hge
  · intro h
    have hcard : Fintype.card (EIndex r n s D C × Word r s) =
        Fintype.card (FIndex r n D × Word r s) := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, h]
    exact mul_conjTranspose_of_conjTranspose_mul _ hcard (Wmat_conjTranspose_mul_self r n s D C)

/-- The converse isometry law under the hypothesis `dim E = dim F`. -/
theorem Wmat_mul_conjTranspose_of_finrank_regE (r n s : ℕ) (D : Mat r) (C : PolarControl r)
    (h : Module.finrank ℂ (regE r n s D C) = Module.finrank ℂ (regF r n D)) :
    Wmat r n s D C * (Wmat r n s D C)ᴴ = 1 :=
  (Wmat_mul_conjTranspose_iff_finrank_regE r n s D C).mpr h

/-- For a matrix with a left inverse, `W Wᴴ` is idempotent. -/
private lemma mul_conjTranspose_mul_self_of_conjTranspose_mul {m n : Type} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] (W : Matrix m n ℂ) (hW : Wᴴ * W = 1) :
    (W * Wᴴ) * (W * Wᴴ) = W * Wᴴ := by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc W, hW, Matrix.mul_one]

/-- Compression through a matrix with a left inverse: if the Hermitian matrices `X` and
`Y` intertwine through `W`, `X * W = W * Y`, then `W * Y * Wᴴ` is the compression
`(W Wᴴ) X (W Wᴴ)` of `X` to the image of `W`, not `X` itself. -/
private lemma compression_of_intertwine {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (W : Matrix m n ℂ) (X : CMatrix m) (Y : CMatrix n)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hW : Wᴴ * W = 1) (h : X * W = W * Y) :
    (W * Wᴴ) * X * (W * Wᴴ) = W * Y * Wᴴ := by
  have h' : Wᴴ * X = Y * Wᴴ := by
    have ht : (X * W)ᴴ = (W * Y)ᴴ := by rw [h]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX.eq, hY.eq] at ht
    exact ht
  calc
    W * Wᴴ * X * (W * Wᴴ) = W * (Wᴴ * X) * (W * Wᴴ) := by rw [Matrix.mul_assoc W Wᴴ X]
    _ = W * (Y * Wᴴ) * (W * Wᴴ) := by rw [h']
    _ = W * Y * Wᴴ * (W * Wᴴ) := by rw [← Matrix.mul_assoc W Y Wᴴ]
    _ = W * Y * (Wᴴ * (W * Wᴴ)) := by rw [Matrix.mul_assoc (W * Y) Wᴴ (W * Wᴴ)]
    _ = W * Y * (Wᴴ * W * Wᴴ) := by rw [← Matrix.mul_assoc Wᴴ W Wᴴ]
    _ = W * Y * ((1 : CMatrix n) * Wᴴ) := by rw [hW]
    _ = W * Y * Wᴴ := by rw [Matrix.one_mul]

/-- `W Wᴴ` is an orthogonal projection (Hermitian and idempotent): the projection onto
the image of `W`.  `W` is an isometry `F ⊗ H^{⊗s} → E ⊗ H^{⊗s}`
(`Wmat_conjTranspose_mul_self`); `W Wᴴ` is `1` exactly when `dim E = dim F`
(`Wmat_mul_conjTranspose_iff_finrank_regE`). -/
theorem Wmat_mul_conjTranspose (r n s : ℕ) (D : Mat r) (C : PolarControl r) :
    (Wmat r n s D C * (Wmat r n s D C)ᴴ).IsHermitian ∧
      (Wmat r n s D C * (Wmat r n s D C)ᴴ) *
          (Wmat r n s D C * (Wmat r n s D C)ᴴ) = Wmat r n s D C * (Wmat r n s D C)ᴴ :=
  ⟨Matrix.isHermitian_mul_conjTranspose_self _,
    mul_conjTranspose_mul_self_of_conjTranspose_mul _ (Wmat_conjTranspose_mul_self r n s D C)⟩

/-- The transport identity in compression form: if the Hermitian `X` (on `E ⊗ H^{⊗s}`)
and `Y` (on `F ⊗ H^{⊗s}`) intertwine through `W`, `X * W = W * Y`, then
`W Y Wᴴ` is the compression of `X` to the image of `W`.  An operator on
`E ⊗ H^{⊗s}` and an operator of the form `W Y Wᴴ` therefore agree on the image of `W`,
not on the whole space. -/
theorem Wmat_conjTranspose_compression (r n s : ℕ) (D : Mat r) (C : PolarControl r)
    (X : CMatrix (EIndex r n s D C × Word r s)) (Y : CMatrix (FIndex r n D × Word r s))
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (h : X * Wmat r n s D C = Wmat r n s D C * Y) :
    (Wmat r n s D C * (Wmat r n s D C)ᴴ) * X * (Wmat r n s D C * (Wmat r n s D C)ᴴ) =
      Wmat r n s D C * Y * (Wmat r n s D C)ᴴ :=
  compression_of_intertwine _ _ _ hX hY (Wmat_conjTranspose_mul_self r n s D C) h

/-! ## §4 The intertwining `Π(V) W = W (L(V) ⊗ 𝕀)` -/



/-- `L(V)` acting on a multiplier, in terms of `mulE`. -/
private lemma regShift_mulE {r s : ℕ} (C : PolarControl r)
    (V : Matrix.unitaryGroup (Fin r) ℂ) (α β : Word r s) (f : Register r) :
    regShift r V (mulE r s C α β f) =
      ∑ γ : Word r s, (∏ i, star ((V : Mat r) (γ i) (α i))) • mulE r s C γ β (regShift r V f) := by
  apply Lp.ext
  have hF : regShift r V f =ᵐ[sphereMeasure r] f ∘ mulLeft r V⁻¹ :=
    Lp.coeFn_compMeasurePreserving f (measurePreserving_mulLeft r V⁻¹)
  have hL : regShift r V (mulE r s C α β f) =ᵐ[sphereMeasure r]
      fun A => mulEntry r s C α β (mulLeft r V⁻¹ A) * f (mulLeft r V⁻¹ A) := by
    have h1 : regShift r V (mulE r s C α β f) =ᵐ[sphereMeasure r]
        (mulE r s C α β f) ∘ mulLeft r V⁻¹ :=
      Lp.coeFn_compMeasurePreserving (mulE r s C α β f) (measurePreserving_mulLeft r V⁻¹)
    have h2 : (mulE r s C α β f) ∘ mulLeft r V⁻¹ =ᵐ[sphereMeasure r]
        (fun A => mulEntry r s C α β A * f A) ∘ mulLeft r V⁻¹ :=
      (measurePreserving_mulLeft r V⁻¹).quasiMeasurePreserving.ae_eq_comp
        (coeFn_regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
          (norm_mulEntry_le r s C α β) f)
    exact h1.trans h2
  have hR : (∑ γ : Word r s, (∏ i, star ((V : Mat r) (γ i) (α i))) •
        mulE r s C γ β (regShift r V f)) =ᵐ[sphereMeasure r]
      fun A => ∑ γ : Word r s, (∏ i, star ((V : Mat r) (γ i) (α i))) *
        (mulEntry r s C γ β A * f (mulLeft r V⁻¹ A)) := by
    refine (coeFn_finset_smul_sum Finset.univ _ _).trans ?_
    filter_upwards [Filter.eventually_all.mpr (fun γ => coeFn_regMul (mulEntry r s C γ β)
        (measurable_mulEntry r s C γ β) 1 (norm_mulEntry_le r s C γ β) (regShift r V f)), hF]
      with A h1 h2
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [h1 γ, h2]
    rfl
  filter_upwards [hL, hR, C.hequiv V] with A hA hB hC
  rw [hA, hB, mulEntry_mulLeft C V α β A hC, Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ _ => by ring

/-- The reversed form of `regShift_mulE`: `(V^{⊗s})_{αα'} · L(V)((x^{⊗s})_{α'β} · f)`,
summed over `α'`, is `(x^{⊗s})_{αβ} · L(V) f`. -/
private lemma sum_smul_regShift_mulE (r s : ℕ) (C : PolarControl r)
    (V : Matrix.unitaryGroup (Fin r) ℂ) (α β : Word r s) (f : Register r) :
    ∑ α' : Word r s, (diagUnitaryMatrix r s V α α') • regShift r V (mulE r s C α' β f) =
      mulE r s C α β (regShift r V f) := by
  -- `Matrix` is semireducible: the entries are read through a local function so
  -- that `rw` can abstract them (as `PolynomialModel.lean` does).
  set D : Word r s → Word r s → ℂ := diagUnitaryMatrix r s V with hDdef
  have hstar : ∀ γ α' : Word r s, (∏ i, star ((V : Mat r) (γ i) (α' i))) = star (D γ α') := by
    intro γ α'
    have h : D γ α' = ∏ i, (V : CMatrix (Fin r)) (γ i) (α' i) := diagUnitaryMatrix_apply r s V γ α'
    rw [h]
    exact (map_prod (starRingEnd ℂ) _ _).symm
  have hD : ∀ γ : Word r s, (∑ α' : Word r s, D α α' * star (D γ α')) = if α = γ then 1 else 0 := by
    intro γ
    have h := diagUnitaryMatrix_mul_star_self r s V
    have h' := congrFun (congrFun h α) γ
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply] at h'
    exact h'
  calc
    (∑ α' : Word r s, (diagUnitaryMatrix r s V α α') • regShift r V (mulE r s C α' β f))
        = ∑ α' : Word r s, (D α α') • regShift r V (mulE r s C α' β f) := rfl
    _ = ∑ α' : Word r s, (D α α') •
            ∑ γ : Word r s, (∏ i, star ((V : Mat r) (γ i) (α' i))) •
              mulE r s C γ β (regShift r V f) := by
              simp only [regShift_mulE]
    _ = ∑ α' : Word r s, ∑ γ : Word r s, (D α α' * star (D γ α')) •
            mulE r s C γ β (regShift r V f) := by
              refine Finset.sum_congr rfl fun α' _ => ?_
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun γ _ => ?_
              rw [hstar γ α', smul_smul]
    _ = ∑ γ : Word r s, ∑ α' : Word r s, (D α α' * star (D γ α')) •
            mulE r s C γ β (regShift r V f) := Finset.sum_comm
    _ = ∑ γ : Word r s, (∑ α' : Word r s, D α α' * star (D γ α')) •
            mulE r s C γ β (regShift r V f) := by
              refine Finset.sum_congr rfl fun γ _ => ?_
              rw [← Finset.sum_smul]
    _ = ∑ γ : Word r s, (if α = γ then (1 : ℂ) else 0) • mulE r s C γ β (regShift r V f) := by
              refine Finset.sum_congr rfl fun γ _ => ?_
              exact congrArg (fun c => c • mulE r s C γ β (regShift r V f)) (hD γ)
    _ = mulE r s C α β (regShift r V f) := by
              rw [Finset.sum_eq_single α]
              · simp
              · intro b _ hb
                rw [ite_eq_right (fun h => hb h.symm), zero_smul]
              · simp

/-- Parseval for the shift on `E`: the matrix of `L(V)` contracted against a
vector of `E` is the matrix of `L(V)` acting on that vector (entrywise form). -/
private lemma sum_shift_inner_bE (r n s : ℕ) (D : Mat r) (C : PolarControl r)
    (V : Matrix.unitaryGroup (Fin r) ℂ) (κ : EIndex r n s D C) (y : Register r)
    (hy : y ∈ regE r n s D C) :
    (∑ κ', ⟪((bE r n s D C κ : regE r n s D C) : Register r),
          regShift r V ((bE r n s D C κ' : regE r n s D C) : Register r)⟫_ℂ *
        ⟪((bE r n s D C κ' : regE r n s D C) : Register r), y⟫_ℂ) =
      ⟪((bE r n s D C κ : regE r n s D C) : Register r), regShift r V y⟫_ℂ := by
  have hVV : ∀ u : Register r, regShift r V (regShift r V⁻¹ u) = u := by
    intro u
    rw [regShift_mul_apply, mul_inv_cancel, regShift_one_apply]
  have h1 : ∀ κ' : EIndex r n s D C,
      ⟪((bE r n s D C κ : regE r n s D C) : Register r),
          regShift r V ((bE r n s D C κ' : regE r n s D C) : Register r)⟫_ℂ =
        ⟪regShift r V⁻¹ ((bE r n s D C κ : regE r n s D C) : Register r),
          ((bE r n s D C κ' : regE r n s D C) : Register r)⟫_ℂ := by
    intro κ'
    calc ⟪((bE r n s D C κ : regE r n s D C) : Register r),
            regShift r V ((bE r n s D C κ' : regE r n s D C) : Register r)⟫_ℂ
        = ⟪regShift r V (regShift r V⁻¹ ((bE r n s D C κ : regE r n s D C) : Register r)),
            regShift r V ((bE r n s D C κ' : regE r n s D C) : Register r)⟫_ℂ := by
              rw [hVV]
        _ = ⟪regShift r V⁻¹ ((bE r n s D C κ : regE r n s D C) : Register r),
            ((bE r n s D C κ' : regE r n s D C) : Register r)⟫_ℂ :=
          LinearIsometry.inner_map_map _ _ _
  simp only [h1]
  rw [sum_inner_bE r n s D C _ _ (regShift_mem_regE r n s D C V⁻¹ _ (bE r n s D C κ : regE r n s D C).2) hy]
  calc ⟪regShift r V⁻¹ ((bE r n s D C κ : regE r n s D C) : Register r), y⟫_ℂ
      = ⟪regShift r V (regShift r V⁻¹ ((bE r n s D C κ : regE r n s D C) : Register r)),
          regShift r V y⟫_ℂ := (LinearIsometry.inner_map_map _ _ _).symm
    _ = ⟪((bE r n s D C κ : regE r n s D C) : Register r), regShift r V y⟫_ℂ := by rw [hVV]

/-- The coordinates of a vector of `F` in the basis `bF` reproduce it. -/
private lemma sum_repr_bF (r n : ℕ) (D : Mat r) (x : Register r) (hx : x ∈ regF r n D) :
    ∑ ι, ⟪((bF r n D ι : regF r n D) : Register r), x⟫_ℂ • ((bF r n D ι : regF r n D) : Register r) =
      x := by
  have h := (bF r n D).sum_repr' (𝕜 := ℂ) ⟨x, hx⟩
  simpa [Submodule.coe_inner] using congrArg (fun v : regF r n D => (v : Register r)) h

/-- Contraction of the `α`-th column of `Wmat` against the coordinates of a vector of `F`. -/
private lemma sum_inner_mulE (r n s : ℕ) (D : Mat r) (C : PolarControl r) (α β : Word r s)
    (x : Register r) (hx : x ∈ regF r n D) (κ : EIndex r n s D C) :
    (∑ ι, ⟪((bE r n s D C κ : regE r n s D C) : Register r),
          mulE r s C α β ((bF r n D ι : regF r n D) : Register r)⟫_ℂ *
        ⟪((bF r n D ι : regF r n D) : Register r), x⟫_ℂ) =
      ⟪((bE r n s D C κ : regE r n s D C) : Register r), mulE r s C α β x⟫_ℂ := by
  have hterm : ∀ ι : FIndex r n D,
      ⟪((bE r n s D C κ : regE r n s D C) : Register r),
          mulE r s C α β ((bF r n D ι : regF r n D) : Register r)⟫_ℂ *
        ⟪((bF r n D ι : regF r n D) : Register r), x⟫_ℂ =
      ⟪((bE r n s D C κ : regE r n s D C) : Register r),
        ⟪((bF r n D ι : regF r n D) : Register r), x⟫_ℂ •
          mulE r s C α β ((bF r n D ι : regF r n D) : Register r)⟫_ℂ := by
    intro ι
    rw [inner_smul_right]
    ring
  simp only [hterm, ← inner_sum]
  congr 1
  have h2 : ∀ ι : FIndex r n D,
      ⟪((bF r n D ι : regF r n D) : Register r), x⟫_ℂ •
          mulE r s C α β ((bF r n D ι : regF r n D) : Register r) =
        mulE r s C α β (⟪((bF r n D ι : regF r n D) : Register r), x⟫_ℂ •
          ((bF r n D ι : regF r n D) : Register r)) := fun ι => (map_smul _ _ _).symm
  simp only [h2, ← map_sum]
  exact congrArg _ (sum_repr_bF r n D x hx)

/-- Eq. `sm:eq:intertwine`, `Π(V) W = W (L(V) ⊗ 𝕀)`: `regShift V` on `E` has the
matrix `shiftMatE V ⊗ₖ V^{⊗s}` in the transported basis. -/
theorem PiE_mul_Wmat (r n s : ℕ) (D : Mat r) (C : PolarControl r)
    (V : Matrix.unitaryGroup (Fin r) ℂ) :
    Matrix.kronecker (shiftMatE r n s D C V) (diagUnitaryMatrix r s V) * Wmat r n s D C =
      Wmat r n s D C * Matrix.kronecker (shiftMatF r n D V) (1 : CMatrix (Word r s)) := by
  ext q p
  obtain ⟨κ, α⟩ := q
  obtain ⟨ι, β⟩ := p
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker, Matrix.kronecker_apply,
    Matrix.one_apply]
  simp only [Wmat, Matrix.of_apply, shiftMatE, Matrix.of_apply, shiftMatF, Matrix.of_apply]
  set Dᵥ : Word r s → Word r s → ℂ := diagUnitaryMatrix r s V with hDᵥ
  -- the right side: the `β'`-sum collapses against the identity on `H^{⊗s}`
  have hR : (∑ x : FIndex r n D, ∑ y : Word r s,
      ⟪((bE r n s D C κ : regE r n s D C) : Register r),
        mulE r s C α y ((bF r n D x : regF r n D) : Register r)⟫_ℂ *
        (⟪((bF r n D x : regF r n D) : Register r),
            regShift r V ((bF r n D ι : regF r n D) : Register r)⟫_ℂ *
          if y = β then 1 else 0)) =
      ∑ x : FIndex r n D,
        ⟪((bE r n s D C κ : regE r n s D C) : Register r),
          mulE r s C α β ((bF r n D x : regF r n D) : Register r)⟫_ℂ *
        ⟪((bF r n D x : regF r n D) : Register r),
          regShift r V ((bF r n D ι : regF r n D) : Register r)⟫_ℂ := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single β]
    · simp
    · intro b _ hb
      rw [ite_eq_right (fun h => hb h), mul_zero, mul_zero]
    · simp
  rw [hR, Finset.sum_comm]
  -- the left side: Parseval over `κ'`, then the reversed shift-multiplier identity
  have hLsum : (∑ y : Word r s, ∑ x : EIndex r n s D C,
      ⟪((bE r n s D C κ : regE r n s D C) : Register r),
          regShift r V ((bE r n s D C x : regE r n s D C) : Register r)⟫_ℂ * Dᵥ α y *
        ⟪((bE r n s D C x : regE r n s D C) : Register r),
          mulE r s C y β ((bF r n D ι : regF r n D) : Register r)⟫_ℂ) =
      ⟪((bE r n s D C κ : regE r n s D C) : Register r),
        mulE r s C α β (regShift r V ((bF r n D ι : regF r n D) : Register r))⟫_ℂ := by
    have hL : ∀ y : Word r s,
        (∑ x : EIndex r n s D C,
          ⟪((bE r n s D C κ : regE r n s D C) : Register r),
              regShift r V ((bE r n s D C x : regE r n s D C) : Register r)⟫_ℂ * Dᵥ α y *
            ⟪((bE r n s D C x : regE r n s D C) : Register r),
              mulE r s C y β ((bF r n D ι : regF r n D) : Register r)⟫_ℂ) =
        Dᵥ α y * ⟪((bE r n s D C κ : regE r n s D C) : Register r),
          regShift r V (mulE r s C y β ((bF r n D ι : regF r n D) : Register r))⟫_ℂ := by
      intro y
      have hterm : ∀ x : EIndex r n s D C,
          ⟪((bE r n s D C κ : regE r n s D C) : Register r),
              regShift r V ((bE r n s D C x : regE r n s D C) : Register r)⟫_ℂ * Dᵥ α y *
            ⟪((bE r n s D C x : regE r n s D C) : Register r),
              mulE r s C y β ((bF r n D ι : regF r n D) : Register r)⟫_ℂ =
          Dᵥ α y * (⟪((bE r n s D C κ : regE r n s D C) : Register r),
              regShift r V ((bE r n s D C x : regE r n s D C) : Register r)⟫_ℂ *
            ⟪((bE r n s D C x : regE r n s D C) : Register r),
              mulE r s C y β ((bF r n D ι : regF r n D) : Register r)⟫_ℂ) := fun x => by ring
      simp only [hterm, ← Finset.mul_sum]
      rw [sum_shift_inner_bE r n s D C V _ _ (mulE_mem_regE r n s D C y β (bF r n D ι : regF r n D).2)]
    simp only [hL]
    simp only [← inner_smul_right, ← inner_sum]
    refine congrArg _ ?_
    have h := sum_smul_regShift_mulE r s C V α β ((bF r n D ι : regF r n D) : Register r)
    rw [← hDᵥ] at h
    exact h
  rw [hLsum]
  exact (sum_inner_mulE r n s D C α β (regShift r V ((bF r n D ι : regF r n D) : Register r))
    (regShift_mem_regF r n D V _ (bF r n D ι : regF r n D).2) κ).symm

/-! ## §5 `omegaMat` and `omegaMat'` -/

/-- `Ω = (W ⊗ 𝕀_R)(|f⟩⟨f| ⊗ ω)(Wᴴ ⊗ 𝕀_R)` on `E ⊗ X^s ⊗ R`, index order
`((EIndex × Word r s) × R)`, fixed once. The one reindex of this definition
moves `Matrix.kronecker fF ω.matrix`, which is indexed by
`FIndex × (Word r s × R)`, to `(FIndex × Word r s) × R`; that is the **symmetric**
direction of `Equiv.prodAssoc`, in **both** slots of `Matrix.reindex`
(`Matrix.reindex (eₘ : m ≃ l) (eₙ : n ≃ o) : Matrix m n α ≃ Matrix l o α`). -/
def omegaMat (r s h : ℕ) (D : Mat r) (C : PolarControl r) {R : Type} [Fintype R] [DecidableEq R]
    (ω : QIT.State (Word r s × R)) : CMatrix ((EIndex r (s + h) s D C × Word r s) × R) :=
  let WR : Matrix ((EIndex r (s + h) s D C × Word r s) × R)
      ((FIndex r (s + h) D × Word r s) × R) ℂ :=
    Matrix.kronecker (Wmat r (s + h) s D C) (1 : CMatrix R)
  let fF : CMatrix (FIndex r (s + h) D) :=
    Matrix.of fun ι ι' => fCoeff r (s + h) D ι * star (fCoeff r (s + h) D ι')
  let fω : CMatrix ((FIndex r (s + h) D × Word r s) × R) :=
    Matrix.reindex (Equiv.prodAssoc (FIndex r (s + h) D) (Word r s) R).symm
      (Equiv.prodAssoc (FIndex r (s + h) D) (Word r s) R).symm (Matrix.kronecker fF ω.matrix)
  WR * fω * WRᴴ

/-- `Ω` in the order `E ⊗ (X^s ⊗ R)`: the only order in which "trace out the
register alone" is expressible. A reindex of `omegaMat`, used when
the register alone is traced out. The input is indexed by
`(EIndex × Word r s) × R` and the output by `EIndex × (Word r s × R)`, so this is
the **forward** direction of `Equiv.prodAssoc`, in both slots. -/
def omegaMat' (r s h : ℕ) (D : Mat r) (C : PolarControl r) {R : Type} [Fintype R] [DecidableEq R]
    (ω : QIT.State (Word r s × R)) : CMatrix (EIndex r (s + h) s D C × (Word r s × R)) :=
  Matrix.reindex (Equiv.prodAssoc (EIndex r (s + h) s D C) (Word r s) R)
    (Equiv.prodAssoc (EIndex r (s + h) s D C) (Word r s) R) (omegaMat r s h D C ω)


end

end Decoupling.Achievability
