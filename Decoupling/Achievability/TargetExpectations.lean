import Decoupling.Achievability.SymmetricMoment
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The local register on the uniform matrix sphere

This file constructs the local register of Lemma `sm:lem:char`, its unitary
shift, and proves its normalization and characteristic-function identities.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix InnerProductSpace Topology Classical

open MeasureTheory Metric Set

namespace Decoupling.Achievability

noncomputable section

open scoped Matrix.Norms.Frobenius

open Decoupling.Representation

/-- The local register is the complex `L²` space of the uniform sphere measure. -/
abbrev Register (r : ℕ) := Lp ℂ 2 (sphereMeasure r)

/-- The representative of the local-register vector. -/
def regFun (r n : ℕ) (D : Mat r) : MatSphere r → ℂ :=
  fun A => (Real.sqrt (symDim r n) : ℂ) * ((A.1)ᴴ * D).trace ^ n

private lemma continuous_regFun (r n : ℕ) (D : Mat r) : Continuous (regFun r n D) := by
  unfold regFun
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine continuous_const.mul ((continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => ?_).pow n)
  exact (((matEntryCLM j i).continuous.comp continuous_subtype_val).star).mul continuous_const

lemma memLp_regFun (r n : ℕ) (D : Mat r) : MemLp (regFun r n D) 2 (sphereMeasure r) := by
  have : CompactSpace (MatSphere r) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Mat r) 1)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_regFun r n D).continuousOn
  exact MemLp.of_bound (continuous_regFun r n D).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun A => hC A (mem_univ A))

/-- The `L²` class of `A ↦ √(symDim r n) · Tr(AᴴD)ⁿ`. -/
def regVec (r n : ℕ) (D : Mat r) : Register r :=
  (memLp_regFun r n D).toLp (regFun r n D)

/-- Precomposition with left multiplication by `V⁻¹ = Vᴴ`. -/
def regShift (r : ℕ) (V : Matrix.unitaryGroup (Fin r) ℂ) :
    Register r →ₗᵢ[ℂ] Register r :=
  Lp.compMeasurePreservingₗᵢ ℂ (mulLeft r V⁻¹) (measurePreserving_mulLeft r V⁻¹)

private lemma mulLeft_one_apply (r : ℕ) (A : MatSphere r) : mulLeft r 1 A = A := by
  apply Subtype.ext
  simp

private lemma mulLeft_mul_inv_apply (r : ℕ)
    (V W : Matrix.unitaryGroup (Fin r) ℂ) (A : MatSphere r) :
    mulLeft r (V * W)⁻¹ A = mulLeft r W⁻¹ (mulLeft r V⁻¹ A) := by
  apply Subtype.ext
  simp only [mulLeft_apply, Matrix.UnitaryGroup.mul_val,
    Matrix.UnitaryGroup.inv_val, star_mul, Matrix.mul_assoc]

/-- The shift fixes the identity of the unitary group. -/
theorem regShift_one (r : ℕ) : regShift r 1 = LinearIsometry.id := by
  apply LinearIsometry.ext
  intro u
  apply Lp.ext
  have h := Lp.coeFn_compMeasurePreserving u (measurePreserving_mulLeft r (1 : Matrix.unitaryGroup (Fin r) ℂ)⁻¹)
  filter_upwards [h] with A hA
  simpa [regShift, Function.comp_def, mulLeft_one_apply] using hA

/-- The shifts form a unitary representation, with the usual composition order. -/
theorem regShift_mul (r : ℕ) (V W : Matrix.unitaryGroup (Fin r) ℂ) :
    regShift r (V * W) = (regShift r V).comp (regShift r W) := by
  apply LinearIsometry.ext
  intro u
  apply Lp.ext
  have hVW := Lp.coeFn_compMeasurePreserving u (measurePreserving_mulLeft r (V * W)⁻¹)
  have hV := Lp.coeFn_compMeasurePreserving (regShift r W u)
    (measurePreserving_mulLeft r V⁻¹)
  have hW := Lp.coeFn_compMeasurePreserving u (measurePreserving_mulLeft r W⁻¹)
  have hW' := (measurePreserving_mulLeft r V⁻¹).quasiMeasurePreserving.ae_eq_comp hW
  filter_upwards [hVW, hV, hW'] with A hA hAV hAW
  change (Lp.compMeasurePreserving (mulLeft r (V * W)⁻¹) _ u) A =
    (Lp.compMeasurePreserving (mulLeft r V⁻¹) _ (regShift r W u)) A
  rw [hA, hAV]
  change u (mulLeft r (V * W)⁻¹ A) = regShift r W u (mulLeft r V⁻¹ A)
  change regShift r W u (mulLeft r V⁻¹ A) =
    u (mulLeft r W⁻¹ (mulLeft r V⁻¹ A)) at hAW
  rw [hAW, mulLeft_mul_inv_apply]

lemma coeFn_regShift_regVec (r n : ℕ) (D : Mat r)
    (V : Matrix.unitaryGroup (Fin r) ℂ) :
    regShift r V (regVec r n D) =ᵐ[sphereMeasure r]
      regFun r n D ∘ mulLeft r V⁻¹ := by
  change Lp.compMeasurePreserving (mulLeft r V⁻¹) (measurePreserving_mulLeft r V⁻¹)
    ((memLp_regFun r n D).toLp (regFun r n D)) =ᵐ[sphereMeasure r] _
  rw [Lp.toLp_compMeasurePreserving]
  exact MemLp.coeFn_toLp _

private lemma trace_conjTranspose_mul_eq_sum (r : ℕ) (A B : Mat r) :
    (Aᴴ * B).trace = ∑ k, star (matWordEquiv r A k) * matWordEquiv r B k := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  calc
    (∑ i, ∑ j, star (A j i) * B j i) = ∑ j, ∑ i, star (A j i) * B j i :=
      Finset.sum_comm
    _ = ∑ p : Fin r × Fin r, star (A p.1 p.2) * B p.1 p.2 :=
      (Fintype.sum_prod_type (fun p : Fin r × Fin r => star (A p.1 p.2) * B p.1 p.2)).symm
    _ = ∑ k, star (matWordEquiv r A k) * matWordEquiv r B k := by
      symm
      exact Fintype.sum_equiv finProdFinEquiv.symm
        (fun k => star (matWordEquiv r A k) * matWordEquiv r B k)
        (fun p : Fin r × Fin r => star (A p.1 p.2) * B p.1 p.2) (fun _ => rfl)

private lemma star_trace_conjTranspose_mul_eq_sum (r : ℕ) (A B : Mat r) :
    star ((Aᴴ * B).trace) = ∑ k, matWordEquiv r A k * star (matWordEquiv r B k) := by
  rw [trace_conjTranspose_mul_eq_sum, star_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [star_mul, star_star]
  ring

private lemma sum_pow (d n : ℕ) (f : Fin d → ℂ) :
    (∑ k, f k) ^ n = ∑ x : Fin n → Fin d, ∏ i, f (x i) := by
  calc
    (∑ k, f k) ^ n = ∏ _i : Fin n, ∑ k, f k := by simp
    _ = ∑ x : Fin n → Fin d, ∏ i, f (x i) := Fintype.prod_sum _

private lemma permMatrix_mulVec_wordProd (d n : ℕ) (g : Fin d → ℂ)
    (σ : Equiv.Perm (Fin n)) :
    (permMatrix (α := Fin d) n σ).mulVec (fun w => ∏ i, g (w i)) =
      (fun w => ∏ i, g (w i)) := by
  ext w
  rw [permMatrix_mulVec, permActionLinearMap_apply]
  exact Equiv.prod_comp σ (fun k => g (w k))

private lemma wordSymmetricProjector_mulVec_wordProd (d n : ℕ) (g : Fin d → ℂ) :
    (wordSymmetricProjector d n).mulVec (fun w => ∏ i, g (w i)) =
      (fun w => ∏ i, g (w i)) :=
  mem_wordSymmetricSubspace_iff.mp
    (mem_wordSymmetricSubspace_iff_perm_invariant.mpr (permMatrix_mulVec_wordProd d n g))

private lemma sum_wordSymmetricProjector_prod (d n : ℕ) (g h : Fin d → ℂ) :
    (∑ x : Fin n → Fin d, ∑ y : Fin n → Fin d,
      (∏ i, g (x i)) * wordSymmetricProjector d n x y * (∏ i, h (y i))) =
      ∑ x : Fin n → Fin d, ∏ i, g (x i) * h (x i) := by
  have hP := wordSymmetricProjector_mulVec_wordProd d n h
  calc
    (∑ x : Fin n → Fin d, ∑ y : Fin n → Fin d,
      (∏ i, g (x i)) * wordSymmetricProjector d n x y * (∏ i, h (y i))) =
        ∑ x : Fin n → Fin d, (∏ i, g (x i)) *
          ((wordSymmetricProjector d n).mulVec (fun y => ∏ i, h (y i))) x := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = ∑ x : Fin n → Fin d, (∏ i, g (x i)) * (∏ i, h (x i)) := by rw [hP]
    _ = ∑ x : Fin n → Fin d, ∏ i, g (x i) * h (x i) := by
      simp only [Finset.prod_mul_distrib]

private lemma star_trace_pow_mul_trace_pow (r n : ℕ) (A D H : Mat r) :
    star ((Aᴴ * D).trace) ^ n * ((Aᴴ * H).trace) ^ n =
      ∑ x : Fin n → Fin (r * r), ∑ y : Fin n → Fin (r * r),
        ((∏ i, star (matWordEquiv r D (x i))) * (∏ i, matWordEquiv r H (y i))) *
          (∏ i, matWordEquiv r A (x i) * star (matWordEquiv r A (y i))) := by
  rw [star_trace_conjTranspose_mul_eq_sum, trace_conjTranspose_mul_eq_sum,
    sum_pow, sum_pow, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [Finset.prod_mul_distrib]
  ring

private lemma symDim_pos (r n : ℕ) (hr : 0 < r) : 0 < symDim r n := by
  unfold symDim
  apply Nat.choose_pos
  have : 0 < r * r := Nat.mul_pos hr hr
  omega

private lemma integral_trace_moment (r n : ℕ) (hr : 0 < r) (D H : Mat r) :
    (∫ A : MatSphere r, (symDim r n : ℂ) *
      (star (((A.1)ᴴ * D).trace) ^ n * (((A.1)ᴴ * H).trace) ^ n) ∂sphereMeasure r) =
      (∑ k, star (matWordEquiv r D k) * matWordEquiv r H k) ^ n := by
  have hc : (symDim r n : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (symDim_pos r n hr))
  have hintegrable (x y : Fin n → Fin (r * r)) :
      Integrable (fun A : MatSphere r =>
        (∏ i, matWordEquiv r A.1 (x i) * star (matWordEquiv r A.1 (y i))))
        (sphereMeasure r) :=
    integrable_of_continuous (continuous_tensorPowerProjector_entry r n
      (continuous_matWordEquiv r) x y)
  rw [integral_const_mul]
  simp_rw [star_trace_pow_mul_trace_pow]
  have hswap :
      (∫ A : MatSphere r, ∑ x : Fin n → Fin (r * r), ∑ y : Fin n → Fin (r * r),
        ((∏ i, star (matWordEquiv r D (x i))) * (∏ i, matWordEquiv r H (y i))) *
          (∏ i, matWordEquiv r A.1 (x i) * star (matWordEquiv r A.1 (y i))) ∂sphereMeasure r) =
        ∑ x : Fin n → Fin (r * r), ∑ y : Fin n → Fin (r * r),
          ((∏ i, star (matWordEquiv r D (x i))) * (∏ i, matWordEquiv r H (y i))) *
            (∫ A : MatSphere r,
              (∏ i, matWordEquiv r A.1 (x i) * star (matWordEquiv r A.1 (y i)))
                ∂sphereMeasure r) := by
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro x _
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro y _
        rw [integral_const_mul]
      · intro y _
        exact (hintegrable x y).const_mul _
    · intro x _
      exact integrable_finsetSum Finset.univ fun y _ => (hintegrable x y).const_mul _
  rw [hswap]
  simp_rw [integral_tensorPowerProjector_apply r n hr]
  have hcancel (x y : Fin n → Fin (r * r)) :
      (symDim r n : ℂ) * (((∏ i, star (matWordEquiv r D (x i))) *
        (∏ i, matWordEquiv r H (y i))) *
          ((symDim r n : ℂ)⁻¹ * wordSymmetricProjector (r * r) n x y)) =
        ((∏ i, star (matWordEquiv r D (x i))) * wordSymmetricProjector (r * r) n x y) *
          (∏ i, matWordEquiv r H (y i)) := by
    calc
      _ = ((symDim r n : ℂ) * (symDim r n : ℂ)⁻¹) *
          (((∏ i, star (matWordEquiv r D (x i))) * wordSymmetricProjector (r * r) n x y) *
            (∏ i, matWordEquiv r H (y i))) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hc, one_mul]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  simp_rw [hcancel]
  rw [sum_pow]
  exact sum_wordSymmetricProjector_prod (r * r) n
    (fun k => star (matWordEquiv r D k)) (fun k => matWordEquiv r H k)

private lemma diagonal_word_sum (r : ℕ) (D H : Mat r) (hD : D.IsHermitian) :
    (∑ k, star (matWordEquiv r D k) * matWordEquiv r H k) = (D * H).trace := by
  calc
    (∑ k, star (matWordEquiv r D k) * matWordEquiv r H k) =
        ∑ p : Fin r × Fin r, star (D p.1 p.2) * H p.1 p.2 := by
      exact Fintype.sum_equiv finProdFinEquiv.symm
        (fun k => star (matWordEquiv r D k) * matWordEquiv r H k)
        (fun p : Fin r × Fin r => star (D p.1 p.2) * H p.1 p.2) (fun _ => rfl)
    _ = ∑ a, ∑ b, star (D a b) * H a b := Fintype.sum_prod_type _
    _ = ∑ a, ∑ b, D b a * H a b := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [← Matrix.conjTranspose_apply, hD.eq]
    _ = (D * H).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [Finset.sum_comm]

private lemma trace_DVD_eq_DDV (r : ℕ) (D : Mat r)
    (V : Matrix.unitaryGroup (Fin r) ℂ) :
    (D * ((V : Mat r) * D)).trace = (D * D * (V : Mat r)).trace := by
  calc
    (D * ((V : Mat r) * D)).trace = ((D * (V : Mat r)) * D).trace := by
      rw [Matrix.mul_assoc]
    _ = (D * (D * (V : Mat r))).trace := Matrix.trace_mul_comm _ _
    _ = (D * D * (V : Mat r)).trace := by rw [Matrix.mul_assoc]

/-- The characteristic function of the local register.  The positive-dimension
hypothesis is necessary: the displayed identity is false when `r = n = 0`. -/
theorem inner_regVec_regShift (r n : ℕ) (hr : 0 < r) (D : Mat r) (hD : D.IsHermitian)
    (V : Matrix.unitaryGroup (Fin r) ℂ) :
    ⟪regVec r n D, regShift r V (regVec r n D)⟫_ℂ =
      ((D * D * (V : Mat r)).trace) ^ n := by
  rw [L2.inner_def]
  have hvec : regVec r n D =ᵐ[sphereMeasure r] regFun r n D :=
    MemLp.coeFn_toLp (memLp_regFun r n D)
  have hshift := coeFn_regShift_regVec r n D V
  have hinner : (fun A : MatSphere r =>
      ⟪regVec r n D A, regShift r V (regVec r n D) A⟫_ℂ) =ᵐ[sphereMeasure r]
      (fun A => (symDim r n : ℂ) *
        (star (((A.1)ᴴ * D).trace) ^ n * (((A.1)ᴴ * ((V : Mat r) * D)).trace) ^ n)) := by
    filter_upwards [hvec, hshift] with A hA hAV
    rw [hA, hAV]
    simp only [Function.comp_apply, RCLike.inner_apply, regFun, mulLeft_apply,
      Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hc : (Real.sqrt (symDim r n) : ℂ) * (Real.sqrt (symDim r n) : ℂ) =
        (symDim r n : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      norm_cast
    calc
      _ = (Real.sqrt (symDim r n) : ℂ) * (Real.sqrt (symDim r n) : ℂ) *
          (star (((A.1)ᴴ * D).trace) ^ n * (((A.1)ᴴ * ((V : Mat r) * D)).trace) ^ n) := by
        simp only [Complex.star_def, map_mul, map_pow, Complex.conj_ofReal]
        ring
      _ = _ := by rw [hc]
  rw [integral_congr_ae hinner, integral_trace_moment r n hr,
    diagonal_word_sum r D ((V : Mat r) * D) hD, trace_DVD_eq_DDV]

/-- Normalization of the local-register vector when `Tr(D²) = 1`. -/
theorem regVec_norm (r n : ℕ) (D : Mat r) (hD : D.IsHermitian)
    (htr : (D * D).trace = 1) :
    ‖regVec r n D‖ = 1 := by
  have hr : 0 < r := by
    by_contra h
    have : r = 0 := Nat.eq_zero_of_not_pos h
    subst r
    simp at htr
  have h := inner_regVec_regShift r n hr D hD 1
  rw [regShift_one] at h
  simp only [LinearIsometry.id_apply, Matrix.UnitaryGroup.one_val, Matrix.mul_one, htr,
    one_pow] at h
  have hn : ‖regVec r n D‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h]
    norm_num
  nlinarith [norm_nonneg (regVec r n D)]

end

end Decoupling.Achievability
