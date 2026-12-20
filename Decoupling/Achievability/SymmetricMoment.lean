import Decoupling.Achievability.SphereMeasure
import Decoupling.Representation.SymmetricSector

/-!
# The symmetric-power moment identity (issue #11, Eq. `sm:eq:sym`)

The `j`th moment of the uniform sphere measure on `MatSphere r` is `(D_j)⁻¹`
times the symmetric projector, where `D_j = dim Sym^j(ℂ^{r²})`.

The proof is Schur's lemma on the symmetric sector
(`Decoupling.Representation.wordSymmetricProjector_schur`): the moment matrix is
supported on the symmetric sector and is invariant under the collective unitary
action, hence a scalar multiple of the symmetric projector; its trace is `1`.

The main theorems are `integral_tensorPowerProjector` and
`integral_tensorPowerProjector_apply`. They are one-line applications of
`integral_tensorPowerProjector_of` and `integral_tensorPowerProjector_apply_of`,
which prove the same conclusions from three explicit facts about the sphere
measure module — continuity and isometry of `matWordEquiv`, and its
compatibility with `wordUnitary` — together with that module's integrability,
measure-preservation and probability statements. The conditional forms make
explicit which properties of the sphere measure the identity uses.
-/

open scoped BigOperators ComplexOrder MatrixOrder Topology Classical

open MeasureTheory Metric Set

namespace Decoupling.Achievability

noncomputable section

open scoped Matrix.Norms.Frobenius

open Decoupling.Representation

/-- `|A^{⊗j}⟩⟨A^{⊗j}|` as a matrix on words of length `j` over `Fin (r²)`. -/
def tensorPowerProjector (r j : ℕ) (A : Mat r) :
    Matrix (Fin j → Fin (r * r)) (Fin j → Fin (r * r)) ℂ :=
  Matrix.of fun w w' => ∏ i, matWordEquiv r A (w i) * star (matWordEquiv r A (w' i))

/-- `D_j = dim Sym^j(ℂ^{r²}) = C(j + r² - 1, r² - 1)`. -/
def symDim (r j : ℕ) : ℕ := Nat.choose (j + r * r - 1) (r * r - 1)

/-! ### The word vector of a matrix -/

/-- The `j`th tensor power of the entry vector of `A`. -/
def wordVec (r j : ℕ) (A : Mat r) : (Fin j → Fin (r * r)) → ℂ :=
  fun w => ∏ i, matWordEquiv r A (w i)

theorem tensorPowerProjector_apply (r j : ℕ) (A : Mat r) (w w' : Fin j → Fin (r * r)) :
    tensorPowerProjector r j A w w' = wordVec r j A w * star (wordVec r j A w') := by
  simp only [tensorPowerProjector, Matrix.of_apply, wordVec, star_prod, Finset.prod_mul_distrib]

theorem tensorPowerProjector_conjTranspose (r j : ℕ) (A : Mat r) :
    (tensorPowerProjector r j A).conjTranspose = tensorPowerProjector r j A := by
  ext w w'
  simp only [Matrix.conjTranspose_apply, tensorPowerProjector_apply]
  rw [star_mul, star_star, mul_comm]

/-! ### Symmetric support -/

theorem permMatrix_mulVec_wordVec (r j : ℕ) (A : Mat r) (σ : Equiv.Perm (Fin j)) :
    (permMatrix (α := Fin (r * r)) j σ).mulVec (wordVec r j A) = wordVec r j A := by
  ext w
  rw [permMatrix_mulVec, permActionLinearMap_apply]
  simp only [wordVec]
  exact Equiv.prod_comp σ (fun k => matWordEquiv r A (w k))

theorem wordSymmetricProjector_mulVec_wordVec (r j : ℕ) (A : Mat r) :
    (wordSymmetricProjector (r * r) j).mulVec (wordVec r j A) = wordVec r j A :=
  mem_wordSymmetricSubspace_iff.mp
    (mem_wordSymmetricSubspace_iff_perm_invariant.mpr (permMatrix_mulVec_wordVec r j A))

theorem wordSymmetricProjector_mul_tensorPowerProjector (r j : ℕ) (A : Mat r) :
    wordSymmetricProjector (r * r) j * tensorPowerProjector r j A =
      tensorPowerProjector r j A := by
  ext w w'
  simp only [Matrix.mul_apply, tensorPowerProjector_apply]
  have h : ∑ z, wordSymmetricProjector (r * r) j w z * (wordVec r j A z * star (wordVec r j A w')) =
      (wordSymmetricProjector (r * r) j).mulVec (wordVec r j A) w * star (wordVec r j A w') := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => (mul_assoc _ _ _).symm
  rw [h, wordSymmetricProjector_mulVec_wordVec]

theorem tensorPowerProjector_mul_wordSymmetricProjector (r j : ℕ) (A : Mat r) :
    tensorPowerProjector r j A * wordSymmetricProjector (r * r) j =
      tensorPowerProjector r j A := by
  have h := congrArg Matrix.conjTranspose (wordSymmetricProjector_mul_tensorPowerProjector r j A)
  rw [Matrix.conjTranspose_mul, wordSymmetricProjector_conjTranspose,
    tensorPowerProjector_conjTranspose] at h
  exact h

/-! ### Trace -/

theorem trace_tensorPowerProjector (r j : ℕ) (A : Mat r) :
    (tensorPowerProjector r j A).trace =
      ∏ _i : Fin j, ∑ k : Fin (r * r), matWordEquiv r A k * star (matWordEquiv r A k) := by
  simp only [Matrix.trace, Matrix.diag, tensorPowerProjector, Matrix.of_apply]
  exact (Fintype.prod_sum (fun (_ : Fin j) (k : Fin (r * r)) =>
    matWordEquiv r A k * star (matWordEquiv r A k))).symm

/-! ### Continuity and integrability of the integrand -/

theorem continuous_tensorPowerProjector_entry (r j : ℕ) (hcont : Continuous (matWordEquiv r))
    (w w' : Fin j → Fin (r * r)) :
    Continuous (fun A : MatSphere r => tensorPowerProjector r j A.1 w w') := by
  have hv : Continuous (fun A : MatSphere r => matWordEquiv r A.1) :=
    hcont.comp continuous_subtype_val
  simp only [tensorPowerProjector, Matrix.of_apply]
  refine continuous_finsetProd _ fun i _ => ?_
  exact ((continuous_apply (w i)).comp hv).mul (((continuous_apply (w' i)).comp hv).star)

theorem continuous_tensorPowerProjector (r j : ℕ) (hcont : Continuous (matWordEquiv r)) :
    Continuous (fun A : MatSphere r => tensorPowerProjector r j A.1) := by
  simp only [tensorPowerProjector]
  exact continuous_pi fun w => continuous_pi fun w' =>
    continuous_tensorPowerProjector_entry r j hcont w w'

/-- Reading a matrix entry is a continuous `ℝ`-linear map (for the Frobenius norm). -/
def matEntryCLM {m n : Type*} [Fintype m] [Fintype n] (x : m) (y : n) :
    Matrix m n ℂ →L[ℝ] ℂ where
  toFun A := A x y
  map_add' _ _ := rfl
  map_smul' c A := by simp
  cont := by fun_prop

theorem integral_tensorPowerProjector_entry (r j : ℕ) (hcont : Continuous (matWordEquiv r))
    (x y : Fin j → Fin (r * r)) :
    (∫ A : MatSphere r, tensorPowerProjector r j A.1 ∂sphereMeasure r) x y =
      ∫ A : MatSphere r, tensorPowerProjector r j A.1 x y ∂sphereMeasure r :=
  ((matEntryCLM x y).integral_comp_comm
    (integrable_of_continuous (continuous_tensorPowerProjector r j hcont))).symm

/-! ### The collective unitary action -/

theorem prod_mul_prod {ι : Type*} (s : Finset ι) (f g h k : ι → ℂ) :
    (∏ i ∈ s, f i) * ((∏ i ∈ s, g i * h i) * (∏ i ∈ s, k i)) =
      (∏ i ∈ s, f i * g i) * (∏ i ∈ s, h i * k i) := by
  simp only [Finset.prod_mul_distrib]
  ring

theorem sum_sum_diagUnitaryMatrix (d j : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) (a : Fin d → ℂ)
    (x y : Fin j → Fin d) :
    ∑ z : Fin j → Fin d, ∑ z' : Fin j → Fin d,
      (∏ i, U (x i) (z' i)) * ((∏ i, a (z' i) * star (a (z i))) * star (∏ i, U (y i) (z i))) =
    ∏ i, (Matrix.mulVec U a) (x i) * star ((Matrix.mulVec U a) (y i)) := by
  have hterm : ∀ z z' : Fin j → Fin d,
      (∏ i, U (x i) (z' i)) * ((∏ i, a (z' i) * star (a (z i))) * star (∏ i, U (y i) (z i))) =
      (∏ i, U (x i) (z' i) * a (z' i)) * (∏ i, star (a (z i)) * star (U (y i) (z i))) := by
    intro z z'
    simp only [star_prod]
    exact prod_mul_prod Finset.univ (fun i => U (x i) (z' i)) (fun i => a (z' i))
      (fun i => star (a (z i))) (fun i => star (U (y i) (z i)))
  simp_rw [hterm]
  rw [Finset.sum_comm, ← Finset.sum_mul_sum]
  have hF : (∑ z' : Fin j → Fin d, ∏ i, U (x i) (z' i) * a (z' i)) =
      ∏ i, ∑ k : Fin d, U (x i) k * a k :=
    (Fintype.prod_sum (fun i (k : Fin d) => U (x i) k * a k)).symm
  have hG : (∑ z : Fin j → Fin d, ∏ i, star (a (z i)) * star (U (y i) (z i))) =
      ∏ i, ∑ l : Fin d, star (a l) * star (U (y i) l) :=
    (Fintype.prod_sum (fun i (l : Fin d) => star (a l) * star (U (y i) l))).symm
  rw [hF, hG]
  have hmul : (∏ i, ∑ k : Fin d, U (x i) k * a k) * (∏ i, ∑ l : Fin d, star (a l) * star (U (y i) l)) =
      (∏ i, (Matrix.mulVec U a) (x i)) * (∏ i, star ((Matrix.mulVec U a) (y i))) := by
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
      (Finset.prod_congr rfl fun i _ => ?_)
    · simp only [Matrix.mulVec, dotProduct]
    · simp only [Matrix.mulVec, dotProduct, star_sum, star_mul]
  rw [hmul, ← Finset.prod_mul_distrib]

/-! ### The moment identity -/

theorem integral_tensorPowerProjector_of (r j : ℕ) (hr : 0 < r)
    (hcont : Continuous (matWordEquiv r))
    (hnorm : ∀ A : Mat r, ∑ k, ‖matWordEquiv r A k‖ ^ 2 = ‖A‖ ^ 2)
    (hword : ∀ (U : Matrix.unitaryGroup (Fin (r * r)) ℂ) (A : MatSphere r),
      matWordEquiv r (wordUnitary r U A).1 = Matrix.mulVec U (matWordEquiv r A.1)) :
    ∫ A : MatSphere r, tensorPowerProjector r j A.1 ∂sphereMeasure r =
      ((symDim r j : ℂ)⁻¹) • Decoupling.Representation.wordSymmetricProjector (r * r) j := by
  have : NeZero r := ⟨by omega⟩
  set μ := sphereMeasure r
  set T : MatSphere r → Matrix (Fin j → Fin (r * r)) (Fin j → Fin (r * r)) ℂ :=
    fun A => tensorPowerProjector r j A.1
  set M := ∫ A, T A ∂μ
  set P := wordSymmetricProjector (r * r) j
  have hT := integrable_of_continuous (continuous_tensorPowerProjector r j hcont)
  have hentry (x y) :=
    integrable_of_continuous (continuous_tensorPowerProjector_entry r j hcont x y)
  have hM : ∀ x y, M x y = ∫ A, T A x y ∂μ :=
    fun x y => ((matEntryCLM x y).integral_comp_comm hT).symm
  -- The moment matrix is supported on the symmetric sector.
  have hMP : M * P = M := by
    ext x y
    simp only [Matrix.mul_apply]
    simp_rw [hM]
    have h1 : ∀ z, (∫ A, T A x z ∂μ) * P z y = ∫ A, T A x z * P z y ∂μ := by
      intro z
      rw [mul_comm (∫ A, T A x z ∂μ) (P z y), ← integral_const_mul]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun A => by ring)
    simp_rw [h1]
    rw [← integral_finsetSum Finset.univ (fun z _ => (hentry x z).mul_const (P z y))]
    have h2 : (fun A : MatSphere r => ∑ z, T A x z * P z y) = fun A => T A x y := by
      ext A
      exact congrFun (congrFun (tensorPowerProjector_mul_wordSymmetricProjector r j A.1) x) y
    rw [h2]
  -- The moment matrix is invariant under the collective unitary action.
  have hinv : ∀ U : Matrix.unitaryGroup (Fin (r * r)) ℂ,
      diagUnitaryMatrix (r * r) j U * M * star (diagUnitaryMatrix (r * r) j U) = M := by
    intro U
    ext x y
    let c : (Fin j → Fin (r * r)) → (Fin j → Fin (r * r)) → ℂ :=
      fun w w' => ∏ i, (U : Matrix (Fin (r * r)) (Fin (r * r)) ℂ) (w i) (w' i)
    have hstep1 : (diagUnitaryMatrix (r * r) j U * M * star (diagUnitaryMatrix (r * r) j U)) x y =
        ∑ z, ∑ z', c x z' * (M z' z * star (c y z)) := by
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        diagUnitaryMatrix_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
      dsimp only [c]
      ring
    have hpull : ∀ z z', c x z' * ((∫ A, T A z' z ∂μ) * star (c y z)) =
        ∫ A, c x z' * (T A z' z * star (c y z)) ∂μ := by
      intro z z'
      calc c x z' * ((∫ A, T A z' z ∂μ) * star (c y z))
          = (c x z' * star (c y z)) * ∫ A, T A z' z ∂μ := by ring
        _ = ∫ A, (c x z' * star (c y z)) * T A z' z ∂μ := (integral_const_mul _ _).symm
        _ = ∫ A, c x z' * (T A z' z * star (c y z)) ∂μ :=
            MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun A => by ring)
    have hint1 (z z') := ((hentry z' z).mul_const (star (c y z))).const_mul (c x z')
    have hint2 (z) := MeasureTheory.integrable_finsetSum Finset.univ fun z' _ => hint1 z z'
    have hstep2 : (∑ z, ∑ z', c x z' * (M z' z * star (c y z))) =
        ∫ A, ∑ z, ∑ z', c x z' * (T A z' z * star (c y z)) ∂μ := by
      calc (∑ z, ∑ z', c x z' * (M z' z * star (c y z)))
          = ∑ z, ∑ z', ∫ A, c x z' * (T A z' z * star (c y z)) ∂μ := by
            refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
            rw [hM z' z]
            exact hpull z z'
        _ = ∑ z, ∫ A, ∑ z', c x z' * (T A z' z * star (c y z)) ∂μ := by
            refine Finset.sum_congr rfl fun z _ => ?_
            exact (integral_finsetSum Finset.univ (fun z' _ => hint1 z z')).symm
        _ = ∫ A, ∑ z, ∑ z', c x z' * (T A z' z * star (c y z)) ∂μ :=
            (integral_finsetSum Finset.univ (fun z _ => hint2 z)).symm
    have hstep3 : (∫ A, ∑ z, ∑ z', c x z' * (T A z' z * star (c y z)) ∂μ) =
        ∫ A, T (wordUnitary r U A) x y ∂μ := by
      have hfun : (fun A : MatSphere r => ∑ z, ∑ z', c x z' * (T A z' z * star (c y z))) =
          fun A => T (wordUnitary r U A) x y := by
        ext A
        have hA : (∑ z, ∑ z', c x z' * (T A z' z * star (c y z))) =
            ∏ i, Matrix.mulVec (U : Matrix (Fin (r * r)) (Fin (r * r)) ℂ) (matWordEquiv r A.1)
                (x i) *
              star (Matrix.mulVec (U : Matrix (Fin (r * r)) (Fin (r * r)) ℂ) (matWordEquiv r A.1)
                (y i)) := by
          dsimp only [T, c]
          simp only [tensorPowerProjector, Matrix.of_apply]
          exact sum_sum_diagUnitaryMatrix (r * r) j (U : Matrix (Fin (r * r)) (Fin (r * r)) ℂ)
            (matWordEquiv r A.1) x y
        rw [hA, ← hword U A]
        dsimp only [T]
        simp only [tensorPowerProjector, Matrix.of_apply]
      exact MeasureTheory.integral_congr_ae
        (Filter.Eventually.of_forall fun A => congrFun hfun A)
    have hstep4 : (∫ A, T (wordUnitary r U A) x y ∂μ) = ∫ A, T A x y ∂μ := by
      have hmp := measurePreserving_wordUnitary r U
      have hg : Continuous (fun A : MatSphere r => T A x y) :=
        continuous_tensorPowerProjector_entry r j hcont x y
      have hsm : AEStronglyMeasurable (fun A : MatSphere r => T A x y)
          (μ.map (wordUnitary r U)) := by
        rw [hmp.map_eq]
        exact (integrable_of_continuous hg).aestronglyMeasurable
      calc (∫ A, T (wordUnitary r U A) x y ∂μ)
          = ∫ A, T A x y ∂(μ.map (wordUnitary r U)) :=
            (integral_map (continuous_wordUnitary r U).measurable.aemeasurable hsm).symm
        _ = ∫ A, T A x y ∂μ := by rw [hmp.map_eq]
    calc (diagUnitaryMatrix (r * r) j U * M * star (diagUnitaryMatrix (r * r) j U)) x y
        = ∑ z, ∑ z', c x z' * (M z' z * star (c y z)) := hstep1
      _ = ∫ A, ∑ z, ∑ z', c x z' * (T A z' z * star (c y z)) ∂μ := hstep2
      _ = ∫ A, T (wordUnitary r U A) x y ∂μ := hstep3
      _ = ∫ A, T A x y ∂μ := hstep4
      _ = M x y := (hM x y).symm
  -- The trace of the moment matrix is `1`.
  have htr : M.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag]
    simp_rw [hM]
    rw [← integral_finsetSum Finset.univ (fun w _ => hentry w w)]
    have h1 : (fun A : MatSphere r => ∑ w, T A w w) = fun _ => (1 : ℂ) := by
      ext A
      have hk : ∑ k : Fin (r * r), matWordEquiv r A.1 k * star (matWordEquiv r A.1 k) = 1 := by
        have h2 : ∑ k : Fin (r * r), matWordEquiv r A.1 k * star (matWordEquiv r A.1 k) =
            ((∑ k : Fin (r * r), ‖matWordEquiv r A.1 k‖ ^ 2 : ℝ) : ℂ) := by
          push_cast
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_pow]
        rw [h2, hnorm A.1]
        have hn : ‖A.1‖ = 1 := by
          have hs : dist A.1 0 = 1 := Metric.mem_sphere.mp A.2
          rwa [dist_zero_right] at hs
        rw [hn]
        norm_num
      have htrA : ∑ w, T A w w = (T A).trace := by simp only [Matrix.trace, Matrix.diag]
      rw [htrA]
      dsimp only [T]
      rw [trace_tensorPowerProjector]
      simp only [hk, Finset.prod_const_one]
    rw [h1, integral_const, probReal_univ, one_smul]
  -- Schur's lemma and the trace pin down the scalar.
  have : Nonempty (Fin (r * r)) := ⟨⟨0, Nat.mul_pos hr hr⟩⟩
  obtain ⟨lam, hlam⟩ := wordSymmetricProjector_schur (r * r) j M hinv
  have hMeq : M = lam • P := by rw [← hMP, hlam]
  have htrP : P.trace = (symDim r j : ℂ) := by
    rw [wordSymmetricProjector_trace_eq_choose (r * r) j (Nat.mul_pos hr hr)]
    norm_cast
    simp only [symDim]
    have hrr : 0 < r * r := Nat.mul_pos hr hr
    have hle : j ≤ j + r * r - 1 := by omega
    calc Nat.choose (j + r * r - 1) j
        = Nat.choose (j + r * r - 1) (j + r * r - 1 - j) := (Nat.choose_symm hle).symm
      _ = Nat.choose (j + r * r - 1) (r * r - 1) := by congr 1; omega
  have hlam_eq : lam = (symDim r j : ℂ)⁻¹ := by
    have h2 : M.trace = lam * (symDim r j : ℂ) := by
      rw [hMeq, Matrix.trace_smul, htrP, smul_eq_mul]
    have h3 : lam * (symDim r j : ℂ) = 1 := by rw [← h2, htr]
    exact eq_inv_of_mul_eq_one_left h3
  rw [hMeq, hlam_eq]

/-- The entrywise form of Eq. `sm:eq:sym`. -/
theorem integral_tensorPowerProjector_apply_of (r j : ℕ) (hr : 0 < r)
    (hcont : Continuous (matWordEquiv r))
    (hnorm : ∀ A : Mat r, ∑ k, ‖matWordEquiv r A k‖ ^ 2 = ‖A‖ ^ 2)
    (hword : ∀ (U : Matrix.unitaryGroup (Fin (r * r)) ℂ) (A : MatSphere r),
      matWordEquiv r (wordUnitary r U A).1 = Matrix.mulVec U (matWordEquiv r A.1))
    (x y : Fin j → Fin (r * r)) :
    ∫ A : MatSphere r,
        (∏ i, matWordEquiv r A.1 (x i) * star (matWordEquiv r A.1 (y i))) ∂sphereMeasure r =
      ((symDim r j : ℂ)⁻¹) *
        Decoupling.Representation.wordSymmetricProjector (r * r) j x y := by
  have h := congrFun (congrFun (integral_tensorPowerProjector_of r j hr hcont hnorm hword) x) y
  rw [integral_tensorPowerProjector_entry r j hcont x y] at h
  simpa [tensorPowerProjector, Matrix.smul_apply, smul_eq_mul] using h

/-- Eq. `sm:eq:sym`: the `j`th moment of the uniform sphere. -/
theorem integral_tensorPowerProjector (r j : ℕ) (hr : 0 < r) :
    ∫ A : MatSphere r, tensorPowerProjector r j A.1 ∂sphereMeasure r =
      ((symDim r j : ℂ)⁻¹) • Decoupling.Representation.wordSymmetricProjector (r * r) j :=
  integral_tensorPowerProjector_of r j hr (continuous_matWordEquiv r) (matWordEquiv_norm r)
    (matWordEquiv_wordUnitary r)

/-- The entrywise form of Eq. `sm:eq:sym`. -/
theorem integral_tensorPowerProjector_apply (r j : ℕ) (hr : 0 < r)
    (x y : Fin j → Fin (r * r)) :
    ∫ A : MatSphere r,
        (∏ i, matWordEquiv r A.1 (x i) * star (matWordEquiv r A.1 (y i))) ∂sphereMeasure r =
      ((symDim r j : ℂ)⁻¹) *
        Decoupling.Representation.wordSymmetricProjector (r * r) j x y :=
  integral_tensorPowerProjector_apply_of r j hr (continuous_matWordEquiv r) (matWordEquiv_norm r)
    (matWordEquiv_wordUnitary r) x y

end

end Decoupling.Achievability
