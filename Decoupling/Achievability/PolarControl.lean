import Decoupling.Achievability.ConcentrationPolarPair

/-!
# Polar control: conullity of the singular locus and a.e. equivariance of `sphereControl`

Issues #13–#16, step A3, task T1 of the A3–A5 design: the abstract polar
control and its inhabitant for the canonical control of #12.

The module defines the abstract polar control `PolarControl r` of the design
(§1.2) and discharges it for the canonical control `sphereControl` of #12:

* `sphereMeasure_det_eq_zero`: the singular matrices form a `sphereMeasure`-null
  set, and `ae_isUnit_sphereMeasure`: almost every sphere point is invertible.
* `sphereControl_equiv`: `sphereControl (V⁻¹ A) = V⁻¹ * sphereControl A` for
  almost every `A`, for every unitary `V`.
* `sphereControl_polarControl`: the inhabitant of `PolarControl r`.

The null-set statement is proved on the Lebesgue measure of the word space
`EuclideanSpace ℂ (Fin (r * r))` that underlies `sphereMeasure`: the zero set of
a nonzero polynomial in the real and imaginary parts of the entries is null
(`volume_eval_eq_zero`, by induction on the number of variables and Fubini),
and the determinant's zero set is null (`volume_det_eq_zero_word`).  The
equivariance then follows from the uniqueness of the polar factor on the
invertible locus, which is a corollary of `sphereControl_polarPair_eq_psdSqrt`
(#42).
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix Topology Classical Pointwise

open MeasureTheory Metric Set Filter

namespace Decoupling.Achievability

noncomputable section

open scoped Matrix.Norms.Frobenius

/-! ### The zero set of a nonzero polynomial is a null set -/

/-- A real coordinate vector, read as complex coordinates. -/
private def ofRealPi {σ : Type*} (x : σ → ℝ) : σ → ℂ := fun k => (x k : ℂ)

/-- Evaluation of a complex polynomial at real coordinates is continuous. -/
private lemma continuous_mvEval {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℂ) :
    Continuous (fun x : σ → ℝ => MvPolynomial.eval (ofRealPi x) P) := by
  have h : (fun x : σ → ℝ => MvPolynomial.eval (ofRealPi x) P) =
      fun x => ∑ d ∈ P.support, P.coeff d * ∏ i ∈ d.support, (x i : ℂ) ^ d i := by
    ext x
    exact MvPolynomial.eval_eq (ofRealPi x) P
  rw [h]
  refine continuous_finsetSum _ fun d _ => continuous_const.mul ?_
  exact continuous_finsetProd _ fun i _ =>
    (Complex.continuous_ofReal.comp (continuous_apply i)).pow (d i)

/-- `Fin.cons` commutes with the cast of real coordinates to complex ones. -/
private lemma ofRealPi_finCons {n : ℕ} (y : ℝ) (s : Fin n → ℝ) :
    ofRealPi (Fin.cons y s) = Fin.cons (y : ℂ) (ofRealPi s) := by
  funext k
  refine Fin.cases ?_ ?_ k
  · simp [ofRealPi]
  · intro j
    simp [ofRealPi]

/-- `Fin.cons` is continuous on the product of the first value and the tail. -/
private lemma continuous_finCons {n : ℕ} :
    Continuous (fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ)) := by
  refine continuous_pi fun j => ?_
  refine Fin.cases ?_ ?_ j
  · exact continuous_fst
  · intro k
    exact (continuous_apply k).comp continuous_snd

/-- The zero set of a nonzero polynomial in `n` real variables (with complex
coefficients) has Lebesgue measure zero.  The proof is the usual induction on
the number of variables: the polynomial is a polynomial in the first variable
with coefficients that are polynomials in the remaining ones; outside the zero
set of a nonzero coefficient the specialization is a nonzero univariate
polynomial, whose zero set is finite. -/
private theorem volume_eval_eq_zero :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ), P ≠ 0 →
      (volume : Measure (Fin n → ℝ))
        {x : Fin n → ℝ | MvPolynomial.eval (ofRealPi x) P = 0} = 0 := by
  intro n
  induction n with
  | zero =>
    intro P hP
    have h0 : (0 : Fin 0 →₀ ℕ) ∈ P.support := by
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hP
      have hm0 : m = 0 := Finsupp.ext fun i => Fin.elim0 i
      rw [hm0] at hm
      exact hm
    have hsupp : P.support = {0} := Finset.ext fun m =>
      ⟨fun _ => Finset.mem_singleton.mpr (Finsupp.ext fun i => Fin.elim0 i),
        fun hm => by rw [Finset.mem_singleton.mp hm]; exact h0⟩
    have heval : ∀ x : Fin 0 → ℝ, MvPolynomial.eval (ofRealPi x) P ≠ 0 := by
      intro x
      rw [MvPolynomial.eval_eq, hsupp, Finset.sum_singleton]
      simp only [Finsupp.support_zero, Finset.prod_empty, mul_one]
      exact MvPolynomial.mem_support_iff.mp h0
    have hempty : {x : Fin 0 → ℝ | MvPolynomial.eval (ofRealPi x) P = 0} = ∅ :=
      Set.eq_empty_of_forall_notMem heval
    rw [hempty, measure_empty]
  | succ n ih =>
    intro P hP
    let Q : Polynomial (MvPolynomial (Fin n) ℂ) := MvPolynomial.finSuccEquiv ℂ n P
    have hQ : Q ≠ 0 := by
      intro h0
      have h := congrArg (MvPolynomial.finSuccEquiv ℂ n).symm h0
      exact hP (by simpa [Q] using h)
    obtain ⟨i, hi⟩ : ∃ i, Q.coeff i ≠ 0 := by
      by_contra! hall
      exact hQ (Polynomial.ext fun j => hall j)
    let N : Set (Fin n → ℝ) := {s | MvPolynomial.eval (ofRealPi s) (Q.coeff i) = 0}
    have hN : (volume : Measure (Fin n → ℝ)) N = 0 := ih (Q.coeff i) hi
    have hNmeas : MeasurableSet N :=
      (continuous_mvEval (Q.coeff i)).measurable (measurableSet_singleton 0)
    let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ 0
    let T : Set (ℝ × (Fin n → ℝ)) := {p | MvPolynomial.eval (ofRealPi (Fin.cons p.1 p.2)) P = 0}
    let T₂ : Set (ℝ × (Fin n → ℝ)) :=
      {p | p.2 ∉ N ∧ MvPolynomial.eval (ofRealPi (Fin.cons p.1 p.2)) P = 0}
    have hcont : Continuous (fun p : ℝ × (Fin n → ℝ) =>
        MvPolynomial.eval (ofRealPi (Fin.cons p.1 p.2)) P) :=
      (continuous_mvEval P).comp continuous_finCons
    have hT₂meas : MeasurableSet T₂ :=
      (hNmeas.compl.preimage measurable_snd).inter
        (hcont.measurable (measurableSet_singleton 0))
    have hpre : e.symm ⁻¹' {x : Fin (n + 1) → ℝ | MvPolynomial.eval (ofRealPi x) P = 0} = T := by
      ext p
      simp [T, e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    have hvol : (volume : Measure (Fin (n + 1) → ℝ))
        {x : Fin (n + 1) → ℝ | MvPolynomial.eval (ofRealPi x) P = 0} =
        (volume : Measure (ℝ × (Fin n → ℝ))) T := by
      rw [← hpre]
      exact (he.symm.measure_preimage_equiv _).symm
    have h1 : (volume : Measure (ℝ × (Fin n → ℝ))) (univ ×ˢ N) = 0 := by
      change (volume.prod volume) (univ ×ˢ N) = 0
      rw [Measure.prod_prod, hN, mul_zero]
    have hsec : ∀ s : Fin n → ℝ, (volume : Measure ℝ) {y : ℝ | (y, s) ∈ T₂} = 0 := by
      intro s
      by_cases hs : s ∈ N
      · have hempty : {y : ℝ | (y, s) ∈ T₂} = ∅ := by
          ext y
          simp [T₂, hs]
        rw [hempty, measure_empty]
      · have hq : Polynomial.map (MvPolynomial.eval (ofRealPi s)) Q ≠ 0 := by
          intro h0
          have hc := congrArg (fun q : Polynomial ℂ => q.coeff i) h0
          rw [MvPolynomial.coeff_eval_eq_eval_coeff] at hc
          exact hs hc
        have hset : {y : ℝ | (y, s) ∈ T₂} =
            {y : ℝ | (Polynomial.map (MvPolynomial.eval (ofRealPi s)) Q).eval (y : ℂ) = 0} := by
          ext y
          simp [T₂, hs, ofRealPi_finCons, MvPolynomial.eval_eq_eval_mv_eval' (ofRealPi s) (y : ℂ) P, Q]
        have hfin : {y : ℝ | (y, s) ∈ T₂}.Finite := by
          rw [hset]
          exact Set.Finite.preimage Complex.ofReal_injective.injOn
            (Polynomial.finite_setOfPred_isRoot hq)
        exact hfin.measure_zero volume
    have h2 : (volume : Measure (ℝ × (Fin n → ℝ))) T₂ = 0 := by
      change (volume.prod volume) T₂ = 0
      rw [Measure.prod_apply_symm hT₂meas]
      have hfun : (fun s : Fin n → ℝ => (volume : Measure ℝ) ((fun y : ℝ => (y, s)) ⁻¹' T₂)) =
          fun _ => 0 := funext hsec
      rw [hfun, lintegral_zero]
    have hsub : T ⊆ (univ ×ˢ N) ∪ T₂ := by
      intro p hp
      by_cases h : p.2 ∈ N
      · exact Or.inl ⟨trivial, h⟩
      · exact Or.inr ⟨h, hp⟩
    rw [hvol]
    exact measure_mono_null hsub (measure_union_null h1 h2)

/-! ### The singular locus is a null set for Lebesgue measure -/

/-- The matrix whose entries have the prescribed real and imaginary parts. -/
private def realWordMatrix (r : ℕ) (x : Fin (r * r + r * r) → ℝ) : Mat r :=
  (matWordEquiv r).symm fun k =>
    (x (finSumFinEquiv (Sum.inl k)) : ℂ) + Complex.I * (x (finSumFinEquiv (Sum.inr k)) : ℂ)

private lemma matWordEquiv_realWordMatrix (r : ℕ) (x : Fin (r * r + r * r) → ℝ)
    (k : Fin (r * r)) :
    matWordEquiv r (realWordMatrix r x) k =
      (x (finSumFinEquiv (Sum.inl k)) : ℂ) + Complex.I * (x (finSumFinEquiv (Sum.inr k)) : ℂ) := by
  simp only [realWordMatrix, Equiv.apply_symm_apply]

private lemma realWordMatrix_apply (r : ℕ) (x : Fin (r * r + r * r) → ℝ) (i j : Fin r) :
    realWordMatrix r x i j =
      (x (finSumFinEquiv (Sum.inl (finProdFinEquiv (i, j)))) : ℂ) +
        Complex.I * (x (finSumFinEquiv (Sum.inr (finProdFinEquiv (i, j)))) : ℂ) := rfl

private lemma realWordMatrix_add (r : ℕ) (x y : Fin (r * r + r * r) → ℝ) :
    realWordMatrix r (x + y) = realWordMatrix r x + realWordMatrix r y := by
  ext i j
  simp only [realWordMatrix_apply, Matrix.add_apply, Pi.add_apply, Complex.ofReal_add]
  ring

private lemma realWordMatrix_smul (r : ℕ) (c : ℝ) (x : Fin (r * r + r * r) → ℝ) :
    realWordMatrix r (c • x) = c • realWordMatrix r x := by
  ext i j
  simp only [realWordMatrix_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_mul]
  ring

private lemma norm_realWordMatrix (r : ℕ) (x : Fin (r * r + r * r) → ℝ) :
    ‖realWordMatrix r x‖ = ‖WithLp.toLp 2 x‖ := by
  have hsq : ‖realWordMatrix r x‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [← matWordEquiv_norm, EuclideanSpace.norm_sq_eq (WithLp.toLp 2 x),
      ← Equiv.sum_comp finSumFinEquiv (fun m => ‖x m‖ ^ 2), Fintype.sum_sum_type,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [matWordEquiv_realWordMatrix]
    set a : ℂ := (x (finSumFinEquiv (Sum.inl k)) : ℂ) +
      Complex.I * (x (finSumFinEquiv (Sum.inr k)) : ℂ)
    have hnsq : ‖a‖ ^ 2 = a.re * a.re + a.im * a.im := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [hnsq]
    simp only [a, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Real.norm_eq_abs, sq_abs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The determinant as a polynomial in the real and imaginary parts of the
entries. -/
private noncomputable def detPolynomial (r : ℕ) : MvPolynomial (Fin (r * r + r * r)) ℂ :=
  ∑ σ : Equiv.Perm (Fin r), MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ∏ i : Fin r, (MvPolynomial.X (finSumFinEquiv (Sum.inl (finProdFinEquiv (σ i, i)))) +
      MvPolynomial.C Complex.I *
        MvPolynomial.X (finSumFinEquiv (Sum.inr (finProdFinEquiv (σ i, i)))))

private lemma eval_detPolynomial (r : ℕ) (x : Fin (r * r + r * r) → ℝ) :
    MvPolynomial.eval (ofRealPi x) (detPolynomial r) = (realWordMatrix r x).det := by
  rw [Matrix.det_apply]
  simp only [detPolynomial, map_sum, map_mul, MvPolynomial.eval_C, map_prod, map_add,
    MvPolynomial.eval_X, realWordMatrix_apply, Units.smul_def, zsmul_eq_mul, ofRealPi]

private lemma detPolynomial_ne_zero (r : ℕ) : detPolynomial r ≠ 0 := by
  intro h
  let x₀ : Fin (r * r + r * r) → ℝ := fun m =>
    match finSumFinEquiv.symm m with
    | Sum.inl k => if (finProdFinEquiv.symm k).1 = (finProdFinEquiv.symm k).2 then 1 else 0
    | Sum.inr _ => 0
  have h1 := eval_detPolynomial r x₀
  rw [h, map_zero] at h1
  have hl : ∀ i j : Fin r, x₀ (finSumFinEquiv (Sum.inl (finProdFinEquiv (i, j)))) =
      if i = j then 1 else 0 := by
    intro i j
    dsimp only [x₀]
    rw [Equiv.symm_apply_apply]
    dsimp only
    rw [Equiv.symm_apply_apply]
  have hr : ∀ i j : Fin r, x₀ (finSumFinEquiv (Sum.inr (finProdFinEquiv (i, j)))) = 0 := by
    intro i j
    dsimp only [x₀]
    rw [Equiv.symm_apply_apply]
  have hid : realWordMatrix r x₀ = 1 := by
    ext i j
    rw [realWordMatrix_apply, hl i j, hr i j]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [hid, Matrix.det_one] at h1
  exact zero_ne_one h1

/-- The singular matrices form a null set for Lebesgue measure on the space of
real and imaginary parts of the entries. -/
private theorem volume_det_eq_zero_real (r : ℕ) :
    (volume : Measure (Fin (r * r + r * r) → ℝ))
      {x : Fin (r * r + r * r) → ℝ | (realWordMatrix r x).det = 0} = 0 := by
  have h := volume_eval_eq_zero (r * r + r * r) (detPolynomial r) (detPolynomial_ne_zero r)
  convert h using 2
  ext x
  simp [eval_detPolynomial]

/-- The real linear isometry between the real coordinates of the entries and
the word space of `Mat r`. -/
private def realWordLinearIsometryEquiv (r : ℕ) :
    EuclideanSpace ℝ (Fin (r * r + r * r)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (r * r)) where
  toFun x := matWordIsometry r (realWordMatrix r x.ofLp)
  invFun v := WithLp.toLp 2 fun m =>
    Sum.elim (fun k => (v.ofLp k).re) (fun k => (v.ofLp k).im) (finSumFinEquiv.symm m)
  map_add' x y := by simp only [WithLp.ofLp_add, realWordMatrix_add, map_add]
  map_smul' c x := by simp only [WithLp.ofLp_smul, realWordMatrix_smul, map_smul,
    RingHom.id_apply]
  left_inv x := by
    ext m
    rcases finSumFinEquiv.surjective m with ⟨s, rfl⟩
    cases s with
    | inl k =>
      simp only [Sum.elim_inl, finSumFinEquiv.symm_apply_apply, matWordIsometry_apply_ofLp,
        matWordEquiv_realWordMatrix]
      simp
    | inr k =>
      simp only [Sum.elim_inr, finSumFinEquiv.symm_apply_apply, matWordIsometry_apply_ofLp,
        matWordEquiv_realWordMatrix]
      simp
  right_inv v := by
    dsimp only
    conv_rhs => rw [← LinearIsometryEquiv.apply_symm_apply (matWordIsometry r) v]
    congr 1
    ext i j
    have hv : (matWordIsometry r).symm v = (matWordEquiv r).symm v.ofLp :=
      matWordIsometry_symm_apply_toLp r v.ofLp
    simp only [realWordMatrix_apply, hv, matWordEquiv_symm_apply, Sum.elim_inl, Sum.elim_inr,
      finSumFinEquiv.symm_apply_apply]
    calc ((v.ofLp (finProdFinEquiv (i, j))).re : ℂ) +
          Complex.I * ((v.ofLp (finProdFinEquiv (i, j))).im : ℂ)
        = (v.ofLp (finProdFinEquiv (i, j))).re +
            (v.ofLp (finProdFinEquiv (i, j))).im * Complex.I := by ring
      _ = v.ofLp (finProdFinEquiv (i, j)) := Complex.re_add_im _
  norm_map' x := by
    change ‖matWordIsometry r (realWordMatrix r x.ofLp)‖ = ‖x‖
    rw [(matWordIsometry r).norm_map, norm_realWordMatrix]

/-- The same map as a measurable equivalence. -/
private def realWordMeasurableEquiv (r : ℕ) :
    EuclideanSpace ℝ (Fin (r * r + r * r)) ≃ᵐ EuclideanSpace ℂ (Fin (r * r)) where
  toEquiv := (realWordLinearIsometryEquiv r).toEquiv
  measurable_toFun := (realWordLinearIsometryEquiv r).continuous.measurable
  measurable_invFun := (realWordLinearIsometryEquiv r).symm.continuous.measurable

private lemma measurePreserving_realWordMeasurableEquiv (r : ℕ) :
    MeasurePreserving (realWordMeasurableEquiv r) volume volume := by
  have h : MeasurePreserving (realWordLinearIsometryEquiv r) volume volume :=
    (realWordLinearIsometryEquiv r).measurePreserving
  exact h

/-- The singular matrices form a null set for Lebesgue measure on the word
space of `Mat r`. -/
private theorem volume_det_eq_zero_word (r : ℕ) :
    (volume : Measure (EuclideanSpace ℂ (Fin (r * r))))
      {v : EuclideanSpace ℂ (Fin (r * r)) | ((matWordIsometry r).symm v).det = 0} = 0 := by
  let e := realWordMeasurableEquiv r
  have he : MeasurePreserving e volume volume := measurePreserving_realWordMeasurableEquiv r
  have hpre : (volume : Measure (EuclideanSpace ℂ (Fin (r * r))))
      {v : EuclideanSpace ℂ (Fin (r * r)) | ((matWordIsometry r).symm v).det = 0} =
      (volume : Measure (EuclideanSpace ℝ (Fin (r * r + r * r))))
        (e ⁻¹' {v : EuclideanSpace ℂ (Fin (r * r)) | ((matWordIsometry r).symm v).det = 0}) :=
    (he.measure_preimage_equiv _).symm
  rw [hpre]
  have hsub : e ⁻¹' {v : EuclideanSpace ℂ (Fin (r * r)) |
      ((matWordIsometry r).symm v).det = 0} ⊆
      WithLp.ofLp ⁻¹' {x : Fin (r * r + r * r) → ℝ | (realWordMatrix r x).det = 0} := by
    intro x hx
    have hx' : ((matWordIsometry r).symm (e x)).det = 0 := hx
    have hsymm : e x = matWordIsometry r (realWordMatrix r x.ofLp) := rfl
    rw [hsymm, LinearIsometryEquiv.symm_apply_apply] at hx'
    exact hx'
  exact measure_mono_null hsub
    ((PiLp.volume_preserving_ofLp (Fin (r * r + r * r))).preimage_null
      (volume_det_eq_zero_real r))

/-! ### The singular locus is a null set for the sphere measure -/

/-- The singular matrices form a `sphereMeasure`-null set. -/
theorem sphereMeasure_det_eq_zero (r : ℕ) :
    sphereMeasure r {A : MatSphere r | A.1.det = 0} = 0 := by
  have hS : MeasurableSet {A : MatSphere r | A.1.det = 0} :=
    (continuous_id.matrix_det.measurable (measurableSet_singleton 0)).preimage
      measurable_subtype_coe
  have hpre : MeasurableSet
      ((matSphereEquiv r).symm ⁻¹' {A : MatSphere r | A.1.det = 0}) :=
    (matSphereEquiv r).symm.measurable hS
  have hcone : (volume : Measure (EuclideanSpace ℂ (Fin (r * r))))
      (Ioo (0 : ℝ) 1 • Subtype.val ''
        ((matSphereEquiv r).symm ⁻¹' {A : MatSphere r | A.1.det = 0})) = 0 := by
    have hsub : Ioo (0 : ℝ) 1 • Subtype.val ''
        ((matSphereEquiv r).symm ⁻¹' {A : MatSphere r | A.1.det = 0}) ⊆
        {v : EuclideanSpace ℂ (Fin (r * r)) | ((matWordIsometry r).symm v).det = 0} := by
      intro v hv
      rcases hv with ⟨c, hc, y, hy, rfl⟩
      obtain ⟨A, hA, hAy⟩ := hy
      change ((matWordIsometry r).symm (c • y)).det = 0
      have hA' : ((matWordIsometry r).symm A.1).det = 0 := hA
      have hsmul : c • (matWordIsometry r).symm A.1 = (c : ℂ) • (matWordIsometry r).symm A.1 := by
        ext i j
        simp [Complex.real_smul]
      rw [← hAy, map_smul, hsmul, Matrix.det_smul, hA', mul_zero]
    exact measure_mono_null hsub (volume_det_eq_zero_word r)
  rw [sphereMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (matSphereEquiv r).symm.measurable hS]
  change ((volume : Measure (EuclideanSpace ℂ (Fin (r * r)))).toSphere univ)⁻¹ *
      (volume : Measure (EuclideanSpace ℂ (Fin (r * r)))).toSphere
        ((matSphereEquiv r).symm ⁻¹' {A : MatSphere r | A.1.det = 0}) = 0
  rw [Measure.toSphere_apply' _ hpre, hcone, mul_zero, mul_zero]

/-- Almost every sphere point is an invertible matrix. -/
theorem ae_isUnit_sphereMeasure (r : ℕ) :
    ∀ᵐ A ∂sphereMeasure r, IsUnit A.1 := by
  rw [ae_iff]
  have hsub : {A : MatSphere r | ¬ IsUnit A.1} ⊆ {A : MatSphere r | A.1.det = 0} := by
    intro A hA
    by_contra hdet
    have hdet' : A.1.det ≠ 0 := hdet
    exact hA ((Matrix.isUnit_iff_isUnit_det A.1).trans isUnit_iff_ne_zero |>.mpr hdet')
  exact measure_mono_null hsub (sphereMeasure_det_eq_zero r)

/-! ### Almost-everywhere equivariance of the canonical control -/

/-- On the invertible locus the canonical control is equivariant: if `A` is
invertible, then `sphereControl (V⁻¹ A) = V⁻¹ * sphereControl A`. -/
theorem sphereControl_equiv_of_isUnit {r : ℕ} (V : Matrix.unitaryGroup (Fin r) ℂ)
    (A : MatSphere r) (hA : IsUnit A.1) :
    sphereControl (mulLeft r V⁻¹ A) = V⁻¹ * sphereControl A := by
  let X := sphereControl (mulLeft r V⁻¹ A)
  let Y := sphereControl A
  have hpsd : (X : Mat r)ᴴ * (mulLeft r V⁻¹ A).1 = (Y : Mat r)ᴴ * A.1 := by
    rw [sphereControl_polarPair_eq_psdSqrt, sphereControl_polarPair_eq_psdSqrt]
    congr 1
    simp only [mulLeft_apply, Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hV : (V : Mat r) * (V : Mat r)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.2
    rw [← Matrix.mul_assoc (V : Mat r) (V : Mat r)ᴴ A.1, hV, Matrix.one_mul]
  have hmul : (X : Mat r)ᴴ * (V : Mat r)ᴴ * A.1 = (Y : Mat r)ᴴ * A.1 := by
    simpa only [mulLeft_apply, Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose,
      Matrix.mul_assoc] using hpsd
  have hdet : IsUnit A.1.det := (Matrix.isUnit_iff_isUnit_det A.1).mp hA
  have hAA : A.1 * A.1⁻¹ = 1 := Matrix.mul_nonsing_inv A.1 hdet
  have hcancel : (X : Mat r)ᴴ * (V : Mat r)ᴴ = (Y : Mat r)ᴴ := by
    calc (X : Mat r)ᴴ * (V : Mat r)ᴴ
        = ((X : Mat r)ᴴ * (V : Mat r)ᴴ * A.1) * A.1⁻¹ := by
            rw [Matrix.mul_assoc ((X : Mat r)ᴴ * (V : Mat r)ᴴ) A.1 A.1⁻¹, hAA, Matrix.mul_one]
      _ = (Y : Mat r)ᴴ * A.1 * A.1⁻¹ := by rw [hmul]
      _ = (Y : Mat r)ᴴ := by rw [Matrix.mul_assoc ((Y : Mat r)ᴴ) A.1 A.1⁻¹, hAA, Matrix.mul_one]
  have hadj : (V : Mat r) * (X : Mat r) = (Y : Mat r) := by
    have h := congrArg Matrix.conjTranspose hcancel
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h
  have hY : Y = V * X := Subtype.ext hadj.symm
  change X = V⁻¹ * Y
  rw [hY, inv_mul_cancel_left]

/-- The canonical control is equivariant almost everywhere: for every unitary
`V`, `sphereControl (V⁻¹ A) = V⁻¹ * sphereControl A` for almost every `A`. -/
theorem sphereControl_equiv {r : ℕ} (V : Matrix.unitaryGroup (Fin r) ℂ) :
    ∀ᵐ A ∂sphereMeasure r, sphereControl (mulLeft r V⁻¹ A) = V⁻¹ * sphereControl A := by
  filter_upwards [ae_isUnit_sphereMeasure r] with A hA
  exact sphereControl_equiv_of_isUnit V A hA

/-! ### The abstract polar control -/

/-- An abstract polar control on the matrix sphere: a Borel measurable choice
of a polar maximizer `x(A)` of `Re Tr(UᴴA)` which is equivariant under left
multiplication almost everywhere. -/
structure PolarControl (r : ℕ) where
  control : MatSphere r → Matrix.unitaryGroup (Fin r) ℂ
  hmeas : Measurable (fun A => (control A : Mat r))
  hmax : ∀ A U, polarObjective A.1 U ≤ polarObjective A.1 (control A)
  hequiv : ∀ V : Matrix.unitaryGroup (Fin r) ℂ,
    ∀ᵐ A ∂sphereMeasure r, control (mulLeft r V⁻¹ A) = V⁻¹ * control A

/-- The canonical control `sphereControl` of #12 as a `PolarControl`. -/
def sphereControl_polarControl (r : ℕ) : PolarControl r where
  control := sphereControl
  hmeas := measurable_subtype_coe.comp (measurable_sphereControl r)
  hmax := fun A U => sphereControl_maximizes A U
  hequiv := fun V => sphereControl_equiv V

end

end Decoupling.Achievability
