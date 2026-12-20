import Decoupling.Achievability.OccupiedRegister

/-!
# Cancellation after the controlled rotation

The primary matrix index order is `((EIndex × Word) × R)`. The reindexed
`omegaMat'` has order `EIndex × (Word × R)`, which is the order in which the
occupied register can be traced out by itself. Three different partial-trace
statements are kept separate: `traceB_eq_partialTraceA` replaces the diagonal
`L²` kernel trace by the finite `E` trace; `traceEXs_eq_omegaR` traces out both
`E` and the retained sites; and `omegaMat_marginal_sites` traces out first the
reference and then `E`. For a non-product input, the sphere average in the
first statement is not asserted to equal the original state.

`Wmat` is used only as a rectangular isometry, through `Wmatᴴ * Wmat = 1` and
`PiE_mul_Wmat`; neither surjectivity nor `Wmat * Wmatᴴ = 1` is assumed.
Continuity of the register subspaces in pair coordinates is a separate task
(T19), not a claim made about the sphere model here.

This module formalizes issue #13, step A3 (Lemma `sm:lem:cancel`), including the
scalar integral bridge and the retained-site packet marginal.
-/

open scoped Matrix.Norms.Frobenius MatrixOrder BigOperators ComplexOrder Matrix
  InnerProductSpace

open Decoupling.Representation MeasureTheory Metric Set QIT QIT.TensorPower

namespace Decoupling.Achievability

noncomputable section

/-- Measurability of one matrix-entry sum in the rotated vector. -/
theorem measurable_rotEntry (r s : ℕ) (C : PolarControl r) {R : Type}
    (ψ : Word r s × R → ℂ) (α : Word r s) (ν : R) :
    Measurable (fun A => ∑ β, mulEntry r s C α β A * ψ (β, ν)) := by
  exact Finset.measurable_sum Finset.univ fun β _ =>
    (measurable_mulEntry r s C α β).mul measurable_const

/-- The explicit bound used for the rotated multiplier. -/
theorem norm_rotEntry_le (r s : ℕ) (C : PolarControl r) {R : Type}
    (ψ : Word r s × R → ℂ) (α : Word r s) (ν : R) (A : MatSphere r) :
    ‖∑ β, mulEntry r s C α β A * ψ (β, ν)‖ ≤ ∑ β, ‖ψ (β, ν)‖ := by
  refine (norm_sum_le Finset.univ fun β => mulEntry r s C α β A * ψ (β, ν)).trans ?_
  refine Finset.sum_le_sum fun β _ => ?_
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (norm_mulEntry_le r s C α β A) (norm_nonneg _)).trans_eq
    (one_mul ‖ψ (β, ν)‖)

/-- A unitary conjugation on the factor being traced out does not change the
partial trace. -/
theorem partialTraceA_conj_unitary {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (X : CMatrix (a × b)) (U : Matrix.unitaryGroup a ℂ) :
    QIT.partialTraceA
      (Matrix.kronecker (U : CMatrix a) (1 : CMatrix b) * X *
        (Matrix.kronecker (U : CMatrix a) (1 : CMatrix b))ᴴ) =
      QIT.partialTraceA X := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker] using
    (QIT.partialTraceA_left_unitary_conj X (star U))

private lemma partialTraceB_conj_unitary {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (X : CMatrix (a × b)) (U : Matrix.unitaryGroup a ℂ) :
    QIT.partialTraceB
      (Matrix.kronecker (U : CMatrix a) (1 : CMatrix b) * X *
        (Matrix.kronecker (U : CMatrix a) (1 : CMatrix b))ᴴ) =
      (U : CMatrix a) * QIT.partialTraceB X * (U : CMatrix a)ᴴ := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker] using
    (QIT.partialTraceB_left_unitary_conj X (star U))

private lemma coeFn_finset_smul_sum_aux {r : ℕ} {ι : Type*} [Finite ι]
    (t : Finset ι) (c : ι → ℂ) (g : ι → Register r) :
    (∑ i ∈ t, c i • g i : Register r) =ᵐ[sphereMeasure r]
      fun A => ∑ i ∈ t, c i * g i A := by
  refine (Lp.coeFn_fun_finsetSum t (fun i => c i • g i)).trans ?_
  filter_upwards [Filter.eventually_all.mpr (fun i => Lp.coeFn_smul (c i) (g i))] with A hA
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [Pi.smul_apply, smul_eq_mul] using hA i

/-- The ideal controlled rotation sends a vector with `F`-register component
into the occupied space `E`. -/
theorem rotVec_mem_regE {r s h : ℕ} (D : Mat r) (C : PolarControl r) {R : Type}
    [Fintype R] [DecidableEq R] (u : Register r) (hu : u ∈ regF r (s + h) D)
    (ψ : Word r s × R → ℂ) (α : Word r s) (ν : R) :
    regMul (fun A => ∑ β, mulEntry r s C α β A * ψ (β, ν))
      (measurable_rotEntry r s C ψ α ν) (∑ β, ‖ψ (β, ν)‖)
      (norm_rotEntry_le r s C ψ α ν) u ∈ regE r (s + h) s D C := by
  let v : Register r := ∑ β, ψ (β, ν) •
    regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
      (norm_mulEntry_le r s C α β) u
  have hv : v ∈ regE r (s + h) s D C := by
    dsimp [v]
    refine Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨α, β, u, hu, rfl⟩
  have heq :
      regMul (fun A => ∑ β, mulEntry r s C α β A * ψ (β, ν))
        (measurable_rotEntry r s C ψ α ν) (∑ β, ‖ψ (β, ν)‖)
        (norm_rotEntry_le r s C ψ α ν) u = v := by
    apply Lp.ext
    filter_upwards [
      coeFn_regMul (fun A => ∑ β, mulEntry r s C α β A * ψ (β, ν))
        (measurable_rotEntry r s C ψ α ν) (∑ β, ‖ψ (β, ν)‖)
        (norm_rotEntry_le r s C ψ α ν) u,
      coeFn_finset_smul_sum_aux Finset.univ (fun β => ψ (β, ν))
        (fun β => regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
          (norm_mulEntry_le r s C α β) u),
      Filter.eventually_all.mpr (fun β => coeFn_regMul (mulEntry r s C α β)
        (measurable_mulEntry r s C α β) 1 (norm_mulEntry_le r s C α β) u)] with A h0 h1 h2
    rw [h0, h1, Finset.sum_mul]
    show (∑ β : Word r s, (mulEntry r s C α β A * ψ (β, ν)) * u A) =
      ∑ β : Word r s, ψ (β, ν) *
        regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
          (norm_mulEntry_le r s C α β) u A
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [h2 β]
    ring
  rw [heq]
  exact hv

private lemma regShift_phase_of_mem_regF {r n : ℕ} (D : Mat r) (z : ℂ) (hz : ‖z‖ = 1)
    (u : Register r) (hu : u ∈ regF r n D) :
    regShift r (phaseUnitary z hz) u = z ^ n • u := by
  let uF : regF r n D := ⟨u, hu⟩
  have huF : uF ∈ LinearMap.range (polyToLp_symm r n D) := by
    rw [range_polyToLp_symm]
    exact Submodule.mem_top
  rcases huF with ⟨p, hp⟩
  have hp' : polyToLp r n (p : PolyWord r n → ℂ) = u := congrArg Subtype.val hp
  rw [← hp', ← polyToLp_shiftMat, shiftMat_scalar, Matrix.smul_mulVec,
    Matrix.one_mulVec, map_smul]

/-- The scalar representation on `F` has weight `n`. -/
theorem shiftMatF_phaseUnitary (r n : ℕ) (D : Mat r) (z : ℂ) (hz : ‖z‖ = 1) :
    shiftMatF r n D (phaseUnitary z hz) = (z ^ n) • 1 := by
  ext ι ι'
  simp only [shiftMatF, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [regShift_phase_of_mem_regF D z hz _ (bF r n D ι').property, inner_smul_right]
  have hb := orthonormal_iff_ite.mp (bF r n D).orthonormal ι ι'
  change (z ^ n) * ⟪bF r n D ι, bF r n D ι'⟫_ℂ = _
  rw [hb]

private lemma regShift_phase_regMul {r n s : ℕ} (D : Mat r) (C : PolarControl r)
    (z : ℂ) (hz : ‖z‖ = 1) (α β : Word r s) (u : Register r) (hu : u ∈ regF r n D) :
    regShift r (phaseUnitary z hz)
      (regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
        (norm_mulEntry_le r s C α β) u) =
      ((star z) ^ s * z ^ n) •
        regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
          (norm_mulEntry_le r s C α β) u := by
  have hF : regShift r (phaseUnitary z hz) u = z ^ n • u :=
    regShift_phase_of_mem_regF D z hz u hu
  have hF1 : regShift r (phaseUnitary z hz) u =ᵐ[sphereMeasure r]
      u ∘ mulLeft r (phaseUnitary z hz)⁻¹ :=
    Lp.coeFn_compMeasurePreserving u
      (measurePreserving_mulLeft r (phaseUnitary z hz)⁻¹)
  have hF2 : regShift r (phaseUnitary z hz) u =ᵐ[sphereMeasure r]
      fun A => z ^ n * u A := by
    rw [hF]
    filter_upwards [Lp.coeFn_smul (z ^ n) u] with A hA
    rw [hA]
    rfl
  have hU : (u ∘ mulLeft r (phaseUnitary z hz)⁻¹) =ᵐ[sphereMeasure r]
      fun A => z ^ n * u A := hF1.symm.trans hF2
  have hL : regShift r (phaseUnitary z hz)
      (regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
        (norm_mulEntry_le r s C α β) u) =ᵐ[sphereMeasure r]
      fun A => mulEntry r s C α β (mulLeft r (phaseUnitary z hz)⁻¹ A) *
        u (mulLeft r (phaseUnitary z hz)⁻¹ A) := by
    have h1 : regShift r (phaseUnitary z hz)
        (regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
          (norm_mulEntry_le r s C α β) u) =ᵐ[sphereMeasure r]
        (regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
          (norm_mulEntry_le r s C α β) u) ∘ mulLeft r (phaseUnitary z hz)⁻¹ :=
      Lp.coeFn_compMeasurePreserving _
        (measurePreserving_mulLeft r (phaseUnitary z hz)⁻¹)
    have h2 : ((regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
          (norm_mulEntry_le r s C α β) u) ∘ mulLeft r (phaseUnitary z hz)⁻¹) =ᵐ[sphereMeasure r]
        (fun A => mulEntry r s C α β A * u A) ∘ mulLeft r (phaseUnitary z hz)⁻¹ :=
      (measurePreserving_mulLeft r (phaseUnitary z hz)⁻¹).quasiMeasurePreserving.ae_eq_comp
        (coeFn_regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
          (norm_mulEntry_le r s C α β) u)
    exact h1.trans h2
  have hR : (((star z) ^ s * z ^ n) •
      regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
        (norm_mulEntry_le r s C α β) u : Register r) =ᵐ[sphereMeasure r]
      fun A => ((star z) ^ s * z ^ n) * (mulEntry r s C α β A * u A) := by
    filter_upwards [Lp.coeFn_smul ((star z) ^ s * z ^ n)
      (regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
        (norm_mulEntry_le r s C α β) u),
      coeFn_regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
        (norm_mulEntry_le r s C α β) u] with A h1 h2
    rw [h1]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h2]
  apply Lp.ext
  filter_upwards [hL, hR, hU, C.hequiv (phaseUnitary z hz)] with A hLA hRA hUA hCA
  rw [hLA, hRA]
  have hV : (((phaseUnitary z hz)⁻¹ : Matrix.unitaryGroup (Fin r) ℂ) : Mat r) =
      (star z) • (1 : Mat r) := by
    rw [Matrix.UnitaryGroup.inv_val, phaseUnitary_val]
    simp
  have hCX : (C.control (mulLeft r (phaseUnitary z hz)⁻¹ A) : Mat r) =
      (star z) • (C.control A : Mat r) := by
    rw [hCA, Matrix.UnitaryGroup.mul_val, hV, Matrix.smul_mul, Matrix.one_mul]
  have hm : mulEntry r s C α β (mulLeft r (phaseUnitary z hz)⁻¹ A) =
      (star z) ^ s * mulEntry r s C α β A := by
    simp [mulEntry, hCX, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  change u (mulLeft r (phaseUnitary z hz)⁻¹ A) = z ^ n * u A at hUA
  rw [hUA, hm]
  ring
private lemma regShift_phase_of_mem_regE {r n s : ℕ} (D : Mat r) (C : PolarControl r)
    (z : ℂ) (hz : ‖z‖ = 1) (u : Register r) (hu : u ∈ regE r n s D C) :
    regShift r (phaseUnitary z hz) u = ((star z) ^ s * z ^ n) • u := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨α, β, f, hf, rfl⟩
    exact regShift_phase_regMul D C z hz α β f hf
  | zero => simp
  | add x y _ _ ihx ihy => simp only [map_add, smul_add, ihx, ihy]
  | smul c x _ ih => rw [map_smul, ih, smul_comm]

/-- The scalar representation on `E` has weight `h` when `n = s + h`. -/
theorem shiftMatE_phaseUnitary (r s h : ℕ) (D : Mat r) (C : PolarControl r)
    (z : ℂ) (hz : ‖z‖ = 1) :
    shiftMatE r (s + h) s D C (phaseUnitary z hz) = (z ^ h) • 1 := by
  have hzz : star z * z = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hz]
    norm_num
  have hweight : (star z) ^ s * z ^ (s + h) = z ^ h := by
    rw [pow_add]
    calc
      (star z) ^ s * (z ^ s * z ^ h) = (star z * z) ^ s * z ^ h := by
        rw [mul_pow]
        ring
      _ = z ^ h := by rw [hzz]; simp
  ext κ κ'
  simp only [shiftMatE, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [regShift_phase_of_mem_regE D C z hz _ (bE r (s + h) s D C κ').property,
    inner_smul_right, hweight]
  have hb := orthonormal_iff_ite.mp (bE r (s + h) s D C).orthonormal κ κ'
  change (z ^ h) * ⟪bE r (s + h) s D C κ, bE r (s + h) s D C κ'⟫_ℂ = _
  rw [hb]

private lemma regVec_eq_sum_fCoeff (r n : ℕ) (D : Mat r) :
    regVec r n D = ∑ ι, fCoeff r n D ι • ((bF r n D ι : regF r n D) : Register r) := by
  have h := (bF r n D).sum_repr' (𝕜 := ℂ) ⟨regVec r n D, regVec_mem_regF r n D⟩
  symm
  simpa [fCoeff, Submodule.coe_inner] using
    congrArg (fun v : regF r n D => (v : Register r)) h

private lemma trace_shiftMatF_fCoeff (r n : ℕ) (hr : 0 < r) (D : Mat r)
    (hD : D.IsHermitian) (V : Matrix.unitaryGroup (Fin r) ℂ) :
    (shiftMatF r n D V * Matrix.of fun ι ι' =>
      fCoeff r n D ι * star (fCoeff r n D ι')).trace =
      ((D * D * (V : Mat r)).trace) ^ n := by
  rw [← inner_regVec_regShift r n hr D hD V, regVec_eq_sum_fCoeff]
  simp only [map_sum, map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, shiftMatF, Matrix.of_apply]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  simp only [Complex.star_def]
  refine Finset.sum_congr rfl fun ι _ => Finset.sum_congr rfl fun ι' _ => ?_
  ring

private lemma trace_reindex {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (e : m ≃ n) (M : CMatrix m) :
    (Matrix.reindex e e M).trace = M.trace := by
  exact Matrix.trace_map (Matrix.reindexAlgEquiv ℂ ℂ e) M
private lemma trace_reindex_kronecker_test {f x R : Type} [Fintype f] [Fintype x]
    [Fintype R] [DecidableEq f] [DecidableEq x] [DecidableEq R]
    (S G : CMatrix f) (T : CMatrix x) (ω : CMatrix (x × R)) (B : CMatrix R) :
    (Matrix.kronecker (Matrix.kronecker S T) (1 : CMatrix R) *
      Matrix.reindex (Equiv.prodAssoc f x R).symm (Equiv.prodAssoc f x R).symm
        (Matrix.kronecker G ω) *
      Matrix.kronecker (1 : CMatrix (f × x)) B).trace =
      (S * G).trace * (ω * Matrix.kronecker T B).trace := by
  have hQ : Matrix.kronecker (Matrix.kronecker S T) (1 : CMatrix R) =
      Matrix.reindex (Equiv.prodAssoc f x R).symm (Equiv.prodAssoc f x R).symm
        (Matrix.kronecker S (Matrix.kronecker T (1 : CMatrix R))) := by
    ext q p
    rcases q with ⟨⟨i, j⟩, k⟩
    rcases p with ⟨⟨i', j'⟩, k'⟩
    simp [Matrix.reindex_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, mul_assoc]
  have hB : Matrix.kronecker (1 : CMatrix (f × x)) B =
      Matrix.reindex (Equiv.prodAssoc f x R).symm (Equiv.prodAssoc f x R).symm
        (Matrix.kronecker (1 : CMatrix f) (Matrix.kronecker (1 : CMatrix x) B)) := by
    have h := congrArg (fun M : CMatrix (f × (x × R)) =>
      Matrix.reindex (Equiv.prodAssoc f x R).symm (Equiv.prodAssoc f x R).symm M)
      (Matrix.kronecker_assoc (1 : CMatrix f) (1 : CMatrix x) B)
    simpa using h
  have hmul (M N : CMatrix (f × (x × R))) :
      Matrix.reindex (Equiv.prodAssoc f x R).symm (Equiv.prodAssoc f x R).symm M *
        Matrix.reindex (Equiv.prodAssoc f x R).symm (Equiv.prodAssoc f x R).symm N =
      Matrix.reindex (Equiv.prodAssoc f x R).symm (Equiv.prodAssoc f x R).symm (M * N) := by
    exact Matrix.reindexLinearEquiv_mul (R := ℂ) (A := ℂ)
      (Equiv.prodAssoc f x R).symm (Equiv.prodAssoc f x R).symm
      (Equiv.prodAssoc f x R).symm M N
  rw [hQ, hB, hmul, hmul, trace_reindex]
  have hK1 : Matrix.kronecker S (Matrix.kronecker T (1 : CMatrix R)) *
      Matrix.kronecker G ω =
      Matrix.kronecker (S * G) (Matrix.kronecker T (1 : CMatrix R) * ω) :=
    (Matrix.mul_kronecker_mul S G (Matrix.kronecker T (1 : CMatrix R)) ω).symm
  have hK2 : Matrix.kronecker (S * G) (Matrix.kronecker T (1 : CMatrix R) * ω) *
      Matrix.kronecker (1 : CMatrix f) (Matrix.kronecker (1 : CMatrix x) B) =
      Matrix.kronecker (S * G * 1)
        ((Matrix.kronecker T (1 : CMatrix R) * ω) *
          Matrix.kronecker (1 : CMatrix x) B) :=
    (Matrix.mul_kronecker_mul (S * G) (1 : CMatrix f)
      (Matrix.kronecker T (1 : CMatrix R) * ω)
      (Matrix.kronecker (1 : CMatrix x) B)).symm
  have hK3 : Matrix.kronecker (1 : CMatrix x) B *
      Matrix.kronecker T (1 : CMatrix R) = Matrix.kronecker T B := by
    simpa using (Matrix.mul_kronecker_mul (1 : CMatrix x) T B (1 : CMatrix R)).symm
  have htrace : ((Matrix.kronecker T (1 : CMatrix R) * ω) *
      Matrix.kronecker (1 : CMatrix x) B).trace =
      (ω * Matrix.kronecker T B).trace := by
    calc
      ((Matrix.kronecker T (1 : CMatrix R) * ω) *
          Matrix.kronecker (1 : CMatrix x) B).trace =
          (ω * Matrix.kronecker (1 : CMatrix x) B *
            Matrix.kronecker T (1 : CMatrix R)).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = (ω * Matrix.kronecker T B).trace := by
        rw [Matrix.mul_assoc, hK3]
  have htr : (Matrix.kronecker (S * G)
      ((Matrix.kronecker T (1 : CMatrix R) * ω) *
        Matrix.kronecker (1 : CMatrix x) B)).trace =
      (S * G).trace * ((Matrix.kronecker T (1 : CMatrix R) * ω) *
        Matrix.kronecker (1 : CMatrix x) B).trace :=
    Matrix.trace_kronecker _ _
  rw [hK1, hK2, Matrix.mul_one, htr, htrace]

/-- The tested form of cancellation after the controlled rotation. -/
theorem cancellation_test {r s h : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ h) (hss : 1 ≤ s)
    (D : Mat r) (hD : D.PosSemidef) (htr : (D * D).trace = 1) (C : PolarControl r)
    {R : Type} [Fintype R] [DecidableEq R] (ω : QIT.State (Word r s × R))
    (hω : ω.marginalA.matrix = QIT.TensorPower.tensorPowMatrixPi (D * D) s)
    (V : Matrix.unitaryGroup (Fin r) ℂ) (B : CMatrix R) :
    (QIT.partialTraceA
        (Matrix.kronecker
          (Matrix.kronecker (shiftMatE r (s + h) s D C V) (diagUnitaryMatrix r s V))
          (1 : CMatrix R) * omegaMat r s h D C ω *
          Matrix.kronecker (1 : CMatrix (EIndex r (s + h) s D C × Word r s)) B)).trace =
      (((D * D * (V : Mat r)).trace) ^ (s + h)) * (ω.marginalB.matrix * B).trace := by
  have _ : 1 ≤ h := hs
  have _ : 1 ≤ s := hss
  have _ : (D * D).trace = 1 := htr
  have _ : ω.marginalA.matrix = QIT.TensorPower.tensorPowMatrixPi (D * D) s := hω
  let W := Wmat r (s + h) s D C
  let P := Matrix.kronecker (shiftMatE r (s + h) s D C V) (diagUnitaryMatrix r s V)
  let Q := Matrix.kronecker (shiftMatF r (s + h) D V) (1 : CMatrix (Word r s))
  let WR := Matrix.kronecker W (1 : CMatrix R)
  let QR := Matrix.kronecker Q (1 : CMatrix R)
  let PiR := Matrix.kronecker P (1 : CMatrix R)
  let BR := Matrix.kronecker (1 : CMatrix (EIndex r (s + h) s D C × Word r s)) B
  let BR0 := Matrix.kronecker (1 : CMatrix (FIndex r (s + h) D × Word r s)) B
  let fF : CMatrix (FIndex r (s + h) D) := Matrix.of fun ι ι' =>
    fCoeff r (s + h) D ι * star (fCoeff r (s + h) D ι')
  let fω : CMatrix ((FIndex r (s + h) D × Word r s) × R) :=
    Matrix.reindex (Equiv.prodAssoc (FIndex r (s + h) D) (Word r s) R).symm
      (Equiv.prodAssoc (FIndex r (s + h) D) (Word r s) R).symm
      (Matrix.kronecker fF ω.matrix)
  have hPW : P * W = W * Q := PiE_mul_Wmat r (s + h) s D C V
  have hW : Wᴴ * W = 1 := Wmat_conjTranspose_mul_self r (s + h) s D C
  have hPi : PiR * WR = WR * QR := by
    have hleft : PiR * WR = Matrix.kronecker (P * W) (1 : CMatrix R) := by
      dsimp [PiR, WR]
      simpa using (Matrix.mul_kronecker_mul P W (1 : CMatrix R) (1 : CMatrix R)).symm
    have hright : WR * QR = Matrix.kronecker (W * Q) (1 : CMatrix R) := by
      dsimp [WR, QR]
      simpa using (Matrix.mul_kronecker_mul W Q (1 : CMatrix R) (1 : CMatrix R)).symm
    calc
      PiR * WR = Matrix.kronecker (P * W) (1 : CMatrix R) := hleft
      _ = Matrix.kronecker (W * Q) (1 : CMatrix R) := by rw [hPW]
      _ = WR * QR := hright.symm
  have hWRc : WRᴴ = Matrix.kronecker Wᴴ (1 : CMatrix R) := by
    dsimp [WR]
    simpa using Matrix.conjTranspose_kronecker W (1 : CMatrix R)
  have hleft : WRᴴ * BR = Matrix.kronecker Wᴴ B := by
    rw [hWRc]
    dsimp [BR]
    simpa using (Matrix.mul_kronecker_mul Wᴴ
      (1 : CMatrix (EIndex r (s + h) s D C × Word r s)) (1 : CMatrix R) B).symm
  have hright : Matrix.kronecker Wᴴ B * WR = Matrix.kronecker (Wᴴ * W) B := by
    dsimp [WR]
    simpa using (Matrix.mul_kronecker_mul Wᴴ W B (1 : CMatrix R)).symm
  have hBR : WRᴴ * BR * WR = BR0 := by
    calc
      WRᴴ * BR * WR = Matrix.kronecker (Wᴴ * W) B := by rw [hleft, hright]
      _ = BR0 := by simp [hW, BR0]
  rw [QIT.partialTraceA_trace]
  change (PiR * (WR * fω * WRᴴ) * BR).trace = _
  calc
    (PiR * (WR * fω * WRᴴ) * BR).trace =
        ((PiR * WR) * fω * WRᴴ * BR).trace := by
      simp only [Matrix.mul_assoc]
    _ = ((WR * QR) * fω * WRᴴ * BR).trace := by rw [hPi]
    _ = (WR * (QR * fω * WRᴴ * BR)).trace := by
      simp only [Matrix.mul_assoc]
    _ = ((QR * fω * WRᴴ * BR) * WR).trace := Matrix.trace_mul_comm _ _
    _ = (QR * fω * (WRᴴ * BR * WR)).trace := by
      simp only [Matrix.mul_assoc]
    _ = (QR * fω * BR0).trace := by rw [hBR]
    _ = (shiftMatF r (s + h) D V * fF).trace *
        (ω.matrix * Matrix.kronecker (1 : CMatrix (Word r s)) B).trace := by
      dsimp [QR, Q, BR0, fω]
      exact trace_reindex_kronecker_test (shiftMatF r (s + h) D V) fF
        (1 : CMatrix (Word r s)) ω.matrix B
    _ = (((D * D * (V : Mat r)).trace) ^ (s + h)) *
        (ω.marginalB.matrix * B).trace := by
      rw [trace_shiftMatF_fCoeff r (s + h) (by omega) D hD.isHermitian V]
      have href : (ω.marginalB.matrix * B).trace =
          (ω.matrix * Matrix.kronecker (1 : CMatrix (Word r s)) B).trace :=
        QIT.partialTraceA_mul_trace_eq_trace_mul_kronecker_one_right ω.matrix B
      rw [href]

/-- Lemma `sm:lem:cancel`: the collective expectation cancels after the
controlled rotation. -/
theorem cancellation {r s h : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ h) (hss : 1 ≤ s)
    (D : Mat r) (hD : D.PosSemidef) (htr : (D * D).trace = 1) (C : PolarControl r)
    {R : Type} [Fintype R] [DecidableEq R] (ω : QIT.State (Word r s × R))
    (hω : ω.marginalA.matrix = QIT.TensorPower.tensorPowMatrixPi (D * D) s)
    (V : Matrix.unitaryGroup (Fin r) ℂ) :
    QIT.partialTraceA
        (Matrix.kronecker
          (Matrix.kronecker (shiftMatE r (s + h) s D C V) (diagUnitaryMatrix r s V))
          (1 : CMatrix R) * omegaMat r s h D C ω) =
      (((D * D * (V : Mat r)).trace) ^ (s + h)) • ω.marginalB.matrix := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro B
  have h := cancellation_test hr hs hss D hD htr C ω hω V B
  rw [QIT.partialTraceA_mul_kronecker_one_right] at h
  simpa [Matrix.smul_mul, smul_eq_mul] using h

/-- Tracing out the occupied register and the retained sites at the identity
recovers the reference marginal. -/
theorem traceEXs_eq_omegaR {r s h : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ h) (hss : 1 ≤ s)
    (D : Mat r) (hD : D.PosSemidef) (htr : (D * D).trace = 1) (C : PolarControl r)
    {R : Type} [Fintype R] [DecidableEq R] (ω : QIT.State (Word r s × R))
    (hω : ω.marginalA.matrix = QIT.TensorPower.tensorPowMatrixPi (D * D) s) :
    QIT.partialTraceA (omegaMat r s h D C ω) = ω.marginalB.matrix := by
  have hE : shiftMatE r (s + h) s D C (1 : Matrix.unitaryGroup (Fin r) ℂ) = 1 := by
    ext κ κ'
    simp only [shiftMatE, Matrix.of_apply, Matrix.one_apply]
    have hreg : regShift r (1 : Matrix.unitaryGroup (Fin r) ℂ)
        (((bE r (s + h) s D C κ' : regE r (s + h) s D C) : Register r)) =
        (((bE r (s + h) s D C κ' : regE r (s + h) s D C) : Register r)) := by
      rw [regShift_one]
      rfl
    rw [hreg]
    exact orthonormal_iff_ite.mp (bE r (s + h) s D C).orthonormal κ κ'
  have hc := cancellation hr hs hss D hD htr C ω hω (1 : Matrix.unitaryGroup (Fin r) ℂ)
  have hEX : Matrix.kronecker (1 : CMatrix (EIndex r (s + h) s D C))
      (1 : CMatrix (Word r s)) = 1 := Matrix.one_kronecker_one
  have hEXR : Matrix.kronecker (1 : CMatrix (EIndex r (s + h) s D C × Word r s))
      (1 : CMatrix R) = 1 := Matrix.one_kronecker_one
  rw [hE, diagUnitaryMatrix_one, hEX, hEXR, Matrix.one_mul] at hc
  simpa [Matrix.UnitaryGroup.one_val, htr] using hc

private abbrev rotVec (r n s : ℕ) (D : Mat r) (C : PolarControl r)
    (α β : Word r s) : Register r :=
  regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
    (norm_mulEntry_le r s C α β) (regVec r n D)

private lemma rotVec_mem (r n s : ℕ) (D : Mat r) (C : PolarControl r) (α β : Word r s) :
    rotVec r n s D C α β ∈ regE r n s D C :=
  Submodule.subset_span ⟨α, β, regVec r n D, regVec_mem_regF r n D, rfl⟩

private lemma sum_Wmat_fCoeff (r n s : ℕ) (D : Mat r) (C : PolarControl r)
    (κ : EIndex r n s D C) (α β : Word r s) :
    (∑ ι, Wmat r n s D C (κ, α) (ι, β) * fCoeff r n D ι) =
      ⟪(((bE r n s D C κ : regE r n s D C) : Register r)), rotVec r n s D C α β⟫_ℂ := by
  have hterm : ∀ ι : FIndex r n D,
      Wmat r n s D C (κ, α) (ι, β) * fCoeff r n D ι =
        ⟪(((bE r n s D C κ : regE r n s D C) : Register r)),
          fCoeff r n D ι •
            regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
              (norm_mulEntry_le r s C α β)
              (((bF r n D ι : regF r n D) : Register r))⟫_ℂ := by
    intro ι
    simp only [Wmat, Matrix.of_apply, inner_smul_right]
    ring
  simp only [hterm, ← inner_sum]
  congr 1
  have hmap : ∀ ι : FIndex r n D,
      fCoeff r n D ι •
        regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
          (norm_mulEntry_le r s C α β) (((bF r n D ι : regF r n D) : Register r)) =
      regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
        (norm_mulEntry_le r s C α β)
        (fCoeff r n D ι • (((bF r n D ι : regF r n D) : Register r))) :=
    fun ι => (map_smul _ _ _).symm
  simp only [hmap, ← map_sum]
  rw [← regVec_eq_sum_fCoeff]

private lemma omegaMat_apply {r s h : ℕ} (D : Mat r) (C : PolarControl r)
    {R : Type} [Fintype R] [DecidableEq R] (ω : QIT.State (Word r s × R))
    (κ κ' : EIndex r (s + h) s D C) (α β : Word r s) (ν μ : R) :
    omegaMat r s h D C ω ((κ, α), ν) ((κ', β), μ) =
      ∑ ι', ∑ γ', ∑ ι, ∑ γ,
        Wmat r (s + h) s D C (κ, α) (ι, γ) *
          (fCoeff r (s + h) D ι * star (fCoeff r (s + h) D ι') *
            ω.matrix (γ, ν) (γ', μ)) *
          star (Wmat r (s + h) s D C (κ', β) (ι', γ')) := by
  simp only [omegaMat, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, Matrix.of_apply, Fintype.sum_prod_type, Equiv.symm_symm,
    Equiv.prodAssoc_apply]
  simp only [ite_mul, mul_one, mul_zero, zero_mul, apply_ite, star_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]

private lemma partialTraceA_omegaMat'_apply {r s h : ℕ} (D : Mat r) (C : PolarControl r)
    {R : Type} [Fintype R] [DecidableEq R] (ω : QIT.State (Word r s × R))
    (a a' : Word r s × R) :
    QIT.partialTraceA (omegaMat' r s h D C ω) a a' =
      ∑ γ', ∑ γ, ω.matrix (γ, a.2) (γ', a'.2) *
        ⟪rotVec r (s + h) s D C a'.1 γ', rotVec r (s + h) s D C a.1 γ⟫_ℂ := by
  rcases a with ⟨α, ν⟩
  rcases a' with ⟨β, μ⟩
  change (∑ κ, omegaMat r s h D C ω ((κ, α), ν) ((κ, β), μ)) = _
  have hfactor (κ : EIndex r (s + h) s D C) (γ' γ : Word r s) :
      (∑ ι', ∑ ι,
        Wmat r (s + h) s D C (κ, α) (ι, γ) *
          (fCoeff r (s + h) D ι * star (fCoeff r (s + h) D ι') *
            ω.matrix (γ, ν) (γ', μ)) *
          star (Wmat r (s + h) s D C (κ, β) (ι', γ'))) =
        ω.matrix (γ, ν) (γ', μ) *
          (star ⟪(((bE r (s + h) s D C κ : regE r (s + h) s D C) : Register r)),
              rotVec r (s + h) s D C β γ'⟫_ℂ *
            ⟪(((bE r (s + h) s D C κ : regE r (s + h) s D C) : Register r)),
              rotVec r (s + h) s D C α γ⟫_ℂ) := by
    rw [← sum_Wmat_fCoeff r (s + h) s D C κ α γ,
      ← sum_Wmat_fCoeff r (s + h) s D C κ β γ', star_sum]
    rw [Fintype.sum_mul_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ι' _ => Finset.sum_congr rfl fun ι _ => ?_
    simp only [star_mul]
    ring
  have hparse (x y : Register r) (hx : x ∈ regE r (s + h) s D C)
      (hy : y ∈ regE r (s + h) s D C) :
      (∑ κ, star ⟪(((bE r (s + h) s D C κ : regE r (s + h) s D C) : Register r)), y⟫_ℂ *
        ⟪(((bE r (s + h) s D C κ : regE r (s + h) s D C) : Register r)), x⟫_ℂ) =
        ⟪y, x⟫_ℂ := by
    have hstar : ∀ κ : EIndex r (s + h) s D C,
        star ⟪(((bE r (s + h) s D C κ : regE r (s + h) s D C) : Register r)), y⟫_ℂ =
          ⟪y, (((bE r (s + h) s D C κ : regE r (s + h) s D C) : Register r))⟫_ℂ := by
      intro κ
      have h : (starRingEnd ℂ)
          ⟪(((bE r (s + h) s D C κ : regE r (s + h) s D C) : Register r)), y⟫_ℂ =
          ⟪y, (((bE r (s + h) s D C κ : regE r (s + h) s D C) : Register r))⟫_ℂ :=
        inner_conj_symm y _
      rwa [starRingEnd_apply] at h
    calc
      (∑ κ, star ⟪(((bE r (s + h) s D C κ : regE r (s + h) s D C) : Register r)), y⟫_ℂ *
          ⟪(((bE r (s + h) s D C κ : regE r (s + h) s D C) : Register r)), x⟫_ℂ) =
          ∑ κ, ⟪y, (((bE r (s + h) s D C κ : regE r (s + h) s D C) : Register r))⟫_ℂ *
            ⟪(((bE r (s + h) s D C κ : regE r (s + h) s D C) : Register r)), x⟫_ℂ := by
        refine Finset.sum_congr rfl fun κ _ => ?_
        rw [hstar]
      _ = ⟪y, x⟫_ℂ := by
        have hp := OrthonormalBasis.sum_inner_mul_inner (bE r (s + h) s D C)
          ⟨y, hy⟩ ⟨x, hx⟩
        simpa [Submodule.coe_inner] using hp
  have hreorder (f : EIndex r (s + h) s D C → FIndex r (s + h) D →
      FIndex r (s + h) D → Word r s → ℂ) :
      (∑ κ, ∑ ι', ∑ ι, ∑ γ, f κ ι' ι γ) =
        ∑ γ, ∑ κ, ∑ ι', ∑ ι, f κ ι' ι γ := by
    calc
      (∑ κ, ∑ ι', ∑ ι, ∑ γ, f κ ι' ι γ) =
          ∑ κ, ∑ ι', ∑ γ, ∑ ι, f κ ι' ι γ := by
        refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun ι' _ => ?_
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm_cycle
  simp_rw [omegaMat_apply]
  rw [Finset.sum_comm_cycle]
  simp_rw [hreorder, hfactor, ← Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ' _ => Finset.sum_congr rfl fun γ _ => ?_
  rw [hparse _ _ (rotVec_mem r (s + h) s D C α γ) (rotVec_mem r (s + h) s D C β γ')]

private lemma rotatedState_apply {r s : ℕ} (C : PolarControl r) {R : Type}
    [Fintype R] [DecidableEq R] (ω : QIT.State (Word r s × R)) (A : MatSphere r)
    (α β : Word r s) (ν μ : R) :
    (Matrix.kronecker (diagUnitaryMatrix r s (C.control A)) (1 : CMatrix R) * ω.matrix *
      (Matrix.kronecker (diagUnitaryMatrix r s (C.control A)) (1 : CMatrix R))ᴴ)
        (α, ν) (β, μ) =
      ∑ γ', ∑ γ, mulEntry r s C α γ A * ω.matrix (γ, ν) (γ', μ) *
        star (mulEntry r s C β γ' A) := by
  simp only [Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [ite_mul, mul_one, mul_zero, zero_mul, apply_ite, star_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
  simp only [mulEntry, diagUnitaryMatrix_apply]

private lemma tensorPowMatrixPi_conjTranspose_aux {a : Type} [DecidableEq a]
    (M : CMatrix a) (n : ℕ) :
    (QIT.TensorPower.tensorPowMatrixPi M n)ᴴ =
      QIT.TensorPower.tensorPowMatrixPi Mᴴ n := by
  ext x y
  simp only [Matrix.conjTranspose_apply,
    QIT.TensorPower.tensorPowMatrixPi_apply, star_prod]

private lemma partialTraceB_rotatedState {r s : ℕ} (D : Mat r) (C : PolarControl r)
    {R : Type} [Fintype R] [DecidableEq R] (ω : QIT.State (Word r s × R))
    (hω : ω.marginalA.matrix = QIT.TensorPower.tensorPowMatrixPi (D * D) s)
    (A : MatSphere r) :
    QIT.partialTraceB
      (Matrix.kronecker (diagUnitaryMatrix r s (C.control A)) (1 : CMatrix R) * ω.matrix *
        (Matrix.kronecker (diagUnitaryMatrix r s (C.control A)) (1 : CMatrix R))ᴴ) =
      QIT.TensorPower.tensorPowMatrixPi
        ((C.control A : Mat r) * (D * D) * (C.control A : Mat r)ᴴ) s := by
  rw [← diagUnitaryGroupHom_apply r s (C.control A)]
  rw [partialTraceB_conj_unitary]
  change diagUnitaryMatrix r s (C.control A) * ω.marginalA.matrix *
    (diagUnitaryMatrix r s (C.control A))ᴴ = _
  rw [hω]
  change QIT.TensorPower.tensorPowMatrixPi (C.control A : Mat r) s *
    QIT.TensorPower.tensorPowMatrixPi (D * D) s *
      (QIT.TensorPower.tensorPowMatrixPi (C.control A : Mat r) s)ᴴ = _
  rw [tensorPowMatrixPi_conjTranspose_aux]
  rw [← QIT.TensorPower.tensorPowMatrixPi_mul,
    ← QIT.TensorPower.tensorPowMatrixPi_mul]

/-- The finite partial trace over `E` is the diagonal sphere integral of the
rotated input state. -/
theorem traceB_eq_partialTraceA {r s h : ℕ} (D : Mat r) (C : PolarControl r)
    {R : Type} [Fintype R] [DecidableEq R] (ω : QIT.State (Word r s × R)) :
    QIT.partialTraceA (omegaMat' r s h D C ω) =
      Matrix.of fun a a' => ∫ A : MatSphere r,
        ((Real.sqrt (symDim r (s + h)) : ℂ) * ((A.1)ᴴ * D).trace ^ (s + h)) *
          star ((Real.sqrt (symDim r (s + h)) : ℂ) * ((A.1)ᴴ * D).trace ^ (s + h)) *
        (Matrix.kronecker (diagUnitaryMatrix r s (C.control A)) (1 : CMatrix R) * ω.matrix *
          (Matrix.kronecker (diagUnitaryMatrix r s (C.control A)) (1 : CMatrix R))ᴴ) a a'
        ∂(sphereMeasure r) := by
  ext ⟨α, ν⟩ ⟨β, μ⟩
  rw [partialTraceA_omegaMat'_apply]
  simp only [Matrix.of_apply]
  let F : Word r s → Word r s → MatSphere r → ℂ := fun γ' γ A =>
    ω.matrix (γ, ν) (γ', μ) *
      ⟪rotVec r (s + h) s D C β γ' A, rotVec r (s + h) s D C α γ A⟫_ℂ
  have hsum :
      (∑ γ', ∑ γ, ω.matrix (γ, ν) (γ', μ) *
        ⟪rotVec r (s + h) s D C β γ', rotVec r (s + h) s D C α γ⟫_ℂ) =
      ∑ γ', ∑ γ, ∫ A : MatSphere r, F γ' γ A ∂(sphereMeasure r) := by
    refine Finset.sum_congr rfl fun γ' _ => Finset.sum_congr rfl fun γ _ => ?_
    simp only [F]
    rw [L2.inner_def, ← integral_const_mul]
  have hF (γ' γ : Word r s) : Integrable (F γ' γ) (sphereMeasure r) := by
    have hi := (L2.integrable_inner (𝕜 := ℂ) (E := ℂ)
      (rotVec r (s + h) s D C β γ') (rotVec r (s + h) s D C α γ)).const_mul
        (ω.matrix (γ, ν) (γ', μ))
    simpa only [F] using hi
  have hinner (γ' : Word r s) :
      (∑ γ, ∫ A : MatSphere r, F γ' γ A ∂(sphereMeasure r)) =
        ∫ A : MatSphere r, ∑ γ, F γ' γ A ∂(sphereMeasure r) :=
    (integral_finsetSum Finset.univ (fun γ _ => hF γ' γ)).symm
  rw [hsum]
  simp_rw [hinner]
  rw [← integral_finsetSum Finset.univ (fun γ' _ =>
    integrable_finsetSum Finset.univ (fun γ _ => hF γ' γ))]
  refine integral_congr_ae ?_
  have hvec : regVec r (s + h) D =ᵐ[sphereMeasure r] regFun r (s + h) D :=
    MemLp.coeFn_toLp (memLp_regFun r (s + h) D)
  have hrot (δ ε : Word r s) : rotVec r (s + h) s D C δ ε =ᵐ[sphereMeasure r]
      fun A => mulEntry r s C δ ε A *
        ((Real.sqrt (symDim r (s + h)) : ℂ) * ((A.1)ᴴ * D).trace ^ (s + h)) := by
    filter_upwards [coeFn_regMul (mulEntry r s C δ ε) (measurable_mulEntry r s C δ ε) 1
      (norm_mulEntry_le r s C δ ε) (regVec r (s + h) D), hvec] with A h1 h2
    rw [h1, h2]
    rfl
  filter_upwards [Filter.eventually_all.mpr (fun γ' => hrot β γ'),
    Filter.eventually_all.mpr (fun γ => hrot α γ)] with A hY hX
  rw [rotatedState_apply]
  simp only [F, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ' _ => Finset.sum_congr rfl fun γ _ => ?_
  rw [hY γ', hX γ]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_mul]
  ring

private lemma partialTraceAB_omegaMat_eq {r s h : ℕ}
    (D : Mat r) (C : PolarControl r) {R : Type} [Fintype R] [DecidableEq R]
    (ω : QIT.State (Word r s × R)) :
    QIT.partialTraceA (QIT.partialTraceB (omegaMat r s h D C ω)) =
      QIT.partialTraceB (QIT.partialTraceA (omegaMat' r s h D C ω)) := by
  ext α β
  simp only [QIT.partialTraceA, QIT.partialTraceB, omegaMat',
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply]
  rw [Finset.sum_comm]

private lemma continuous_overlap_trace_aux {r : ℕ} (D : Mat r) :
    Continuous (fun A : MatSphere r => ((A.1)ᴴ * D).trace) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (((matEntryCLM j i).continuous.comp continuous_subtype_val).star).mul continuous_const

private lemma continuous_packetWeight_aux {r : ℕ} (n : ℕ) (D : Mat r) :
    Continuous (packetWeight n D) := by
  apply Continuous.subtype_mk
  unfold packetWeightReal overlapY
  exact continuous_const.mul (((continuous_overlap_trace_aux D).norm.pow 2).pow n)

private lemma sphereWeight_mul_star {r : ℕ} (n : ℕ) (D : Mat r) (A : MatSphere r) :
    ((Real.sqrt (symDim r n) : ℂ) * ((A.1)ᴴ * D).trace ^ n) *
      star ((Real.sqrt (symDim r n) : ℂ) * ((A.1)ᴴ * D).trace ^ n) =
        (packetWeight n D A : ℂ) := by
  let t : ℂ := ((A.1)ᴴ * D).trace
  have hsqrt : (Real.sqrt (symDim r n) : ℂ) * (Real.sqrt (symDim r n) : ℂ) =
      (symDim r n : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    norm_cast
  have hnorm : ((starRingEnd ℂ t * t) ^ n) = (((‖t‖ ^ 2) ^ n : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    norm_cast
  change ((Real.sqrt (symDim r n) : ℂ) * t ^ n) *
    star ((Real.sqrt (symDim r n) : ℂ) * t ^ n) =
      ((packetWeightReal n D A : ℝ) : ℂ)
  simp only [packetWeightReal, overlapY, Complex.ofReal_mul, Complex.ofReal_natCast]
  change ((Real.sqrt (symDim r n) : ℂ) * t ^ n) *
    star ((Real.sqrt (symDim r n) : ℂ) * t ^ n) =
      (symDim r n : ℂ) * (((‖t‖ ^ 2) ^ n : ℝ) : ℂ)
  simp only [Complex.star_def, map_mul, map_pow, Complex.conj_ofReal]
  calc
    _ = ((Real.sqrt (symDim r n) : ℂ) * (Real.sqrt (symDim r n) : ℂ)) *
        ((starRingEnd ℂ t * t) ^ n) := by
      rw [mul_pow]
      ring
    _ = _ := by rw [hsqrt, hnorm]

private lemma integrable_weighted_rotatedState_diag {r s h : ℕ}
    (D : Mat r) (C : PolarControl r) {R : Type} [Fintype R] [DecidableEq R]
    (ω : QIT.State (Word r s × R)) (α β : Word r s) (ν : R) :
    Integrable (fun A : MatSphere r =>
      ((Real.sqrt (symDim r (s + h)) : ℂ) * ((A.1)ᴴ * D).trace ^ (s + h)) *
        star ((Real.sqrt (symDim r (s + h)) : ℂ) * ((A.1)ᴴ * D).trace ^ (s + h)) *
      (Matrix.kronecker (diagUnitaryMatrix r s (C.control A)) (1 : CMatrix R) * ω.matrix *
        (Matrix.kronecker (diagUnitaryMatrix r s (C.control A)) (1 : CMatrix R))ᴴ)
          (α, ν) (β, ν)) (sphereMeasure r) := by
  let F : Word r s → Word r s → MatSphere r → ℂ := fun γ' γ A =>
    ω.matrix (γ, ν) (γ', ν) *
      ⟪rotVec r (s + h) s D C β γ' A, rotVec r (s + h) s D C α γ A⟫_ℂ
  have hF (γ' γ : Word r s) : Integrable (F γ' γ) (sphereMeasure r) := by
    have hi := (L2.integrable_inner (𝕜 := ℂ) (E := ℂ)
      (rotVec r (s + h) s D C β γ') (rotVec r (s + h) s D C α γ)).const_mul
        (ω.matrix (γ, ν) (γ', ν))
    simpa only [F] using hi
  have hsum : Integrable (fun A => ∑ γ', ∑ γ, F γ' γ A) (sphereMeasure r) :=
    integrable_finsetSum Finset.univ fun γ' _ =>
      integrable_finsetSum Finset.univ fun γ _ => hF γ' γ
  have hvec : regVec r (s + h) D =ᵐ[sphereMeasure r] regFun r (s + h) D :=
    MemLp.coeFn_toLp (memLp_regFun r (s + h) D)
  have hrot (δ ε : Word r s) : rotVec r (s + h) s D C δ ε =ᵐ[sphereMeasure r]
      fun A => mulEntry r s C δ ε A *
        ((Real.sqrt (symDim r (s + h)) : ℂ) * ((A.1)ᴴ * D).trace ^ (s + h)) := by
    filter_upwards [coeFn_regMul (mulEntry r s C δ ε) (measurable_mulEntry r s C δ ε) 1
      (norm_mulEntry_le r s C δ ε) (regVec r (s + h) D), hvec] with A h1 h2
    rw [h1, h2]
    rfl
  refine hsum.congr ?_
  filter_upwards [Filter.eventually_all.mpr (fun γ' => hrot β γ'),
    Filter.eventually_all.mpr (fun γ => hrot α γ)] with A hY hX
  rw [rotatedState_apply]
  simp only [F, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ' _ => Finset.sum_congr rfl fun γ _ => ?_
  rw [hY γ', hX γ]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_mul]
  ring

/-- The retained-site marginal is the packet average of the rotated tensor
power of `D²`. -/
theorem omegaMat_marginal_sites {r s h : ℕ} (hr : 0 < r) (D : Mat r) (hD : D.IsHermitian)
    (htr : (D * D).trace = 1) (C : PolarControl r) {R : Type} [Fintype R] [DecidableEq R]
    (ω : QIT.State (Word r s × R))
    (hω : ω.marginalA.matrix = QIT.TensorPower.tensorPowMatrixPi (D * D) s) :
    QIT.partialTraceA (QIT.partialTraceB (omegaMat r s h D C ω)) =
      Matrix.of fun α β => ∫ A : MatSphere r,
        QIT.TensorPower.tensorPowMatrixPi
          ((C.control A : Mat r) * (D * D) * (C.control A : Mat r)ᴴ) s α β
        ∂(packetMeasure (s + h) D) := by
  have _ : 0 < r := hr
  have _ : D.IsHermitian := hD
  have _ : (D * D).trace = 1 := htr
  rw [partialTraceAB_omegaMat_eq, traceB_eq_partialTraceA]
  ext α β
  simp only [QIT.partialTraceB, Matrix.of_apply]
  rw [← integral_finsetSum Finset.univ (fun ν _ =>
    integrable_weighted_rotatedState_diag D C ω α β ν)]
  rw [packetMeasure, integral_withDensity_eq_integral_smul
    (continuous_packetWeight_aux (s + h) D).measurable]
  apply integral_congr_ae
  filter_upwards [] with A
  have hmarg :
      (∑ ν, (Matrix.kronecker (diagUnitaryMatrix r s (C.control A)) (1 : CMatrix R) *
        ω.matrix * (Matrix.kronecker (diagUnitaryMatrix r s (C.control A))
          (1 : CMatrix R))ᴴ) (α, ν) (β, ν)) =
        QIT.TensorPower.tensorPowMatrixPi
          ((C.control A : Mat r) * (D * D) * (C.control A : Mat r)ᴴ) s α β := by
    have h := congrArg (fun M : CMatrix (Word r s) => M α β)
      (partialTraceB_rotatedState D C ω hω A)
    simpa only [QIT.partialTraceB] using h
  simp only [NNReal.smul_def, Complex.real_smul]
  rw [← Finset.mul_sum, hmarg, sphereWeight_mul_star]

/-- Cancellation for the canonical measurable polar control, with no abstract
control parameter. -/
theorem cancellation_sphereControl {r s h : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ h) (hss : 1 ≤ s)
    (D : Mat r) (hD : D.PosSemidef) (htr : (D * D).trace = 1)
    {R : Type} [Fintype R] [DecidableEq R] (ω : QIT.State (Word r s × R))
    (hω : ω.marginalA.matrix = QIT.TensorPower.tensorPowMatrixPi (D * D) s)
    (V : Matrix.unitaryGroup (Fin r) ℂ) :
    QIT.partialTraceA
        (Matrix.kronecker
          (Matrix.kronecker
            (shiftMatE r (s + h) s D (sphereControl_polarControl r) V)
            (diagUnitaryMatrix r s V))
          (1 : CMatrix R) * omegaMat r s h D (sphereControl_polarControl r) ω) =
      (((D * D * (V : Mat r)).trace) ^ (s + h)) • ω.marginalB.matrix := by
  exact cancellation hr hs hss D hD htr (sphereControl_polarControl r) ω hω V

end

end Decoupling.Achievability
