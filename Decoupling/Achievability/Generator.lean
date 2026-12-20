import Decoupling.Achievability.OccupiedRegister
import Decoupling.Achievability.HaarCap
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# The generator and the count calculus

Issues #13–#16, steps A3–A5, task T5 of the A3–A5 design (revision 5).

This module implements the T5 deliverables of the design:

* the rank-one projection `projMat` and the one-parameter group `expUnitary`;
* the finite spectral expansion `shiftMat_expUnitary` of the collective shift;
* the preservation of the cyclic polynomial span `cyclicPoly` by the count
  operators `countMat` and `bidegProj`, the descended map `fBideg`, and the
  matrices `bidegMatF`, `JvMatF`, `bidegMatHS`, `Kv`;
* the retained tensor-power projection calculus (`siteProjHS`, `wordProjHS`,
  `bidegMatHS`, `Kv` and its Hermitian/product/sum laws);
* the finite-Fourier spectral projections `genProjE`, `genProjE_le`, the
  generator `JvMat`, the transported retained operator `transportHS`/`KvE` and
  the total count `NvMat`.
-/

open scoped Matrix.Norms.Frobenius MatrixOrder BigOperators ComplexOrder Matrix
  InnerProductSpace IsMulCommutative

open Decoupling.Representation MeasureTheory Metric Set QIT QIT.TensorPower

namespace Decoupling.Achievability

noncomputable section

/-! ## §1 The rank-one projector and the one-parameter group -/

/-- The rank-one projection `P_v = |v⟩⟨v|`. -/
def projMat {r : ℕ} (v : EuclideanSpace ℂ (Fin r)) : Mat r :=
  Matrix.of fun a b => v.ofLp a * star (v.ofLp b)

@[simp]
theorem projMat_apply {r : ℕ} (v : EuclideanSpace ℂ (Fin r)) (a b : Fin r) :
    projMat v a b = v.ofLp a * star (v.ofLp b) := rfl

theorem projMat_isHermitian {r : ℕ} (v : EuclideanSpace ℂ (Fin r)) :
    (projMat v).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, projMat_apply, star_mul', star_star]
  ring

theorem star_dotProduct_eq_sum {r : ℕ} (v : EuclideanSpace ℂ (Fin r)) (x : Fin r → ℂ) :
    star v.ofLp ⬝ᵥ x = ∑ i : Fin r, star (v.ofLp i) * x i := rfl

theorem projMat_mul_apply {r : ℕ} (v : EuclideanSpace ℂ (Fin r)) (a b : Fin r) :
    (projMat v * projMat v) a b =
      (star v.ofLp ⬝ᵥ v.ofLp) * (v.ofLp a * star (v.ofLp b)) := by
  rw [star_dotProduct_eq_sum, Finset.sum_mul]
  change (∑ c : Fin r, (v.ofLp a * star (v.ofLp c)) * (v.ofLp c * star (v.ofLp b))) =
    ∑ x : Fin r, (star (v.ofLp x) * v.ofLp x) * (v.ofLp a * star (v.ofLp b))
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

theorem projMat_mulVec {r : ℕ} (v : EuclideanSpace ℂ (Fin r)) (x : Fin r → ℂ) (a : Fin r) :
    (projMat v *ᵥ x) a = v.ofLp a * (star v.ofLp ⬝ᵥ x) := by
  rw [star_dotProduct_eq_sum, Finset.mul_sum]
  change (∑ b : Fin r, (v.ofLp a * star (v.ofLp b)) * x b) =
    ∑ x_1 : Fin r, v.ofLp a * (star (v.ofLp x_1) * x x_1)
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem projMat_trace {r : ℕ} (v : EuclideanSpace ℂ (Fin r)) :
    (projMat v).trace = star v.ofLp ⬝ᵥ v.ofLp := by
  rw [star_dotProduct_eq_sum]
  change (∑ i : Fin r, v.ofLp i * star (v.ofLp i)) =
    ∑ i : Fin r, star (v.ofLp i) * v.ofLp i
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem star_dotProduct_self_eq_norm_sq {r : ℕ} (v : EuclideanSpace ℂ (Fin r)) :
    star v.ofLp ⬝ᵥ v.ofLp = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [star_dotProduct_eq_sum]
  calc
    (∑ i : Fin r, star (v.ofLp i) * v.ofLp i)
        = ∑ i : Fin r, ((‖v.ofLp i‖ : ℂ) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj']
    _ = ((∑ i : Fin r, ‖v.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.ofReal_pow]
    _ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by rw [← EuclideanSpace.norm_sq_eq]

theorem projMat_idempotent_of_norm_eq_one {r : ℕ} (v : EuclideanSpace ℂ (Fin r))
    (hv : ‖v‖ = 1) : projMat v * projMat v = projMat v := by
  ext a b
  rw [projMat_mul_apply, star_dotProduct_self_eq_norm_sq, hv]
  norm_num

theorem norm_of_unitVec {r : ℕ} (v : UnitVec r) : ‖v.1‖ = 1 :=
  mem_sphere_zero_iff_norm.mp v.2

theorem projMat_idempotent {r : ℕ} (v : UnitVec r) : projMat v.1 * projMat v.1 = projMat v.1 :=
  projMat_idempotent_of_norm_eq_one v.1 (norm_of_unitVec v)

/-- `e^{itP_v} = 1 + (e^{it} − 1)|v⟩⟨v|`, for `v` on the unit sphere. -/
def expUnitary {r : ℕ} (v : UnitVec r) (t : ℝ) : Matrix.unitaryGroup (Fin r) ℂ :=
  ⟨1 + (Complex.exp ((t : ℂ) * Complex.I) - 1) • projMat v.1, by
    set z : ℂ := Complex.exp ((t : ℂ) * Complex.I) with hzdef
    set zbar : ℂ := Complex.exp (-((t : ℂ) * Complex.I)) with hzbardef
    have hstar : star z = zbar := by
      rw [hzdef, hzbardef, Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [Complex.conj_I]
    have hunit : z * zbar = 1 := by
      rw [hzdef, hzbardef, ← Complex.exp_add]
      ring_nf
      simp
    have hP : projMat v.1 * projMat v.1 = projMat v.1 := projMat_idempotent v
    have hPherm : (projMat v.1).IsHermitian := projMat_isHermitian v.1
    have hstarP : star (projMat v.1) = projMat v.1 := by
      rw [Matrix.star_eq_conjTranspose, hPherm.eq]
    have hstar_sub : star (z - 1) = zbar - 1 := by
      rw [star_sub, star_one, hstar]
    have hconj : (1 + (z - 1) • projMat v.1)ᴴ = 1 + (zbar - 1) • projMat v.1 := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        hPherm.eq]
      rw [show star (z - 1) = zbar - 1 from hstar_sub]
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hconj]
    have hcoeff : (z - 1) + (zbar - 1) + (z - 1) * (zbar - 1) = 0 := by
      linear_combination hunit
    have hcalc : (1 + (z - 1) • projMat v.1) * (1 + (zbar - 1) • projMat v.1) =
        1 + (((z - 1) + (zbar - 1) + (z - 1) * (zbar - 1)) • projMat v.1) := by
      calc
        (1 + (z - 1) • projMat v.1) * (1 + (zbar - 1) • projMat v.1)
            = 1 * (1 + (zbar - 1) • projMat v.1) +
                ((z - 1) • projMat v.1) * (1 + (zbar - 1) • projMat v.1) :=
              Matrix.add_mul _ _ _
        _ = (1 + (zbar - 1) • projMat v.1) +
              (((z - 1) • projMat v.1) * 1 +
                ((z - 1) • projMat v.1) * ((zbar - 1) • projMat v.1)) := by
              rw [Matrix.one_mul, Matrix.mul_add]
        _ = (1 + (zbar - 1) • projMat v.1) +
              ((z - 1) • projMat v.1 +
                ((z - 1) * (zbar - 1)) • (projMat v.1 * projMat v.1)) := by
              rw [Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = (1 + (zbar - 1) • projMat v.1) +
              ((z - 1) • projMat v.1 + ((z - 1) * (zbar - 1)) • projMat v.1) := by
              rw [hP]
        _ = 1 + (((z - 1) + (zbar - 1) + (z - 1) * (zbar - 1)) • projMat v.1) := by
              rw [add_assoc, ← add_smul, ← add_smul]
              congr 2
              ring
    rw [hcalc, hcoeff, zero_smul, add_zero]
  ⟩

@[simp]
theorem expUnitary_val {r : ℕ} (v : UnitVec r) (t : ℝ) :
    ((expUnitary v t : Matrix.unitaryGroup (Fin r) ℂ) : Mat r) =
      1 + (Complex.exp ((t : ℂ) * Complex.I) - 1) • projMat v.1 := rfl

theorem expUnitary_apply {r : ℕ} (v : UnitVec r) (t : ℝ) (a b : Fin r) :
    ((expUnitary v t : Matrix.unitaryGroup (Fin r) ℂ) : Mat r) a b =
      (if a = b then 1 else 0) +
        (Complex.exp ((t : ℂ) * Complex.I) - 1) * (v.1.ofLp a * star (v.1.ofLp b)) := by
  simp [expUnitary_val, Matrix.add_apply, Matrix.smul_apply, projMat_apply, Matrix.one_apply]

/-- The affine-in-`P_v` product law used for the group law of `expUnitary`. -/
theorem projMat_affine_mul {r : ℕ} (v : UnitVec r) (a b : ℂ) :
    (1 + a • projMat v.1) * (1 + b • projMat v.1) =
      1 + (a + b + a * b) • projMat v.1 := by
  have hP : projMat v.1 * projMat v.1 = projMat v.1 := projMat_idempotent v
  calc
    (1 + a • projMat v.1) * (1 + b • projMat v.1)
        = 1 * (1 + b • projMat v.1) + (a • projMat v.1) * (1 + b • projMat v.1) :=
          Matrix.add_mul _ _ _
    _ = (1 + b • projMat v.1) +
          ((a • projMat v.1) * 1 + (a • projMat v.1) * (b • projMat v.1)) := by
          rw [Matrix.one_mul, Matrix.mul_add]
    _ = (1 + b • projMat v.1) + (a • projMat v.1 + (a * b) • projMat v.1) := by
          rw [Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP]
    _ = 1 + ((a + b + a * b) • projMat v.1) := by
          have h1 : b • projMat v.1 + (a • projMat v.1 + (a * b) • projMat v.1) =
              (a + b + a * b) • projMat v.1 := by
            rw [← add_smul, ← add_smul]
            congr 1
            ring
          rw [add_assoc, h1]

theorem expUnitary_add {r : ℕ} (v : UnitVec r) (t u : ℝ) :
    expUnitary v (t + u) = expUnitary v t * expUnitary v u := by
  apply Subtype.ext
  rw [expUnitary_val, Matrix.UnitaryGroup.mul_val, expUnitary_val, expUnitary_val,
    projMat_affine_mul]
  congr 1
  congr 1
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

theorem expUnitary_two_pi {r : ℕ} (v : UnitVec r) : expUnitary v (2 * Real.pi) = 1 := by
  apply Subtype.ext
  rw [expUnitary_val, Matrix.UnitaryGroup.one_val]
  have hz : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    have hcast : (((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        (2 : ℂ) * (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [hcast]
    exact Complex.exp_two_pi_mul_I
  rw [hz]
  simp

theorem unitVecMul_ofLp {r : ℕ} (U : Matrix.unitaryGroup (Fin r) ℂ) (v : UnitVec r)
    (a : Fin r) :
    (unitVecMul U v).1.ofLp a = ∑ c : Fin r, (U : Mat r) a c * v.1.ofLp c := rfl

/-- Conjugation of the rank-one projector: `P_{Uv} = U P_v U⁻¹`. -/
theorem projMat_unitVecMul {r : ℕ} (U : Matrix.unitaryGroup (Fin r) ℂ) (v : UnitVec r) :
    projMat (unitVecMul U v).1 =
      (U : Mat r) * projMat v.1 * ((U⁻¹ : Matrix.unitaryGroup (Fin r) ℂ) : Mat r) := by
  ext a b
  have hL : projMat (unitVecMul U v).1 a b =
      (∑ c : Fin r, (U : Mat r) a c * v.1.ofLp c) *
        ∑ x : Fin r, star ((U : Mat r) b x) * star (v.1.ofLp x) := by
    have hval : (unitVecMul U v).1.ofLp =
        fun a => ∑ c : Fin r, (U : Mat r) a c * v.1.ofLp c :=
      funext fun a => unitVecMul_ofLp U v a
    rw [projMat_apply, hval, star_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [star_mul']
  have hR : ((U : Mat r) * projMat v.1 * ((U⁻¹ : Matrix.unitaryGroup (Fin r) ℂ) : Mat r)) a b =
      ∑ d : Fin r, (∑ c : Fin r, (U : Mat r) a c * (v.1.ofLp c * star (v.1.ofLp d))) *
          star ((U : Mat r) b d) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Matrix.mul_apply, Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply]
    congr 1
  rw [hL, hR]
  rw [Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

theorem expUnitary_conj {r : ℕ} (v : UnitVec r) (U : Matrix.unitaryGroup (Fin r) ℂ) (t : ℝ) :
    U * expUnitary v t * U⁻¹ = expUnitary (unitVecMul U v) t := by
  apply Subtype.ext
  rw [Matrix.UnitaryGroup.mul_val, expUnitary_val, Matrix.UnitaryGroup.mul_val,
    Matrix.UnitaryGroup.inv_val, expUnitary_val]
  have hUU : (U : Mat r) * (star U : Mat r) = 1 := by
    rw [Matrix.star_eq_conjTranspose]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hUP : (U : Mat r) * projMat v.1 * (star U : Mat r) =
      projMat (unitVecMul U v).1 := (projMat_unitVecMul U v).symm
  set c : ℂ := Complex.exp ((t : ℂ) * Complex.I) - 1
  calc
    (U : Mat r) * (1 + c • projMat v.1) * (star U : Mat r)
        = ((U : Mat r) + c • ((U : Mat r) * projMat v.1)) * (star U : Mat r) := by
          rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
    _ = (U : Mat r) * (star U : Mat r) + c • ((U : Mat r) * projMat v.1 * (star U : Mat r)) := by
          rw [Matrix.add_mul, Matrix.smul_mul]
    _ = 1 + c • projMat (unitVecMul U v).1 := by
          rw [hUU, hUP]
    _ = 1 + (Complex.exp ((t : ℂ) * Complex.I) - 1) • projMat (unitVecMul U v).1 := rfl

/-- `P_v`, `p_v` and `p_v(x)`. -/
def pv {r : ℕ} (D : Mat r) (v : EuclideanSpace ℂ (Fin r)) : ℝ :=
  (star v.ofLp ⬝ᵥ ((D * D) *ᵥ v.ofLp)).re

def pvX {r : ℕ} (D : Mat r) (C : PolarControl r) (v : EuclideanSpace ℂ (Fin r))
    (A : MatSphere r) : ℝ :=
  (star v.ofLp ⬝ᵥ
    (((C.control A : Mat r) * (D * D) * (C.control A : Mat r)ᴴ) *ᵥ v.ofLp)).re

/-! ## §2 The finite spectral expansion of the collective shift -/

private lemma prod_ite_mem_univ {n : ℕ} (S : Finset (Fin n))
    (a b : Fin n → ℂ) :
    (∏ j : Fin n, (if j ∈ S then a j else b j)) =
      (∏ j ∈ S, a j) * (∏ j ∈ Finset.univ.filter (fun j => j ∉ S), b j) := by
  rw [Finset.prod_ite]
  have h1 : Finset.univ.filter (fun j : Fin n => j ∈ S) = S := by
    ext j
    simp
  rw [h1]

/-- Scaling one matrix of a row tensor power by a scalar multiplies the
entries belonging to that position by the scalar. -/
theorem rowTensor_scaled_left {r n : ℕ} (z : ℂ) (P Q : Mat r) (S : Finset (Fin n)) :
    rowTensor r n (fun j => if j ∈ S then z • P else Q) =
      z ^ S.card • rowTensor r n (fun j => if j ∈ S then P else Q) := by
  ext w w'
  simp only [rowTensor_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : ∀ i, colOf (w i) = colOf (w' i)
  · rw [ite_eq_left h, ite_eq_left h]
    have hfac : ∀ j : Fin n,
        matEntry (if j ∈ S then z • P else Q) (rowOf (w j)) (rowOf (w' j)) =
          if j ∈ S then z * matEntry P (rowOf (w j)) (rowOf (w' j))
          else matEntry Q (rowOf (w j)) (rowOf (w' j)) := by
      intro j
      by_cases hj : j ∈ S
      · rw [ite_eq_left hj, ite_eq_left hj, matEntry_smul]
      · rw [ite_eq_right hj, ite_eq_right hj]
    have hRprod :
        (∏ j : Fin n, matEntry (if j ∈ S then P else Q)
            (rowOf (w j)) (rowOf (w' j))) =
          (∏ j ∈ S, matEntry P (rowOf (w j)) (rowOf (w' j))) *
            (∏ j ∈ Finset.univ.filter (fun j => j ∉ S),
              matEntry Q (rowOf (w j)) (rowOf (w' j))) := by
      have h1 : (fun j : Fin n =>
            matEntry (if j ∈ S then P else Q) (rowOf (w j)) (rowOf (w' j))) =
          fun j => if j ∈ S then matEntry P (rowOf (w j)) (rowOf (w' j))
            else matEntry Q (rowOf (w j)) (rowOf (w' j)) := by
        funext j
        exact matEntry_ite (j ∈ S) P Q (rowOf (w j)) (rowOf (w' j))
      rw [h1]
      exact prod_ite_mem_univ S
        (fun j => matEntry P (rowOf (w j)) (rowOf (w' j)))
        (fun j => matEntry Q (rowOf (w j)) (rowOf (w' j)))
    simp_rw [hfac]
    rw [prod_ite_mem_univ S
      (fun j => z * matEntry P (rowOf (w j)) (rowOf (w' j)))
      (fun j => matEntry Q (rowOf (w j)) (rowOf (w' j)))]
    have hleft : (∏ j ∈ S, z * matEntry P (rowOf (w j)) (rowOf (w' j))) =
        z ^ S.card * ∏ j ∈ S, matEntry P (rowOf (w j)) (rowOf (w' j)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [hleft, hRprod]
    ring
  · rw [ite_eq_right h, ite_eq_right h]
    simp

theorem sum_rowTensor_weighted (r n : ℕ) (z : ℂ) (P Q : Mat r) :
    (∑ S : Finset (Fin n), z ^ S.card •
        rowTensor r n (fun j => if j ∈ S then P else Q)) =
      rowTensor r n (fun _ : Fin n => z • P + Q) := by
  rw [← sum_rowTensor_membership (r := r) (n := n) (f := fun _ => z • P)
    (g := fun _ => Q)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← rowTensor_scaled_left z P Q S]

private lemma sum_powersetCard' (r n : ℕ) (f : Finset (Fin n) → CMatrix (PolyWord r n)) :
    (∑ k ∈ Finset.range (n + 1), ∑ S ∈ Finset.powersetCard k Finset.univ, f S) =
      ∑ S : Finset (Fin n), f S := by
  have hfilt : ∀ k : ℕ, Finset.powersetCard k (Finset.univ : Finset (Fin n)) =
      Finset.univ.filter (fun S : Finset (Fin n) => S.card = k) := by
    intro k
    rw [Finset.powersetCard_eq_filter, Finset.powerset_univ]
  simp_rw [hfilt]
  have H : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))), S.card ∈ Finset.range (n + 1) := by
    intro S _
    rw [Finset.mem_range]
    have hle : S.card ≤ Fintype.card (Fin n) := Finset.card_le_univ S
    simp only [Fintype.card_fin] at hle
    omega
  exact Finset.sum_fiberwise_of_maps_to H f

theorem shiftMat_expUnitary {r : ℕ} (n : ℕ) (v : UnitVec r) (t : ℝ) :
    shiftMat r n (expUnitary v t) =
      ∑ i ∈ Finset.range (n + 1), (Complex.exp ((t : ℂ) * Complex.I)) ^ i •
        bidegProj r n (projMat v.1) i := by
  set z : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  set P : Mat r := projMat v.1
  rw [shiftMat_eq_rowTensor, expUnitary_val]
  have hM : (1 : Mat r) + (z - 1) • P = z • P + (1 - P) := by
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    ring
  rw [hM, ← sum_rowTensor_weighted r n z P (1 - P)]
  have hwp : ∀ S : Finset (Fin n),
      rowTensor r n (fun j => if j ∈ S then P else 1 - P) =
        wordProj r n P S := fun S => (wordProj_eq_rowTensor r n P S).symm
  simp_rw [hwp]
  rw [← sum_powersetCard' r n (fun S => z ^ S.card • wordProj r n P S)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold bidegProj
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.mem_powersetCard] at hS
  rw [hS.2]

/-! ### Finite Fourier orthogonality -/

private lemma int_mul_ne_of_lt {m d : ℕ} (hm : 0 < m) (hd0 : 0 < d) (hdm : d < m) (t : ℤ)
    (h : (d : ℤ) = t * (m : ℤ)) : False := by
  have hmpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hdpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd0
  have hdle : (d : ℤ) < (m : ℤ) := by exact_mod_cast hdm
  have htpos : 0 < t := by
    rcases lt_trichotomy t 0 with ht | ht | ht
    · have hneg : t * (m : ℤ) < 0 := mul_neg_of_neg_of_pos ht hmpos
      omega
    · subst ht
      simp at h
      omega
    · exact ht
  have ht1 : (1 : ℤ) ≤ t := by omega
  have hmul : (m : ℤ) ≤ t * (m : ℤ) := by
    calc (m : ℤ) = 1 * (m : ℤ) := by ring
      _ ≤ t * (m : ℤ) := mul_le_mul_of_nonneg_right ht1 (le_of_lt hmpos)
  omega

private lemma fourier_kernel {m : ℕ} (hm : 0 < m) {i k : ℕ} (hi : i < m) (hk : k < m) :
    (∑ l ∈ Finset.range m,
      Complex.exp ((((2 * Real.pi * (l : ℝ) / (m : ℝ)) : ℂ) * Complex.I) *
        ((i : ℂ) - (k : ℂ)))) =
      if i = k then (m : ℂ) else 0 := by
  set B : ℂ := 2 * Real.pi * Complex.I / (m : ℂ) with hB
  have hmc : (m : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.pos_iff_ne_zero.mp hm)
  have hpt : ∀ l : ℕ,
      Complex.exp ((((2 * Real.pi * (l : ℝ) / (m : ℝ)) : ℂ) * Complex.I) *
        ((i : ℂ) - (k : ℂ))) =
        (Complex.exp (B * ((i : ℂ) - (k : ℂ)))) ^ l := by
    intro l
    rw [← Complex.exp_nat_mul]
    congr 1
    rw [hB]
    push_cast
    field_simp [hmc]
  rw [Finset.sum_congr rfl fun l _ => hpt l]
  by_cases hik : i = k
  · subst hik
    rw [ite_eq_left rfl]
    simp [Finset.sum_const, Finset.card_range]
  · rw [ite_eq_right hik]
    set w : ℂ := Complex.exp (B * ((i : ℂ) - (k : ℂ)))
    have hw : w ≠ 1 := by
      intro hw1
      obtain ⟨t, ht⟩ := Complex.exp_eq_one_iff.mp hw1
      have hcancel : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have heq : B * ((i : ℂ) - (k : ℂ)) = (t : ℂ) * (2 * Real.pi * Complex.I) := ht
      have hBm : B * (m : ℂ) = 2 * Real.pi * Complex.I := by
        rw [hB]
        field_simp [hmc]
      have hmul' : ((i : ℂ) - (k : ℂ)) * (2 * Real.pi * Complex.I) =
          (t : ℂ) * (2 * Real.pi * Complex.I) * (m : ℂ) := by
        calc
          ((i : ℂ) - (k : ℂ)) * (2 * Real.pi * Complex.I)
              = ((i : ℂ) - (k : ℂ)) * (B * (m : ℂ)) := by rw [hBm]
          _ = (B * ((i : ℂ) - (k : ℂ))) * (m : ℂ) := by ring
          _ = ((t : ℂ) * (2 * Real.pi * Complex.I)) * (m : ℂ) := by rw [heq]
      have hmul'' : ((i : ℂ) - (k : ℂ)) * (2 * Real.pi * Complex.I) =
          ((t * (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hmul']
        push_cast
        ring
      have hik_eq : ((i : ℂ) - (k : ℂ)) = ((t * (m : ℤ) : ℤ) : ℂ) := by
        exact mul_right_cancel₀ hcancel hmul''
      have hint : (i : ℤ) - (k : ℤ) = t * (m : ℤ) := by
        exact_mod_cast hik_eq
      rcases lt_or_gt_of_ne hik with hlt | hgt
      · have hd0 : 0 < k - i := by omega
        have hdm : k - i < m := by omega
        have hd : ((k - i : ℕ) : ℤ) = (-t) * (m : ℤ) := by
          have : ((k - i : ℕ) : ℤ) = (k : ℤ) - (i : ℤ) := by omega
          rw [this]
          linear_combination -hint
        exact int_mul_ne_of_lt hm hd0 hdm (-t) hd
      · have hd0 : 0 < i - k := by omega
        have hdm : i - k < m := by omega
        have hd : ((i - k : ℕ) : ℤ) = t * (m : ℤ) := by
          have : ((i - k : ℕ) : ℤ) = (i : ℤ) - (k : ℤ) := by omega
          rw [this]; exact hint
        exact int_mul_ne_of_lt hm hd0 hdm t hd
    have hpow : w ^ m = 1 := by
      change (Complex.exp (B * ((i : ℂ) - (k : ℂ)))) ^ m = 1
      rw [← Complex.exp_nat_mul]
      have harg : (m : ℂ) * (B * ((i : ℂ) - (k : ℂ))) =
          (((i : ℤ) - (k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hB]
        field_simp [hmc]
        push_cast
        ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((i : ℤ) - (k : ℤ))
    have hgeom := geom_sum_mul w m
    rw [hpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hw)

/-- Finite Fourier inversion of `shiftMat_expUnitary` on a rank-one projection. -/
private lemma bidegProj_eq_fourier {r n : ℕ} (v : UnitVec r) {k : ℕ} (hk : k < n + 1) :
    bidegProj r n (projMat v.1) k =
      ((n + 1 : ℕ) : ℂ)⁻¹ • ∑ l ∈ Finset.range (n + 1),
        Complex.exp (-((((2 * Real.pi * (l : ℝ) / ((n + 1 : ℕ) : ℝ)) : ℂ) *
          Complex.I) * (k : ℂ))) •
          shiftMat r n (expUnitary v (2 * Real.pi * (l : ℝ) / ((n + 1 : ℕ) : ℝ))) := by
  set m : ℕ := n + 1 with hmdef
  have hm : 0 < m := by omega
  have hmc : (m : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.pos_iff_ne_zero.mp hm)
  let tl : ℕ → ℝ := fun l => 2 * Real.pi * (l : ℝ) / (m : ℝ)
  let z : ℕ → ℂ := fun l => Complex.exp (((tl l : ℂ) * Complex.I))
  let cc : ℕ → ℂ := fun l => Complex.exp (-(((tl l : ℂ) * Complex.I) * (k : ℂ)))
  have hzpow : ∀ l i : ℕ, z l ^ i =
      Complex.exp ((i : ℂ) * ((tl l : ℂ) * Complex.I)) := by
    intro l i
    rw [show z l = Complex.exp ((tl l : ℂ) * Complex.I) from rfl, ← Complex.exp_nat_mul]
  have hinner : ∀ i ∈ Finset.range m,
      (∑ l ∈ Finset.range m, cc l * z l ^ i) = if i = k then (m : ℂ) else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hterm : ∀ l, cc l * z l ^ i =
        Complex.exp ((((2 * Real.pi * (l : ℝ) / (m : ℝ)) : ℂ) * Complex.I) *
          ((i : ℂ) - (k : ℂ))) := by
      intro l
      rw [hzpow l i, show cc l = Complex.exp (-(((tl l : ℂ) * Complex.I) * (k : ℂ))) from rfl,
        ← Complex.exp_add]
      congr 1
      dsimp [tl]
      push_cast
      ring
    simp_rw [hterm]
    exact fourier_kernel hm hi hk
  have hmul : (m : ℂ) • bidegProj r n (projMat v.1) k =
      ∑ l ∈ Finset.range m, cc l •
        shiftMat r n (expUnitary v (tl l)) := by
    have hcalc : (∑ l ∈ Finset.range m, cc l •
        shiftMat r n (expUnitary v (tl l))) =
        ∑ l ∈ Finset.range m, ∑ i ∈ Finset.range m,
          (cc l * z l ^ i) • bidegProj r n (projMat v.1) i := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [shiftMat_expUnitary]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
    rw [hcalc, Finset.sum_comm]
    have hswap : (∑ i ∈ Finset.range m, ∑ l ∈ Finset.range m,
        (cc l * z l ^ i) • bidegProj r n (projMat v.1) i) =
        ∑ i ∈ Finset.range m,
          (if i = k then (m : ℂ) else 0) • bidegProj r n (projMat v.1) i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_smul]
      rw [hinner i hi]
    rw [hswap]
    rw [Finset.sum_eq_single k]
    · rw [ite_eq_left rfl]
    · intro i hi hik
      rw [ite_eq_right hik, zero_smul]
    · intro hknot
      exact absurd (Finset.mem_range.mpr hk) hknot
  have hmul_ne : (m : ℂ) ≠ 0 := hmc
  calc
    bidegProj r n (projMat v.1) k
        = (1 : ℂ) • bidegProj r n (projMat v.1) k := (one_smul _ _).symm
    _ = ((m : ℂ)⁻¹ * (m : ℂ)) • bidegProj r n (projMat v.1) k := by
          rw [inv_mul_cancel₀ hmul_ne]
    _ = (m : ℂ)⁻¹ • ((m : ℂ) • bidegProj r n (projMat v.1) k) := by
          rw [smul_smul]
    _ = (m : ℂ)⁻¹ • ∑ l ∈ Finset.range m, cc l •
          shiftMat r n (expUnitary v (tl l)) := by rw [hmul]
    _ = ((n + 1 : ℕ) : ℂ)⁻¹ • ∑ l ∈ Finset.range (n + 1),
        Complex.exp (-((((2 * Real.pi * (l : ℝ) / ((n + 1 : ℕ) : ℝ)) : ℂ) *
          Complex.I) * (k : ℂ))) •
          shiftMat r n (expUnitary v (2 * Real.pi * (l : ℝ) / ((n + 1 : ℕ) : ℝ))) := by
        rw [← hmdef]
        dsimp only [tl, cc]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        push_cast
        ring

private lemma bidegProj_eq_zero_of_le {r n : ℕ} (P : Mat r) {k : ℕ} (hk : n < k) :
    bidegProj r n P k = 0 := by
  have hempty : Finset.powersetCard k (Finset.univ : Finset (Fin n)) = ∅ := by
    rw [Finset.powersetCard_eq_empty]
    simpa using hk
  rw [bidegProj, hempty, Finset.sum_empty]

/-- `bidegProj` at a rank-one unit projection preserves the cyclic polynomial span. -/
theorem bidegProj_maps_cyclicPoly_projMat {r n : ℕ} (D : Mat r) (v : UnitVec r) (k : ℕ) :
    ∀ c ∈ cyclicPoly r n D,
      bidegProj r n (projMat v.1) k *ᵥ c ∈ cyclicPoly r n D := by
  intro c hc
  by_cases hk : k < n + 1
  · rw [bidegProj_eq_fourier v hk]
    rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
    simp_rw [Matrix.smul_mulVec]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l _ => ?_)
    exact Submodule.smul_mem _ _ (shiftMat_maps_cyclicPoly r n D _ c hc)
  · have hk' : n < k := by omega
    rw [bidegProj_eq_zero_of_le (projMat v.1) hk']
    simp

/-! ### Rank-one decomposition of an arbitrary matrix -/

private theorem hermitian_eq_sum_projMat_eigenvector {r : ℕ} {A : Mat r} (hA : A.IsHermitian) :
    A = ∑ j : Fin r, ((hA.eigenvalues j : ℝ) : ℂ) • projMat (hA.eigenvectorBasis j) := by
  have hspec := hA.spectral_theorem
  calc
    A = Unitary.conjStarAlgAut ℂ (CMatrix (Fin r)) hA.eigenvectorUnitary
          (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) := hspec
    _ = ∑ j : Fin r, ((hA.eigenvalues j : ℝ) : ℂ) • projMat (hA.eigenvectorBasis j) := by
      rw [Unitary.conjStarAlgAut_apply]
      ext a b
      rw [Matrix.sum_apply]
      simp only [Matrix.smul_apply, projMat_apply, smul_eq_mul]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_diagonal]
      simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      rw [Matrix.IsHermitian.eigenvectorUnitary_apply (hA := hA) a j]
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
      rw [Matrix.IsHermitian.eigenvectorUnitary_apply (hA := hA) b j]
      ring

private lemma hermitianPartA_isHermitian {r : ℕ} (Q : Mat r) :
    ((2 : ℂ)⁻¹ • (Q + Qᴴ)).IsHermitian := by
  apply Matrix.IsHermitian.smul
  · exact Matrix.isHermitian_add_transpose_self Q
  · simp [IsSelfAdjoint]

private lemma hermitianPartB_isHermitian {r : ℕ} (Q : Mat r) :
    ((2 : ℂ)⁻¹ • (Complex.I • (Qᴴ - Q))).IsHermitian := by
  rw [Matrix.IsHermitian]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose]
  have h1 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, map_ofNat]
  have h2 : star Complex.I = -Complex.I := by
    rw [Complex.star_def, Complex.conj_I]
  rw [h1, h2]
  ext a b
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

private lemma matrix_eq_hermitianParts {r : ℕ} (Q : Mat r) :
    Q = ((2 : ℂ)⁻¹ • (Q + Qᴴ)) +
      Complex.I • ((2 : ℂ)⁻¹ • (Complex.I • (Qᴴ - Q))) := by
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
    smul_eq_mul]
  ring_nf
  rw [show Complex.I ^ 2 = -1 by rw [sq, Complex.I_mul_I]]
  ring

private def unitVecOfEigenvector {r : ℕ} {A : Mat r} (hA : A.IsHermitian) (j : Fin r) :
    UnitVec r :=
  ⟨hA.eigenvectorBasis j, by
    rw [mem_sphere_zero_iff_norm]
    exact hA.eigenvectorBasis.norm_eq_one j⟩

private lemma matrix_eq_sum_unit_projMat {r : ℕ} (Q : Mat r) :
    ∃ (c : Fin r ⊕ Fin r → ℂ) (v : Fin r ⊕ Fin r → UnitVec r),
      Q = ∑ i, c i • projMat (v i).1 := by
  let A : Mat r := (2 : ℂ)⁻¹ • (Q + Qᴴ)
  let B : Mat r := (2 : ℂ)⁻¹ • (Complex.I • (Qᴴ - Q))
  have hA : A.IsHermitian := hermitianPartA_isHermitian Q
  have hB : B.IsHermitian := hermitianPartB_isHermitian Q
  let c0 : Fin r ⊕ Fin r → ℂ :=
    Sum.elim (fun j => ((hA.eigenvalues j : ℝ) : ℂ))
      (fun j => Complex.I * ((hB.eigenvalues j : ℝ) : ℂ))
  let v0 : Fin r ⊕ Fin r → UnitVec r :=
    Sum.elim (fun j => unitVecOfEigenvector hA j)
      (fun j => unitVecOfEigenvector hB j)
  refine ⟨c0, v0, ?_⟩
  have hQ : Q = A + Complex.I • B := by
    dsimp only [A, B]
    exact matrix_eq_hermitianParts Q
  have hAe : A = ∑ j : Fin r, ((hA.eigenvalues j : ℝ) : ℂ) •
      projMat (hA.eigenvectorBasis j) := hermitian_eq_sum_projMat_eigenvector hA
  have hBe : B = ∑ j : Fin r, ((hB.eigenvalues j : ℝ) : ℂ) •
      projMat (hB.eigenvectorBasis j) := hermitian_eq_sum_projMat_eigenvector hB
  rw [hQ, hAe, hBe, Fintype.sum_sum_type]
  simp only [c0, v0, Sum.elim_inl, Sum.elim_inr, unitVecOfEigenvector]
  rw [Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]

theorem countMat_maps_cyclicPoly_projMat {r n : ℕ} (D : Mat r) (v : UnitVec r) :
    ∀ c ∈ cyclicPoly r n D,
      countMat r n (projMat v.1) *ᵥ c ∈ cyclicPoly r n D := by
  intro c hc
  rw [countMat_eq_sum_bidegProj (projMat v.1) (projMat_idempotent v)]
  rw [Matrix.sum_mulVec]
  simp_rw [Matrix.smul_mulVec]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (bidegProj_maps_cyclicPoly_projMat D v i c hc)

private def countMatLin (r n : ℕ) : Mat r →ₗ[ℂ] CMatrix (PolyWord r n) where
  toFun := countMat r n
  map_add' := countMat_add r n
  map_smul' := countMat_smul r n

private lemma countMat_maps_cyclicPoly_of_sum {r n : ℕ} (D : Mat r) {P : Mat r}
    {ι : Type} [Fintype ι] (c0 : ι → ℂ) (v : ι → UnitVec r)
    (hP : P = ∑ i, c0 i • projMat (v i).1) :
    ∀ c ∈ cyclicPoly r n D, countMat r n P *ᵥ c ∈ cyclicPoly r n D := by
  intro c hc
  rw [hP]
  change (countMatLin r n (∑ i, c0 i • projMat (v i).1)) *ᵥ c ∈ cyclicPoly r n D
  rw [map_sum]
  simp_rw [map_smul]
  rw [Matrix.sum_mulVec]
  simp_rw [Matrix.smul_mulVec]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (countMat_maps_cyclicPoly_projMat D (v i) c hc)

/-- The count operator preserves the cyclic polynomial span for every matrix. -/
theorem countMat_maps_cyclicPoly {r n : ℕ} (D : Mat r) (P : Mat r) :
    ∀ c ∈ cyclicPoly r n D, countMat r n P *ᵥ c ∈ cyclicPoly r n D := by
  obtain ⟨c0, v, hP⟩ := matrix_eq_sum_unit_projMat P
  exact countMat_maps_cyclicPoly_of_sum D c0 v hP

/-! ### The elementary symmetric operators in the letter operators -/

private lemma letterOp_one {r n : ℕ} (j : Fin n) : letterOp r n (1 : Mat r) j = 1 := by
  rw [letterOp_eq_rowTensor]
  have hfun : (fun i : Fin n => if i = j then (1 : Mat r) else 1) = fun _ => 1 := by
    funext i
    by_cases hi : i = j <;> simp [hi]
  rw [hfun]
  exact rowTensor_one r n

private lemma letterOp_mul_same {r n : ℕ} (P Q : Mat r) (j : Fin n) :
    letterOp r n P j * letterOp r n Q j = letterOp r n (P * Q) j := by
  rw [letterOp_eq_rowTensor, letterOp_eq_rowTensor, letterOp_eq_rowTensor, rowTensor_mul]
  congr 1
  funext i
  by_cases hi : i = j <;> simp [hi]

private lemma letterOp_pow {r n : ℕ} (P : Mat r) (j : Fin n) (m : ℕ) :
    letterOp r n P j ^ m = letterOp r n (P ^ m) j := by
  induction m with
  | zero =>
      simpa using (letterOp_one (r := r) (n := n) j).symm
  | succ m ih =>
      rw [pow_succ, ih, letterOp_mul_same, pow_succ]

/-- Newton's identities in any commutative ring, obtained from Mathlib's
`MvPolynomial.mul_esymm_eq_sum` by evaluation. -/
private lemma newton_esymm_comm {R : Type*} [CommRing R] {n : ℕ} (X : Fin n → R) (k : ℕ) :
    (k : R) * (∑ S ∈ Finset.powersetCard k Finset.univ, ∏ j ∈ S, X j) =
      (-1 : R) ^ (k + 1) *
        ∑ a ∈ Finset.antidiagonal k with a.1 < k,
          (-1 : R) ^ a.1 *
            ((∑ S ∈ Finset.powersetCard a.1 Finset.univ, ∏ j ∈ S, X j) *
              (∑ j : Fin n, X j ^ a.2)) := by
  let φ : MvPolynomial (Fin n) ℤ →ₐ[ℤ] R := MvPolynomial.aeval X
  have hφX : ∀ i : Fin n, φ (MvPolynomial.X i) = X i := by
    intro i
    simp [φ]
  have hφesymm : ∀ j, φ (MvPolynomial.esymm (Fin n) ℤ j) =
      ∑ T ∈ Finset.powersetCard j Finset.univ, ∏ i ∈ T, X i := by
    intro j
    rw [MvPolynomial.esymm]
    simp only [map_sum, map_prod, hφX]
  have hφpsum : ∀ j, φ (MvPolynomial.psum (Fin n) ℤ j) = ∑ i : Fin n, X i ^ j := by
    intro j
    rw [MvPolynomial.psum]
    simp only [map_sum, map_pow, hφX]
  have hN := MvPolynomial.mul_esymm_eq_sum (Fin n) ℤ k
  have h := congrArg φ hN
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum] at h
  have hsum : ∀ a : ℕ × ℕ,
      (-1 : R) ^ a.1 * φ (MvPolynomial.esymm (Fin n) ℤ a.1) *
          φ (MvPolynomial.psum (Fin n) ℤ a.2) =
        (-1 : R) ^ a.1 *
          (∑ T ∈ Finset.powersetCard a.1 Finset.univ, ∏ i ∈ T, X i) *
          (∑ i : Fin n, X i ^ a.2) := by
    intro a
    rw [hφesymm, hφpsum]
  simp_rw [hsum] at h
  rw [hφesymm] at h
  simpa only [mul_assoc] using h

private def esymmOp (r n : ℕ) (P : Mat r) (k : ℕ) : CMatrix (PolyWord r n) :=
  ∑ T ∈ Finset.powersetCard k Finset.univ,
    rowTensor r n (fun j => if j ∈ T then P else 1)

private lemma rowTensor_single_step (r n : ℕ) (P : Mat r) (a : Fin n) :
    letterOp r n P a = rowTensor r n (fun j => if j = a then P else 1) :=
  letterOp_eq_rowTensor r n P a

private lemma newton_esymm_letterOp {r n : ℕ} (P : Mat r) (k : ℕ) :
    (k : ℂ) • esymmOp r n P k =
      ∑ a ∈ Finset.antidiagonal k with a.1 < k,
        ((-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ a.1) •
          (esymmOp r n P a.1 * countMat r n (P ^ a.2)) := by
  let A := CMatrix (PolyWord r n)
  let X : Fin n → A := fun j => letterOp r n P j
  have hcomm : ∀ i j : Fin n, Commute (X i) (X j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      exact Commute.refl _
    · exact letterOp_comm P hij
  let S : Subalgebra ℂ A := Algebra.adjoin ℂ (Set.range X)
  have hpair : (Set.range X).Pairwise Commute := by
    rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩ _
    exact hcomm i j
  have hcommS : IsMulCommutative S := Algebra.isMulCommutative_adjoin (R := ℂ) hpair
  let g : Fin n → S := fun j => ⟨X j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have hvalprod : ∀ T : Finset (Fin n),
      Subalgebra.val S (∏ j ∈ T, g j) =
        rowTensor r n (fun j => if j ∈ T then P else 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        simp only [Finset.prod_empty, map_one]
        exact (rowTensor_one r n).symm
    | insert a T ha ih =>
        rw [Finset.prod_insert ha, map_mul]
        change (g a : A) * Subalgebra.val S (∏ j ∈ T, g j) = _
        rw [ih]
        have hga : (g a : A) = rowTensor r n (fun j => if j = a then P else 1) := by
          change letterOp r n P a = rowTensor r n (fun j => if j = a then P else 1)
          exact rowTensor_single_step r n P a
        rw [hga, rowTensor_mul]
        congr 1
        funext j
        by_cases hj : j = a
        · subst hj
          simp [ha]
        · by_cases hjT : j ∈ T <;> simp [hj, hjT]
  have hvalsum : ∀ k,
      Subalgebra.val S (∑ T ∈ Finset.powersetCard k Finset.univ,
          ∏ j ∈ T, g j) = esymmOp r n P k := by
    intro k
    rw [map_sum]
    unfold esymmOp
    rw [Finset.sum_congr rfl fun T _ => hvalprod T]
  have hvalpow : ∀ j : Fin n, ∀ m : ℕ, Subalgebra.val S (g j ^ m) = X j ^ m := by
    intro j m
    rw [map_pow]
    rfl
  have hvalpsum : ∀ m : ℕ,
      Subalgebra.val S (∑ j : Fin n, g j ^ m) = countMat r n (P ^ m) := by
    intro m
    rw [map_sum]
    simp_rw [hvalpow]
    unfold X countMat
    refine Finset.sum_congr rfl fun j _ => ?_
    exact letterOp_pow P j m
  have hN := newton_esymm_comm (R := S) g k
  have hv := congrArg (Subalgebra.val S) hN
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum, hvalsum,
    hvalpsum] at hv
  -- rewrite signs as complex scalar multiplication
  have hneg : ∀ (m : ℕ) (Z : A),
      ((-1 : A) ^ m) * Z = ((-1 : ℂ) ^ m) • Z := by
    intro m Z
    have hcast : (-1 : A) = algebraMap ℂ A (-1 : ℂ) := by
      rw [map_neg, map_one]
    rw [hcast, ← map_pow, Algebra.smul_def]
  have hnat : ((k : A)) = (k : ℂ) • (1 : A) := by
    have hcast : (k : A) = algebraMap ℂ A (k : ℂ) := by
      rw [map_natCast]
    rw [hcast, Algebra.smul_def, mul_one]
  -- transform hv to target
  have hvL : (k : A) * esymmOp r n P k = (k : ℂ) • esymmOp r n P k := by
    rw [hnat, Matrix.smul_mul, Matrix.one_mul]
  rw [hvL] at hv
  -- simplify RHS of hv
  have hrhs : (∑ a ∈ Finset.antidiagonal k with a.1 < k,
        (-1 : A) ^ (k + 1) * ((-1 : A) ^ a.1 *
          (esymmOp r n P a.1 * countMat r n (P ^ a.2)))) =
      ∑ a ∈ Finset.antidiagonal k with a.1 < k,
        ((-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ a.1) •
          (esymmOp r n P a.1 * countMat r n (P ^ a.2)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    calc
      (-1 : A) ^ (k + 1) * ((-1 : A) ^ a.1 *
          (esymmOp r n P a.1 * countMat r n (P ^ a.2)))
          = ((-1 : ℂ) ^ (k + 1)) • (((-1 : A) ^ a.1) *
              (esymmOp r n P a.1 * countMat r n (P ^ a.2))) := by
            rw [hneg]
      _ = ((-1 : ℂ) ^ (k + 1)) • (((-1 : ℂ) ^ a.1) •
              (esymmOp r n P a.1 * countMat r n (P ^ a.2))) := by
            rw [hneg]
      _ = ((-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ a.1) •
              (esymmOp r n P a.1 * countMat r n (P ^ a.2)) := by
            rw [smul_smul]
  rw [Finset.mul_sum] at hv
  rw [hrhs] at hv
  exact hv

private lemma esymmOp_zero {r n : ℕ} (P : Mat r) : esymmOp r n P 0 = 1 := by
  unfold esymmOp
  rw [Finset.powersetCard_zero, Finset.sum_singleton]
  have hfun : (fun j : Fin n => if j ∈ (∅ : Finset (Fin n)) then P else (1 : Mat r)) =
      fun _ => 1 := by
    funext j
    simp
  rw [hfun, rowTensor_one]

private lemma esymmOp_maps_cyclicPoly {r n : ℕ} (D : Mat r) (P : Mat r) :
    ∀ k, ∀ c ∈ cyclicPoly r n D, esymmOp r n P k *ᵥ c ∈ cyclicPoly r n D := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro c hc
    by_cases hk : k = 0
    · subst hk
      rw [esymmOp_zero, Matrix.one_mulVec]
      exact hc
    · have hkc : (k : ℂ) ≠ 0 := by
        exact_mod_cast hk
      have hmap : ((k : ℂ) • esymmOp r n P k) *ᵥ c ∈ cyclicPoly r n D := by
        rw [newton_esymm_letterOp P k]
        rw [Matrix.sum_mulVec]
        simp_rw [Matrix.smul_mulVec]
        refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_
        have hlt : a.1 < k := (Finset.mem_filter.mp ha).2
        rw [← Matrix.mulVec_mulVec]
        exact ih a.1 hlt _ (countMat_maps_cyclicPoly D (P ^ a.2) c hc)
      have hres : esymmOp r n P k *ᵥ c =
          (k : ℂ)⁻¹ • (((k : ℂ) • esymmOp r n P k) *ᵥ c) := by
        rw [Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ hkc, one_smul]
      rw [hres]
      exact Submodule.smul_mem _ _ hmap

private lemma sum_powersetCard_group {R : Type*} [AddCommMonoid R] {n : ℕ}
    (f : Finset (Fin n) → R) :
    (∑ k ∈ Finset.range (n + 1), ∑ S ∈ Finset.powersetCard k Finset.univ, f S) =
      ∑ S : Finset (Fin n), f S := by
  have hfilt : ∀ k : ℕ, Finset.powersetCard k (Finset.univ : Finset (Fin n)) =
      Finset.univ.filter (fun S : Finset (Fin n) => S.card = k) := by
    intro k
    rw [Finset.powersetCard_eq_filter, Finset.powerset_univ]
  simp_rw [hfilt]
  have H : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))), S.card ∈ Finset.range (n + 1) := by
    intro S _
    rw [Finset.mem_range]
    have hle : S.card ≤ Fintype.card (Fin n) := Finset.card_le_univ S
    simp only [Fintype.card_fin] at hle
    omega
  exact Finset.sum_fiberwise_of_maps_to H f

private lemma prod_C_eq_C_prod {R : Type*} [CommRing R] {α : Type*} (s : Finset α) (f : α → R) :
    (∏ i ∈ s, Polynomial.C (f i)) = Polynomial.C (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.C_mul, ih]

private lemma coeff_prod_linear_first {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (i : ℕ) :
    (∏ j : Fin n, (Polynomial.C (1 - x j) + Polynomial.X * Polynomial.C (x j))).coeff i =
      ∑ T ∈ Finset.powersetCard i Finset.univ,
        (∏ j ∈ T, x j) * ∏ j ∈ Finset.univ \ T, (1 - x j) := by
  classical
  have hfac : (∏ j : Fin n, (Polynomial.C (1 - x j) + Polynomial.X * Polynomial.C (x j))) =
      ∏ j : Fin n, (Polynomial.X * Polynomial.C (x j) + Polynomial.C (1 - x j)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [add_comm]
  rw [hfac]
  rw [Finset.prod_add (f := fun j => Polynomial.X * Polynomial.C (x j))
    (g := fun j => Polynomial.C (1 - x j)) Finset.univ]
  rw [Polynomial.finsetSum_coeff]
  have hcoeff : ∀ T ∈ (Finset.univ : Finset (Fin n)).powerset,
      (Polynomial.coeff
        ((∏ j ∈ T, (Polynomial.X * Polynomial.C (x j))) *
          (∏ j ∈ ((Finset.univ : Finset (Fin n)) \ T), Polynomial.C (1 - x j))) i) =
      if T.card = i then (∏ j ∈ T, x j) * ∏ j ∈ Finset.univ \ T, (1 - x j) else 0 := by
    intro T _
    have h1 : (∏ j ∈ T, (Polynomial.X * Polynomial.C (x j))) =
        Polynomial.X ^ T.card * Polynomial.C (∏ j ∈ T, x j) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      rw [prod_C_eq_C_prod]
    have h2 : (∏ j ∈ Finset.univ \ T, Polynomial.C (1 - x j)) =
        Polynomial.C (∏ j ∈ Finset.univ \ T, (1 - x j)) :=
      prod_C_eq_C_prod _ _
    rw [h1, h2, mul_assoc, ← Polynomial.C_mul]
    rw [Polynomial.coeff_X_pow_mul']
    by_cases hle : T.card ≤ i
    · rw [ite_eq_left hle]
      by_cases heq : T.card = i
      · have hsub : i - T.card = 0 := by omega
        rw [Polynomial.coeff_C, hsub]
        simp [heq]
      · rw [ite_eq_right heq, Polynomial.coeff_C]
        have hsub : i - T.card ≠ 0 := by omega
        rw [ite_eq_right hsub]
    · rw [ite_eq_right hle]
      have hne : ¬ T.card = i := by omega
      rw [ite_eq_right hne]
  rw [Finset.sum_congr rfl fun T hT => hcoeff T hT]
  rw [← Finset.sum_filter]
  have hfilt : ((Finset.univ : Finset (Fin n)).powerset).filter
      (fun T : Finset (Fin n) => T.card = i) =
      Finset.powersetCard i Finset.univ := by
    rw [Finset.powersetCard_eq_filter, Finset.powerset_univ]
  rw [hfilt]

private lemma prod_ite_eq_complement {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (T : Finset (Fin n)) :
    (∏ j : Fin n, (if j ∈ T then x j else 1 - x j)) =
      (∏ j ∈ T, x j) * ∏ j ∈ Finset.univ \ T, (1 - x j) := by
  classical
  rw [Finset.prod_ite]
  congr 1
  · congr 1
    ext j
    simp
  · congr 1
    ext j
    simp


private lemma coeff_prod_linear_second {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (i : ℕ) :
    (∏ j : Fin n, (Polynomial.C (1 : R) + Polynomial.C (x j) *
      (Polynomial.X - Polynomial.C 1))).coeff i =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ (k - i) * (Nat.choose k i : R) *
          (∑ T ∈ Finset.powersetCard k Finset.univ, ∏ j ∈ T, x j) := by
  classical
  have hfac : (∏ j : Fin n, (Polynomial.C (1 : R) + Polynomial.C (x j) *
        (Polynomial.X - Polynomial.C 1))) =
      ∏ j : Fin n, (Polynomial.C (x j) * (Polynomial.X - Polynomial.C 1) +
        Polynomial.C (1 : R)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [add_comm]
  rw [hfac]
  rw [Finset.prod_add (f := fun j => Polynomial.C (x j) *
      (Polynomial.X - Polynomial.C 1)) (g := fun _ => Polynomial.C (1 : R)) Finset.univ]
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ T ∈ (Finset.univ : Finset (Fin n)).powerset,
      (Polynomial.coeff
        ((∏ j ∈ T, (Polynomial.C (x j) * (Polynomial.X - Polynomial.C 1))) *
          (∏ j ∈ ((Finset.univ : Finset (Fin n)) \ T), Polynomial.C (1 : R))) i) =
      (∏ j ∈ T, x j) * ((-1 : R) ^ (T.card - i) * (Nat.choose T.card i : R)) := by
    intro T _
    have h1 : (∏ j ∈ T, (Polynomial.C (x j) * (Polynomial.X - Polynomial.C 1))) =
        Polynomial.C (∏ j ∈ T, x j) * (Polynomial.X - Polynomial.C 1) ^ T.card := by
      rw [Finset.prod_mul_distrib, prod_C_eq_C_prod, Finset.prod_const]
    have h2 : (∏ j ∈ ((Finset.univ : Finset (Fin n)) \ T), Polynomial.C (1 : R)) = 1 := by
      rw [prod_C_eq_C_prod]
      simp
    rw [h1, h2, mul_one]
    rw [Polynomial.coeff_C_mul]
    have hX : Polynomial.X - Polynomial.C (1 : R) = Polynomial.X + Polynomial.C (-1 : R) := by
      rw [Polynomial.C_neg, Polynomial.C_1]
      ring
    rw [hX, Polynomial.coeff_X_add_C_pow]
  rw [Finset.sum_congr rfl fun T hT => hterm T hT]
  rw [Finset.powerset_univ]
  rw [← sum_powersetCard_group (f := fun T : Finset (Fin n) =>
    (∏ j ∈ T, x j) * ((-1 : R) ^ (T.card - i) * (Nat.choose T.card i : R)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.mem_powersetCard] at hT
  rw [hT.2]
  ring

private lemma bideg_eq_sum_esymm_comm {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (i : ℕ) :
    (∑ T ∈ Finset.powersetCard i Finset.univ,
      ∏ j : Fin n, (if j ∈ T then x j else 1 - x j)) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ (k - i) * (Nat.choose k i : R) *
          (∑ T ∈ Finset.powersetCard k Finset.univ, ∏ j ∈ T, x j) := by
  rw [Finset.sum_congr rfl fun T _ => prod_ite_eq_complement x T]
  rw [← coeff_prod_linear_first x i]
  have hF : (∏ j : Fin n, (Polynomial.C (1 - x j) + Polynomial.X * Polynomial.C (x j))) =
      ∏ j : Fin n, (Polynomial.C (1 : R) + Polynomial.C (x j) *
        (Polynomial.X - Polynomial.C 1)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Polynomial.C_sub, Polynomial.C_1]
    ring
  rw [hF, coeff_prod_linear_second]

private lemma letterOp_one_sub {r n : ℕ} (P : Mat r) (j : Fin n) :
    letterOp r n (1 - P) j = 1 - letterOp r n P j := by
  have h := letterOp_add (r := r) (n := n) P (1 - P) j
  rw [show P + (1 - P) = (1 : Mat r) by abel,
    letterOp_one (r := r) (n := n) j] at h
  rw [eq_sub_iff_add_eq, add_comm]
  exact h.symm

private lemma bidegProj_eq_sum_esymm {r n : ℕ} (P : Mat r) (i : ℕ) :
    bidegProj r n P i =
      ∑ k ∈ Finset.range (n + 1),
        (((-1 : ℂ) ^ (k - i)) * (Nat.choose k i : ℂ)) • esymmOp r n P k := by
  let A := CMatrix (PolyWord r n)
  let X : Fin n → A := fun j => letterOp r n P j
  have hcomm : ∀ i j : Fin n, Commute (X i) (X j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      exact Commute.refl _
    · exact letterOp_comm P hij
  let S : Subalgebra ℂ A := Algebra.adjoin ℂ (Set.range X)
  have hpair : (Set.range X).Pairwise Commute := by
    rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩ _
    exact hcomm i j
  have hcommS : IsMulCommutative S := Algebra.isMulCommutative_adjoin (R := ℂ) hpair
  let g : Fin n → S := fun j => ⟨X j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have hvalprod : ∀ T : Finset (Fin n),
      Subalgebra.val S (∏ j ∈ T, g j) =
        rowTensor r n (fun j => if j ∈ T then P else 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        simp only [Finset.prod_empty, map_one]
        exact (rowTensor_one r n).symm
    | insert a T ha ih =>
        rw [Finset.prod_insert ha, map_mul]
        change (g a : A) * Subalgebra.val S (∏ j ∈ T, g j) = _
        rw [ih]
        have hga : (g a : A) = rowTensor r n (fun j => if j = a then P else 1) := by
          change letterOp r n P a = rowTensor r n (fun j => if j = a then P else 1)
          exact rowTensor_single_step r n P a
        rw [hga, rowTensor_mul]
        congr 1
        funext j
        by_cases hj : j = a
        · subst hj
          simp [ha]
        · by_cases hjT : j ∈ T <;> simp [hj, hjT]
  have hvalone : ∀ j : Fin n,
      Subalgebra.val S (1 - g j) =
        rowTensor r n (fun i => if i = j then 1 - P else 1) := by
    intro j
    change (1 : A) - X j = _
    have hX : X j = letterOp r n P j := rfl
    rw [hX, ← letterOp_one_sub P j]
    exact rowTensor_single_step r n (1 - P) j
  have hvalcomp : ∀ U : Finset (Fin n),
      Subalgebra.val S (∏ j ∈ U, (1 - g j)) =
        rowTensor r n (fun i => if i ∈ U then 1 - P else 1) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
        simp only [Finset.prod_empty, map_one]
        exact (rowTensor_one r n).symm
    | insert a U ha ih =>
        rw [Finset.prod_insert ha, map_mul, ih]
        change Subalgebra.val S (1 - g a) *
          rowTensor r n (fun i => if i ∈ U then 1 - P else 1) = _
        rw [hvalone a, rowTensor_mul]
        congr 1
        funext j
        by_cases hj : j = a
        · subst hj
          simp [ha]
        · by_cases hjU : j ∈ U <;> simp [hj, hjU]
  have hvalsum : ∀ k : ℕ,
      Subalgebra.val S (∑ T ∈ Finset.powersetCard k Finset.univ,
          ∏ j ∈ T, g j) = esymmOp r n P k := by
    intro k
    rw [map_sum]
    unfold esymmOp
    rw [Finset.sum_congr rfl fun T _ => hvalprod T]
  have hwordval : ∀ T : Finset (Fin n),
      Subalgebra.val S (∏ j : Fin n, (if j ∈ T then g j else 1 - g j)) =
        wordProj r n P T := by
    intro T
    rw [prod_ite_eq_complement (R := S) g T, map_mul, hvalprod T,
      hvalcomp (Finset.univ \ T), rowTensor_mul, wordProj_eq_rowTensor]
    congr 1
    funext j
    by_cases hjT : j ∈ T
    · simp [hjT]
    · simp [hjT, Finset.mem_sdiff]
  have hcomm_id := bideg_eq_sum_esymm_comm (R := S) g i
  have hv := congrArg (Subalgebra.val S) hcomm_id
  -- evaluate both sides of hv
  have hL : Subalgebra.val S (∑ T ∈ Finset.powersetCard i Finset.univ,
        ∏ j : Fin n, (if j ∈ T then g j else 1 - g j)) = bidegProj r n P i := by
    rw [map_sum]
    unfold bidegProj
    rw [Finset.sum_congr rfl fun T _ => hwordval T]
  have hR : Subalgebra.val S (∑ k ∈ Finset.range (n + 1),
        (-1 : S) ^ (k - i) * (Nat.choose k i : S) *
          (∑ T ∈ Finset.powersetCard k Finset.univ, ∏ j ∈ T, g j)) =
      ∑ k ∈ Finset.range (n + 1),
        (((-1 : ℂ) ^ (k - i)) * (Nat.choose k i : ℂ)) • esymmOp r n P k := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, hvalsum k]
    have h1 : (-1 : A) = algebraMap ℂ A (-1 : ℂ) := by
      rw [map_neg, map_one]
    have h2 : (Nat.choose k i : A) = algebraMap ℂ A (Nat.choose k i : ℂ) :=
      (map_natCast (algebraMap ℂ A) (Nat.choose k i)).symm
    rw [h1, h2, ← map_pow]
    rw [show algebraMap ℂ A ((-1 : ℂ) ^ (k - i)) * algebraMap ℂ A (Nat.choose k i : ℂ) *
        esymmOp r n P k =
        algebraMap ℂ A (((-1 : ℂ) ^ (k - i)) * (Nat.choose k i : ℂ)) *
          esymmOp r n P k by rw [map_mul]]
    rw [Algebra.smul_def]
  rw [hL, hR] at hv
  exact hv

/-- The bidegree projection preserves the cyclic polynomial span for every matrix. -/
theorem bidegProj_maps_cyclicPoly {r n : ℕ} (D : Mat r) (P : Mat r) (i : ℕ) :
    ∀ c ∈ cyclicPoly r n D, bidegProj r n P i *ᵥ c ∈ cyclicPoly r n D := by
  intro c hc
  rw [bidegProj_eq_sum_esymm P i]
  rw [Matrix.sum_mulVec]
  simp_rw [Matrix.smul_mulVec]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
    (esymmOp_maps_cyclicPoly D P k c hc)

/-- Permutation commutation of `bidegProj` for an arbitrary matrix `P` (no
idempotence hypothesis). -/
theorem bidegProj_comm_wordSymmetricProjector_any {r n : ℕ} (P : Mat r) (i : ℕ) :
    bidegProj r n P i * wordSymmetricProjector (r * r) n =
      wordSymmetricProjector (r * r) n * bidegProj r n P i := by
  rw [wordSymmetricProjector_eq_perm_average']
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => bidegProj_mul_permMatrix r n P i σ

private lemma polyToLp_symm_injective_of_pos {r n : ℕ} (hr : 0 < r) (D : Mat r) :
    Function.Injective (polyToLp_symm r n D) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  apply Subtype.ext
  have hval : polyToLp r n c.1 = 0 := by
    have := congrArg Subtype.val hc
    simpa [polyToLp_symm] using this
  have hcSymm : wordSymmetricProjector (r * r) n *ᵥ c.1 = c.1 := by
    have hmem : c.1 ∈ polySym r n := cyclicPoly_le_polySym r n D c.2
    rwa [polySym_mem_iff] at hmem
  have hpos : 0 < symDim r n := by
    unfold symDim
    apply Nat.choose_pos
    have : 0 < r * r := Nat.mul_pos hr hr
    omega
  have hne : (symDim r n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hpos
  have hinner := inner_polyToLp r n hr c.1 c.1
  rw [hval, inner_zero_left, hcSymm] at hinner
  have hdot : star c.1 ⬝ᵥ c.1 = 0 := by
    have h2 := congrArg (fun z : ℂ => (symDim r n : ℂ) * z) hinner.symm
    rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ hne, one_mul] at h2
    exact h2
  exact dotProduct_star_self_eq_zero.mp hdot

private lemma subsingleton_register_zero' : Subsingleton (Register 0) := by
  constructor
  intro x y
  apply Lp.ext
  filter_upwards with A
  exact isEmptyElim A

theorem polyToLp_symm_bidegProj_eq_zero {r n : ℕ} (D : Mat r) (P : Mat r) (i : ℕ)
    (c : cyclicPoly r n D) (hc : polyToLp_symm r n D c = 0) :
    polyToLp_symm r n D ⟨bidegProj r n P i *ᵥ c.1,
      bidegProj_maps_cyclicPoly D P i c.1 c.2⟩ = 0 := by
  by_cases hr : r = 0
  · subst hr
    have hsub : Subsingleton (regF 0 n D) :=
      ⟨fun a b => Subtype.ext (subsingleton_register_zero'.allEq (a : Register 0) (b : Register 0))⟩
    exact Subsingleton.elim _ _
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    have hc0 : c = 0 := polyToLp_symm_injective_of_pos hrpos D (by simpa using hc)
    subst c
    apply Subtype.ext
    change polyToLp r n (bidegProj r n P i *ᵥ (0 : cyclicPoly r n D).1) = 0
    simp

/-- The bidegree projection as a linear endomorphism of `F`, by descent along
the surjection `polyToLp_symm`. -/
private def bidegCyclicMap (r n : ℕ) (D : Mat r) (P : Mat r) (i : ℕ) :
    cyclicPoly r n D →ₗ[ℂ] cyclicPoly r n D :=
  ((Matrix.mulVecLin (bidegProj r n P i)).comp (cyclicPoly r n D).subtype).codRestrict
    (cyclicPoly r n D) fun c => bidegProj_maps_cyclicPoly D P i c.1 c.2

private lemma polyToLp_symm_surjective (r n : ℕ) (D : Mat r) :
    Function.Surjective (polyToLp_symm r n D) :=
  LinearMap.range_eq_top.mp (range_polyToLp_symm r n D)

def fBideg (r n : ℕ) (D : Mat r) (P : Mat r) (i : ℕ) : regF r n D →ₗ[ℂ] regF r n D :=
  let φ := polyToLp_symm r n D
  let e := φ.quotKerEquivOfSurjective (polyToLp_symm_surjective r n D)
  let g : cyclicPoly r n D →ₗ[ℂ] regF r n D :=
    φ.comp (bidegCyclicMap r n D P i)
  let q : (cyclicPoly r n D ⧸ LinearMap.ker φ) →ₗ[ℂ] regF r n D :=
    (LinearMap.ker φ).liftQ g fun c hc => by
      change polyToLp_symm r n D ⟨bidegProj r n P i *ᵥ c.1,
        bidegProj_maps_cyclicPoly D P i c.1 c.2⟩ = 0
      exact polyToLp_symm_bidegProj_eq_zero D P i c (by simpa [φ] using hc)
  q.comp (e.symm.toLinearMap)

theorem fBideg_polyToLp_symm {r n : ℕ} (D : Mat r) (P : Mat r) (i : ℕ)
    (c : cyclicPoly r n D) :
    fBideg r n D P i (polyToLp_symm r n D c) =
      polyToLp_symm r n D ⟨bidegProj r n P i *ᵥ c.1,
        bidegProj_maps_cyclicPoly D P i c.1 c.2⟩ := by
  dsimp only [fBideg]
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply]
  rw [Submodule.liftQ_apply]
  rfl

/-! ## §3 The retained tensor-power projection calculus -/

private def wordTensor (r s : ℕ) (M : Fin s → Mat r) : CMatrix (Word r s) :=
  Matrix.of fun α β => ∏ i : Fin s, M i (α i) (β i)

@[simp]
private theorem wordTensor_apply (r s : ℕ) (M : Fin s → Mat r) (α β : Word r s) :
    wordTensor r s M α β = ∏ i : Fin s, M i (α i) (β i) := rfl

private theorem wordTensor_mul (r s : ℕ) (M N : Fin s → Mat r) :
    wordTensor r s M * wordTensor r s N = wordTensor r s (fun i => M i * N i) := by
  ext α β
  simp only [Matrix.mul_apply, wordTensor_apply]
  calc
    (∑ γ : Word r s, (∏ i : Fin s, M i (α i) (γ i)) * ∏ i : Fin s, N i (γ i) (β i))
        = ∑ γ : Word r s, ∏ i : Fin s, M i (α i) (γ i) * N i (γ i) (β i) := by
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.prod_mul_distrib]
    _ = ∏ i : Fin s, ∑ x : Fin r, M i (α i) x * N i x (β i) :=
          (Fintype.prod_sum (fun (i : Fin s) (x : Fin r) =>
            M i (α i) x * N i x (β i))).symm
    _ = ∏ i : Fin s, (M i * N i) (α i) (β i) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          simp [Matrix.mul_apply]

private theorem wordTensor_one (r s : ℕ) :
    wordTensor r s (fun _ => (1 : Mat r)) = 1 := by
  ext α β
  simp only [wordTensor_apply, Matrix.one_apply]
  rw [Finset.prod_boole]
  by_cases h : α = β
  · subst h
    simp
  · have hne : ¬ ∀ i : Fin s, α i = β i := fun hh => h (funext hh)
    simp [h, hne]

private theorem wordTensor_sum_membership (r s : ℕ) (f g : Fin s → Mat r) :
    (∑ T : Finset (Fin s), wordTensor r s (fun j => if j ∈ T then f j else g j)) =
      wordTensor r s (fun j => f j + g j) := by
  ext α β
  rw [Matrix.sum_apply]
  have hL : (∑ T : Finset (Fin s),
      wordTensor r s (fun j => if j ∈ T then f j else g j) α β) =
      ∑ T : Finset (Fin s), ∏ i : Fin s,
        (if i ∈ T then f i (α i) (β i) else g i (α i) (β i)) := by
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [wordTensor_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ T <;> simp [hi]
  rw [hL]
  rw [sum_finset_prod_membership (fun i => f i (α i) (β i))
    (fun i => g i (α i) (β i))]
  rw [wordTensor_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Matrix.add_apply]

private theorem wordTensor_isHermitian {r s : ℕ} (M : Fin s → Mat r)
    (hM : ∀ i, (M i).IsHermitian) : (wordTensor r s M).IsHermitian := by
  ext α β
  simp only [Matrix.conjTranspose_apply, wordTensor_apply]
  rw [star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (hM i).apply (α i) (β i)

/-- The retained one-site projection. -/
def siteProjHS (r s : ℕ) (P : Mat r) (j : Fin s) : CMatrix (Word r s) :=
  Matrix.of fun α β => if ∀ l, l ≠ j → α l = β l then P (α j) (β j) else 0

/-- The retained word projection. -/
def wordProjHS (r s : ℕ) (P : Mat r) (T : Finset (Fin s)) : CMatrix (Word r s) :=
  Matrix.of fun α β => ∏ j : Fin s, (if j ∈ T then P else 1 - P) (α j) (β j)

/-- The retained bidegree projections. -/
def bidegMatHS (r s : ℕ) (P : Mat r) (j : ℕ) : CMatrix (Word r s) :=
  ∑ T ∈ Finset.powersetCard j Finset.univ, wordProjHS r s P T

/-- The retained count `K_v`. -/
def Kv (r s : ℕ) (P : Mat r) : CMatrix (Word r s) :=
  ∑ j : Fin s, siteProjHS r s P j

private theorem wordProjHS_eq_wordTensor (r s : ℕ) (P : Mat r) (T : Finset (Fin s)) :
    wordProjHS r s P T = wordTensor r s (fun j => if j ∈ T then P else 1 - P) := rfl

private theorem siteProjHS_eq_wordTensor (r s : ℕ) (P : Mat r) (j : Fin s) :
    siteProjHS r s P j = wordTensor r s (fun i => if i = j then P else 1) := by
  ext α β
  rw [siteProjHS, Matrix.of_apply, wordTensor_apply]
  by_cases h : ∀ l, l ≠ j → α l = β l
  · rw [ite_eq_left h]
    rw [Finset.prod_eq_single j]
    · simp
    · intro i hi hne
      have hij : i ≠ j := hne
      simp [Matrix.one_apply, hij, h i hij]
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot
  · rw [ite_eq_right h]
    push Not at h
    rcases h with ⟨l, hlj, hne⟩
    refine (Finset.prod_eq_zero (Finset.mem_univ l) ?_).symm
    simp [hlj, hne]

private lemma isHermitian_finset_sum {α : Type*} {ι : Type*} (t : Finset ι)
    (f : ι → CMatrix α) (hf : ∀ i ∈ t, (f i).IsHermitian) :
    (∑ i ∈ t, f i).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, star_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact (hf i hi).apply a b

private lemma isHermitian_one_mat {α : Type*} [DecidableEq α] : (1 : CMatrix α).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext a b
  rw [Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; simp
  · have hba : b ≠ a := fun h => hab h.symm
    simp [hab, hba]

theorem wordProjHS_mul {r s : ℕ} (P : Mat r) (hP : P * P = P) (S T : Finset (Fin s)) :
    wordProjHS r s P S * wordProjHS r s P T =
      if S = T then wordProjHS r s P S else 0 := by
  rw [wordProjHS_eq_wordTensor, wordProjHS_eq_wordTensor, wordTensor_mul]
  by_cases hST : S = T
  · subst hST
    rw [ite_eq_left rfl]
    congr 1
    funext j
    by_cases hj : j ∈ S
    · rw [ite_eq_left hj, hP]
    · rw [ite_eq_right hj]
      have h1 : (1 - P) * (1 - P) = 1 - P - P + P * P := by
        simp only [sub_mul, one_mul, mul_sub, mul_one]
        abel
      rw [h1, hP]
      abel
  · rw [ite_eq_right hST]
    have hzero : wordTensor r s (fun i =>
        (if i ∈ S then P else 1 - P) * (if i ∈ T then P else 1 - P)) = 0 := by
      ext α β
      rw [wordTensor_apply, Matrix.zero_apply]
      have hex : ∃ i : Fin s, (i ∈ S ∧ i ∉ T) ∨ (i ∈ T ∧ i ∉ S) := by
        by_contra h
        apply hST
        ext i
        by_cases hS : i ∈ S
        · have hT : i ∈ T := by
            by_contra hT
            exact h ⟨i, Or.inl ⟨hS, hT⟩⟩
          exact ⟨fun _ => hT, fun _ => hS⟩
        · have hT : i ∉ T := by
            by_contra hT
            exact h ⟨i, Or.inr ⟨hT, hS⟩⟩
          exact ⟨fun hS' => absurd hS' hS, fun hT' => absurd hT' hT⟩
      rcases hex with ⟨i, hcase⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hzeroMat : (if i ∈ S then P else 1 - P) * (if i ∈ T then P else 1 - P) = 0 := by
        rcases hcase with ⟨hiS, hiT⟩ | ⟨hiT, hiS⟩
        · rw [ite_eq_left hiS, ite_eq_right hiT, mul_sub, mul_one, hP, sub_self]
        · rw [ite_eq_right hiS, ite_eq_left hiT, sub_mul, one_mul, hP, sub_self]
      rw [hzeroMat]
      simp
    rw [hzero]

theorem sum_wordProjHS {r s : ℕ} (P : Mat r) (_hP : P * P = P) :
    ∑ T : Finset (Fin s), wordProjHS r s P T = 1 := by
  rw [Finset.sum_congr rfl fun T _ => wordProjHS_eq_wordTensor r s P T]
  rw [wordTensor_sum_membership (f := fun _ => P) (g := fun _ => 1 - P)]
  have h : (fun _ : Fin s => P + (1 - P)) = fun _ => (1 : Mat r) := by
    funext j
    abel
  rw [h, wordTensor_one]

theorem bidegMatHS_mul {r s : ℕ} (P : Mat r) (hP : P * P = P) (i j : ℕ) :
    bidegMatHS r s P i * bidegMatHS r s P j =
      if i = j then bidegMatHS r s P i else 0 := by
  unfold bidegMatHS
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp_rw [wordProjHS_mul P hP]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.sum_ite_eq, ite_eq_left hS]
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun T hT => ?_
    rw [ite_eq_right]
    intro hST
    subst hST
    rw [Finset.mem_powersetCard] at hS hT
    exact hij (hS.2.symm.trans hT.2)

theorem sum_bidegMatHS {r s : ℕ} (P : Mat r) (hP : P * P = P) :
    ∑ j ∈ Finset.range (s + 1), bidegMatHS r s P j = 1 := by
  unfold bidegMatHS
  rw [sum_powersetCard_group (f := fun T : Finset (Fin s) => wordProjHS r s P T)]
  exact sum_wordProjHS P hP

theorem bidegMatHS_isHermitian {r s : ℕ} (P : Mat r)
    (hP : P.IsHermitian) (_hPmul : P * P = P) (j : ℕ) :
    (bidegMatHS r s P j).IsHermitian := by
  unfold bidegMatHS
  exact isHermitian_finset_sum (Finset.powersetCard j Finset.univ)
    (fun T => wordProjHS r s P T) fun T _ => by
      rw [wordProjHS_eq_wordTensor]
      refine wordTensor_isHermitian _ fun i => ?_
      by_cases hi : i ∈ T
      · rw [ite_eq_left hi]; exact hP
      · rw [ite_eq_right hi]; exact isHermitian_one_mat.sub hP

private lemma siteProjHS_eq_sum_wordProjHS {r s : ℕ} (P : Mat r) (j : Fin s) :
    siteProjHS r s P j =
      ∑ T : Finset (Fin s), if j ∈ T then wordProjHS r s P T else 0 := by
  have hterm : ∀ T : Finset (Fin s),
      (if j ∈ T then wordProjHS r s P T else 0) =
        wordTensor r s (fun i => if i ∈ T then P else if i = j then 0 else 1 - P) := by
    intro T
    by_cases hjT : j ∈ T
    · rw [ite_eq_left hjT, wordProjHS_eq_wordTensor]
      congr 1
      funext i
      by_cases hiT : i ∈ T
      · rw [ite_eq_left hiT, ite_eq_left hiT]
      · rw [ite_eq_right hiT, ite_eq_right hiT]
        by_cases hij : i = j
        · exact absurd (hij ▸ hjT) hiT
        · rw [ite_eq_right hij]
    · rw [ite_eq_right hjT]
      ext α β
      rw [Matrix.zero_apply, wordTensor_apply]
      refine (Finset.prod_eq_zero (Finset.mem_univ j) ?_).symm
      simp [hjT]
  rw [siteProjHS_eq_wordTensor]
  rw [Finset.sum_congr rfl fun T _ => hterm T]
  rw [wordTensor_sum_membership (f := fun _ => P)
    (g := fun i => if i = j then 0 else 1 - P)]
  congr 1
  funext i
  by_cases hij : i = j
  · subst hij
    simp
  · rw [ite_eq_right hij, ite_eq_right hij]
    exact (add_sub_cancel P 1).symm

theorem Kv_eq_sum_bidegMatHS {r s : ℕ} (P : Mat r) (_hP : P * P = P) :
    Kv r s P = ∑ j ∈ Finset.range (s + 1), (j : ℂ) • bidegMatHS r s P j := by
  unfold Kv
  simp_rw [siteProjHS_eq_sum_wordProjHS]
  rw [Finset.sum_comm]
  have hinner : ∀ T : Finset (Fin s),
      (∑ j : Fin s, if j ∈ T then wordProjHS r s P T else 0) =
        (T.card : ℂ) • wordProjHS r s P T := by
    intro T
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun j : Fin s => j ∈ T) = T := by ext j; simp
    rw [hfilt, Finset.sum_const]
    rw [← Nat.cast_smul_eq_nsmul ℂ]
  simp_rw [hinner]
  rw [← sum_powersetCard_group (f := fun T : Finset (Fin s) =>
    (T.card : ℂ) • wordProjHS r s P T)]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold bidegMatHS
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.mem_powersetCard] at hT
  rw [hT.2]

private lemma diagUnitaryMatrix_eq_wordTensor (r s : ℕ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    diagUnitaryMatrix r s U = wordTensor r s (fun _ => (U : Mat r)) := by
  ext x y
  rw [diagUnitaryMatrix_apply, wordTensor_apply]

private lemma wordTensor_scaled_left {r s : ℕ} (z : ℂ) (P Q : Mat r) (T : Finset (Fin s)) :
    wordTensor r s (fun j => if j ∈ T then z • P else Q) =
      z ^ T.card • wordTensor r s (fun j => if j ∈ T then P else Q) := by
  ext α β
  simp only [wordTensor_apply, Matrix.smul_apply, smul_eq_mul]
  have hfac : ∀ j : Fin s,
      (if j ∈ T then z • P else Q) (α j) (β j) =
        if j ∈ T then z * P (α j) (β j) else Q (α j) (β j) := by
    intro j
    by_cases hj : j ∈ T
    · rw [ite_eq_left hj, ite_eq_left hj, Matrix.smul_apply, smul_eq_mul]
    · rw [ite_eq_right hj, ite_eq_right hj]
  have hfac0 : ∀ j : Fin s,
      (if j ∈ T then P else Q) (α j) (β j) =
        if j ∈ T then P (α j) (β j) else Q (α j) (β j) := by
    intro j
    by_cases hj : j ∈ T <;> simp [hj]
  simp_rw [hfac, hfac0]
  rw [prod_ite_mem_univ T (fun j => z * P (α j) (β j)) (fun j => Q (α j) (β j))]
  rw [prod_ite_mem_univ T (fun j => P (α j) (β j)) (fun j => Q (α j) (β j))]
  have hleft : (∏ j ∈ T, z * P (α j) (β j)) =
      z ^ T.card * ∏ j ∈ T, P (α j) (β j) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [hleft]
  ring

private theorem sum_wordTensor_weighted (r s : ℕ) (z : ℂ) (P Q : Mat r) :
    (∑ T : Finset (Fin s), z ^ T.card •
        wordTensor r s (fun j => if j ∈ T then P else Q)) =
      wordTensor r s (fun _ : Fin s => z • P + Q) := by
  rw [← wordTensor_sum_membership (f := fun _ : Fin s => z • P)
    (g := fun _ : Fin s => Q)]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← wordTensor_scaled_left z P Q T]

/-- The tensor power of the one-parameter group has the finite spectral
expansion on the retained input space. -/
theorem diagUnitaryMatrix_expUnitary {r : ℕ} (s : ℕ) (v : UnitVec r) (t : ℝ) :
    diagUnitaryMatrix r s (expUnitary v t) =
      ∑ j ∈ Finset.range (s + 1), (Complex.exp ((t : ℂ) * Complex.I)) ^ j •
        bidegMatHS r s (projMat v.1) j := by
  set z : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  set P : Mat r := projMat v.1
  have hval : ((expUnitary v t : Matrix.unitaryGroup (Fin r) ℂ) : Mat r) =
      z • P + (1 - P) := by
    rw [expUnitary_val]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    ring
  rw [diagUnitaryMatrix_eq_wordTensor]
  change wordTensor r s (fun _ => ((expUnitary v t : Matrix.unitaryGroup (Fin r) ℂ) : Mat r)) = _
  rw [show (fun _ : Fin s => ((expUnitary v t : Matrix.unitaryGroup (Fin r) ℂ) : Mat r)) =
      fun _ : Fin s => z • P + (1 - P) from by funext _; exact hval]
  rw [← sum_wordTensor_weighted r s z P (1 - P)]
  have hwp : ∀ T : Finset (Fin s),
      wordTensor r s (fun j => if j ∈ T then P else 1 - P) =
        wordProjHS r s P T := fun T => (wordProjHS_eq_wordTensor r s P T).symm
  simp_rw [hwp]
  rw [← sum_powersetCard_group (f := fun T : Finset (Fin s) =>
    z ^ T.card • wordProjHS r s P T)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold bidegMatHS
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.mem_powersetCard] at hT
  rw [hT.2]

theorem Kv_isHermitian {r s : ℕ} (P : Mat r) (hP : P.IsHermitian) (_hPmul : P * P = P) :
    (Kv r s P).IsHermitian := by
  unfold Kv
  exact isHermitian_finset_sum Finset.univ (fun j => siteProjHS r s P j) fun j _ => by
    rw [siteProjHS_eq_wordTensor]
    refine wordTensor_isHermitian _ fun i => ?_
    by_cases hi : i = j
    · rw [ite_eq_left hi]; exact hP
    · rw [ite_eq_right hi]; exact isHermitian_one_mat

/-! ### The `F`-side matrices -/

/-- The matrix of the bidegree projection on `F`. -/
def bidegMatF (r n : ℕ) (D : Mat r) (P : Mat r) (i : ℕ) : CMatrix (FIndex r n D) :=
  Matrix.of fun ι ι' => ⟪(((bF r n D ι : regF r n D) : Register r)),
    ((fBideg r n D P i (bF r n D ι') : regF r n D) : Register r)⟫_ℂ

/-- The matrix of the generator on `F`. -/
def JvMatF (r n : ℕ) (D : Mat r) (v : UnitVec r) : CMatrix (FIndex r n D) :=
  ∑ i ∈ Finset.range (n + 1), (i : ℂ) • bidegMatF r n D (projMat v.1) i

private lemma star_inner_flip' {r : ℕ} (x y : Register r) : star ⟪x, y⟫_ℂ = ⟪y, x⟫_ℂ := by
  have h : (starRingEnd ℂ) ⟪x, y⟫_ℂ = ⟪y, x⟫_ℂ := inner_conj_symm y x
  rwa [starRingEnd_apply] at h

private lemma star_dotProduct_mulVec_of_isHermitian {m : Type*} [Fintype m]
    (A : Matrix m m ℂ) (x y : m → ℂ) (hA : A.IsHermitian) :
    star x ⬝ᵥ (A *ᵥ y) = star (A *ᵥ x) ⬝ᵥ y := by
  have h := hA.star_dotProduct_mulVec_comm y x
  rw [Matrix.star_dotProduct, star_star] at h
  exact h.symm

private lemma wordProj_isHermitian {r n : ℕ} (P : Mat r) (hP : P.IsHermitian)
    (S : Finset (Fin n)) : (wordProj r n P S).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext w w'
  simp only [Matrix.conjTranspose_apply]
  rw [wordProj_eq_brief, wordProj_eq_brief]
  by_cases h : ∀ i, colOf (w i) = colOf (w' i)
  · have h' : ∀ i, colOf (w' i) = colOf (w i) := fun i => (h i).symm
    rw [ite_eq_left h', ite_eq_left h, star_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hherm : (if i ∈ S then P else 1 - P).IsHermitian := by
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi]; exact hP
      · rw [ite_eq_right hi]; exact isHermitian_one_mat.sub hP
    exact hherm.apply (rowOf (w i)) (rowOf (w' i))
  · have h' : ¬ ∀ i, colOf (w' i) = colOf (w i) := by
      intro hh
      exact h fun i => (hh i).symm
    rw [ite_eq_right h', ite_eq_right h, star_zero]

private lemma bidegProj_isHermitian {r n : ℕ} (P : Mat r) (hP : P.IsHermitian)
    (_hPmul : P * P = P) (i : ℕ) : (bidegProj r n P i).IsHermitian := by
  unfold bidegProj
  exact isHermitian_finset_sum (Finset.powersetCard i Finset.univ)
    (fun S => wordProj r n P S) fun S _ => wordProj_isHermitian P hP S

private lemma inner_fBideg {r n : ℕ} (D : Mat r) (P : Mat r)
    (hP : P.IsHermitian) (hPmul : P * P = P) (i : ℕ) (x y : regF r n D) :
    ⟪x, fBideg r n D P i y⟫_ℂ = ⟪fBideg r n D P i x, y⟫_ℂ := by
  obtain ⟨c, hc⟩ := polyToLp_symm_surjective r n D x
  obtain ⟨d, hd⟩ := polyToLp_symm_surjective r n D y
  rw [← hc, ← hd]
  set xc : cyclicPoly r n D := c
  set yd : cyclicPoly r n D := d
  have hfx : fBideg r n D P i (polyToLp_symm r n D xc) =
      polyToLp_symm r n D ⟨bidegProj r n P i *ᵥ xc.1,
        bidegProj_maps_cyclicPoly D P i xc.1 xc.2⟩ := fBideg_polyToLp_symm D P i xc
  have hfy : fBideg r n D P i (polyToLp_symm r n D yd) =
      polyToLp_symm r n D ⟨bidegProj r n P i *ᵥ yd.1,
        bidegProj_maps_cyclicPoly D P i yd.1 yd.2⟩ := fBideg_polyToLp_symm D P i yd
  rw [hfx, hfy, Submodule.coe_inner, Submodule.coe_inner]
  change ⟪polyToLp r n xc.1, polyToLp r n (bidegProj r n P i *ᵥ yd.1)⟫_ℂ =
    ⟪polyToLp r n (bidegProj r n P i *ᵥ xc.1), polyToLp r n yd.1⟫_ℂ
  by_cases hrzero : r = 0
  · subst hrzero
    have hz : ∀ z : Register 0, z = 0 := fun z => subsingleton_register_zero'.allEq z 0
    rw [hz (polyToLp 0 n xc.1), hz (polyToLp 0 n (bidegProj 0 n P i *ᵥ yd.1)),
      hz (polyToLp 0 n (bidegProj 0 n P i *ᵥ xc.1)), hz (polyToLp 0 n yd.1)]
  have hr : 0 < r := Nat.pos_of_ne_zero hrzero
  rw [inner_polyToLp r n hr, inner_polyToLp r n hr]
  have hxcSymm : wordSymmetricProjector (r * r) n *ᵥ xc.1 = xc.1 := by
    have hmem : xc.1 ∈ polySym r n := cyclicPoly_le_polySym r n D xc.2
    rwa [polySym_mem_iff] at hmem
  have hydSymm : wordSymmetricProjector (r * r) n *ᵥ yd.1 = yd.1 := by
    have hmem : yd.1 ∈ polySym r n := cyclicPoly_le_polySym r n D yd.2
    rwa [polySym_mem_iff] at hmem
  have hbidegSymm : ∀ c : cyclicPoly r n D,
      wordSymmetricProjector (r * r) n *ᵥ (bidegProj r n P i *ᵥ c.1) =
        bidegProj r n P i *ᵥ c.1 := by
    intro c
    have hmem : bidegProj r n P i *ᵥ c.1 ∈ polySym r n :=
      cyclicPoly_le_polySym r n D (bidegProj_maps_cyclicPoly D P i c.1 c.2)
    rwa [polySym_mem_iff] at hmem
  rw [hbidegSymm yd]
  have hA := bidegProj_isHermitian (n := n) P hP hPmul i
  rw [star_dotProduct_mulVec_of_isHermitian _ _ _ hA, hydSymm]

private lemma fBideg_selfAdjoint {r n : ℕ} (D : Mat r) (P : Mat r)
    (hP : P.IsHermitian) (hPmul : P * P = P) (i : ℕ) :
    ∀ x y : regF r n D, ⟪fBideg r n D P i x, y⟫_ℂ = ⟪x, fBideg r n D P i y⟫_ℂ :=
  fun x y => (inner_fBideg D P hP hPmul i x y).symm

theorem bidegMatF_isHermitian {r n : ℕ} (D : Mat r) (P : Mat r)
    (hP : P.IsHermitian) (hPmul : P * P = P) (i : ℕ) :
    (bidegMatF r n D P i).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro ι ι'
  simp only [bidegMatF, Matrix.of_apply]
  rw [star_inner_flip' _ _]
  rw [← Submodule.coe_inner (regF r n D), ← Submodule.coe_inner (regF r n D)]
  exact fBideg_selfAdjoint D P hP hPmul i (bF r n D ι) (bF r n D ι')

theorem JvMatF_isHermitian {r n : ℕ} (D : Mat r) (v : UnitVec r) :
    (JvMatF r n D v).IsHermitian := by
  unfold JvMatF
  refine isHermitian_finset_sum (Finset.range (n + 1))
    (fun i => (i : ℂ) • bidegMatF r n D (projMat v.1) i) fun i _ => ?_
  refine (bidegMatF_isHermitian D (projMat v.1) (projMat_isHermitian v.1)
    (projMat_idempotent v) i).smul ?_
  simp [IsSelfAdjoint]

private lemma mat_mul_of_comp {r n : ℕ} (D : Mat r)
    (T U : regF r n D →ₗ[ℂ] regF r n D) (ι ι' : FIndex r n D) :
    ((Matrix.of fun a b => ⟪(((bF r n D a : regF r n D) : Register r)),
        (((T (bF r n D b)) : regF r n D) : Register r)⟫_ℂ) *
      (Matrix.of fun a b => ⟪(((bF r n D a : regF r n D) : Register r)),
        (((U (bF r n D b)) : regF r n D) : Register r)⟫_ℂ)) ι ι' =
    ⟪(((bF r n D ι : regF r n D) : Register r)),
      (((T (U (bF r n D ι'))) : regF r n D) : Register r)⟫_ℂ := by
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  simp only [← Submodule.coe_inner (regF r n D)]
  set b := bF r n D
  have hrepr : U (b ι') = ∑ κ, ⟪b κ, U (b ι')⟫_ℂ • b κ := (b.sum_repr' _).symm
  have hT : T (U (b ι')) = ∑ κ, ⟪b κ, U (b ι')⟫_ℂ • T (b κ) := by
    conv_lhs => rw [hrepr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [map_smul]
  rw [hT, inner_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [inner_smul_right]
  ring

private lemma fBideg_comp {r n : ℕ} (D : Mat r) (P : Mat r) (hP : P * P = P)
    (i j : ℕ) :
    (fBideg r n D P i).comp (fBideg r n D P j) =
      if i = j then fBideg r n D P i else 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨c, hc⟩ := polyToLp_symm_surjective r n D x
  rw [← hc, LinearMap.comp_apply]
  let cj : cyclicPoly r n D :=
    ⟨bidegProj r n P j *ᵥ c.1, bidegProj_maps_cyclicPoly D P j c.1 c.2⟩
  change fBideg r n D P i (fBideg r n D P j (polyToLp_symm r n D c)) = _
  rw [fBideg_polyToLp_symm D P j c]
  change fBideg r n D P i (polyToLp_symm r n D cj) = _
  rw [fBideg_polyToLp_symm D P i cj]
  have hsub : (⟨bidegProj r n P i *ᵥ cj.1,
      bidegProj_maps_cyclicPoly D P i cj.1 cj.2⟩ : cyclicPoly r n D) =
      if i = j then cj else 0 := by
    apply Subtype.ext
    dsimp only [cj]
    rw [Matrix.mulVec_mulVec, bidegProj_mul P hP i j]
    by_cases hij : i = j
    · rw [ite_eq_left hij, ite_eq_left hij]
      change bidegProj r n P i *ᵥ c.1 = cj.1
      dsimp only [cj]
      rw [hij]
    · rw [ite_eq_right hij, ite_eq_right hij, Matrix.zero_mulVec]
      rfl
  rw [hsub]
  by_cases hij : i = j
  · rw [ite_eq_left hij, ite_eq_left hij]
    have hcj : cj = ⟨bidegProj r n P i *ᵥ c.1,
        bidegProj_maps_cyclicPoly D P i c.1 c.2⟩ := by
      apply Subtype.ext
      dsimp only [cj]
      rw [hij]
    rw [hcj]
    exact (fBideg_polyToLp_symm D P i c).symm
  · rw [ite_eq_right hij, ite_eq_right hij]
    simp

private lemma sum_fBideg {r n : ℕ} (D : Mat r) (P : Mat r) (hP : P * P = P) :
    ∑ i ∈ Finset.range (n + 1), fBideg r n D P i = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨c, hc⟩ := polyToLp_symm_surjective r n D x
  rw [← hc]
  rw [LinearMap.sum_apply]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      fBideg r n D P i (polyToLp_symm r n D c) =
        polyToLp_symm r n D ⟨bidegProj r n P i *ᵥ c.1,
          bidegProj_maps_cyclicPoly D P i c.1 c.2⟩ := by
    intro i _
    exact fBideg_polyToLp_symm D P i c
  rw [Finset.sum_congr rfl hterm]
  let s : cyclicPoly r n D := ∑ i ∈ Finset.range (n + 1),
    (⟨bidegProj r n P i *ᵥ c.1,
      bidegProj_maps_cyclicPoly D P i c.1 c.2⟩ : cyclicPoly r n D)
  have hsum : (∑ i ∈ Finset.range (n + 1),
      polyToLp_symm r n D ⟨bidegProj r n P i *ᵥ c.1,
        bidegProj_maps_cyclicPoly D P i c.1 c.2⟩) =
      polyToLp_symm r n D s := by
    dsimp only [s]
    rw [map_sum]
  rw [hsum]
  have hsc : s = c := by
    apply Subtype.ext
    dsimp only [s]
    rw [Submodule.coe_sum]
    change (∑ i ∈ Finset.range (n + 1), bidegProj r n P i *ᵥ c.1) = c.1
    rw [← Matrix.sum_mulVec, sum_bidegProj P hP, Matrix.one_mulVec]
  rw [hsc, LinearMap.id_apply]

theorem bidegMatF_mul {r n : ℕ} (D : Mat r) (P : Mat r) (hP : P * P = P) (i j : ℕ) :
    bidegMatF r n D P i * bidegMatF r n D P j =
      if i = j then bidegMatF r n D P i else 0 := by
  ext ι ι'
  change ((Matrix.of fun a b => ⟪(((bF r n D a : regF r n D) : Register r)),
        (((fBideg r n D P i (bF r n D b)) : regF r n D) : Register r)⟫_ℂ) *
      (Matrix.of fun a b => ⟪(((bF r n D a : regF r n D) : Register r)),
        (((fBideg r n D P j (bF r n D b)) : regF r n D) : Register r)⟫_ℂ)) ι ι' = _
  rw [mat_mul_of_comp D (fBideg r n D P i) (fBideg r n D P j) ι ι']
  have hcomp := fBideg_comp (n := n) D P hP i j
  have heval : (fBideg r n D P i (fBideg r n D P j (bF r n D ι'))) =
      (if i = j then fBideg r n D P i else 0) (bF r n D ι') := by
    have := congrArg (fun L : regF r n D →ₗ[ℂ] regF r n D => L (bF r n D ι')) hcomp
    simpa [LinearMap.comp_apply] using this
  have hinner : ⟪(((bF r n D ι : regF r n D) : Register r)),
      (((fBideg r n D P i (fBideg r n D P j (bF r n D ι'))) : regF r n D) : Register r)⟫_ℂ =
      ⟪(((bF r n D ι : regF r n D) : Register r)),
      ((((if i = j then fBideg r n D P i else 0) (bF r n D ι')) : regF r n D) : Register r)⟫_ℂ := by
    rw [heval]
  rw [hinner]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl]
    rfl
  · rw [ite_eq_right hij, ite_eq_right hij]
    simp

theorem sum_bidegMatF {r n : ℕ} (D : Mat r) (P : Mat r) (hP : P * P = P) :
    ∑ i ∈ Finset.range (n + 1), bidegMatF r n D P i = 1 := by
  ext ι ι'
  rw [Matrix.sum_apply, Matrix.one_apply]
  have hterm : ∀ i, bidegMatF r n D P i ι ι' =
      ⟪(((bF r n D ι : regF r n D) : Register r)),
        (((fBideg r n D P i (bF r n D ι')) : regF r n D) : Register r)⟫_ℂ := fun i => rfl
  simp_rw [hterm]
  have hinnerSum : (∑ i ∈ Finset.range (n + 1),
      ⟪(((bF r n D ι : regF r n D) : Register r)),
        (((fBideg r n D P i (bF r n D ι')) : regF r n D) : Register r)⟫_ℂ) =
      ⟪(((bF r n D ι : regF r n D) : Register r)),
        (((∑ i ∈ Finset.range (n + 1), fBideg r n D P i (bF r n D ι')) : regF r n D) : Register r)⟫_ℂ := by
    rw [← inner_sum]
    congr 1
    exact (Submodule.coe_sum (p := regF r n D) _ _).symm
  rw [hinnerSum]
  have hvec : (∑ i ∈ Finset.range (n + 1), fBideg r n D P i (bF r n D ι')) = bF r n D ι' := by
    have hsumF := sum_fBideg (n := n) D P hP
    have := congrArg (fun L : regF r n D →ₗ[ℂ] regF r n D => L (bF r n D ι')) hsumF
    simpa [LinearMap.sum_apply] using this
  rw [hvec]
  rw [← Submodule.coe_inner (regF r n D)]
  rw [OrthonormalBasis.inner_eq_ite]

private lemma polyToLp_symm_shiftMat {r n : ℕ} (D : Mat r)
    (V : Matrix.unitaryGroup (Fin r) ℂ) (c : cyclicPoly r n D) :
    polyToLp_symm r n D ⟨shiftMat r n V *ᵥ c.1,
      shiftMat_maps_cyclicPoly r n D V c.1 c.2⟩ =
      regShift r V (polyToLp_symm r n D c) := by
  apply Subtype.ext
  simpa [polyToLp_symm] using polyToLp_shiftMat r n V c.1

/-- The collective shift on `F` has the same finite spectral expansion. -/
theorem shiftMatF_expUnitary {r : ℕ} (n : ℕ) (D : Mat r) (v : UnitVec r) (t : ℝ) :
    shiftMatF r n D (expUnitary v t) =
      ∑ i ∈ Finset.range (n + 1), (Complex.exp ((t : ℂ) * Complex.I)) ^ i •
        bidegMatF r n D (projMat v.1) i := by
  set z : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  set P : Mat r := projMat v.1
  ext ι ι'
  obtain ⟨c, hc⟩ := polyToLp_symm_surjective r n D (bF r n D ι')
  have hval : ((bF r n D ι' : regF r n D) : Register r) = polyToLp r n c.1 := by
    have h := congrArg Subtype.val hc
    simpa [polyToLp_symm] using h.symm
  have hreg : regShift r (expUnitary v t) (((bF r n D ι' : regF r n D) : Register r)) =
      ∑ i ∈ Finset.range (n + 1),
        z ^ i • (((fBideg r n D P i (bF r n D ι')) : regF r n D) : Register r) := by
    rw [hval, ← polyToLp_shiftMat r n (expUnitary v t) c.1]
    have hvec : shiftMat r n (expUnitary v t) *ᵥ c.1 =
        ∑ i ∈ Finset.range (n + 1), z ^ i • (bidegProj r n P i *ᵥ c.1) := by
      have h := congrArg (fun M : CMatrix (PolyWord r n) => M *ᵥ c.1)
        (shiftMat_expUnitary n v t)
      simpa [z, P, Matrix.sum_mulVec, Matrix.smul_mulVec] using h
    rw [hvec, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    have hfi : fBideg r n D P i (polyToLp_symm r n D c) =
        polyToLp_symm r n D ⟨bidegProj r n P i *ᵥ c.1,
          bidegProj_maps_cyclicPoly D P i c.1 c.2⟩ := fBideg_polyToLp_symm D P i c
    have hfi2 : (((fBideg r n D P i (bF r n D ι')) : regF r n D) : Register r) =
        polyToLp r n (bidegProj r n P i *ᵥ c.1) := by
      have h := congrArg Subtype.val hfi
      rw [hc] at h
      simpa [polyToLp_symm] using h
    rw [hfi2]
  rw [shiftMatF, Matrix.of_apply, hreg]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, bidegMatF, Matrix.of_apply]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right]

/-- The `F`-side spectral projection with difference eigenvalue `k`. -/
def genProjF (r n s : ℕ) (D : Mat r) (v : UnitVec r) (k : ℤ) :
    CMatrix (FIndex r n D × Word r s) :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (s + 1),
    if (i : ℤ) - (j : ℤ) = k then
      Matrix.kronecker (bidegMatF r n D (projMat v.1) i)
        (bidegMatHS r s (projMat v.1) j)
    else 0

private lemma kronecker_isHermitian {α β : Type*} (A : CMatrix α) (B : CMatrix β)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.kronecker A B).IsHermitian := by
  apply Matrix.IsHermitian.ext
  rintro ⟨i, a⟩ ⟨j, b⟩
  change star (Matrix.kroneckerMap (· * ·) A B (j, b) (i, a)) =
    Matrix.kroneckerMap (· * ·) A B (i, a) (j, b)
  rw [Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply]
  rw [star_mul', hA.apply i j, hB.apply a b]

theorem genProjF_isHermitian {r n s : ℕ} (D : Mat r) (v : UnitVec r) (k : ℤ) :
    (genProjF r n s D v k).IsHermitian := by
  unfold genProjF
  refine isHermitian_finset_sum (Finset.range (n + 1)) _ fun i _ => ?_
  refine isHermitian_finset_sum (Finset.range (s + 1)) _ fun j _ => ?_
  by_cases h : (i : ℤ) - (j : ℤ) = k
  · rw [ite_eq_left h]
    exact kronecker_isHermitian _ _
      (bidegMatF_isHermitian D (projMat v.1) (projMat_isHermitian v.1)
        (projMat_idempotent v) i)
      (bidegMatHS_isHermitian (projMat v.1) (projMat_isHermitian v.1)
        (projMat_idempotent v) j)
  · rw [ite_eq_right h]
    exact Matrix.isHermitian_zero

theorem sum_genProjF {r n s : ℕ} (D : Mat r) (v : UnitVec r) :
    ∑ k ∈ Finset.Icc (-(s : ℤ)) (n : ℤ), genProjF r n s D v k = 1 := by
  have h1 : (∑ k ∈ Finset.Icc (-(s : ℤ)) (n : ℤ), genProjF r n s D v k) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (s + 1),
        Matrix.kronecker (bidegMatF r n D (projMat v.1) i)
          (bidegMatHS r s (projMat v.1) j) := by
    unfold genProjF
    calc
      (∑ k ∈ Finset.Icc (-(s : ℤ)) (n : ℤ),
          ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (s + 1),
            (if (i : ℤ) - (j : ℤ) = k then
              Matrix.kronecker (bidegMatF r n D (projMat v.1) i)
                (bidegMatHS r s (projMat v.1) j) else 0))
          = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (s + 1),
              ∑ k ∈ Finset.Icc (-(s : ℤ)) (n : ℤ),
                (if (i : ℤ) - (j : ℤ) = k then
                  Matrix.kronecker (bidegMatF r n D (projMat v.1) i)
                    (bidegMatHS r s (projMat v.1) j) else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (s + 1),
            Matrix.kronecker (bidegMatF r n D (projMat v.1) i)
              (bidegMatHS r s (projMat v.1) j) := by
            refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
            have hmem : (i : ℤ) - (j : ℤ) ∈ Finset.Icc (-(s : ℤ)) (n : ℤ) := by
              rw [Finset.mem_Icc]
              have hi' := Finset.mem_range.mp hi
              have hj' := Finset.mem_range.mp hj
              omega
            rw [Finset.sum_eq_single ((i : ℤ) - (j : ℤ))]
            · rw [ite_eq_left rfl]
            · intro k _ hk
              rw [ite_eq_right (fun h => hk h.symm)]
            · intro hnot
              exact absurd hmem hnot
  rw [h1]
  ext q q'
  obtain ⟨ι, α⟩ := q
  obtain ⟨ι', β⟩ := q'
  simp only [Matrix.sum_apply, Matrix.one_apply]
  -- entries of the double sum of Kronecker products
  have hAcoord : (∑ i ∈ Finset.range (n + 1),
      bidegMatF r n D (projMat v.1) i ι ι') =
      (1 : CMatrix (FIndex r n D)) ι ι' := by
    have hA := sum_bidegMatF (n := n) D (projMat v.1) (projMat_idempotent v)
    have h2 := congrArg (fun M : CMatrix (FIndex r n D) => M ι ι') hA
    rwa [Matrix.sum_apply] at h2
  have hBcoord : (∑ j ∈ Finset.range (s + 1),
      bidegMatHS r s (projMat v.1) j α β) =
      (1 : CMatrix (Word r s)) α β := by
    have hB := sum_bidegMatHS (r := r) (s := s) (projMat v.1) (projMat_idempotent v)
    have h2 := congrArg (fun M : CMatrix (Word r s) => M α β) hB
    rwa [Matrix.sum_apply] at h2
  have hkron : ∀ i j : ℕ,
      Matrix.kronecker (bidegMatF r n D (projMat v.1) i)
        (bidegMatHS r s (projMat v.1) j) (ι, α) (ι', β) =
        bidegMatF r n D (projMat v.1) i ι ι' *
          bidegMatHS r s (projMat v.1) j α β := by
    intro i j
    change Matrix.kroneckerMap (· * ·)
      (bidegMatF r n D (projMat v.1) i)
      (bidegMatHS r s (projMat v.1) j) (ι, α) (ι', β) = _
    rw [Matrix.kroneckerMap_apply]
  simp_rw [hkron]
  rw [← Finset.sum_mul_sum, hAcoord, hBcoord]
  change (if ι = ι' then (1 : ℂ) else 0) * (if α = β then (1 : ℂ) else 0) =
    if (ι, α) = (ι', β) then (1 : ℂ) else 0
  by_cases hι : ι = ι'
  · by_cases hα : α = β
    · subst hι; subst hα; simp
    · simp [hι, hα]
  · have hne : (ι, α) ≠ (ι', β) := by
      intro h; exact hι (Prod.mk.inj h).1
    simp [hι, hne]

/-! ## §4 Transport, the `E`-side generator and the total count -/

/-- Transport an operator on the retained input through the rectangular isometry. -/
def transportHS (r n s : ℕ) (D : Mat r) (C : PolarControl r)
    (B : CMatrix (Word r s)) : CMatrix (EIndex r n s D C × Word r s) :=
  Wmat r n s D C * Matrix.kronecker (1 : CMatrix (FIndex r n D)) B * (Wmat r n s D C)ᴴ

theorem Wmat_conjTranspose_transportHS {r n s : ℕ} (D : Mat r) (C : PolarControl r)
    (B : CMatrix (Word r s)) :
    (Wmat r n s D C)ᴴ * transportHS r n s D C B * Wmat r n s D C =
      Matrix.kronecker (1 : CMatrix (FIndex r n D)) B := by
  unfold transportHS
  set W := Wmat r n s D C
  set K := Matrix.kronecker (1 : CMatrix (FIndex r n D)) B
  have hW : Wᴴ * W = 1 := Wmat_conjTranspose_mul_self r n s D C
  calc
    Wᴴ * (W * K * Wᴴ) * W = Wᴴ * (W * (K * (Wᴴ * W))) := by
          simp only [Matrix.mul_assoc]
    _ = Wᴴ * (W * (K * 1)) := by rw [hW]
    _ = Wᴴ * (W * K) := by simp
    _ = (Wᴴ * W) * K := by simp only [Matrix.mul_assoc]
    _ = K := by rw [hW, Matrix.one_mul]

theorem transportHS_mul {r n s : ℕ} (D : Mat r) (C : PolarControl r)
    (A B : CMatrix (Word r s)) :
    transportHS r n s D C (A * B) = transportHS r n s D C A * transportHS r n s D C B := by
  unfold transportHS
  set W := Wmat r n s D C
  set K1 := Matrix.kronecker (1 : CMatrix (FIndex r n D)) A
  set K2 := Matrix.kronecker (1 : CMatrix (FIndex r n D)) B
  have hW : Wᴴ * W = 1 := Wmat_conjTranspose_mul_self r n s D C
  have hK : Matrix.kronecker (1 : CMatrix (FIndex r n D)) (A * B) = K1 * K2 := by
    have h := Matrix.mul_kronecker_mul (1 : CMatrix (FIndex r n D))
      (1 : CMatrix (FIndex r n D)) A B
    simpa [K1, K2, Matrix.one_mul] using h
  rw [hK]
  have hW' : Wᴴ * (W * (K2 * Wᴴ)) = K2 * Wᴴ := by
    rw [← Matrix.mul_assoc, hW, Matrix.one_mul]
  have hR : (W * K1 * Wᴴ) * (W * K2 * Wᴴ) = W * (K1 * K2) * Wᴴ := by
    calc
      (W * K1 * Wᴴ) * (W * K2 * Wᴴ)
          = W * (K1 * (Wᴴ * (W * (K2 * Wᴴ)))) := by simp only [Matrix.mul_assoc]
      _ = W * (K1 * (K2 * Wᴴ)) := by rw [hW']
      _ = W * (K1 * K2) * Wᴴ := by simp only [Matrix.mul_assoc]
  rw [← hR]

theorem transportHS_isHermitian {r n s : ℕ} (D : Mat r) (C : PolarControl r)
    (B : CMatrix (Word r s)) (hB : B.IsHermitian) :
    (transportHS r n s D C B).IsHermitian := by
  unfold transportHS
  rw [Matrix.IsHermitian]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hK : (Matrix.kronecker (1 : CMatrix (FIndex r n D)) B)ᴴ =
      Matrix.kronecker (1 : CMatrix (FIndex r n D)) B :=
    (kronecker_isHermitian (1 : CMatrix (FIndex r n D)) B
      (isHermitian_one_mat (α := FIndex r n D)) hB).eq
  rw [hK]
  simp only [Matrix.mul_assoc]

/-- The transported retained count used in `NvMat`. -/
def KvE (r n s : ℕ) (D : Mat r) (C : PolarControl r) (P : Mat r) :
    CMatrix (EIndex r n s D C × Word r s) :=
  transportHS r n s D C (Kv r s P)

/-- Spectral projection of `J_v` on `E`, defined intrinsically by finite Fourier
inversion of `t ↦ L(e^{itP_v})|_E` over `n + s + 1` points. -/
def genProjE (r n s : ℕ) (D : Mat r) (C : PolarControl r) (v : UnitVec r) (k : ℤ) :
    CMatrix (EIndex r n s D C) :=
  ((n + s + 1 : ℕ) : ℂ)⁻¹ • ∑ l ∈ Finset.range (n + s + 1),
    Complex.exp (-((((2 * Real.pi : ℝ) : ℂ) * Complex.I * (k : ℂ) * (l : ℂ)) /
      ((n + s + 1 : ℕ) : ℂ))) •
      shiftMatE r n s D C (expUnitary v (2 * Real.pi * (l : ℝ) / ((n + s + 1 : ℕ) : ℝ)))

/-- `1_{J_v ≤ a}` on `E`. -/
def genProjE_le (r n s : ℕ) (D : Mat r) (C : PolarControl r) (v : UnitVec r) (a : ℝ) :
    CMatrix (EIndex r n s D C) :=
  ∑ k ∈ Finset.filter (fun k : ℤ => (k : ℝ) ≤ a) (Finset.Icc (-(s : ℤ)) (n : ℤ)),
    genProjE r n s D C v k

/-- The generator `J_v = Σ_k k · genProjE k`. -/
def JvMat (r n s : ℕ) (D : Mat r) (C : PolarControl r) (v : UnitVec r) :
    CMatrix (EIndex r n s D C) :=
  ∑ k ∈ Finset.Icc (-(s : ℤ)) (n : ℤ), (k : ℂ) • genProjE r n s D C v k

/-- The total count `N_v` on `E ⊗ H^{⊗s}` with the bare-output retained term. -/
def NvMat (r n s : ℕ) (D : Mat r) (C : PolarControl r) (v : UnitVec r) :
    CMatrix (EIndex r n s D C × Word r s) :=
  Matrix.kronecker (JvMat r n s D C v) (1 : CMatrix (Word r s)) +
    Matrix.kronecker (1 : CMatrix (EIndex r n s D C)) (Kv r s (projMat v.1))

end