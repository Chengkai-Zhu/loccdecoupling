import Decoupling.Representation.DoubleCentralizer
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The permutation commutant is spanned by collective unitaries

The entries of an arbitrary matrix tensor power are monomials in the one-site
matrix entries. Their exponents classify simultaneous permutation orbits of
the row and column words. Extracting coefficients after applying a linear
functional proves the span statement for unrestricted one-site matrices.

Two polynomial identities then suffice to restrict the spanning set to unitaries.
Diagonal phases give every diagonal matrix, hence by the spectral theorem every
Hermitian matrix. Interpolating along a real pencil of Hermitian matrices gives
arbitrary complex matrices. Both arguments work in every tensor degree.
-/

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix QIT QIT.TensorPower

namespace Decoupling.Representation

noncomputable section

variable {r n : ℕ}

private abbrev Words (r n : ℕ) := Fin n → Fin r
private abbrev Pairs (r n : ℕ) := Words r n × Words r n

/-- Joint multiplicities of the row and column letters. -/
def jointWordProfile (x y : Fin n → Fin r) : (Fin r × Fin r) →₀ ℕ :=
  ∑ i, Finsupp.single (x i, y i) 1

theorem jointWordProfile_apply (x y : Fin n → Fin r) (z : Fin r × Fin r) :
    jointWordProfile x y z = Fintype.card {i : Fin n // (x i, y i) = z} := by
  simp only [jointWordProfile, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Fintype.card_subtype, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]

/-- Matching joint profiles suffice for simultaneous permutation of the two words. -/
theorem exists_permuteWord_of_jointWordProfile_eq {x y u v : Fin n → Fin r}
    (h : jointWordProfile x y = jointWordProfile u v) :
    ∃ σ : Equiv.Perm (Fin n), permuteWord n σ x = u ∧ permuteWord n σ y = v := by
  let f : Fin n → Fin r × Fin r := fun i ↦ (x i, y i)
  let g : Fin n → Fin r × Fin r := fun i ↦ (u i, v i)
  have hc (z : Fin r × Fin r) :
      Fintype.card {i // g i = z} = Fintype.card {i // f i = z} := by
    rw [show g = fun i ↦ (u i, v i) from rfl, show f = fun i ↦ (x i, y i) from rfl]
    exact (jointWordProfile_apply u v z).symm.trans
      ((congrArg (fun d : (Fin r × Fin r) →₀ ℕ ↦ d z) h.symm).trans
        (jointWordProfile_apply x y z))
  let e := fun z ↦ Fintype.equivOfCardEq (hc z)
  let τ := Equiv.ofFiberEquiv e
  have ht : ∀ i, f (τ i) = g i := fun i ↦ Equiv.ofFiberEquiv_map e i
  exact ⟨τ.symm, funext fun i ↦ congrArg Prod.fst (ht i),
    funext fun i ↦ congrArg Prod.snd (ht i)⟩

theorem permutationCommutant_entry_permuteWord {B : CMatrix (Fin n → Fin r)}
    (hB : B ∈ permutationCommutant (Fin r) n) (σ : Equiv.Perm (Fin n))
    (x y : Fin n → Fin r) :
    B (permuteWord n σ x) (permuteWord n σ y) = B x y := by
  let τ := permuteWord (α := Fin r) n σ
  have h := congrArg (fun M : CMatrix (Fin n → Fin r) ↦ M (τ x) y)
    ((mem_permutationCommutant_iff n).mp hB σ)
  change ((Equiv.Perm.permMatrix ℂ τ⁻¹) *ᵥ (fun i ↦ B i y)) (τ x) =
    ((fun j ↦ B (τ x) j) ᵥ* (Equiv.Perm.permMatrix ℂ τ⁻¹)) y at h
  rw [Matrix.permMatrix_mulVec, Matrix.vecMul_permMatrix, Function.comp_apply,
    show τ⁻¹ (τ x) = x from τ.symm_apply_apply x] at h
  exact h.symm

theorem permutationCommutant_entry_of_jointWordProfile_eq {B : CMatrix (Fin n → Fin r)}
    (hB : B ∈ permutationCommutant (Fin r) n) {x y u v : Fin n → Fin r}
    (h : jointWordProfile x y = jointWordProfile u v) : B x y = B u v := by
  obtain ⟨σ, rfl, rfl⟩ := exists_permuteWord_of_jointWordProfile_eq h
  exact (permutationCommutant_entry_permuteWord hB σ x y).symm

private def weight (φ : Module.Dual ℂ (CMatrix (Words r n))) (p : Pairs r n) : ℂ :=
  φ (Matrix.single p.1 p.2 1)

private theorem dual_expansion (φ : Module.Dual ℂ (CMatrix (Words r n)))
    (B : CMatrix (Words r n)) :
    φ B = ∑ p : Pairs r n, weight φ p * B p.1 p.2 := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single B]
  rw [Fintype.sum_prod_type]
  simp only [map_sum, weight]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have hs : Matrix.single x y (B x y) = B x y • (Matrix.single x y 1 : CMatrix (Words r n)) :=
    by rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, smul_eq_mul, mul_comm]

private def powerPolynomial {σ : Type} (φ : Module.Dual ℂ (CMatrix (Words r n)))
    (A : Fin r → Fin r → MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  ∑ p : Pairs r n, MvPolynomial.C (weight φ p) * ∏ i : Fin n, A (p.1 i) (p.2 i)

private theorem eval_powerPolynomial {σ : Type} (φ : Module.Dual ℂ (CMatrix (Words r n)))
    (A : Fin r → Fin r → MvPolynomial σ ℂ) (z : σ → ℂ) :
    MvPolynomial.eval z (powerPolynomial φ A) =
      φ (tensorPowMatrixPi (Matrix.of fun i j ↦ MvPolynomial.eval z (A i j)) n) := by
  rw [dual_expansion]
  simp only [powerPolynomial, map_sum, map_mul, map_prod, MvPolynomial.eval_C,
    tensorPowMatrixPi_apply, Matrix.of_apply]

private theorem dual_zero_of_all_powers (φ : Module.Dual ℂ (CMatrix (Words r n)))
    (hφ : ∀ A : CMatrix (Fin r), φ (tensorPowMatrixPi A n) = 0)
    {B : CMatrix (Words r n)} (hB : B ∈ permutationCommutant (Fin r) n) : φ B = 0 := by
  classical
  let d : Pairs r n → (Fin r × Fin r) →₀ ℕ := fun p ↦ jointWordProfile p.1 p.2
  let P := powerPolynomial φ (fun i j ↦ MvPolynomial.X (i, j))
  have hz : P = 0 := by
    apply MvPolynomial.funext
    intro z
    unfold P
    rw [eval_powerPolynomial, hφ, map_zero]
  have hp : P = ∑ p : Pairs r n, MvPolynomial.monomial (d p) (weight φ p) := by
    apply Finset.sum_congr rfl
    intro p _
    rw [show d p = jointWordProfile p.1 p.2 from rfl, jointWordProfile,
      MvPolynomial.monomial_sum_index]
    rfl
  have hcoeff (q : (Fin r × Fin r) →₀ ℕ) :
      ∑ p : Pairs r n, (if d p = q then weight φ p else 0) = 0 := by
    have h := congrArg (fun p : MvPolynomial (Fin r × Fin r) ℂ ↦ p.coeff q) (hp.symm.trans hz)
    simpa only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using h
  have hfact : Function.FactorsThrough (fun p : Pairs r n ↦ B p.1 p.2) d :=
    fun _ _ h ↦ permutationCommutant_entry_of_jointWordProfile_eq hB h
  obtain ⟨c, hc⟩ := (Function.factorsThrough_iff _).mp hfact
  let s := Finset.univ.image d
  rw [dual_expansion]
  calc
    _ = ∑ p : Pairs r n, ∑ q ∈ s, (if d p = q then weight φ p else 0) * c q := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hmem : d p ∈ s := Finset.mem_image_of_mem d (Finset.mem_univ p)
      have hv : B p.1 p.2 = c (d p) := congrFun hc p
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, ite_eq_left hmem, hv]
    _ = 0 := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hcoeff, zero_mul, Finset.sum_const_zero]

/-- Every permutation-invariant matrix is a linear combination of tensor powers. -/
theorem permutationCommutant_le_tensorPowSpan (r n : ℕ) :
    (permutationCommutant (Fin r) n).toSubmodule ≤
      Submodule.span ℂ (Set.range fun A : CMatrix (Fin r) ↦ tensorPowMatrixPi A n) := by
  intro B hB
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro φ hφ
  exact dual_zero_of_all_powers φ
    (fun A ↦ (Submodule.mem_dualAnnihilator φ).mp hφ _ (Submodule.subset_span ⟨A, rfl⟩)) hB

/-! ## Restricting the spanning set to unitaries -/

private theorem infinite_phases : {z : ℂ | ‖z‖ = 1}.Infinite := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp (t * Complex.I)
  have hf : Set.InjOn f (Set.Ioo 0 Real.pi) := by
    intro x hx y hy h
    have he := Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (x := (x : ℂ) * Complex.I) (y := (y : ℂ) * Complex.I)
      (by simpa using lt_trans (neg_neg_of_pos Real.pi_pos) hx.1)
      (by simpa using hx.2.le)
      (by simpa using lt_trans (neg_neg_of_pos Real.pi_pos) hy.1)
      (by simpa using hy.2.le) h
    simpa using congrArg Complex.im he
  exact ((Set.Ioo_infinite Real.pi_pos).image hf).mono <| by
    rintro _ ⟨x, _, rfl⟩
    exact Complex.norm_exp_ofReal_mul_I x

private theorem diagonal_unitary_of_phase (z : Fin r → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    Matrix.diagonal z ∈ Matrix.unitaryGroup (Fin r) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  have hu : (fun i ↦ z i * star (z i)) = fun _ ↦ (1 : ℂ) := by
    funext i
    change z i * (starRingEnd ℂ) (z i) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz i]
    norm_num
  simp only [Pi.star_apply, hu, Matrix.diagonal_one]

/-- Interpolation from the unit circle, independently in each diagonal entry. -/
theorem tensorPowMatrixPi_diagonal_mem_collectiveUnitarySpan (n : ℕ) (z : Fin r → ℂ) :
    tensorPowMatrixPi (Matrix.diagonal z) n ∈ collectiveUnitarySpan r n := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro φ hφ
  let A : Fin r → Fin r → MvPolynomial (Fin r) ℂ := fun i j ↦
    if i = j then MvPolynomial.X i else 0
  have heval (x : Fin r → ℂ) : MvPolynomial.eval x (powerPolynomial φ A) =
      φ (tensorPowMatrixPi (Matrix.diagonal x) n) := by
    rw [eval_powerPolynomial]
    have hx : (Matrix.of fun i j ↦ MvPolynomial.eval x (A i j)) = Matrix.diagonal x := by
      ext i j
      by_cases hij : i = j <;> simp [A, hij]
    rw [hx]
  have hz : powerPolynomial φ A = 0 := by
    apply MvPolynomial.funext_set (fun _ ↦ {w : ℂ | ‖w‖ = 1}) (fun _ ↦ infinite_phases)
    intro x hx
    rw [heval, map_zero]
    let U : Matrix.unitaryGroup (Fin r) ℂ :=
      ⟨_, diagonal_unitary_of_phase x (fun i ↦ hx i (Set.mem_univ _))⟩
    exact (Submodule.mem_dualAnnihilator φ).mp hφ _
      (diagUnitaryMatrix_mem_collectiveUnitarySpan r n U)
  rw [← heval, hz, map_zero]

/-- A unitary change of eigenbasis gives the tensor power of a Hermitian matrix. -/
theorem tensorPowMatrixPi_hermitian_mem_collectiveUnitarySpan (n : ℕ)
    {H : CMatrix (Fin r)} (hH : H.IsHermitian) :
    tensorPowMatrixPi H n ∈ collectiveUnitarySpan r n := by
  let U := hH.eigenvectorUnitary
  let z : Fin r → ℂ := RCLike.ofReal ∘ hH.eigenvalues
  have h : H = (U : CMatrix (Fin r)) * Matrix.diagonal z * (U⁻¹ : Matrix.unitaryGroup
      (Fin r) ℂ).1 := hH.spectral_theorem
  rw [h, tensorPowMatrixPi_mul, tensorPowMatrixPi_mul]
  exact mul_mem_collectiveUnitarySpan r n
    (mul_mem_collectiveUnitarySpan r n
      (diagUnitaryMatrix_mem_collectiveUnitarySpan r n U)
      (tensorPowMatrixPi_diagonal_mem_collectiveUnitarySpan n z))
    (diagUnitaryMatrix_mem_collectiveUnitarySpan r n U⁻¹)

/-- A real pencil of Hermitian matrices specializes at `I` to an arbitrary matrix. -/
theorem tensorPowMatrixPi_mem_collectiveUnitarySpan (n : ℕ) (M : CMatrix (Fin r)) :
    tensorPowMatrixPi M n ∈ collectiveUnitarySpan r n := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro φ hφ
  let H := (realPart M).1
  let K := (imaginaryPart M).1
  let A : Fin r → Fin r → MvPolynomial Unit ℂ := fun i j ↦
    MvPolynomial.C (H i j) + MvPolynomial.X () * MvPolynomial.C (K i j)
  have heval (x : Unit → ℂ) : MvPolynomial.eval x (powerPolynomial φ A) =
      φ (tensorPowMatrixPi (H + x () • K) n) := by
    rw [eval_powerPolynomial]
    have hx : (Matrix.of fun i j ↦ MvPolynomial.eval x (A i j)) = H + x () • K := by
      ext i j
      simp [A]
    rw [hx]
  have hz : powerPolynomial φ A = 0 := by
    apply MvPolynomial.funext_set (fun _ ↦ Set.range Complex.ofReal)
      (fun _ ↦ Set.infinite_range_of_injective Complex.ofReal_injective)
    intro x hx
    obtain ⟨t, ht⟩ := hx () (Set.mem_univ _)
    rw [heval, ← ht, map_zero]
    have hH : H.IsHermitian := (realPart M).2
    have hK : K.IsHermitian := (imaginaryPart M).2
    have ht' : IsSelfAdjoint (t : ℂ) := by simp [IsSelfAdjoint]
    exact (Submodule.mem_dualAnnihilator φ).mp hφ _
      (tensorPowMatrixPi_hermitian_mem_collectiveUnitarySpan n (hH.add (hK.smul ht')))
  have he := heval (fun _ ↦ Complex.I)
  rw [hz, map_zero, show H + Complex.I • K = M from realPart_add_I_smul_imaginaryPart M] at he
  exact he.symm

/-- The reverse inclusion in the permutation commutant identity for all degrees. -/
theorem permutationCommutant_le_collectiveUnitarySpan (r n : ℕ) :
    (permutationCommutant (Fin r) n).toSubmodule ≤ collectiveUnitarySpan r n := by
  refine (permutationCommutant_le_tensorPowSpan r n).trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨A, rfl⟩
  exact tensorPowMatrixPi_mem_collectiveUnitarySpan n A

/-- The finite-dimensional collective moment identity used in the decoder. -/
theorem collectiveUnitarySpan_eq_permutationCommutant (r n : ℕ) :
    collectiveUnitarySpan r n = (permutationCommutant (Fin r) n).toSubmodule :=
  le_antisymm (collectiveUnitarySpan_le_permutationCommutant r n)
    (permutationCommutant_le_collectiveUnitarySpan r n)

theorem collectiveUnitarySubalgebra_eq_permutationCommutant (r n : ℕ) :
    collectiveUnitarySubalgebra r n = permutationCommutant (Fin r) n :=
  le_antisymm (collectiveUnitarySubalgebra_le_permutationCommutant r n)
    fun _ h ↦ permutationCommutant_le_collectiveUnitarySpan r n h

end

end Decoupling.Representation
