import Decoupling.Representation.CollectiveSpan

/-!
# Polynomial identities determined by the unitary group

Independent diagonal phases, unitary diagonalization, and a real pencil
of self-adjoint matrices extend scalar polynomial identities to arbitrary
complex matrices. The identities need not be homogeneous.
-/

open Matrix MvPolynomial

namespace Decoupling.Representation

noncomputable section

variable {r : ℕ}

/-- The unit circle supplies infinitely many interpolation nodes. -/
theorem infinite_unit_phases : {z : ℂ | ‖z‖ = 1}.Infinite := by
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
  refine ((Set.Ioo_infinite Real.pi_pos).image hf).mono ?_
  rintro _ ⟨x,_,rfl⟩
  exact Complex.norm_exp_ofReal_mul_I x

private theorem phase_unitary (z : Fin r → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    Matrix.diagonal z ∈ Matrix.unitaryGroup (Fin r) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  have hu : (fun i ↦ z i * star (z i)) = fun _ ↦ (1 : ℂ) := by
    funext i
    change z i * (starRingEnd ℂ) (z i) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz i]
    norm_num
  simp only [Pi.star_apply, hu, Matrix.diagonal_one]

private theorem diagonal_zero (P : MvPolynomial (Fin r × Fin r) ℂ)
    (hp : ∀ U : Matrix.unitaryGroup (Fin r) ℂ, eval (fun ij ↦ U.1 ij.1 ij.2) P = 0)
    (U V : Matrix.unitaryGroup (Fin r) ℂ) (z : Fin r → ℂ) :
    eval (fun ij ↦ (U.1 * Matrix.diagonal z * V.1) ij.1 ij.2) P = 0 := by
  let f : Fin r × Fin r → MvPolynomial (Fin r) ℂ :=
    fun ij ↦ ∑ k, C (U.1 ij.1 k) * X k * C (V.1 k ij.2)
  have he (x : Fin r → ℂ) : eval x (aeval f P) =
      eval (fun ij ↦ (U.1 * Matrix.diagonal x * V.1) ij.1 ij.2) P := by
    change aeval x (aeval f P) = _
    rw [MvPolynomial.comp_aeval_apply]
    refine congrArg (fun y ↦ eval y P) (show (fun i ↦ aeval x (f i)) = _ from ?_)
    funext ij
    rw [Matrix.mul_apply]
    simp [f]
  have hz : aeval f P = 0 := by
    apply MvPolynomial.funext_set (fun _ ↦ {w : ℂ | ‖w‖ = 1}) (fun _ ↦ infinite_unit_phases)
    intro x hx
    rw [he, map_zero]
    let D : Matrix.unitaryGroup (Fin r) ℂ :=
      ⟨_, phase_unitary x (fun i ↦ hx i (Set.mem_univ _))⟩
    exact hp (U * D * V)
  rw [← he, hz, map_zero]

/-- A scalar polynomial vanishing on all unitaries is identically zero. -/
theorem polynomial_zero_of_unitary (P : MvPolynomial (Fin r × Fin r) ℂ)
    (hp : ∀ U : Matrix.unitaryGroup (Fin r) ℂ, eval (fun ij ↦ U.1 ij.1 ij.2) P = 0) :
    P = 0 := by
  have herm (H : Matrix (Fin r) (Fin r) ℂ) (hH : H.IsHermitian) :
      eval (fun ij ↦ H ij.1 ij.2) P = 0 := by
    let U := hH.eigenvectorUnitary
    let z : Fin r → ℂ := RCLike.ofReal ∘ hH.eigenvalues
    have h : H = U.1 * Matrix.diagonal z * (U⁻¹).1 := hH.spectral_theorem
    exact h.symm ▸ diagonal_zero P hp U U⁻¹ z
  apply MvPolynomial.funext
  intro y
  let M := Matrix.of (Function.curry y)
  let H := (realPart M).1
  let K := (imaginaryPart M).1
  let f : Fin r × Fin r → MvPolynomial Unit ℂ := fun ij ↦
    C (H ij.1 ij.2) + X () * C (K ij.1 ij.2)
  have he (x : Unit → ℂ) : eval x (aeval f P) =
      eval (fun ij ↦ (H + x () • K) ij.1 ij.2) P := by
    change aeval x (aeval f P) = _
    rw [MvPolynomial.comp_aeval_apply]
    refine congrArg (fun y ↦ eval y P) (show (fun i ↦ aeval x (f i)) = _ from ?_)
    funext ij
    simp [f]
  have hz : aeval f P = 0 := by
    apply MvPolynomial.funext_set (fun _ ↦ Set.range Complex.ofReal)
      (fun _ ↦ Set.infinite_range_of_injective Complex.ofReal_injective)
    intro x hx
    obtain ⟨t, ht⟩ := hx () (Set.mem_univ _)
    rw [he, ← ht, map_zero]
    have hH : H.IsHermitian := (realPart M).2
    have hK : K.IsHermitian := (imaginaryPart M).2
    have ht' : IsSelfAdjoint (t : ℂ) := by simp [IsSelfAdjoint]
    exact herm _ (hH.add (hK.smul ht'))
  have hm := he (fun _ ↦ Complex.I)
  rw [hz, map_zero, show H + Complex.I • K = M from realPart_add_I_smul_imaginaryPart M] at hm
  rw [map_zero]
  exact hm.symm

end
end Decoupling.Representation
