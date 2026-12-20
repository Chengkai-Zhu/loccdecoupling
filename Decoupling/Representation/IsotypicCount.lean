/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Decoupling.Representation.Isotypic
import Decoupling.Representation.HighestWeight
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Counting the isotypic blocks

A central operator with zero diagonal pairs to zero against every Hermitian
tensor power by the spectral theorem, and then against all powers by polynomial
interpolation. Its diagonal determines it, and is constant up to reordering
positions and relabelling letters. Thus one sample per dominant weight suffices.
-/

open scoped MatrixOrder ComplexOrder Matrix
open QIT QIT.TensorPower

namespace Decoupling.Representation

noncomputable section

variable {r n : ℕ} {A : CMatrix (Fin n → Fin r)}

private theorem trace_pow_hermitian_zero (hc : A ∈ unitaryCommutant r n)
    (hz : ∀ x, A x x = 0) {H : CMatrix (Fin r)} (hH : H.IsHermitian) :
    (A * tensorPowMatrixPi H n).trace = 0 := by
  let U := hH.eigenvectorUnitary
  let z : Fin r → ℂ := RCLike.ofReal ∘ hH.eigenvalues
  have h : H = U.val * Matrix.diagonal z * (U⁻¹).val := hH.spectral_theorem
  rw [h, tensorPowMatrixPi_mul, tensorPowMatrixPi_mul]
  change (A * (diagUnitaryMatrix r n U * tensorPowMatrixPi (Matrix.diagonal z) n *
    diagUnitaryMatrix r n U⁻¹)).trace = 0
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← (mem_unitaryCommutant_iff r n).mp hc,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_assoc, ← diagUnitaryMatrix_mul, inv_mul_cancel, diagUnitaryMatrix_one,
    Matrix.mul_one]
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases he : y = x
  · rw [he, hz, zero_mul]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp he
  rw [tensorPowMatrixPi_apply]
  refine mul_eq_zero.mpr (.inr (Finset.prod_eq_zero (Finset.mem_univ i) ?_))
  exact Matrix.diagonal_apply_ne _ hi

private theorem trace_pow_zero (hc : A ∈ unitaryCommutant r n)
    (hz : ∀ x, A x x = 0) (M : CMatrix (Fin r)) :
    (A * tensorPowMatrixPi M n).trace = 0 := by
  let H := (realPart M).1
  let K := (imaginaryPart M).1
  let p : MvPolynomial Unit ℂ :=
    ∑ x : Fin n → Fin r, ∑ y : Fin n → Fin r, MvPolynomial.C (A x y) *
      ∏ i, (MvPolynomial.C (H (y i) (x i)) +
        MvPolynomial.X () * MvPolynomial.C (K (y i) (x i)))
  have hev (z : Unit → ℂ) : MvPolynomial.eval z p =
      (A * tensorPowMatrixPi (H + z () • K) n).trace := by
    simp only [p, map_sum, map_mul, map_prod, map_add, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      tensorPowMatrixPi_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hp : p = 0 := by
    apply MvPolynomial.funext_set (fun _ ↦ Set.range Complex.ofReal)
      (fun _ ↦ Set.infinite_range_of_injective Complex.ofReal_injective)
    intro z hz'
    obtain ⟨t, ht⟩ := hz' () (Set.mem_univ _)
    rw [hev, ← ht, map_zero]
    have hH : H.IsHermitian := (realPart M).2
    have hK : K.IsHermitian := (imaginaryPart M).2
    exact trace_pow_hermitian_zero hc hz
      (hH.add (hK.smul (show IsSelfAdjoint (t : ℂ) by simp [IsSelfAdjoint])))
  have he := hev (fun _ ↦ Complex.I)
  rw [hp, map_zero, show H + Complex.I • K = M from realPart_add_I_smul_imaginaryPart M] at he
  exact he.symm

/-- On the common centre of the tensor actions, the word diagonal detects zero. -/
theorem central_eq_zero_of_diag_zero (hc : A ∈ unitaryCommutant r n)
    (hp : A ∈ permutationCommutant (Fin r) n) (hz : ∀ x, A x x = 0) : A = 0 := by
  apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
  have ha := permutationCommutant_le_collectiveUnitarySpan r n
    (permutationCommutant_star_mem hp)
  rw [Matrix.star_eq_conjTranspose] at ha
  refine Submodule.span_induction (p := fun X _ ↦ (A * X).trace = 0) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨U, rfl⟩
    exact trace_pow_zero hc hz U.val
  · simp
  · intro X Y _ _ hx hy
    rw [Matrix.mul_add, Matrix.trace_add, hx, hy, add_zero]
  · intro c X _ hx
    rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]

private theorem diag_relabel (hc : A ∈ unitaryCommutant r n)
    (σ : Equiv.Perm (Fin r)) (x : Fin n → Fin r) :
    A (σ ∘ x) (σ ∘ x) = A x x := by
  have hs := unitaryCommutant_le_permutationSpan r n hc
  refine Submodule.span_induction (p := fun X _ ↦ X (σ ∘ x) (σ ∘ x) = X x x) ?_ ?_ ?_ ?_ hs
  · rintro _ ⟨τ, rfl⟩
    have he : (permuteWord n τ)⁻¹ (σ ∘ x) = σ ∘ ((permuteWord n τ)⁻¹ x) := rfl
    change (Equiv.Perm.permMatrix ℂ (permuteWord n τ)⁻¹) (σ ∘ x) (σ ∘ x) =
      (Equiv.Perm.permMatrix ℂ (permuteWord n τ)⁻¹) x x
    have hinj (u : Fin n → Fin r) : σ ∘ u = σ ∘ x ↔ u = x :=
      ⟨fun h ↦ funext fun i ↦ σ.injective (congrFun h i), by rintro rfl; rfl⟩
    simp [Equiv.toPEquiv_apply, he, hinj]
  · rfl
  · intro X Y _ _ hx hy
    rw [Matrix.add_apply, Matrix.add_apply, hx, hy]
  · intro c X _ hx
    rw [Matrix.smul_apply, Matrix.smul_apply, hx]

private theorem diag_of_same_profile (hp : A ∈ permutationCommutant (Fin r) n)
    {x y : Fin n → Fin r} (he : wordProfile r n x = wordProfile r n y) :
    A x x = A y y := by
  let e := fun z ↦ Fintype.equivOfCardEq (show Fintype.card {i // x i = z} =
    Fintype.card {i // y i = z} from congrFun he z)
  let τ := Equiv.ofFiberEquiv e
  have ht : permuteWord n τ.symm y = x := funext fun i ↦ Equiv.ofFiberEquiv_map e i
  rw [← ht, permutationCommutant_entry_permuteWord hp]

private theorem exists_sorted_profile (x : Fin n → Fin r) :
    ∃ (σ : Equiv.Perm (Fin r)) (p : DominantWeight r n),
      wordProfile r n (σ ∘ x) = fun i ↦ (p.val i).val := by
  let f : Fin r → ℕᵒᵈ := fun i ↦ OrderDual.toDual (wordProfile r n x i)
  let σ := Tuple.sort f
  let y := σ.symm ∘ x
  have he (i) : wordProfile r n y i = wordProfile r n x (σ i) := by
    simp only [wordProfile, y, Function.comp_apply, Equiv.symm_apply_eq]
  have hle (i) : wordProfile r n y i ≤ n := by
    conv_rhs => rw [← wordProfile_sum r n y]
    exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (wordProfile r n y j))
      (Finset.mem_univ i)
  refine ⟨σ.symm, ⟨fun i ↦ ⟨wordProfile r n y i, Nat.lt_succ_of_le (hle i)⟩,
    ?_, wordProfile_sum r n y⟩, rfl⟩
  intro i j hij
  change wordProfile r n y j ≤ wordProfile r n y i
  rw [he, he]
  exact Tuple.monotone_sort f hij

/-- Read one diagonal entry per dominant profile, with zero for any empty fibre. -/
def dominantSamples (r n : ℕ) :
    CMatrix (Fin n → Fin r) →ₗ[ℂ] (DominantWeight r n → ℂ) where
  toFun M p :=
    if h : ∃ x, wordProfile r n x = fun i ↦ (p.val i).val then M h.choose h.choose else 0
  map_add' M N := by
    funext p
    rw [Pi.add_apply]
    split <;> simp
  map_smul' c M := by
    funext p
    rw [Pi.smul_apply]
    split <;> simp

/-- Relabelling the alphabet and permuting tensor positions reduces diagonal
testing on central operators to dominant profiles alone. -/
theorem central_eq_zero_of_dominantSamples_zero (hc : A ∈ unitaryCommutant r n)
    (hp : A ∈ permutationCommutant (Fin r) n) (hz : dominantSamples r n A = 0) :
    A = 0 := by
  apply central_eq_zero_of_diag_zero hc hp
  intro x
  obtain ⟨σ, p, he⟩ := exists_sorted_profile x
  have hex : ∃ y, wordProfile r n y = fun i ↦ (p.val i).val := ⟨_, he⟩
  rw [← diag_relabel hc σ x, diag_of_same_profile hp (he.trans hex.choose_spec.symm)]
  simpa only [dominantSamples, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left hex, Pi.zero_apply]
    using congrFun hz p

/-- A family of pairwise orthogonal isotypic blocks has at most one dimension
of central data per dominant weight. No labelling of irreducibles is assumed. -/
theorem isotypic_card_le_dominantWeight {m : ℕ}
    (B : Fin m → CMatrix (Fin n → Fin r)) (ho : Pairwise fun i j ↦ B i * B j = 0)
    (hb : ∀ i, IsotypicBlock r n (B i)) :
    m ≤ Fintype.card (DominantWeight r n) := by
  have hi : LinearIndependent ℂ (fun i ↦ dominantSamples r n (B i)) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    have he : ∑ j, c j • B j = 0 := by
      refine central_eq_zero_of_dominantSamples_zero
        ((unitaryCommutant r n).sum_mem fun j _ ↦
          (unitaryCommutant r n).toSubmodule.smul_mem (c j) (hb j).unitaryComm)
        ((permutationCommutant (Fin r) n).sum_mem fun j _ ↦
          (permutationCommutant (Fin r) n).toSubmodule.smul_mem (c j) (hb j).permComm) ?_
      simp only [map_sum, map_smul]
      exact hc
    have hprod := congrArg (fun M ↦ M * B i) he
    rw [Finset.sum_mul, Finset.sum_eq_single i, Matrix.smul_mul, (hb i).idem,
      Matrix.zero_mul] at hprod
    · exact (smul_eq_zero.mp hprod).resolve_right (hb i).ne_zero
    · intro j _ hji
      rw [Matrix.smul_mul, ho hji, smul_zero]
    · simp
  simpa using hi.fintype_card_le_finrank

/-- The polynomial bound on the number of actual isotypic blocks. -/
theorem exists_bounded_isotypic_decomposition (r n : ℕ) (hr : 0 < r) :
    ∃ (m : ℕ) (B : Fin m → CMatrix (Fin n → Fin r)), m ≤ (n + 1) ^ (r - 1) ∧
      (∑ i, B i) = 1 ∧ (Pairwise fun i j ↦ B i * B j = 0) ∧
      ∀ i, IsotypicBlock r n (B i) := by
  obtain ⟨m, B, hs, ho, hb⟩ := exists_isotypic_decomposition r n
  exact ⟨m, B, (isotypic_card_le_dominantWeight B ho hb).trans
    (dominantWeight_card_le_pow r n hr), hs, ho, hb⟩

/-- The set of all isotypic projections is finite and obeys the same bound,
independently of the chosen resolution. -/
theorem isotypic_blocks_finite_card_le (r n : ℕ) :
    Set.Finite {P | IsotypicBlock r n P} ∧
      Nat.card {P // IsotypicBlock r n P} ≤ Fintype.card (DominantWeight r n) := by
  obtain ⟨m, B, hs, ho, hb⟩ := exists_isotypic_decomposition r n
  let f : Fin m → {P // IsotypicBlock r n P} := fun i ↦ ⟨B i, hb i⟩
  have hf : Function.Surjective f := by
    intro P
    obtain ⟨i, hi⟩ := P.property.mem_resolution B hs hb
    exact ⟨i, Subtype.ext hi⟩
  refine ⟨(Set.finite_range B).subset fun _ h ↦ IsotypicBlock.mem_resolution h B hs hb,
    (Nat.card_le_card_of_surjective f hf).trans ?_⟩
  simpa using isotypic_card_le_dominantWeight B ho hb

end

end Decoupling.Representation
