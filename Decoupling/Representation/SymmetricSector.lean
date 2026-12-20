import Decoupling.Representation.DoubleCentralizer

/-!
# The symmetric Schur--Weyl sector in every tensor degree

The permutation-averaging (Reynolds) projector on `(Fin n → Fin r) → ℂ`
transported from QIT's `symmetricProjectionMatrix`:

* `wordSymmetricProjector` is idempotent, Hermitian, commutes with every
  permutation and collective unitary, and equals the permutation average;
* `wordSymmetricSubspace` is its range, equivalently the subspace of vectors
  invariant under all tensor-factor permutations;
* its trace is the number of tensor-power type profiles,
  `Nat.choose (n + r - 1) n` for `r > 0`, and is bounded by `(n+1)^r`;
* the Schur-lemma statement that any collective-unitary invariant operator
  acts by a scalar on the symmetric sector.
-/

open scoped BigOperators ComplexOrder MatrixOrder Kronecker

open QIT

namespace Decoupling.Representation

noncomputable section

universe u

theorem matReindex_star {ι κ : Type u} (e : ι ≃ κ) (M : CMatrix ι) :
    WireFam.matReindex e (star M) = star (WireFam.matReindex e M) := by
  rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
    WireFam.matReindex_conjTranspose]

theorem matReindex_sum {ι κ : Type u} {β : Type u} (e : ι ≃ κ) (s : Finset β)
    (f : β → CMatrix ι) :
    WireFam.matReindex e (∑ i ∈ s, f i) = ∑ i ∈ s, WireFam.matReindex e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      ext x y
      simp [WireFam.matReindex_apply]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, WireFam.matReindex_add, ih]

/-- The permutation-averaging projector onto symmetric word functions. -/
def wordSymmetricProjector (r n : ℕ) : CMatrix (Fin n → Fin r) :=
  WireFam.matReindex (tensorPowerEquiv (a := Fin r) n)
    (symmetricProjectionMatrix (a := Fin r) n)

theorem matReindex_symm_wordSymmetricProjector (r n : ℕ) :
    WireFam.matReindex (tensorPowerEquiv (a := Fin r) n).symm
        (wordSymmetricProjector r n) =
      symmetricProjectionMatrix (a := Fin r) n := by
  unfold wordSymmetricProjector
  exact WireFam.matReindex_symm_matReindex _ _

theorem wordSymmetricProjector_idempotent (r n : ℕ) :
    wordSymmetricProjector r n * wordSymmetricProjector r n =
      wordSymmetricProjector r n := by
  change WireFam.matReindex (tensorPowerEquiv (a := Fin r) n)
        (symmetricProjectionMatrix (a := Fin r) n) *
      WireFam.matReindex (tensorPowerEquiv (a := Fin r) n)
        (symmetricProjectionMatrix (a := Fin r) n) =
    WireFam.matReindex (tensorPowerEquiv (a := Fin r) n)
      (symmetricProjectionMatrix (a := Fin r) n)
  rw [← WireFam.matReindex_mul, QIT.symmetricProjectionMatrix_idempotent]

theorem wordSymmetricProjector_conjTranspose (r n : ℕ) :
    (wordSymmetricProjector r n).conjTranspose = wordSymmetricProjector r n := by
  change (WireFam.matReindex (tensorPowerEquiv (a := Fin r) n)
      (symmetricProjectionMatrix (a := Fin r) n)).conjTranspose =
    WireFam.matReindex (tensorPowerEquiv (a := Fin r) n)
      (symmetricProjectionMatrix (a := Fin r) n)
  rw [← WireFam.matReindex_conjTranspose, QIT.symmetricProjectionMatrix_conjTranspose]

theorem permMatrix_mul_wordSymmetricProjector (r n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    permMatrix (α := Fin r) n σ * wordSymmetricProjector r n =
      wordSymmetricProjector r n := by
  have hperm : permMatrix (α := Fin r) n σ =
      WireFam.matReindex (tensorPowerEquiv (a := Fin r) n)
        (permutationMatrix (a := Fin r) n σ⁻¹) := by
    rw [matReindex_tensorPowerEquiv_permutationMatrix]
    simp
  rw [hperm]
  change WireFam.matReindex (tensorPowerEquiv (a := Fin r) n)
        (permutationMatrix (a := Fin r) n σ⁻¹) *
      WireFam.matReindex (tensorPowerEquiv (a := Fin r) n)
        (symmetricProjectionMatrix (a := Fin r) n) =
    WireFam.matReindex (tensorPowerEquiv (a := Fin r) n)
      (symmetricProjectionMatrix (a := Fin r) n)
  rw [← WireFam.matReindex_mul, QIT.permutationMatrix_mul_symmetricProjectionMatrix]

theorem wordSymmetricProjector_mul_permMatrix (r n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    wordSymmetricProjector r n * permMatrix (α := Fin r) n σ =
      wordSymmetricProjector r n := by
  have hperm : permMatrix (α := Fin r) n σ =
      WireFam.matReindex (tensorPowerEquiv (a := Fin r) n)
        (permutationMatrix (a := Fin r) n σ⁻¹) := by
    rw [matReindex_tensorPowerEquiv_permutationMatrix]
    simp
  rw [hperm]
  change WireFam.matReindex (tensorPowerEquiv (a := Fin r) n)
        (symmetricProjectionMatrix (a := Fin r) n) *
      WireFam.matReindex (tensorPowerEquiv (a := Fin r) n)
        (permutationMatrix (a := Fin r) n σ⁻¹) =
    WireFam.matReindex (tensorPowerEquiv (a := Fin r) n)
      (symmetricProjectionMatrix (a := Fin r) n)
  rw [← WireFam.matReindex_mul, QIT.symmetricProjectionMatrix_mul_permutationMatrix]

theorem wordSymmetricProjector_mul_diagUnitaryMatrix (r n : ℕ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    wordSymmetricProjector r n * diagUnitaryMatrix r n U =
      diagUnitaryMatrix r n U * wordSymmetricProjector r n := by
  have hdiag : diagUnitaryMatrix r n U =
      WireFam.matReindex (tensorPowerEquiv (a := Fin r) n)
        (unitaryTensorPowerMatrix (a := Fin r) U n :
          CMatrix (TensorPower (Fin r) n)) :=
    (matReindex_unitaryTensorPowerMatrix_eq_diagUnitaryMatrix r n U).symm
  rw [hdiag]
  change WireFam.matReindex (tensorPowerEquiv (a := Fin r) n)
        (symmetricProjectionMatrix (a := Fin r) n) *
      WireFam.matReindex (tensorPowerEquiv (a := Fin r) n)
        (unitaryTensorPowerMatrix (a := Fin r) U n :
          CMatrix (TensorPower (Fin r) n)) =
    WireFam.matReindex (tensorPowerEquiv (a := Fin r) n)
        (unitaryTensorPowerMatrix (a := Fin r) U n :
          CMatrix (TensorPower (Fin r) n)) *
      WireFam.matReindex (tensorPowerEquiv (a := Fin r) n)
        (symmetricProjectionMatrix (a := Fin r) n)
  rw [← WireFam.matReindex_mul, ← WireFam.matReindex_mul,
    QIT.symmetricProjectionMatrix_mul_unitaryTensorPowerMatrix]

theorem wordSymmetricProjector_eq_perm_average (r n : ℕ) :
    wordSymmetricProjector r n =
      ((Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹) •
        ∑ σ : Equiv.Perm (Fin n), permMatrix (α := Fin r) n σ⁻¹ := by
  change WireFam.matReindex (tensorPowerEquiv (a := Fin r) n)
      (symmetricProjectionMatrix (a := Fin r) n) = _
  rw [QIT.symmetricProjectionMatrix_eq_perm_average]
  rw [matReindex_smul, matReindex_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [matReindex_tensorPowerEquiv_permutationMatrix]

theorem wordSymmetricProjector_eq_perm_average' (r n : ℕ) :
    wordSymmetricProjector r n =
      ((Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹) •
        ∑ σ : Equiv.Perm (Fin n), permMatrix (α := Fin r) n σ := by
  rw [wordSymmetricProjector_eq_perm_average]
  congr 1
  refine Fintype.sum_equiv
    { toFun := fun σ : Equiv.Perm (Fin n) => σ⁻¹
      invFun := fun σ : Equiv.Perm (Fin n) => σ⁻¹
      left_inv := fun σ => inv_inv σ
      right_inv := fun σ => inv_inv σ }
    (fun σ : Equiv.Perm (Fin n) => permMatrix (α := Fin r) n σ⁻¹)
    (fun σ : Equiv.Perm (Fin n) => permMatrix (α := Fin r) n σ) ?_
  intro σ
  rfl

/-- The symmetric subspace of word functions. -/
def wordSymmetricSubspace (r n : ℕ) : Submodule ℂ (WordSpace r n) :=
  LinearMap.range (wordSymmetricProjector r n).mulVecLin

theorem finiteDimensional_wordSymmetricSubspace (r n : ℕ) :
    FiniteDimensional ℂ (wordSymmetricSubspace r n) :=
  Submodule.finiteDimensional_of_le (le_top)

theorem mem_wordSymmetricSubspace_iff {r n : ℕ} {f : WordSpace r n} :
    f ∈ wordSymmetricSubspace r n ↔ (wordSymmetricProjector r n).mulVec f = f := by
  constructor
  · rintro ⟨g, rfl⟩
    simp only [Matrix.mulVecLin_apply]
    rw [Matrix.mulVec_mulVec, wordSymmetricProjector_idempotent]
  · intro h
    refine ⟨f, ?_⟩
    simpa [Matrix.mulVecLin_apply] using h

theorem mem_wordSymmetricSubspace_iff_perm_invariant {r n : ℕ} {f : WordSpace r n} :
    f ∈ wordSymmetricSubspace r n ↔
      ∀ σ : Equiv.Perm (Fin n), (permMatrix (α := Fin r) n σ).mulVec f = f := by
  constructor
  · intro hf σ
    rw [mem_wordSymmetricSubspace_iff] at hf
    calc
      (permMatrix (α := Fin r) n σ).mulVec f
          = (permMatrix (α := Fin r) n σ).mulVec
              ((wordSymmetricProjector r n).mulVec f) := by rw [hf]
      _ = ((permMatrix (α := Fin r) n σ) * wordSymmetricProjector r n).mulVec f := by
            rw [Matrix.mulVec_mulVec]
      _ = (wordSymmetricProjector r n).mulVec f := by
            rw [permMatrix_mul_wordSymmetricProjector]
      _ = f := hf
  · intro hf
    rw [mem_wordSymmetricSubspace_iff, wordSymmetricProjector_eq_perm_average']
    ext x
    have hsum : (∑ σ : Equiv.Perm (Fin n), permMatrix (α := Fin r) n σ).mulVec f =
        ∑ σ : Equiv.Perm (Fin n), f := by
      ext y
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul,
        Finset.sum_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun σ _ => by
        have hσ := congrFun (hf σ) y
        simpa [Matrix.mulVec, dotProduct] using hσ)
    rw [Matrix.smul_mulVec, hsum]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card (Equiv.Perm (Fin n)) : ℂ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Equiv.Perm (Fin n)) ≠ 0)
    field_simp [hc]

theorem wordSymmetricProjector_trace_eq_profile_card (r n : ℕ) :
    (wordSymmetricProjector r n).trace =
      (Fintype.card (TensorPowerProfile (Fin r) n) : ℂ) := by
  change (WireFam.matReindex (tensorPowerEquiv (a := Fin r) n)
      (symmetricProjectionMatrix (a := Fin r) n)).trace = _
  rw [WireFam.matReindex_trace, QIT.symmetricProjectionMatrix_trace_eq_profile_card]

theorem wordSymmetricProjector_trace_eq_choose (r n : ℕ) (hr : 0 < r) :
    (wordSymmetricProjector r n).trace = (Nat.choose (n + r - 1) n : ℂ) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [wordSymmetricProjector_trace_eq_profile_card,
    QIT.tensorPowerProfile_card_eq_choose (a := Fin r) n]
  simp

theorem wordSymmetricProjector_trace_re_le_pow_succ (r n : ℕ) :
    ((wordSymmetricProjector r n).trace).re ≤ ((n + 1) ^ r : ℝ) := by
  change ((WireFam.matReindex (tensorPowerEquiv (a := Fin r) n)
      (symmetricProjectionMatrix (a := Fin r) n)).trace).re ≤ _
  rw [WireFam.matReindex_trace]
  have h := QIT.symmetricProjectionMatrix_trace_re_le_pow_succ (a := Fin r) n
  simpa using h

/-- Schur's lemma on the symmetric sector: every collective-unitary invariant
operator acts by a scalar on the symmetric subspace. -/
theorem wordSymmetricProjector_schur (r n : ℕ) [Nonempty (Fin r)]
    (B : CMatrix (Fin n → Fin r))
    (hinv : ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
      diagUnitaryMatrix r n U * B * star (diagUnitaryMatrix r n U) = B) :
    ∃ lam : ℂ,
      B * wordSymmetricProjector r n = lam • wordSymmetricProjector r n := by
  let e : TensorPower (Fin r) n ≃ (Fin n → Fin r) := tensorPowerEquiv (a := Fin r) n
  let A : CMatrix (TensorPower (Fin r) n) := WireFam.matReindex e.symm B
  have hdiag_symm : ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
      WireFam.matReindex e.symm (diagUnitaryMatrix r n U) =
        (unitaryTensorPowerMatrix (a := Fin r) U n :
          CMatrix (TensorPower (Fin r) n)) := by
    intro U
    rw [← matReindex_unitaryTensorPowerMatrix_eq_diagUnitaryMatrix r n U]
    exact WireFam.matReindex_symm_matReindex e _
  have hA : ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
      (unitaryTensorPowerMatrix (a := Fin r) U n :
          CMatrix (TensorPower (Fin r) n)) * A *
        star (unitaryTensorPowerMatrix (a := Fin r) U n :
          CMatrix (TensorPower (Fin r) n)) = A := by
    intro U
    have hstar_symm :
        WireFam.matReindex e.symm (star (diagUnitaryMatrix r n U)) =
          star (unitaryTensorPowerMatrix (a := Fin r) U n :
            CMatrix (TensorPower (Fin r) n)) := by
      rw [matReindex_star, hdiag_symm U]
    have h := congrArg (WireFam.matReindex e.symm) (hinv U)
    simp only [WireFam.matReindex_mul] at h
    simp only [hdiag_symm U, hstar_symm] at h
    simpa [A] using h
  obtain ⟨lam, hlam⟩ :=
    QIT.unitaryInvariant_mul_symmetricProjectionMatrix_eq_smul (a := Fin r) (n := n) A hA
  refine ⟨lam, ?_⟩
  have h' := congrArg (WireFam.matReindex e) hlam
  rw [WireFam.matReindex_mul, matReindex_smul] at h'
  have hA_eq : WireFam.matReindex e A = B := by
    dsimp [A]
    exact WireFam.matReindex_matReindex_symm e B
  simpa [wordSymmetricProjector, hA_eq] using h'

end

end Decoupling.Representation
