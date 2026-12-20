import Decoupling.Representation.SymmetricSector

/-!
# General-degree structural facts about the unitary commutant

* Invariance/conjugation form of membership in `unitaryCommutant`.
* Vanishing of matrix entries of `unitaryCommutant` between different
  tensor-power type profiles, transported from QIT's profile-class lemmas.
* Preservation of the symmetric subspace by the unitary commutant and the
  Schur scalar action on that subspace.
* The stars-and-bars profile count bound
  `#profiles ≤ (n+1)^(r-1)` for `r > 0`, matching the diagram-count scaling
  in Eq. `sm:eq:shuffleinfo`.
-/

open scoped BigOperators ComplexOrder MatrixOrder Kronecker

open QIT

namespace Decoupling.Representation

noncomputable section

universe u

theorem matReindex_symm_diagUnitaryMatrix_eq_unitaryTensorPowerMatrix (r n : ℕ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    WireFam.matReindex (tensorPowerEquiv (a := Fin r) n).symm
        (diagUnitaryMatrix r n U) =
      (unitaryTensorPowerMatrix (a := Fin r) U n :
        CMatrix (TensorPower (Fin r) n)) := by
  rw [← matReindex_unitaryTensorPowerMatrix_eq_diagUnitaryMatrix r n U]
  exact WireFam.matReindex_symm_matReindex _ _

/-- Membership in the unitary commutant implies invariance under all
conjugations by collective unitaries. -/
theorem unitaryCommutant_invariance (r n : ℕ) {B : CMatrix (Fin n → Fin r)}
    (hB : B ∈ unitaryCommutant r n) :
    ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
      diagUnitaryMatrix r n U * B * star (diagUnitaryMatrix r n U) = B := by
  intro U
  have hcomm := (mem_unitaryCommutant_iff r n).mp hB U
  calc
    diagUnitaryMatrix r n U * B * star (diagUnitaryMatrix r n U)
        = (B * diagUnitaryMatrix r n U) * star (diagUnitaryMatrix r n U) := by
          rw [hcomm]
    _ = B * (diagUnitaryMatrix r n U * star (diagUnitaryMatrix r n U)) := by
          rw [mul_assoc]
    _ = B := by rw [diagUnitaryMatrix_mul_star_self, mul_one]

/-- The type profile of a word: the multiplicity of each letter. -/
def wordProfile (r n : ℕ) (x : Fin n → Fin r) (z : Fin r) : ℕ :=
  Fintype.card {i : Fin n // x i = z}

theorem tensorPowerTypeProfile_tensorPowerEquiv_symm (r n : ℕ)
    (x : Fin n → Fin r) (z : Fin r) :
    tensorPowerTypeProfile (a := Fin r) n
        ((tensorPowerEquiv (a := Fin r) n).symm x) z =
      wordProfile r n x z := by
  unfold tensorPowerTypeProfile wordProfile
  rw [show tensorPowerEquiv (a := Fin r) n
      ((tensorPowerEquiv (a := Fin r) n).symm x) = x from
    Equiv.apply_symm_apply (tensorPowerEquiv (a := Fin r) n) x]

/-- A unitary-invariant operator has zero entries between words of different
type profile. -/
theorem unitaryCommutant_entry_eq_zero_of_wordProfile_ne (r n : ℕ)
    {B : CMatrix (Fin n → Fin r)} (hB : B ∈ unitaryCommutant r n)
    {x y : Fin n → Fin r} (hxy : wordProfile r n x ≠ wordProfile r n y) :
    B x y = 0 := by
  let e : TensorPower (Fin r) n ≃ (Fin n → Fin r) := tensorPowerEquiv (a := Fin r) n
  let A : CMatrix (TensorPower (Fin r) n) := WireFam.matReindex e.symm B
  have hA : ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
      (unitaryTensorPowerMatrix (a := Fin r) U n :
          CMatrix (TensorPower (Fin r) n)) * A *
        star (unitaryTensorPowerMatrix (a := Fin r) U n :
          CMatrix (TensorPower (Fin r) n)) = A := by
    intro U
    have hdiag := matReindex_symm_diagUnitaryMatrix_eq_unitaryTensorPowerMatrix r n U
    have hstar :
        WireFam.matReindex e.symm (star (diagUnitaryMatrix r n U)) =
          star (unitaryTensorPowerMatrix (a := Fin r) U n :
            CMatrix (TensorPower (Fin r) n)) := by
      rw [matReindex_star, hdiag]
    have h := congrArg (WireFam.matReindex e.symm)
      (unitaryCommutant_invariance r n hB U)
    simp only [WireFam.matReindex_mul] at h
    dsimp only [e] at h hstar
    rw [hdiag, hstar] at h
    simpa [A] using h
  have hxy' : tensorPowerTypeProfile (a := Fin r) n (e.symm x) ≠
      tensorPowerTypeProfile (a := Fin r) n (e.symm y) := by
    intro h
    apply hxy
    funext z
    rw [← tensorPowerTypeProfile_tensorPowerEquiv_symm r n x z,
      ← tensorPowerTypeProfile_tensorPowerEquiv_symm r n y z]
    exact congrFun h z
  have hzero := QIT.unitaryInvariant_matrix_entry_eq_zero_of_typeProfile_ne
    (a := Fin r) A hA hxy'
  simpa [A, WireFam.matReindex_apply] using hzero

/-- A unitary-commutant operator preserves every type-profile subspace. -/
theorem unitaryCommutant_mulVec_eq_zero_of_wordProfile_ne (r n : ℕ)
    {B : CMatrix (Fin n → Fin r)} (hB : B ∈ unitaryCommutant r n)
    {f : WordSpace r n} {p : Fin r → ℕ}
    (hf : ∀ y : Fin n → Fin r, wordProfile r n y ≠ p → f y = 0)
    {x : Fin n → Fin r} (hx : wordProfile r n x ≠ p) :
    (B.mulVec f) x = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero ?_
  intro y _
  by_cases hyp : wordProfile r n y = p
  · have hxy : wordProfile r n x ≠ wordProfile r n y := by
      rw [hyp]
      exact hx
    rw [unitaryCommutant_entry_eq_zero_of_wordProfile_ne r n hB hxy, zero_mul]
  · rw [hf y hyp, mul_zero]

/-- A unitary-commutant operator preserves functions supported on a fixed
type profile. -/
theorem unitaryCommutant_preserves_wordProfileSupport (r n : ℕ)
    {B : CMatrix (Fin n → Fin r)} (hB : B ∈ unitaryCommutant r n)
    {f : WordSpace r n} {p : Fin r → ℕ}
    (hf : ∀ y : Fin n → Fin r, wordProfile r n y ≠ p → f y = 0) :
    ∀ x : Fin n → Fin r, wordProfile r n x ≠ p → (B.mulVec f) x = 0 :=
  fun _x hx => unitaryCommutant_mulVec_eq_zero_of_wordProfile_ne r n hB hf hx

/-- A unitary-commutant operator preserves the symmetric subspace. -/
theorem unitaryCommutant_mulVec_mem_wordSymmetricSubspace (r n : ℕ)
    [Nonempty (Fin r)] {B : CMatrix (Fin n → Fin r)}
    (hB : B ∈ unitaryCommutant r n) {f : WordSpace r n}
    (hf : f ∈ wordSymmetricSubspace r n) :
    B.mulVec f ∈ wordSymmetricSubspace r n := by
  obtain ⟨lam, hlam⟩ :=
    wordSymmetricProjector_schur r n B (unitaryCommutant_invariance r n hB)
  rw [mem_wordSymmetricSubspace_iff] at hf ⊢
  have hBf : B.mulVec f = lam • f := by
    calc
      B.mulVec f = B.mulVec ((wordSymmetricProjector r n).mulVec f) := by rw [hf]
      _ = (B * wordSymmetricProjector r n).mulVec f := by rw [Matrix.mulVec_mulVec]
      _ = (lam • wordSymmetricProjector r n).mulVec f := by rw [hlam]
      _ = lam • ((wordSymmetricProjector r n).mulVec f) := by rw [Matrix.smul_mulVec]
      _ = lam • f := by rw [hf]
  rw [hBf, Matrix.mulVec_smul, hf]

/-- Collective unitaries preserve the symmetric subspace. -/
theorem diagUnitaryMatrix_mulVec_mem_wordSymmetricSubspace (r n : ℕ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) {f : WordSpace r n}
    (hf : f ∈ wordSymmetricSubspace r n) :
    (diagUnitaryMatrix r n U).mulVec f ∈ wordSymmetricSubspace r n := by
  rw [mem_wordSymmetricSubspace_iff] at hf ⊢
  calc
    (wordSymmetricProjector r n).mulVec ((diagUnitaryMatrix r n U).mulVec f)
        = ((wordSymmetricProjector r n) * (diagUnitaryMatrix r n U)).mulVec f := by
          rw [Matrix.mulVec_mulVec]
    _ = ((diagUnitaryMatrix r n U) * (wordSymmetricProjector r n)).mulVec f := by
          rw [wordSymmetricProjector_mul_diagUnitaryMatrix r n U]
    _ = (diagUnitaryMatrix r n U).mulVec ((wordSymmetricProjector r n).mulVec f) := by
          rw [← Matrix.mulVec_mulVec]
    _ = (diagUnitaryMatrix r n U).mulVec f := by rw [hf]

/-- The Schur-lemma scalar action on the symmetric sector, stated for the
unitary commutant. -/
theorem unitaryCommutant_mul_wordSymmetricProjector_eq_smul (r n : ℕ)
    [Nonempty (Fin r)] {B : CMatrix (Fin n → Fin r)}
    (hB : B ∈ unitaryCommutant r n) :
    ∃ lam : ℂ,
      B * wordSymmetricProjector r n = lam • wordSymmetricProjector r n :=
  wordSymmetricProjector_schur r n B (unitaryCommutant_invariance r n hB)

/-! ## Star-closure of the spans and commutants -/

theorem collectiveUnitarySpan_star_mem {r n : ℕ} {x : CMatrix (Fin n → Fin r)}
    (hx : x ∈ collectiveUnitarySpan r n) :
    star x ∈ collectiveUnitarySpan r n := by
  refine Submodule.span_induction (p := fun z _ => star z ∈ collectiveUnitarySpan r n)
    ?_ ?_ ?_ ?_ hx
  · intro y hy
    rcases hy with ⟨U, rfl⟩
    rw [star_diagUnitaryMatrix]
    exact Submodule.subset_span ⟨U⁻¹, rfl⟩
  · simp
  · intro y z _ _ hy hz
    rw [star_add]
    exact Submodule.add_mem _ hy hz
  · intro c y _ hy
    rw [star_smul]
    exact Submodule.smul_mem _ _ hy

theorem permutationSpan_star_mem {r n : ℕ} {x : CMatrix (Fin n → Fin r)}
    (hx : x ∈ permutationSpan (Fin r) n) :
    star x ∈ permutationSpan (Fin r) n := by
  refine Submodule.span_induction (p := fun z _ => star z ∈ permutationSpan (Fin r) n)
    ?_ ?_ ?_ ?_ hx
  · intro y hy
    rcases hy with ⟨σ, rfl⟩
    rw [Matrix.star_eq_conjTranspose, permMatrix_conjTranspose]
    exact Submodule.subset_span ⟨σ⁻¹, rfl⟩
  · simp
  · intro y z _ _ hy hz
    rw [star_add]
    exact Submodule.add_mem _ hy hz
  · intro c y _ hy
    rw [star_smul]
    exact Submodule.smul_mem _ _ hy

theorem unitaryCommutant_star_mem {r n : ℕ} {x : CMatrix (Fin n → Fin r)}
    (hx : x ∈ unitaryCommutant r n) :
    star x ∈ unitaryCommutant r n := by
  rw [mem_unitaryCommutant_iff] at hx ⊢
  intro U
  have h := congrArg star (hx U⁻¹)
  rw [star_mul, star_mul, star_diagUnitaryMatrix, inv_inv] at h
  exact h.symm

theorem permutationCommutant_star_mem {r n : ℕ} {x : CMatrix (Fin n → Fin r)}
    (hx : x ∈ permutationCommutant (Fin r) n) :
    star x ∈ permutationCommutant (Fin r) n := by
  rw [mem_permutationCommutant_iff] at hx ⊢
  intro σ
  have h := congrArg star (hx σ⁻¹)
  rw [star_mul, star_mul] at h
  have hstar : star (permMatrix (α := Fin r) n σ⁻¹) =
      permMatrix (α := Fin r) n σ := by
    rw [Matrix.star_eq_conjTranspose, permMatrix_conjTranspose, inv_inv]
  rw [hstar] at h
  exact h.symm

/-! ## Profile count bounds -/

theorem tensorPowerProfile_card_le_pow_pred (r n : ℕ) (hr : 0 < r) :
    Fintype.card (TensorPowerProfile (Fin r) n) ≤ (n + 1) ^ (r - 1) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [QIT.tensorPowerProfile_card_eq_choose (a := Fin r) n]
  simp only [Fintype.card_fin]
  have hsub : n + r - 1 = n + (r - 1) := by omega
  rw [hsub, Nat.choose_symm_add]
  exact Nat.choose_add_le_add_one_pow n (r - 1)

theorem wordSymmetricProjector_trace_re_le_pow_pred (r n : ℕ) (hr : 0 < r) :
    ((wordSymmetricProjector r n).trace).re ≤ ((n + 1) ^ (r - 1) : ℝ) := by
  rw [wordSymmetricProjector_trace_eq_profile_card]
  have h := tensorPowerProfile_card_le_pow_pred r n hr
  exact_mod_cast h

end

end Decoupling.Representation
