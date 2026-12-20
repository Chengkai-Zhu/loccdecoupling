import Decoupling.Representation.GeneralStructure

/-!
# The sign isotypic sector in every tensor degree

The permutation-averaging projector weighted by the sign character of
`Equiv.Perm (Fin n)`:

* `wordAlternatingProjector` is idempotent, Hermitian, commutes with all
  collective unitaries, and is contained in `permutationSpan`;
* `alternatingSector` is its range; permutation operators act on it by the
  sign character `σ ↦ sign(σ)`;
* `wordAlternatingProjector` is orthogonal to the symmetric projector
  `wordSymmetricProjector` when `n ≥ 2`, so the trivial and sign sectors are
  disjoint isotypic pieces.
-/

open scoped BigOperators ComplexOrder MatrixOrder Kronecker

open QIT

namespace Decoupling.Representation

noncomputable section

universe u

/-- The sign character of a permutation, as a complex number `±1`. -/
def permSign (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℂ :=
  (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)

@[simp]
theorem permSign_one (n : ℕ) : permSign n 1 = 1 := by
  simp [permSign]

@[simp]
theorem permSign_mul (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    permSign n (σ * τ) = permSign n σ * permSign n τ := by
  unfold permSign
  rw [map_mul]
  simp [Units.val_mul]

@[simp]
theorem permSign_inv (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permSign n σ⁻¹ = permSign n σ := by
  unfold permSign
  rw [map_inv]
  simp

@[simp]
theorem star_permSign (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    star (permSign n σ) = permSign n σ := by
  unfold permSign
  simp

theorem permSign_sq (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permSign n σ * permSign n σ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
    simp [permSign, h]

/-- The sum of the sign character over `S_n` vanishes for `n ≥ 2`. -/
theorem sum_permSign_eq_zero (n : ℕ) (hn : 2 ≤ n) :
    ∑ σ : Equiv.Perm (Fin n), permSign n σ = 0 := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  have h01 : z0 ≠ z1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [z0, z1] at hv
  let τ : Equiv.Perm (Fin n) := Equiv.swap z0 z1
  have hτ : permSign n τ = -1 := by
    unfold permSign
    rw [show Equiv.Perm.sign τ = -1 from Equiv.Perm.sign_swap h01]
    norm_num
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun σ => τ * σ
      invFun := fun σ => τ⁻¹ * σ
      left_inv := fun σ => by simp
      right_inv := fun σ => by simp }
  have hsum : (∑ σ : Equiv.Perm (Fin n), permSign n (τ * σ)) =
      ∑ σ : Equiv.Perm (Fin n), permSign n σ := by
    refine Fintype.sum_equiv e
      (fun σ : Equiv.Perm (Fin n) => permSign n (τ * σ))
      (fun σ : Equiv.Perm (Fin n) => permSign n σ) ?_
    intro σ
    rfl
  have hstep : (∑ σ : Equiv.Perm (Fin n), permSign n (τ * σ)) =
      - (∑ σ : Equiv.Perm (Fin n), permSign n σ) := by
    calc
      (∑ σ : Equiv.Perm (Fin n), permSign n (τ * σ))
          = ∑ σ : Equiv.Perm (Fin n), permSign n τ * permSign n σ := by
            refine Finset.sum_congr rfl ?_
            intro σ _
            rw [permSign_mul]
      _ = permSign n τ * ∑ σ : Equiv.Perm (Fin n), permSign n σ := by
            rw [Finset.mul_sum]
      _ = - (∑ σ : Equiv.Perm (Fin n), permSign n σ) := by
            rw [hτ]
            simp
  have hS : (∑ σ : Equiv.Perm (Fin n), permSign n σ) =
      - (∑ σ : Equiv.Perm (Fin n), permSign n σ) := by
    calc
      (∑ σ : Equiv.Perm (Fin n), permSign n σ)
          = ∑ σ : Equiv.Perm (Fin n), permSign n (τ * σ) := hsum.symm
      _ = - (∑ σ : Equiv.Perm (Fin n), permSign n σ) := hstep
  have h2 : (2 : ℂ) * (∑ σ : Equiv.Perm (Fin n), permSign n σ) = 0 := by
    rw [two_mul]
    nth_rewrite 2 [hS]
    simp
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- The unnormalized sign-weighted permutation sum. -/
def altSignSumMatrix (r n : ℕ) : CMatrix (Fin n → Fin r) :=
  ∑ σ : Equiv.Perm (Fin n), permSign n σ • permMatrix (α := Fin r) n σ

/-- The sign-sector projector on word functions. -/
def wordAlternatingProjector (r n : ℕ) : CMatrix (Fin n → Fin r) :=
  ((Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹) • altSignSumMatrix r n

theorem permMatrix_mul_altSignSumMatrix (r n : ℕ) (τ : Equiv.Perm (Fin n)) :
    permMatrix (α := Fin r) n τ * altSignSumMatrix r n =
      permSign n τ • altSignSumMatrix r n := by
  unfold altSignSumMatrix
  rw [Matrix.mul_sum]
  simp_rw [Matrix.mul_smul, ← permMatrix_mul]
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun σ => τ * σ
      invFun := fun σ => τ⁻¹ * σ
      left_inv := fun σ => by simp
      right_inv := fun σ => by simp }
  calc
    (∑ σ : Equiv.Perm (Fin n),
        permSign n σ • permMatrix (α := Fin r) n (τ * σ))
        = ∑ u : Equiv.Perm (Fin n),
            permSign n (τ⁻¹ * u) • permMatrix (α := Fin r) n u := by
          refine Fintype.sum_equiv e
            (fun σ : Equiv.Perm (Fin n) =>
              permSign n σ • permMatrix (α := Fin r) n (τ * σ))
            (fun u : Equiv.Perm (Fin n) =>
              permSign n (τ⁻¹ * u) • permMatrix (α := Fin r) n u) ?_
          intro σ
          have h : τ⁻¹ * (τ * σ) = σ := by simp [← mul_assoc]
          simp [e, h]
    _ = ∑ u : Equiv.Perm (Fin n),
            (permSign n τ * permSign n u) • permMatrix (α := Fin r) n u := by
          refine Finset.sum_congr rfl ?_
          intro u _
          rw [permSign_mul, permSign_inv]
    _ = permSign n τ • ∑ u : Equiv.Perm (Fin n),
            permSign n u • permMatrix (α := Fin r) n u := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl ?_
          intro u _
          rw [smul_smul]

theorem altSignSumMatrix_mul_permMatrix (r n : ℕ) (τ : Equiv.Perm (Fin n)) :
    altSignSumMatrix r n * permMatrix (α := Fin r) n τ =
      permSign n τ • altSignSumMatrix r n := by
  unfold altSignSumMatrix
  rw [Matrix.sum_mul]
  simp_rw [Matrix.smul_mul, ← permMatrix_mul]
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun σ => σ * τ
      invFun := fun σ => σ * τ⁻¹
      left_inv := fun σ => by simp
      right_inv := fun σ => by simp }
  calc
    (∑ σ : Equiv.Perm (Fin n),
        permSign n σ • permMatrix (α := Fin r) n (σ * τ))
        = ∑ u : Equiv.Perm (Fin n),
            permSign n (u * τ⁻¹) • permMatrix (α := Fin r) n u := by
          refine Fintype.sum_equiv e
            (fun σ : Equiv.Perm (Fin n) =>
              permSign n σ • permMatrix (α := Fin r) n (σ * τ))
            (fun u : Equiv.Perm (Fin n) =>
              permSign n (u * τ⁻¹) • permMatrix (α := Fin r) n u) ?_
          intro σ
          have h : σ * τ * τ⁻¹ = σ := by simp
          simp [e, h]
    _ = ∑ u : Equiv.Perm (Fin n),
            (permSign n τ * permSign n u) • permMatrix (α := Fin r) n u := by
          refine Finset.sum_congr rfl ?_
          intro u _
          rw [permSign_mul, permSign_inv, mul_comm]
    _ = permSign n τ • ∑ u : Equiv.Perm (Fin n),
            permSign n u • permMatrix (α := Fin r) n u := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl ?_
          intro u _
          rw [smul_smul]

theorem permMatrix_mul_wordAlternatingProjector (r n : ℕ)
    (τ : Equiv.Perm (Fin n)) :
    permMatrix (α := Fin r) n τ * wordAlternatingProjector r n =
      permSign n τ • wordAlternatingProjector r n := by
  unfold wordAlternatingProjector
  rw [Matrix.mul_smul, permMatrix_mul_altSignSumMatrix]
  ext i j
  simp [Matrix.smul_apply]
  ring

theorem wordAlternatingProjector_mul_permMatrix (r n : ℕ)
    (τ : Equiv.Perm (Fin n)) :
    wordAlternatingProjector r n * permMatrix (α := Fin r) n τ =
      permSign n τ • wordAlternatingProjector r n := by
  unfold wordAlternatingProjector
  rw [Matrix.smul_mul, altSignSumMatrix_mul_permMatrix]
  ext i j
  simp [Matrix.smul_apply]
  ring

theorem altSignSumMatrix_mul_self (r n : ℕ) :
    altSignSumMatrix r n * altSignSumMatrix r n =
      (Fintype.card (Equiv.Perm (Fin n)) : ℂ) • altSignSumMatrix r n := by
  calc
    altSignSumMatrix r n * altSignSumMatrix r n
        = altSignSumMatrix r n *
            (∑ σ : Equiv.Perm (Fin n),
              permSign n σ • permMatrix (α := Fin r) n σ) := rfl
    _ = ∑ σ : Equiv.Perm (Fin n),
          altSignSumMatrix r n *
            (permSign n σ • permMatrix (α := Fin r) n σ) := by
          rw [Matrix.mul_sum]
    _ = ∑ σ : Equiv.Perm (Fin n),
          permSign n σ •
            (altSignSumMatrix r n * permMatrix (α := Fin r) n σ) := by
          refine Finset.sum_congr rfl ?_
          intro σ _
          rw [Matrix.mul_smul]
    _ = ∑ σ : Equiv.Perm (Fin n),
          permSign n σ • (permSign n σ • altSignSumMatrix r n) := by
          refine Finset.sum_congr rfl ?_
          intro σ _
          rw [altSignSumMatrix_mul_permMatrix]
    _ = ∑ σ : Equiv.Perm (Fin n),
          (permSign n σ * permSign n σ) • altSignSumMatrix r n := by
          refine Finset.sum_congr rfl ?_
          intro σ _
          rw [smul_smul]
    _ = ∑ _σ : Equiv.Perm (Fin n),
          (1 : ℂ) • altSignSumMatrix r n := by
          refine Finset.sum_congr rfl ?_
          intro σ _
          rw [permSign_sq]
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℂ) • altSignSumMatrix r n := by
          rw [Finset.sum_const, Finset.card_univ]
          ext i j
          simp [Matrix.smul_apply]

theorem wordAlternatingProjector_idempotent (r n : ℕ) :
    wordAlternatingProjector r n * wordAlternatingProjector r n =
      wordAlternatingProjector r n := by
  have hc : (Fintype.card (Equiv.Perm (Fin n)) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero :
      Fintype.card (Equiv.Perm (Fin n)) ≠ 0)
  unfold wordAlternatingProjector
  rw [Matrix.smul_mul, Matrix.mul_smul, altSignSumMatrix_mul_self]
  rw [smul_smul, smul_smul]
  congr 1
  field_simp [hc]

theorem wordAlternatingProjector_conjTranspose (r n : ℕ) :
    (wordAlternatingProjector r n).conjTranspose = wordAlternatingProjector r n := by
  unfold wordAlternatingProjector altSignSumMatrix
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  congr 1
  · simp
  · let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
      { toFun := fun σ => σ⁻¹
        invFun := fun σ => σ⁻¹
        left_inv := fun σ => inv_inv σ
        right_inv := fun σ => inv_inv σ }
    calc
      (∑ σ : Equiv.Perm (Fin n),
          (permSign n σ • permMatrix (α := Fin r) n σ).conjTranspose)
          = ∑ σ : Equiv.Perm (Fin n),
              star (permSign n σ) • permMatrix (α := Fin r) n σ⁻¹ := by
            refine Finset.sum_congr rfl ?_
            intro σ _
            rw [Matrix.conjTranspose_smul, permMatrix_conjTranspose, star_permSign]
      _ = ∑ u : Equiv.Perm (Fin n),
              permSign n u • permMatrix (α := Fin r) n u := by
            refine Fintype.sum_equiv e
              (fun σ : Equiv.Perm (Fin n) =>
                star (permSign n σ) • permMatrix (α := Fin r) n σ⁻¹)
              (fun u : Equiv.Perm (Fin n) =>
                permSign n u • permMatrix (α := Fin r) n u) ?_
            intro σ
            dsimp [e]
            change star (permSign n σ) • permMatrix (α := Fin r) n σ⁻¹ =
              permSign n (σ⁻¹) • permMatrix (α := Fin r) n σ⁻¹
            rw [star_permSign, permSign_inv]

theorem wordAlternatingProjector_mem_permutationSpan (r n : ℕ) :
    wordAlternatingProjector r n ∈ permutationSpan (Fin r) n := by
  unfold wordAlternatingProjector altSignSumMatrix
  refine Submodule.smul_mem _ _ ?_
  refine Submodule.sum_mem _ ?_
  intro σ _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)

theorem diagUnitaryMatrix_commute_altSignSumMatrix (r n : ℕ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    diagUnitaryMatrix r n U * altSignSumMatrix r n =
      altSignSumMatrix r n * diagUnitaryMatrix r n U := by
  unfold altSignSumMatrix
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [Matrix.mul_smul, Matrix.smul_mul,
    diagUnitaryMatrix_commute_permMatrix r n U σ]

theorem diagUnitaryMatrix_commute_wordAlternatingProjector (r n : ℕ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    diagUnitaryMatrix r n U * wordAlternatingProjector r n =
      wordAlternatingProjector r n * diagUnitaryMatrix r n U := by
  unfold wordAlternatingProjector
  rw [Matrix.mul_smul, Matrix.smul_mul, diagUnitaryMatrix_commute_altSignSumMatrix]

theorem wordSymmetricProjector_mul_wordAlternatingProjector_eq_zero (r n : ℕ)
    (hn : 2 ≤ n) :
    wordSymmetricProjector r n * wordAlternatingProjector r n = 0 := by
  rw [wordSymmetricProjector_eq_perm_average']
  have hsum : (∑ σ : Equiv.Perm (Fin n), permMatrix (α := Fin r) n σ) *
      wordAlternatingProjector r n = 0 := by
    rw [Matrix.sum_mul]
    simp_rw [permMatrix_mul_wordAlternatingProjector]
    rw [← Finset.sum_smul, sum_permSign_eq_zero n hn, zero_smul]
  rw [Matrix.smul_mul, hsum, smul_zero]

theorem wordAlternatingProjector_mul_wordSymmetricProjector_eq_zero (r n : ℕ)
    (hn : 2 ≤ n) :
    wordAlternatingProjector r n * wordSymmetricProjector r n = 0 := by
  rw [wordSymmetricProjector_eq_perm_average']
  have hsum : wordAlternatingProjector r n *
      (∑ σ : Equiv.Perm (Fin n), permMatrix (α := Fin r) n σ) = 0 := by
    rw [Matrix.mul_sum]
    simp_rw [wordAlternatingProjector_mul_permMatrix]
    rw [← Finset.sum_smul, sum_permSign_eq_zero n hn, zero_smul]
  rw [Matrix.mul_smul, hsum, smul_zero]

/-- The sign isotypic (alternating) sector of the word Hilbert space. -/
def alternatingSector (r n : ℕ) : Submodule ℂ (WordSpace r n) :=
  LinearMap.range (wordAlternatingProjector r n).mulVecLin

theorem finiteDimensional_alternatingSector (r n : ℕ) :
    FiniteDimensional ℂ (alternatingSector r n) :=
  Submodule.finiteDimensional_of_le (le_top)

theorem mem_alternatingSector_iff {r n : ℕ} {f : WordSpace r n} :
    f ∈ alternatingSector r n ↔ (wordAlternatingProjector r n).mulVec f = f := by
  constructor
  · rintro ⟨g, rfl⟩
    simp only [Matrix.mulVecLin_apply]
    rw [Matrix.mulVec_mulVec, wordAlternatingProjector_idempotent]
  · intro h
    refine ⟨f, ?_⟩
    simpa [Matrix.mulVecLin_apply] using h

theorem permMatrix_mulVec_of_mem_alternatingSector (r n : ℕ)
    (σ : Equiv.Perm (Fin n)) {f : WordSpace r n}
    (hf : f ∈ alternatingSector r n) :
    (permMatrix (α := Fin r) n σ).mulVec f = permSign n σ • f := by
  rw [mem_alternatingSector_iff] at hf
  calc
    (permMatrix (α := Fin r) n σ).mulVec f
        = (permMatrix (α := Fin r) n σ).mulVec
            ((wordAlternatingProjector r n).mulVec f) := by rw [hf]
    _ = ((permMatrix (α := Fin r) n σ) * wordAlternatingProjector r n).mulVec f := by
          rw [Matrix.mulVec_mulVec]
    _ = (permSign n σ • wordAlternatingProjector r n).mulVec f := by
          rw [permMatrix_mul_wordAlternatingProjector]
    _ = permSign n σ • ((wordAlternatingProjector r n).mulVec f) := by
          rw [Matrix.smul_mulVec]
    _ = permSign n σ • f := by rw [hf]

theorem diagUnitaryMatrix_mulVec_mem_alternatingSector (r n : ℕ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) {f : WordSpace r n}
    (hf : f ∈ alternatingSector r n) :
    (diagUnitaryMatrix r n U).mulVec f ∈ alternatingSector r n := by
  rw [mem_alternatingSector_iff] at hf ⊢
  calc
    (wordAlternatingProjector r n).mulVec ((diagUnitaryMatrix r n U).mulVec f)
        = ((wordAlternatingProjector r n) * (diagUnitaryMatrix r n U)).mulVec f := by
          rw [Matrix.mulVec_mulVec]
    _ = ((diagUnitaryMatrix r n U) * (wordAlternatingProjector r n)).mulVec f := by
          rw [← diagUnitaryMatrix_commute_wordAlternatingProjector r n U]
    _ = (diagUnitaryMatrix r n U).mulVec ((wordAlternatingProjector r n).mulVec f) := by
          rw [Matrix.mulVec_mulVec]
    _ = (diagUnitaryMatrix r n U).mulVec f := by rw [hf]

theorem wordSymmetricSubspace_inf_alternatingSector_eq_bot (r n : ℕ) (hn : 2 ≤ n) :
    wordSymmetricSubspace r n ⊓ alternatingSector r n = ⊥ := by
  apply Submodule.ext
  intro f
  rw [Submodule.mem_bot]
  constructor
  · intro hf
    rw [Submodule.mem_inf] at hf
    obtain ⟨hs, ha⟩ := hf
    rw [mem_wordSymmetricSubspace_iff] at hs
    rw [mem_alternatingSector_iff] at ha
    calc
      f = (wordSymmetricProjector r n).mulVec f := hs.symm
      _ = (wordSymmetricProjector r n).mulVec
            ((wordAlternatingProjector r n).mulVec f) := by rw [ha]
      _ = ((wordSymmetricProjector r n) * (wordAlternatingProjector r n)).mulVec f := by
            rw [Matrix.mulVec_mulVec]
      _ = 0 := by
            rw [wordSymmetricProjector_mul_wordAlternatingProjector_eq_zero r n hn,
              Matrix.zero_mulVec]
  · intro hf
    rw [hf]
    simp

end

end Decoupling.Representation
