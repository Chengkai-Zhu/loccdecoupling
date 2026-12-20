import Decoupling.Representation.DoubleCentralizer
import Decoupling.Representation.SymmetricSector
import Decoupling.Representation.SmallCases
import Decoupling.Representation.GeneralStructure
import Decoupling.Representation.AlternatingSector
import Decoupling.Representation.HighestWeight

open scoped BigOperators ComplexOrder MatrixOrder Kronecker

open QIT

namespace Decoupling.Representation

noncomputable section

example {α : Type} (n : ℕ) :
    permuteWord (α := α) n 1 = 1 := by
  exact permuteWord_one n

example {α : Type} (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    permuteWord (α := α) n (σ * τ) =
      permuteWord (α := α) n σ * permuteWord (α := α) n τ := by
  exact permuteWord_mul n σ τ

example {α : Type} (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permuteWord (α := α) n σ⁻¹ = (permuteWord (α := α) n σ)⁻¹ := by
  exact permuteWord_inv n σ

example {α : Type} (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    permActionLinearMap (α := α) n (σ * τ) =
      permActionLinearMap (α := α) n σ * permActionLinearMap (α := α) n τ := by
  exact permActionLinearMap_mul n σ τ

example {α : Type} [Fintype α] [DecidableEq α] (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    permMatrix (α := α) n (σ * τ) =
      permMatrix (α := α) n σ * permMatrix (α := α) n τ := by
  exact permMatrix_mul n σ τ

example {α : Type} [Fintype α] [DecidableEq α] (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : (Fin n → α) → ℂ) :
    (permMatrix (α := α) n σ).mulVec f = permActionLinearMap (α := α) n σ f := by
  exact permMatrix_mulVec n σ f

example {α : Type} [Fintype α] [DecidableEq α] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permMatrix (α := α) n σ).mulVecLin = permRepresentation α n σ := by
  exact permMatrix_mulVecLin n σ

example {α : Type} [Fintype α] [DecidableEq α] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permMatrix (α := α) n σ).conjTranspose = permMatrix (α := α) n σ⁻¹ := by
  exact permMatrix_conjTranspose n σ

example {α : Type} [Fintype α] [DecidableEq α] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permMatrix (α := α) n σ ∈ Matrix.unitaryGroup (Fin n → α) ℂ := by
  exact permMatrix_mem_unitaryGroup n σ

example {α : Type} (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : TensorPower α n) :
    tensorPowerEquiv (a := α) n (permEquiv (a := α) n σ x) =
      permuteWord (α := α) n σ (tensorPowerEquiv (a := α) n x) := by
  exact tensorPowerEquiv_permEquiv_permuteWord n σ x

example {α : Type} [Fintype α] [DecidableEq α] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    WireFam.matReindex (tensorPowerEquiv (a := α) n)
        (permutationMatrix (a := α) n σ) =
      permMatrix (α := α) n σ⁻¹ := by
  exact matReindex_tensorPowerEquiv_permutationMatrix n σ

example (r n : ℕ) (U V : Matrix.unitaryGroup (Fin r) ℂ) :
    diagUnitaryMatrix r n (U * V) =
      diagUnitaryMatrix r n U * diagUnitaryMatrix r n V := by
  exact diagUnitaryMatrix_mul r n U V

example (r n : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    diagUnitaryMatrix r n U ∈ Matrix.unitaryGroup (Fin n → Fin r) ℂ := by
  exact diagUnitaryMatrix_mem_unitaryGroup r n U

example (r n : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    (diagUnitaryMatrix r n U).conjTranspose = diagUnitaryMatrix r n U⁻¹ := by
  exact diagUnitaryMatrix_conjTranspose r n U

example (r n : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    WireFam.matReindex (tensorPowerEquiv (a := Fin r) n)
        (unitaryTensorPowerMatrix (a := Fin r) U n :
          CMatrix (TensorPower (Fin r) n)) =
      diagUnitaryMatrix r n U := by
  exact matReindex_unitaryTensorPowerMatrix_eq_diagUnitaryMatrix r n U

example (r n : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) (σ : Equiv.Perm (Fin n)) :
    diagUnitaryMatrix r n U * permMatrix (α := Fin r) n σ =
      permMatrix (α := Fin r) n σ * diagUnitaryMatrix r n U := by
  exact diagUnitaryMatrix_commute_permMatrix r n U σ

example (r n : ℕ) (σ : Equiv.Perm (Fin n)) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    (permRepresentation (Fin r) n σ).comp (diagRepresentation r n U) =
      (diagRepresentation r n U).comp (permRepresentation (Fin r) n σ) := by
  exact permRepresentation_comp_diagRepresentation r n σ U

example (r n : ℕ) (B : CMatrix (Fin n → Fin r))
    (hB : ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
      diagUnitaryMatrix r n U * B = B * diagUnitaryMatrix r n U) :
    B ∈ unitaryCommutant r n := by
  exact (mem_unitaryCommutant_iff r n).mpr hB

example (r n : ℕ) (B : CMatrix (Fin n → Fin r))
    (hB : B ∈ permutationCommutant (Fin r) n) :
    ∀ σ : Equiv.Perm (Fin n),
      permMatrix (α := Fin r) n σ * B = B * permMatrix (α := Fin r) n σ := by
  exact (mem_permutationCommutant_iff n).mp hB

example (r n : ℕ) (B : CMatrix (Fin n → Fin r))
    (hB : ∀ σ : Equiv.Perm (Fin n),
      permMatrix (α := Fin r) n σ * B = B * permMatrix (α := Fin r) n σ) :
    B ∈ permutationCommutant (Fin r) n := by
  exact (mem_permutationCommutant_iff n).mpr hB

example (r n : ℕ) :
    collectiveUnitarySpan r n ≤ (permutationCommutant (Fin r) n).toSubmodule := by
  exact collectiveUnitarySpan_le_permutationCommutant r n

example (r n : ℕ) :
    permutationSpan (Fin r) n ≤ (unitaryCommutant r n).toSubmodule := by
  exact permutationSpan_le_unitaryCommutant r n

example (r : ℕ) :
    collectiveUnitarySpan r 1 = ⊤ := by
  exact collectiveUnitarySpan_one_eq_top r

example (r : ℕ) :
    collectiveUnitarySubalgebra r 1 = permutationCommutant (Fin r) 1 := by
  exact collectiveUnitarySubalgebra_one_eq_permutationCommutant r

example (r : ℕ) :
    collectiveUnitarySpan r 1 = (permutationCommutant (Fin r) 1).toSubmodule := by
  exact collectiveUnitarySpan_one_eq_permutationCommutant_toSubmodule r

example (n : ℕ) (A : CMatrix (TensorPower (Fin 2) n))
    (hA : ∀ U : Matrix.unitaryGroup (Fin 2) ℂ,
      (unitaryTensorPowerMatrix U n : CMatrix (TensorPower (Fin 2) n)) * A *
        star (unitaryTensorPowerMatrix U n : CMatrix (TensorPower (Fin 2) n)) = A) :
    unitaryTwirl n A = A := by
  exact unitaryTwirl_eq_self_of_invariant n A hA

example :
    (unitaryCommutant 2 2).toSubmodule = permutationSpan (Fin 2) 2 := by
  exact unitaryCommutant_two_toSubmodule_eq_permutationSpan 2

example :
    unitaryCommutant 2 2 = permutationSubalgebra (Fin 2) 2 := by
  exact unitaryCommutant_two_eq_permutationSubalgebra 2

example (r : ℕ) :
    (symProjector r) * (symProjector r) = symProjector r := by
  exact symProjector_idempotent r

example (r : ℕ) :
    (altProjector r) * (altProjector r) = altProjector r := by
  exact altProjector_idempotent r

example (r : ℕ) :
    (symProjector r).trace = ((r : ℂ) * ((r : ℂ) + 1)) / 2 := by
  exact symProjector_trace r

example (r : ℕ) :
    (altProjector r).trace = ((r : ℂ) * ((r : ℂ) - 1)) / 2 := by
  exact altProjector_trace r

example (r : ℕ) :
    IsCompl (symmetricSector r) (antisymmetricSector r) := by
  exact isCompl_symmetricSector_antisymmetricSector r

example (r : ℕ) {f : WordSpace r 2} (hf : f ∈ symmetricSector r) :
    (wordSwapMatrix r).mulVec f = f := by
  exact wordSwapMatrix_mulVec_of_mem_symmetricSector hf

example (r : ℕ) {f : WordSpace r 2} (hf : f ∈ antisymmetricSector r) :
    (wordSwapMatrix r).mulVec f = -f := by
  exact wordSwapMatrix_mulVec_of_mem_antisymmetricSector hf

example (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) {f : WordSpace r 2}
    (hf : f ∈ symmetricSector r) :
    (diagUnitaryMatrix r 2 U).mulVec f ∈ symmetricSector r := by
  exact diagUnitaryMatrix_mulVec_mem_symmetricSector r U hf

example (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) {f : WordSpace r 2}
    (hf : f ∈ antisymmetricSector r) :
    (diagUnitaryMatrix r 2 U).mulVec f ∈ antisymmetricSector r := by
  exact diagUnitaryMatrix_mulVec_mem_antisymmetricSector r U hf

example (r : ℕ) {B : CMatrix (Fin 2 → Fin r)}
    (hB : B ∈ permutationCommutant (Fin r) 2) :
    B = symProjector r * B * symProjector r +
        altProjector r * B * altProjector r := by
  exact (permutationCommutant_two_block_diagonal_of_mem r hB).1

example (r : ℕ) {B : CMatrix (Fin 2 → Fin r)}
    (hB : B ∈ permutationCommutant (Fin r) 2) :
    symProjector r * B * altProjector r = 0 := by
  exact (permutationCommutant_two_block_diagonal_of_mem r hB).2.1

example (r : ℕ) {B : CMatrix (Fin 2 → Fin r)}
    (hB : B ∈ permutationCommutant (Fin r) 2) :
    altProjector r * B * symProjector r = 0 := by
  exact (permutationCommutant_two_block_diagonal_of_mem r hB).2.2

example (r n : ℕ) :
    wordSymmetricProjector r n =
      ((Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹) •
        ∑ σ : Equiv.Perm (Fin n), permMatrix (α := Fin r) n σ⁻¹ := by
  exact wordSymmetricProjector_eq_perm_average r n

example (r n : ℕ) :
    wordSymmetricProjector r n =
      ((Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹) •
        ∑ σ : Equiv.Perm (Fin n), permMatrix (α := Fin r) n σ := by
  exact wordSymmetricProjector_eq_perm_average' r n

example (r n : ℕ) :
    wordSymmetricProjector r n * wordSymmetricProjector r n =
      wordSymmetricProjector r n := by
  exact wordSymmetricProjector_idempotent r n

example (r n : ℕ) :
    (wordSymmetricProjector r n).conjTranspose = wordSymmetricProjector r n := by
  exact wordSymmetricProjector_conjTranspose r n

example (r n : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    wordSymmetricProjector r n * diagUnitaryMatrix r n U =
      diagUnitaryMatrix r n U * wordSymmetricProjector r n := by
  exact wordSymmetricProjector_mul_diagUnitaryMatrix r n U

example (r n : ℕ) {f : WordSpace r n} :
    f ∈ wordSymmetricSubspace r n ↔
      ∀ σ : Equiv.Perm (Fin n), (permMatrix (α := Fin r) n σ).mulVec f = f := by
  exact mem_wordSymmetricSubspace_iff_perm_invariant

example (r n : ℕ) (hr : 0 < r) :
    (wordSymmetricProjector r n).trace = (Nat.choose (n + r - 1) n : ℂ) := by
  exact wordSymmetricProjector_trace_eq_choose r n hr

example (r n : ℕ) :
    ((wordSymmetricProjector r n).trace).re ≤ ((n + 1) ^ r : ℝ) := by
  exact wordSymmetricProjector_trace_re_le_pow_succ r n

example (n : ℕ) (B : CMatrix (Fin n → Fin 2))
    (hinv : ∀ U : Matrix.unitaryGroup (Fin 2) ℂ,
      diagUnitaryMatrix 2 n U * B * star (diagUnitaryMatrix 2 n U) = B) :
    ∃ lam : ℂ, B * wordSymmetricProjector 2 n = lam • wordSymmetricProjector 2 n := by
  exact wordSymmetricProjector_schur 2 n B hinv

-- Explicit small cases: n = 0, n = 1, n = 2, qubits (`Fin 2`), swap sector.

example (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    diagUnitaryMatrix r 0 U = 1 := by
  exact diagUnitaryMatrix_zero r U

example :
    collectiveUnitarySpan 2 0 = ⊤ := by
  exact collectiveUnitarySpan_zero_eq_top 2

example :
    unitaryCommutant 2 0 = permutationSubalgebra (Fin 2) 0 := by
  exact unitaryCommutant_zero_eq_permutationSubalgebra 2

example :
    collectiveUnitarySubalgebra 2 1 = permutationCommutant (Fin 2) 1 := by
  exact collectiveUnitarySubalgebra_one_eq_permutationCommutant 2

example (n : ℕ) :
    unitaryCommutant 1 n = permutationSubalgebra (Fin 1) n := by
  exact unitaryCommutant_fin_one_eq_permutationSubalgebra n

example (n : ℕ) :
    collectiveUnitarySpan 1 n = (permutationCommutant (Fin 1) n).toSubmodule := by
  exact collectiveUnitarySpan_fin_one_eq_permutationCommutant n

example :
    unitaryCommutant 2 2 = permutationSubalgebra (Fin 2) 2 := by
  exact unitaryCommutant_two_eq_permutationSubalgebra 2

example :
    (unitaryCommutant 2 2).toSubmodule = permutationSpan (Fin 2) 2 := by
  exact unitaryCommutant_two_toSubmodule_eq_permutationSpan 2

example :
    IsCompl (symmetricSector 2) (antisymmetricSector 2) := by
  exact isCompl_symmetricSector_antisymmetricSector 2

example :
    (symProjector 2).trace = 3 := by
  have h := symProjector_trace 2
  norm_num at h ⊢
  exact h

example :
    (altProjector 2).trace = 1 := by
  have h := altProjector_trace 2
  norm_num at h ⊢
  exact h

example (f : WordSpace 2 2) (hf : f ∈ symmetricSector 2) :
    (wordSwapMatrix 2).mulVec f = f := by
  exact wordSwapMatrix_mulVec_of_mem_symmetricSector hf

example (f : WordSpace 2 2) (hf : f ∈ antisymmetricSector 2) :
    (wordSwapMatrix 2).mulVec f = -f := by
  exact wordSwapMatrix_mulVec_of_mem_antisymmetricSector hf

example (B : CMatrix (Fin 2 → Fin 2))
    (hB : B ∈ permutationCommutant (Fin 2) 2) :
    B = symProjector 2 * B * symProjector 2 +
        altProjector 2 * B * altProjector 2 := by
  exact (permutationCommutant_two_block_diagonal_of_mem 2 hB).1

example (σ : Equiv.Perm (Fin 2)) :
    permMatrix (α := Fin 2) 2 (σ * σ⁻¹) = 1 := by
  rw [mul_inv_cancel, permMatrix_one]

-- Permutation invariance tests.

example (r n : ℕ) {f : WordSpace r n} (hf : f ∈ wordSymmetricSubspace r n)
    (σ : Equiv.Perm (Fin n)) :
    (permMatrix (α := Fin r) n σ).mulVec f = f := by
  exact (mem_wordSymmetricSubspace_iff_perm_invariant.mp hf) σ

example {f : WordSpace 2 2} (hf : f ∈ wordSymmetricSubspace 2 2) :
    (wordSwapMatrix 2).mulVec f = f := by
  exact (mem_wordSymmetricSubspace_iff_perm_invariant.mp hf) twoCopySwapPerm

example (r n : ℕ) {f : WordSpace r n} (hf : f ∈ wordSymmetricSubspace r n)
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    (diagUnitaryMatrix r n U).mulVec f ∈ wordSymmetricSubspace r n := by
  exact diagUnitaryMatrix_mulVec_mem_wordSymmetricSubspace r n U hf

-- General-degree structure and alternating-sector tests.

example (r n : ℕ) [Nonempty (Fin r)] {B : CMatrix (Fin n → Fin r)}
    (hB : B ∈ unitaryCommutant r n) :
    ∃ lam : ℂ,
      B * wordSymmetricProjector r n = lam • wordSymmetricProjector r n := by
  exact unitaryCommutant_mul_wordSymmetricProjector_eq_smul r n hB

example :
    Fintype.card (TensorPowerProfile (Fin 2) 3) ≤ (3 + 1) ^ (2 - 1) := by
  exact tensorPowerProfile_card_le_pow_pred 2 3 (by norm_num)

example :
    (wordSymmetricProjector 2 3).trace = (Nat.choose 4 3 : ℂ) := by
  exact wordSymmetricProjector_trace_eq_choose 2 3 (by norm_num)

example :
    wordAlternatingProjector 2 2 * wordAlternatingProjector 2 2 =
      wordAlternatingProjector 2 2 := by
  exact wordAlternatingProjector_idempotent 2 2

example :
    (wordAlternatingProjector 2 2).conjTranspose =
      wordAlternatingProjector 2 2 := by
  exact wordAlternatingProjector_conjTranspose 2 2

example :
    wordSymmetricProjector 2 2 * wordAlternatingProjector 2 2 = 0 := by
  exact wordSymmetricProjector_mul_wordAlternatingProjector_eq_zero 2 2 (by norm_num)

example :
    wordSymmetricProjector 2 2 * wordAlternatingProjector 2 2 = 0 ∧
      wordAlternatingProjector 2 2 * wordSymmetricProjector 2 2 = 0 := by
  exact ⟨wordSymmetricProjector_mul_wordAlternatingProjector_eq_zero 2 2 (by norm_num),
    wordAlternatingProjector_mul_wordSymmetricProjector_eq_zero 2 2 (by norm_num)⟩

example :
    wordSymmetricSubspace 2 2 ⊓ alternatingSector 2 2 = ⊥ := by
  exact wordSymmetricSubspace_inf_alternatingSector_eq_bot 2 2 (by norm_num)

example (σ : Equiv.Perm (Fin 2)) (f : WordSpace 2 2)
    (hf : f ∈ alternatingSector 2 2) :
    (permMatrix (α := Fin 2) 2 σ).mulVec f = permSign 2 σ • f := by
  exact permMatrix_mulVec_of_mem_alternatingSector 2 2 σ hf

example (U : Matrix.unitaryGroup (Fin 2) ℂ) (f : WordSpace 2 2)
    (hf : f ∈ alternatingSector 2 2) :
    (diagUnitaryMatrix 2 2 U).mulVec f ∈ alternatingSector 2 2 := by
  exact diagUnitaryMatrix_mulVec_mem_alternatingSector 2 2 U hf

example : FiniteDimensional ℂ (wordSymmetricSubspace 2 2) := by
  exact finiteDimensional_wordSymmetricSubspace 2 2

example : FiniteDimensional ℂ (symmetricSector 2) := by
  exact finiteDimensional_symmetricSector 2

example : FiniteDimensional ℂ (antisymmetricSector 2) := by
  exact finiteDimensional_antisymmetricSector 2

example : FiniteDimensional ℂ (alternatingSector 2 2) := by
  exact finiteDimensional_alternatingSector 2 2

example (r n : ℕ) {B : CMatrix (Fin n → Fin r)}
    (hB : B ∈ unitaryCommutant r n) {f : WordSpace r n} {p : Fin r → ℕ}
    (hf : ∀ y : Fin n → Fin r, wordProfile r n y ≠ p → f y = 0) :
    ∀ x : Fin n → Fin r, wordProfile r n x ≠ p → (B.mulVec f) x = 0 := by
  exact unitaryCommutant_preserves_wordProfileSupport r n hB hf

example (r n : ℕ) [Nonempty (Fin r)] {B : CMatrix (Fin n → Fin r)}
    (hB : B ∈ unitaryCommutant r n) {f : WordSpace r n}
    (hf : f ∈ wordSymmetricSubspace r n) :
    B.mulVec f ∈ wordSymmetricSubspace r n := by
  exact unitaryCommutant_mulVec_mem_wordSymmetricSubspace r n hB hf

example (r n : ℕ) :
    wordAlternatingProjector r n ∈ permutationSpan (Fin r) n := by
  exact wordAlternatingProjector_mem_permutationSpan r n

example (r n : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    diagUnitaryMatrix r n U * wordAlternatingProjector r n =
      wordAlternatingProjector r n * diagUnitaryMatrix r n U := by
  exact diagUnitaryMatrix_commute_wordAlternatingProjector r n U

example (r n : ℕ) (σ : Equiv.Perm (Fin n)) :
    wordAlternatingProjector r n * permMatrix (α := Fin r) n σ =
      permSign n σ • wordAlternatingProjector r n := by
  exact wordAlternatingProjector_mul_permMatrix r n σ

example (r n : ℕ) (x : Fin n → Fin r) :
    ∑ z : Fin r, wordProfile r n x z = n := by
  exact wordProfile_sum r n x

example (r n : ℕ) (x : Fin n → Fin r) :
    wordBasisDelta r n x ∈ wordProfileSubmodule r n (wordProfile r n x) := by
  exact wordBasisDelta_mem_wordProfileSubmodule r n x

example (r n : ℕ) (hr : 0 < r) :
    Fintype.card (DominantWeight r n) ≤ (n + 1) ^ (r - 1) := by
  exact dominantWeight_card_le_pow r n hr

example (r n : ℕ) :
    (⨆ q : TensorPowerProfile (Fin r) n, wordProfileSubmodule r n q.1) = ⊤ := by
  exact iSup_wordProfileSubmodule_eq_top r n

example (r n : ℕ) {B : CMatrix (Fin n → Fin r)}
    (hB : B ∈ unitaryCommutant r n) {p : Fin r → ℕ} {f : WordSpace r n}
    (hf : f ∈ wordProfileSubmodule r n p) :
    B.mulVec f ∈ wordProfileSubmodule r n p := by
  exact unitaryCommutant_mulVec_mem_wordProfileSubmodule r n hB hf

example (r n : ℕ) (phase : Fin r → ℂ)
    (hphase : ∀ z : Fin r, phase z * star (phase z) = 1)
    {p : Fin r → ℕ} {f : WordSpace r n}
    (hf : f ∈ wordProfileSubmodule r n p) :
    (diagUnitaryMatrix r n (diagonalPhaseUnitary (a := Fin r) phase hphase)).mulVec f =
      wordProfileCharacter r phase p • f := by
  exact diagUnitaryMatrix_diagonalPhase_eq_scalar_on_wordProfileSubmodule r n phase hphase hf

example (r n : ℕ) (phase : Fin r → ℂ)
    (hphase : ∀ z : Fin r, phase z * star (phase z) = 1)
    (x : Fin n → Fin r) :
    (diagUnitaryMatrix r n (diagonalPhaseUnitary (a := Fin r) phase hphase)).mulVec
        (wordBasisDelta r n x) =
      wordProfileCharacter r phase (wordProfile r n x) • wordBasisDelta r n x := by
  exact diagUnitaryMatrix_diagonalPhase_mulVec_wordBasisDelta r n phase hphase x

example (r n : ℕ) {p q : Fin r → ℕ} (hpq : p ≠ q) :
    Disjoint (wordProfileSubmodule r n p) (wordProfileSubmodule r n q) := by
  exact wordProfileSubmodule_disjoint hpq

example (r n : ℕ) {x : CMatrix (Fin n → Fin r)}
    (hx : x ∈ collectiveUnitarySpan r n) :
    star x ∈ collectiveUnitarySpan r n := by
  exact collectiveUnitarySpan_star_mem hx

example (r n : ℕ) {x : CMatrix (Fin n → Fin r)}
    (hx : x ∈ unitaryCommutant r n) :
    star x ∈ unitaryCommutant r n := by
  exact unitaryCommutant_star_mem hx

example (r n : ℕ) {x : CMatrix (Fin n → Fin r)}
    (hx : x ∈ permutationCommutant (Fin r) n) :
    star x ∈ permutationCommutant (Fin r) n := by
  exact permutationCommutant_star_mem hx

end

end Decoupling.Representation
