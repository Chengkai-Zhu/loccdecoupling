import QIT.Symmetry.UnitaryTwirl
import QIT.Util.TensorPower
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Permutation and collective unitary actions on tensor-power words

Finite-dimensional tensor-power models used by the Schur--Weyl interface.

* The permutation action of `Equiv.Perm (Fin n)` on words `Fin n → α` and on
  the function space `(Fin n → α) → ℂ`, together with its matrix form
  `permMatrix`, the representation `permRepresentation`, and compatibility
  with QIT's `TensorPower` permutation action.
* The collective (diagonal) unitary action `V ↦ V^{⊗ n}` of
  `Matrix.unitaryGroup (Fin r) ℂ` on `(Fin n → Fin r) → ℂ`, its matrix
  `diagUnitaryMatrix`, functoriality and unitarity, the associated
  representation `diagRepresentation`, and compatibility with QIT's
  `unitaryTensorPowerMatrix`.
* Commutation of the two actions.
-/

open scoped BigOperators ComplexOrder MatrixOrder Kronecker

open QIT

namespace Decoupling.Representation

noncomputable section

universe u

/-- The finite-dimensional word Hilbert space `(Fin n → Fin r) → ℂ`. -/
abbrev WordSpace (r n : ℕ) := (Fin n → Fin r) → ℂ

/-! ## Permutation action on words and functions -/

/-- Permute the tensor coordinates of a word by a permutation of `Fin n`.
The action is a left action: `permuteWord n (σ * τ) = permuteWord n σ * permuteWord n τ`. -/
def permuteWord {α : Type u} (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n → α) where
  toFun x i := x (σ.symm i)
  invFun x i := x (σ i)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

@[simp]
theorem permuteWord_apply {α : Type u} (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : Fin n → α) (i : Fin n) :
    permuteWord n σ x i = x (σ.symm i) := rfl

@[simp]
theorem perm_symm_one {β : Type*} :
    (1 : Equiv.Perm β).symm = 1 := rfl

@[simp]
theorem perm_symm_mul {β : Type*} (σ τ : Equiv.Perm β) :
    (σ * τ).symm = τ.symm * σ.symm := by
  rw [Equiv.Perm.mul_def, Equiv.Perm.mul_def, Equiv.symm_trans]

@[simp]
theorem perm_symm_inv {β : Type*} (σ : Equiv.Perm β) :
    (σ⁻¹).symm = σ := by
  rw [Equiv.Perm.inv_def, Equiv.symm_symm]

@[simp]
theorem permuteWord_one {α : Type u} (n : ℕ) :
    permuteWord (α := α) n 1 = 1 := by
  ext x i
  change x (((1 : Equiv.Perm (Fin n)).symm) i) = x i
  rw [perm_symm_one]
  rfl

@[simp]
theorem permuteWord_mul {α : Type u} (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    permuteWord (α := α) n (σ * τ) =
      permuteWord (α := α) n σ * permuteWord (α := α) n τ := by
  ext x i
  change x (((σ * τ).symm) i) =
    x ((τ.symm * σ.symm) i)
  rw [perm_symm_mul]

@[simp]
theorem permuteWord_inv {α : Type u} (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permuteWord (α := α) n σ⁻¹ = (permuteWord (α := α) n σ)⁻¹ := by
  ext x i
  change x (((σ⁻¹).symm) i) = x (σ i)
  rw [Equiv.Perm.inv_def, Equiv.symm_symm]

/-- `Equiv.Perm (Fin n)` acts on words `Fin n → α` by permuting tensor factors. -/
def permuteWordHom (α : Type u) (n : ℕ) :
    Equiv.Perm (Fin n) →* Equiv.Perm (Fin n → α) where
  toFun := permuteWord (α := α) n
  map_one' := permuteWord_one n
  map_mul' := permuteWord_mul n

@[simp]
theorem permuteWordHom_apply {α : Type u} (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permuteWordHom α n σ = permuteWord n σ := rfl

/-- The linear action of `Equiv.Perm (Fin n)` on functions on words,
`(σ · f)(x) = f(σ⁻¹ · x)`. -/
def permActionLinearMap {α : Type u} (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((Fin n → α) → ℂ) →ₗ[ℂ] ((Fin n → α) → ℂ) where
  toFun f x := f ((permuteWord (α := α) n σ).symm x)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

@[simp]
theorem permActionLinearMap_apply {α : Type u} (n : ℕ) (σ : Equiv.Perm (Fin n))
    (f : (Fin n → α) → ℂ) (x : Fin n → α) :
    permActionLinearMap n σ f x = f ((permuteWord (α := α) n σ).symm x) := rfl

@[simp]
theorem permActionLinearMap_one {α : Type u} (n : ℕ) :
    permActionLinearMap (α := α) n 1 = LinearMap.id := by
  ext f x
  change f ((permuteWord (α := α) n 1).symm x) = f x
  rw [permuteWord_one, perm_symm_one]
  rfl

theorem permActionLinearMap_mul {α : Type u} (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    permActionLinearMap (α := α) n (σ * τ) =
      permActionLinearMap (α := α) n σ * permActionLinearMap (α := α) n τ := by
  ext f x
  change f ((permuteWord (α := α) n (σ * τ)).symm x) =
    f ((permuteWord (α := α) n τ).symm ((permuteWord (α := α) n σ).symm x))
  rw [permuteWord_mul, perm_symm_mul]
  rfl

/-- The permutation representation on functions on words. -/
def permRepresentation (α : Type u) (n : ℕ) :
    Representation ℂ (Equiv.Perm (Fin n)) ((Fin n → α) → ℂ) where
  toFun := permActionLinearMap (α := α) n
  map_one' := permActionLinearMap_one n
  map_mul' := permActionLinearMap_mul n

@[simp]
theorem permRepresentation_apply {α : Type u} (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permRepresentation α n σ = permActionLinearMap (α := α) n σ := rfl

/-! ### Matrix form of the permutation action -/

section FinitePerm

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Permutation matrix on the word basis `Fin n → α`, packaged as a monoid
homomorphism in `σ`. -/
def permMatrixHom (α : Type u) [Fintype α] [DecidableEq α] (n : ℕ) :
    Equiv.Perm (Fin n) →* CMatrix (Fin n → α) :=
  (Matrix.permMatrixHom (R := ℂ)).comp (permuteWordHom α n)

/-- The permutation matrix associated with a tensor-factor permutation. -/
def permMatrix (n : ℕ) (σ : Equiv.Perm (Fin n)) : CMatrix (Fin n → α) :=
  permMatrixHom α n σ

@[simp]
theorem permMatrixHom_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permMatrixHom α n σ = permMatrix (α := α) n σ := rfl

@[simp]
theorem permMatrix_one (n : ℕ) :
    permMatrix (α := α) n 1 = 1 :=
  map_one (permMatrixHom α n)

@[simp]
theorem permMatrix_mul (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    permMatrix (α := α) n (σ * τ) =
      permMatrix (α := α) n σ * permMatrix (α := α) n τ :=
  map_mul (permMatrixHom α n) σ τ

/-- Multiplying a vector of amplitudes by `permMatrix σ` precomposes with the
inverse word permutation. -/
@[simp]
theorem permMatrix_mulVec (n : ℕ) (σ : Equiv.Perm (Fin n))
    (f : (Fin n → α) → ℂ) :
    (permMatrix (α := α) n σ).mulVec f =
      permActionLinearMap (α := α) n σ f := by
  ext x
  rw [permActionLinearMap_apply]
  change (Equiv.Perm.permMatrix ℂ ((permuteWord (α := α) n σ)⁻¹)).mulVec f x =
    f ((permuteWord (α := α) n σ).symm x)
  rw [Matrix.permMatrix_mulVec]
  rfl

/-- The matrix form and the linear-map form of the permutation
representation agree. -/
theorem permMatrix_mulVecLin (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permMatrix (α := α) n σ).mulVecLin = permRepresentation α n σ := by
  apply LinearMap.ext
  intro f
  change (permMatrix (α := α) n σ).mulVec f =
    permActionLinearMap (α := α) n σ f
  rw [permMatrix_mulVec]

@[simp]
theorem permMatrix_conjTranspose (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permMatrix (α := α) n σ).conjTranspose =
      permMatrix (α := α) n σ⁻¹ := by
  change (Equiv.Perm.permMatrix ℂ ((permuteWord (α := α) n σ)⁻¹)).conjTranspose =
    Equiv.Perm.permMatrix ℂ ((permuteWord (α := α) n σ⁻¹)⁻¹)
  rw [Matrix.conjTranspose_permMatrix, permuteWord_inv]

theorem permMatrix_star_mul_self (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    star (permMatrix (α := α) n σ) * permMatrix (α := α) n σ = 1 := by
  rw [Matrix.star_eq_conjTranspose, permMatrix_conjTranspose, ← permMatrix_mul,
    inv_mul_cancel, permMatrix_one]

theorem permMatrix_mul_star_self (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permMatrix (α := α) n σ * star (permMatrix (α := α) n σ) = 1 := by
  rw [Matrix.star_eq_conjTranspose, permMatrix_conjTranspose, ← permMatrix_mul,
    mul_inv_cancel, permMatrix_one]

theorem permMatrix_mem_unitaryGroup (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permMatrix (α := α) n σ ∈ Matrix.unitaryGroup (Fin n → α) ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr (permMatrix_star_mul_self (α := α) n σ)

/-- The permutation matrices as a group homomorphism into the unitary group. -/
def permUnitaryGroupHom (α : Type u) [Fintype α] [DecidableEq α] (n : ℕ) :
    Equiv.Perm (Fin n) →* Matrix.unitaryGroup (Fin n → α) ℂ where
  toFun σ := ⟨permMatrix (α := α) n σ, permMatrix_mem_unitaryGroup (α := α) n σ⟩
  map_one' := Subtype.ext (permMatrix_one (α := α) n)
  map_mul' σ τ := Subtype.ext (permMatrix_mul (α := α) n σ τ)

@[simp]
theorem permUnitaryGroupHom_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((permUnitaryGroupHom α n σ : Matrix.unitaryGroup (Fin n → α) ℂ) :
        CMatrix (Fin n → α)) = permMatrix (α := α) n σ := rfl

/-- Compatibility of the word-level permutation action with QIT's
permutation action on `TensorPower`. -/
theorem tensorPowerEquiv_permEquiv_permuteWord {α : Type u} (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (x : TensorPower α n) :
    tensorPowerEquiv (a := α) n (permEquiv (a := α) n σ x) =
      permuteWord (α := α) n σ (tensorPowerEquiv (a := α) n x) := by
  ext i
  rw [QIT.tensorPowerEquiv_permEquiv]
  rfl

/-- Transporting QIT's tensor-power permutation matrix along
`tensorPowerEquiv` gives the inverse-indexed word permutation matrix. -/
theorem matReindex_tensorPowerEquiv_permutationMatrix (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    WireFam.matReindex (tensorPowerEquiv (a := α) n)
        (permutationMatrix (a := α) n σ) =
      permMatrix (α := α) n σ⁻¹ := by
  ext x y
  rw [WireFam.matReindex_apply]
  change (Equiv.Perm.permMatrix ℂ (permEquiv (a := α) n σ))
      ((tensorPowerEquiv (a := α) n).symm x)
      ((tensorPowerEquiv (a := α) n).symm y) =
    Equiv.Perm.permMatrix ℂ ((permuteWord (α := α) n σ⁻¹)⁻¹) x y
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]
  have hperm : (permuteWord (α := α) n σ⁻¹)⁻¹ = permuteWord (α := α) n σ := by
    rw [permuteWord_inv, inv_inv]
  have hiff :
      (permEquiv (a := α) n σ ((tensorPowerEquiv (a := α) n).symm x) =
        (tensorPowerEquiv (a := α) n).symm y) ↔
      ((permuteWord (α := α) n σ⁻¹)⁻¹ x = y) := by
    rw [hperm]
    constructor
    · intro h
      have h' := congrArg (tensorPowerEquiv (a := α) n) h
      rw [tensorPowerEquiv_permEquiv_permuteWord] at h'
      simpa using h'
    · intro h
      apply (tensorPowerEquiv (a := α) n).injective
      rw [tensorPowerEquiv_permEquiv_permuteWord]
      simpa using h
  rw [if_congr hiff rfl rfl]

end FinitePerm

/-! ## Collective unitary action `V ↦ V^{⊗ n}` -/

/-- The `n`-fold tensor power of a unitary matrix, acting on the word basis
`Fin n → Fin r`. -/
def diagUnitaryMatrix (r n : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    CMatrix (Fin n → Fin r) :=
  QIT.TensorPower.tensorPowMatrixPi (U : CMatrix (Fin r)) n

@[simp]
theorem diagUnitaryMatrix_apply (r n : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ)
    (x y : Fin n → Fin r) :
    diagUnitaryMatrix r n U x y =
      ∏ i : Fin n, (U : CMatrix (Fin r)) (x i) (y i) :=
  QIT.TensorPower.tensorPowMatrixPi_apply (U : CMatrix (Fin r)) n x y

@[simp]
theorem diagUnitaryMatrix_one (r n : ℕ) :
    diagUnitaryMatrix r n (1 : Matrix.unitaryGroup (Fin r) ℂ) = 1 := by
  simpa [diagUnitaryMatrix] using
    (QIT.TensorPower.tensorPowMatrixPi_one (a := Fin r) n)

@[simp]
theorem diagUnitaryMatrix_mul (r n : ℕ) (U V : Matrix.unitaryGroup (Fin r) ℂ) :
    diagUnitaryMatrix r n (U * V) =
      diagUnitaryMatrix r n U * diagUnitaryMatrix r n V := by
  simpa [diagUnitaryMatrix] using
    (QIT.TensorPower.tensorPowMatrixPi_mul (a := Fin r)
      (M := (U : CMatrix (Fin r))) (N := (V : CMatrix (Fin r))) n)

/-- Compatibility of `diagUnitaryMatrix` with QIT's `unitaryTensorPowerMatrix`
on the recursive tensor power. -/
theorem matReindex_unitaryTensorPowerMatrix_eq_diagUnitaryMatrix (r n : ℕ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    WireFam.matReindex (tensorPowerEquiv (a := Fin r) n)
        (unitaryTensorPowerMatrix (a := Fin r) U n :
          CMatrix (TensorPower (Fin r) n)) =
      diagUnitaryMatrix r n U := by
  ext x y
  rw [WireFam.matReindex_apply, QIT.unitaryTensorPowerMatrix_apply_eq_fin_prod]
  simp [diagUnitaryMatrix]

@[simp]
theorem diagUnitaryMatrix_conjTranspose (r n : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    (diagUnitaryMatrix r n U).conjTranspose = diagUnitaryMatrix r n U⁻¹ := by
  rw [← matReindex_unitaryTensorPowerMatrix_eq_diagUnitaryMatrix r n U,
    ← WireFam.matReindex_conjTranspose,
    QIT.unitaryTensorPowerMatrix_conjTranspose,
    matReindex_unitaryTensorPowerMatrix_eq_diagUnitaryMatrix r n U⁻¹]

@[simp]
theorem star_diagUnitaryMatrix (r n : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    star (diagUnitaryMatrix r n U) = diagUnitaryMatrix r n U⁻¹ := by
  rw [Matrix.star_eq_conjTranspose, diagUnitaryMatrix_conjTranspose]

theorem diagUnitaryMatrix_mem_unitaryGroup (r n : ℕ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    diagUnitaryMatrix r n U ∈ Matrix.unitaryGroup (Fin n → Fin r) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    diagUnitaryMatrix_conjTranspose, ← diagUnitaryMatrix_mul, inv_mul_cancel,
    diagUnitaryMatrix_one]

theorem diagUnitaryMatrix_star_mul_self (r n : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    star (diagUnitaryMatrix r n U) * diagUnitaryMatrix r n U = 1 :=
  (Matrix.mem_unitaryGroup_iff'.mp (diagUnitaryMatrix_mem_unitaryGroup r n U))

theorem diagUnitaryMatrix_mul_star_self (r n : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    diagUnitaryMatrix r n U * star (diagUnitaryMatrix r n U) = 1 :=
  (Matrix.mem_unitaryGroup_iff.mp (diagUnitaryMatrix_mem_unitaryGroup r n U))

/-- The collective unitary action as a monoid homomorphism into the unitary
group on the word Hilbert space. -/
def diagUnitaryGroupHom (r n : ℕ) :
    Matrix.unitaryGroup (Fin r) ℂ →* Matrix.unitaryGroup (Fin n → Fin r) ℂ where
  toFun U := ⟨diagUnitaryMatrix r n U, diagUnitaryMatrix_mem_unitaryGroup r n U⟩
  map_one' := Subtype.ext (diagUnitaryMatrix_one r n)
  map_mul' U V := Subtype.ext (diagUnitaryMatrix_mul r n U V)

@[simp]
theorem diagUnitaryGroupHom_apply (r n : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    ((diagUnitaryGroupHom r n U : Matrix.unitaryGroup (Fin n → Fin r) ℂ) :
        CMatrix (Fin n → Fin r)) = diagUnitaryMatrix r n U := rfl

/-- The collective unitary representation `V ↦ V^{⊗ n}` on word functions. -/
def diagRepresentation (r n : ℕ) :
    Representation ℂ (Matrix.unitaryGroup (Fin r) ℂ) ((Fin n → Fin r) → ℂ) where
  toFun U := (diagUnitaryMatrix r n U).mulVecLin
  map_one' := by
    rw [diagUnitaryMatrix_one, Matrix.mulVecLin_one]
    exact (Module.End.one_eq_id (R := ℂ) (M := (Fin n → Fin r) → ℂ)).symm
  map_mul' U V := by
    rw [diagUnitaryMatrix_mul, Matrix.mulVecLin_mul]
    rfl

@[simp]
theorem diagRepresentation_apply (r n : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ)
    (f : (Fin n → Fin r) → ℂ) :
    diagRepresentation r n U f = (diagUnitaryMatrix r n U).mulVec f := rfl

/-! ## Commutation of the two actions -/

/-- The collective unitary action commutes with every tensor-factor
permutation action. -/
theorem diagUnitaryMatrix_commute_permMatrix (r n : ℕ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) (σ : Equiv.Perm (Fin n)) :
    diagUnitaryMatrix r n U * permMatrix (α := Fin r) n σ =
      permMatrix (α := Fin r) n σ * diagUnitaryMatrix r n U := by
  have h := QIT.permutationMatrix_mul_unitaryTensorPowerMatrix (a := Fin r) U n σ⁻¹
  have h' := congrArg (WireFam.matReindex (tensorPowerEquiv (a := Fin r) n)) h
  simp only [WireFam.matReindex_mul,
    matReindex_tensorPowerEquiv_permutationMatrix (α := Fin r) n σ⁻¹,
    matReindex_unitaryTensorPowerMatrix_eq_diagUnitaryMatrix] at h'
  exact h'.symm

/-- The permutation and collective unitary representations commute as linear
maps on the word Hilbert space. -/
theorem permRepresentation_comp_diagRepresentation (r n : ℕ)
    (σ : Equiv.Perm (Fin n)) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    (permRepresentation (Fin r) n σ).comp (diagRepresentation r n U) =
      (diagRepresentation r n U).comp (permRepresentation (Fin r) n σ) := by
  rw [← permMatrix_mulVecLin (α := Fin r) n σ]
  apply LinearMap.ext
  intro f
  simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, diagRepresentation_apply]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    diagUnitaryMatrix_commute_permMatrix r n U σ]

end

end Decoupling.Representation
