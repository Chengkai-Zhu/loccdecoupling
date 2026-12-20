import Decoupling.Representation.AlternatingSector
import Decoupling.Representation.HighestWeight

/-!
# Column antisymmetrization of a word

For a column assignment `c`, a word records the row of each label. The signed
orbit sum is a polytabloid when these pairs of coordinates are distinct and
form a Young diagram. The construction below needs only distinctness.
-/

open QIT Matrix

namespace Decoupling.Representation

noncomputable section

variable {r n : ℕ}

/-- Permutations preserving the column of each label. -/
def columnSubgroup (c : Fin n → ℕ) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ i, c (σ i) = c i}
  one_mem' := fun _ ↦ rfl
  mul_mem' := fun {σ τ} hσ hτ i ↦ (hσ (τ i)).trans (hτ i)
  inv_mem' := by
    intro σ hσ i
    simpa using (hσ (σ⁻¹ i)).symm

theorem mem_columnSubgroup_iff {c : Fin n → ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ columnSubgroup c ↔ ∀ i, c (σ i) = c i := Iff.rfl

/-- Column permutations act through the sign character. -/
def ColumnAlternating (c : Fin n → ℕ) (v : WordSpace r n) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), (∀ i, c (σ i) = c i) →
    ∀ y, v (permuteWord n σ y) = permSign n σ * v y

namespace ColumnAlternating

variable {c : Fin n → ℕ} {v w : WordSpace r n} {x y : Fin n → Fin r}

theorem sub (hv : ColumnAlternating c v) (hw : ColumnAlternating c w) :
    ColumnAlternating c (v - w) := by
  intro σ hσ z
  rw [Pi.sub_apply, Pi.sub_apply, hv σ hσ, hw σ hσ, mul_sub]

theorem smul (hv : ColumnAlternating c v) (a : ℂ) : ColumnAlternating c (a • v) := by
  intro σ hσ z
  rw [Pi.smul_apply, Pi.smul_apply, hv σ hσ, smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem zero_permuteWord (hv : ColumnAlternating c v) (hx : v x = 0)
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, c (σ i) = c i) : v (permuteWord n σ x) = 0 := by
  rw [hv σ hσ, hx, mul_zero]

/-- A nonzero coefficient cannot repeat a letter within a column. -/
theorem injective (hv : ColumnAlternating c v) (hy : v y ≠ 0) :
    Function.Injective (fun i ↦ (y i, c i)) := by
  intro i j hij
  by_contra hne
  have hrow : y i = y j := congrArg Prod.fst hij
  have hcol : c i = c j := congrArg Prod.snd hij
  have hs : permuteWord n (Equiv.swap i j) y = y := funext (Equiv.apply_swap_eq_self hrow)
  have hsign : permSign n (Equiv.swap i j) = -1 := by
    unfold permSign
    rw [Equiv.Perm.sign_swap hne]
    norm_num
  have he := hv (Equiv.swap i j) (Equiv.apply_swap_eq_self hcol) y
  rw [hs, hsign, neg_one_mul] at he
  exact hy (CharZero.eq_neg_self_iff.mp he)

theorem permMatrix_mulVec_eq (hv : ColumnAlternating c v)
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, c (σ i) = c i) :
    permMatrix n σ *ᵥ v = permSign n σ • v := by
  have hi : ∀ i, c (σ⁻¹ i) = c i :=
    mem_columnSubgroup_iff.mp ((columnSubgroup c).inv_mem hσ)
  funext y
  have he := hv σ⁻¹ hi y
  rw [permuteWord_inv, permSign_inv] at he
  rw [permMatrix_mulVec, permActionLinearMap_apply, Pi.smul_apply, smul_eq_mul]
  exact he

/-- The commutant of the permutation action preserves column alternation. -/
theorem mulVec (hv : ColumnAlternating c v) {T : CMatrix (Fin n → Fin r)}
    (hT : T ∈ permutationCommutant (Fin r) n) : ColumnAlternating c (T *ᵥ v) := by
  intro σ hσ y
  have hi : ∀ i, c (σ⁻¹ i) = c i :=
    mem_columnSubgroup_iff.mp ((columnSubgroup c).inv_mem hσ)
  have he : permMatrix n σ⁻¹ *ᵥ (T *ᵥ v) = permSign n σ • (T *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, (mem_permutationCommutant_iff n).mp hT, ← Matrix.mulVec_mulVec,
      hv.permMatrix_mulVec_eq σ⁻¹ hi, Matrix.mulVec_smul, permSign_inv]
  rw [permMatrix_mulVec] at he
  have he' := congrFun he y
  rw [permActionLinearMap_apply, permuteWord_inv, perm_symm_inv, Pi.smul_apply,
    smul_eq_mul] at he'
  exact he'

end ColumnAlternating

variable (c : Fin n → ℕ) (x : Fin n → Fin r)

open scoped Classical in
/-- The signed sum of word-basis vectors over the column subgroup. -/
def spechtVector : WordSpace r n :=
  ∑ σ : columnSubgroup c, permSign n σ.val • wordBasisDelta r n (permuteWord n σ.val x)

/-- Distinct row-column pairs give a trivial stabilizer in the column subgroup. -/
theorem spechtVector_apply_self (hinj : Function.Injective (fun i ↦ (x i, c i))) :
    spechtVector c x x = 1 := by
  classical
  rw [spechtVector, Finset.sum_apply, Finset.sum_eq_single (1 : columnSubgroup c)]
  · simp [wordBasisDelta]
  · intro σ _ hσ
    have hne : x ≠ permuteWord n σ.val x := by
      intro he
      apply hσ
      apply Subtype.ext
      apply Equiv.ext
      intro i
      apply hinj
      have hx := congrFun he (σ.val i)
      rw [permuteWord_apply, Equiv.symm_apply_apply] at hx
      exact Prod.ext hx (mem_columnSubgroup_iff.mp σ.property i)
    simp [wordBasisDelta, hne]
  · simp

theorem wordProfile_permuteWord (σ : Equiv.Perm (Fin n)) :
    wordProfile r n (permuteWord n σ x) = wordProfile r n x := by
  funext z
  exact Fintype.card_congr (σ.symm.subtypeEquiv fun _ ↦ Iff.rfl)

theorem spechtVector_mem_wordProfileSubmodule :
    spechtVector c x ∈ wordProfileSubmodule r n (wordProfile r n x) := by
  unfold spechtVector
  apply Submodule.sum_mem
  intro σ _
  apply Submodule.smul_mem
  have h := wordBasisDelta_mem_wordProfileSubmodule r n (permuteWord n σ.val x)
  rwa [wordProfile_permuteWord] at h

theorem spechtVector_columnAlternating : ColumnAlternating c (spechtVector c x) := by
  classical
  intro τ hτ y
  let t : columnSubgroup c := ⟨τ, hτ⟩
  rw [spechtVector, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft t).symm _ _ ?_
  intro σ
  obtain ⟨ρ, rfl⟩ := (Equiv.mulLeft t).surjective σ
  rw [Equiv.symm_apply_apply]
  change (permSign n (τ * ρ.val) • wordBasisDelta r n
    (permuteWord n (τ * ρ.val) x)) (permuteWord n τ y) = _
  rw [permSign_mul, permuteWord_mul, Equiv.Perm.mul_apply]
  simp only [Pi.smul_apply, smul_eq_mul, wordBasisDelta, Pi.single_apply,
    Equiv.apply_eq_iff_eq, mul_assoc]

end

end Decoupling.Representation
