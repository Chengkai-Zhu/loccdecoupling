import Decoupling.Representation.ShuffleLOCC

/-!
# Physical implementation of the support-space shuffle

The support of one pair may be a proper subspace of the bipartite system.
Its embedding need not factor into local embeddings. Simultaneous local
permutations nevertheless implement the word shuffle on all supported inputs.
-/

open scoped ComplexOrder MatrixOrder
open QIT QIT.TensorPower Matrix Decoupling.LOCC Decoupling.Achievability

namespace Decoupling.Representation

noncomputable section

variable {r n : ℕ} {A B X Y Z : Type}

private def power (n : ℕ) (M : Matrix X Y ℂ) :
    Matrix (Fin n → X) (Fin n → Y) ℂ :=
  Matrix.of fun x y ↦ ∏ i, M (x i) (y i)

private theorem power_mul [Fintype Y] (n : ℕ) (M : Matrix X Y ℂ) (N : Matrix Y Z ℂ) :
    power n (M * N) = power n M * power n N := by
  ext x y
  simp only [power, Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun f _ ↦ Finset.prod_mul_distrib

private theorem power_adjoint (n : ℕ) (M : Matrix X Y ℂ) :
    power n Mᴴ = (power n M)ᴴ := by
  ext x y
  simp [power]

private def pairWord (A B : Type) (n : ℕ) :
    TensorPower A n × TensorPower B n ≃ (Fin n → A × B) :=
  (tensorPowerProdEquiv A B n).symm.trans (tensorPowerEquiv n)

private theorem pairWord_apply (x : TensorPower A n × TensorPower B n) (i : Fin n) :
    pairWord A B n x i = (tensorPowerEquiv n x.1 i, tensorPowerEquiv n x.2 i) := by
  rw [pairWord, Equiv.trans_apply, tensorPowerProdEquiv_apply, Equiv.apply_symm_apply]

/-- A single-pair embedding raised to the block length, with physical outputs
grouped by laboratory and support inputs indexed by words. -/
def physicalSupport (n : ℕ) (E : Matrix (A × B) (Fin r) ℂ) :
    Matrix (TensorPower A n × TensorPower B n) (Fin n → Fin r) ℂ :=
  (power n E).submatrix (pairWord A B n) id

theorem physicalSupport_apply (E : Matrix (A × B) (Fin r) ℂ)
    (x : TensorPower A n × TensorPower B n) (y : Fin n → Fin r) :
    physicalSupport n E x y =
      ∏ i, E (tensorPowerEquiv n x.1 i, tensorPowerEquiv n x.2 i) (y i) := by
  simp only [physicalSupport, power, Matrix.submatrix_apply, Matrix.of_apply, pairWord_apply, id]

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [DecidableEq A] [DecidableEq B] in
theorem physicalSupport_isometry (n : ℕ) (E : Matrix (A × B) (Fin r) ℂ) (hE : Eᴴ * E = 1) :
    (physicalSupport n E)ᴴ * physicalSupport n E = 1 := by
  rw [physicalSupport, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id, ← power_adjoint, ← power_mul, hE]
  exact tensorPowMatrixPi_one n

private theorem tensor_state_matrix (ρ : State (A × B)) (n : ℕ) :
    (ρ.tensorPower n).matrix = tensorPowMatrix ρ.matrix n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Matrix.kronecker ρ.matrix (ρ.tensorPower n).matrix =
      Matrix.kronecker ρ.matrix (tensorPowMatrix ρ.matrix n)
    rw [ih]

/-- Exact target in the recursive physical tensor-power convention. -/
theorem physicalSupport_target (n : ℕ) (E : Matrix (A × B) (Fin r) ℂ) (ρ : State (A × B))
    (M : CMatrix (Fin r)) (hm : E * M * Eᴴ = ρ.matrix) :
    physicalSupport n E * tensorPowMatrixPi M n * (physicalSupport n E)ᴴ =
      (ρ.tensorPowerBipartite n).matrix := by
  have h : power n E * power n M * (power n E)ᴴ = tensorPowMatrixPi ρ.matrix n := by
    rw [← power_adjoint, ← power_mul, ← power_mul, hm]
    rfl
  have h' := congrArg (fun T ↦ T.submatrix (pairWord A B n) (pairWord A B n)) h
  rw [Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.submatrix_id_id,
    ← Matrix.conjTranspose_submatrix] at h'
  refine h'.trans ?_
  rw [State.tensorPowerBipartite_matrix, tensor_state_matrix,
    ← matReindex_tensorPowerEquiv_tensorPowMatrix]
  ext x y
  simp only [pairWord, Matrix.submatrix_apply, WireFam.matReindex_apply, Equiv.trans_apply,
    Equiv.symm_apply_apply]

/-- Local tensor permutation, with the action convention of `permMatrix`. -/
def physicalPermutation (A : Type) [Fintype A] [DecidableEq A] (n : ℕ)
    (σ : Equiv.Perm (Fin n)) : Matrix.unitaryGroup (TensorPower A n) ℂ :=
  let e : Equiv.Perm (TensorPower A n) := permEquiv n σ⁻¹
  ⟨e.permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩

omit [Fintype A] [Fintype B] in
private theorem pair_perm (a : Equiv.Perm A) (b : Equiv.Perm B) :
    Matrix.kronecker (a.permMatrix ℂ) (b.permMatrix ℂ) =
    (a.prodCongr b).toPEquiv.toMatrix := by
  ext ⟨x,y⟩ ⟨u,v⟩
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
    Equiv.prodCongr_apply, Prod.map, Prod.mk.injEq]
  by_cases ha : a x = u <;> by_cases hb : b y = v <;> simp [ha,hb]

/-- The same site permutation on the two laboratories realizes the support
permutation even for a nonlocal one-pair embedding. -/
theorem physicalSupport_intertwines (E : Matrix (A × B) (Fin r) ℂ) (σ : Equiv.Perm (Fin n)) :
    Matrix.kronecker (physicalPermutation A n σ).1 (physicalPermutation B n σ).1 *
      physicalSupport n E = physicalSupport n E * permMatrix n σ := by
  change Matrix.kronecker (Equiv.Perm.permMatrix ℂ (permEquiv (a := A) n σ⁻¹))
    (Equiv.Perm.permMatrix ℂ (permEquiv (a := B) n σ⁻¹)) * _ =
      _ * ((permuteWord (α := Fin r) n σ)⁻¹).toPEquiv.toMatrix
  rw [pair_perm, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext ⟨a,b⟩ y
  change physicalSupport n E (permEquiv n σ⁻¹ a, permEquiv n σ⁻¹ b) y =
    physicalSupport n E (a,b) (permuteWord n σ y)
  simp only [physicalSupport_apply, tensorPowerEquiv_permEquiv, inv_inv, permuteWord_apply]
  refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
  simp

/-- The shared physical shuffle consumes no Bell pairs. -/
theorem physicalShuffle_free (A B : Type) [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (n : ℕ) :
    BellRealizable 0 (sharedShuffle (physicalPermutation A n) (physicalPermutation B n)) :=
  sharedShuffle_free _ _

/-- On all supported matrices the physical LOCC shuffle is precisely the
conjugated word-basis shuffle. -/
theorem physicalShuffle_supported (E : Matrix (A × B) (Fin r) ℂ)
    (M : CMatrix (Fin n → Fin r)) :
    (sharedShuffle (physicalPermutation A n) (physicalPermutation B n)).map
      (physicalSupport n E * M * (physicalSupport n E)ᴴ) =
      physicalSupport n E * decoderShuffle (permUnitaryGroupHom (Fin r) n) M *
        (physicalSupport n E)ᴴ := by
  rw [sharedShuffle_apply, decoderShuffle, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  let Q := Matrix.kronecker (physicalPermutation A n σ).1 (physicalPermutation B n σ).1
  let T := physicalSupport n E
  let P := permMatrix (α := Fin r) n σ
  have he : Q * T = T * P := physicalSupport_intertwines E σ
  change Q * (T * M * Tᴴ) * Qᴴ = T * (P * M * Pᴴ) * Tᴴ
  calc
    _ = (Q * T) * M * (Q * T)ᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [he, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

end

end Decoupling.Representation
