import Decoupling.Representation.ShuffleSupport

/-!
# Physical shuffle with a spectator reference

Keep the reference on the right of the two grouped laboratories. Applying
the shared permutation after support encoding agrees with encoding after
permuting the words, including for off-diagonal reference blocks.
-/

open QIT QIT.TensorPower Matrix Decoupling.Achievability

namespace Decoupling.Representation

variable {r n : ℕ} {A B R : Type}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]

/-- The shared shuffle, extended by the identity on a right-hand reference. -/
theorem sharedShuffle_reference_right {G : Type} [Group G] [Fintype G]
    (U : G → Matrix.unitaryGroup A ℂ) (V : G → Matrix.unitaryGroup B ℂ)
    (M : CMatrix ((A × B) × R)) :
    ((sharedShuffle U V).prod (Channel.idChannel R)).map M =
      (Fintype.card G : ℝ)⁻¹ • ∑ g,
        Matrix.kronecker (Matrix.kronecker (U g).1 (V g).1) (1 : CMatrix R) * M *
          (Matrix.kronecker (Matrix.kronecker (U g).1 (V g).1) (1 : CMatrix R))ᴴ := by
  ext ⟨x,i⟩ ⟨y,j⟩
  change MatrixMap.kron (sharedShuffle U V).map (Channel.idChannel R).map M (x,i) (y,j) = _
  rw [MatrixMap.kron_idChannel_apply_slice]
  let N : CMatrix (A × B) := Matrix.of fun u v ↦ M (u,i) (v,j)
  change (sharedShuffle U V).map N x y = _
  rw [sharedShuffle_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  let P := Matrix.kronecker (U g).1 (V g).1
  change (P * N * Pᴴ) x y = (Matrix.kronecker P (1 : CMatrix R) * M *
    (Matrix.kronecker P (1 : CMatrix R))ᴴ) (x,i) (y,j)
  simp [N, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, apply_ite]

/-- On a support-encoded matrix with arbitrary reference, the physical LOCC
shuffle intertwines with the decoder shuffle extended to the reference. -/
theorem physicalShuffle_supported_reference (E : Matrix (A × B) (Fin r) ℂ)
    (M : CMatrix ((Fin n → Fin r) × R)) :
    ((sharedShuffle (physicalPermutation A n) (physicalPermutation B n)).prod
      (Channel.idChannel R)).map
      (Matrix.kronecker (physicalSupport n E) (1 : CMatrix R) * M *
        (Matrix.kronecker (physicalSupport n E) (1 : CMatrix R))ᴴ) =
      Matrix.kronecker (physicalSupport n E) (1 : CMatrix R) *
        decoderShuffle (permUnitaryWithReference r n R) M *
        (Matrix.kronecker (physicalSupport n E) (1 : CMatrix R))ᴴ := by
  rw [sharedShuffle_reference_right, decoderShuffle, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  let Q := Matrix.kronecker
    (Matrix.kronecker (physicalPermutation A n σ).1 (physicalPermutation B n σ).1)
    (1 : CMatrix R)
  let T := Matrix.kronecker (physicalSupport n E) (1 : CMatrix R)
  let P := Matrix.kronecker (permMatrix (α := Fin r) n σ) (1 : CMatrix R)
  have he : Q * T = T * P := by
    unfold Q T P Matrix.kronecker
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    exact congrArg (fun S ↦ Matrix.kronecker S (1 : CMatrix R))
      (physicalSupport_intertwines E σ)
  change Q * (T * M * Tᴴ) * Qᴴ = T * (P * M * Pᴴ) * Tᴴ
  calc
    _ = (Q * T) * M * (Q * T)ᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [he, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

end Decoupling.Representation
