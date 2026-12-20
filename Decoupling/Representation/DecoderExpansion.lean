import Decoupling.Representation.CollectiveSpan
import Decoupling.Achievability.Decoding

/-!
# Collective tests with an arbitrary finite reference

This supplies the test expansion of Eq. `sm:eq:test` for every tensor degree,
and discharges the expansion premise of the decoding argument. The application
to `sm:lem:decode` still needs the successful intertwiner and the cancellation
identity for the occupied register.
-/

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix QIT QIT.TensorPower Decoupling.Achievability

namespace Decoupling.Representation

noncomputable section

variable {r n : ℕ} {R : Type} [Fintype R] [DecidableEq R]

/-- The site permutations extended by the identity on the reference. -/
def permUnitaryWithReference (r n : ℕ) (R : Type) [Fintype R] [DecidableEq R] :
    Equiv.Perm (Fin n) →* Matrix.unitaryGroup ((Fin n → Fin r) × R) ℂ where
  toFun σ := ⟨Matrix.kronecker (permMatrix n σ) (1 : CMatrix R),
    Matrix.kronecker_mem_unitary (permMatrix_mem_unitaryGroup n σ)
      (show (1 : CMatrix R) ∈ Matrix.unitaryGroup R ℂ from (1 : Matrix.unitaryGroup R ℂ).2)⟩
  map_one' := by
    apply Subtype.ext
    change Matrix.kronecker (permMatrix (α := Fin r) n 1) (1 : CMatrix R) = 1
    rw [permMatrix_one]
    exact Matrix.one_kronecker_one
  map_mul' σ τ := by
    apply Subtype.ext
    change Matrix.kronecker (permMatrix (α := Fin r) n (σ * τ)) (1 : CMatrix R) =
      Matrix.kronecker (permMatrix n σ) (1 : CMatrix R) *
        Matrix.kronecker (permMatrix n τ) (1 : CMatrix R)
    rw [permMatrix_mul]
    unfold Matrix.kronecker
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- Every permutation-invariant reference test has a collective expansion. -/
theorem collective_reference_expansion (B : CMatrix ((Fin n → Fin r) × R))
    (hB : ∀ σ, Commute B (permUnitaryWithReference r n R σ).1) :
    ∃ (m : ℕ) (f : Fin m → Matrix.unitaryGroup (Fin r) ℂ × CMatrix R),
      B = ∑ i, Matrix.kronecker (diagUnitaryMatrix r n (f i).1) (f i).2 := by
  refine decoder_reference_expansion (permMatrix (α := Fin r) n)
    (diagUnitaryMatrix r n) ?_ B hB
  intro A hA
  exact permutationCommutant_le_collectiveUnitarySpan r n
    ((mem_permutationCommutant_iff n).mpr fun σ ↦ (hA σ).eq.symm)

/-- Eq. `sm:eq:test`, including the shuffle and the positive square root. -/
theorem shuffled_test_expansion (T : CMatrix ((Fin n → Fin r) × R)) :
    ∃ (m : ℕ) (f : Fin m → Matrix.unitaryGroup (Fin r) ℂ × CMatrix R),
      psdSqrt (decoderShuffle (permUnitaryWithReference r n R) T) =
        ∑ i, Matrix.kronecker (diagUnitaryMatrix r n (f i).1) (f i).2 :=
  collective_reference_expansion _ (decoderShuffle_psdSqrt_commute _ T)

/-- The IID output tensored with any reference is fixed by site permutations. -/
theorem collective_target_commute (ρ : CMatrix (Fin r)) (ω : CMatrix R)
    (σ : Equiv.Perm (Fin n)) :
    Commute (Matrix.kronecker (tensorPowMatrixPi ρ n) ω)
      (permUnitaryWithReference r n R σ).1 := by
  have hc := (mem_permutationCommutant_iff n).mp
    (collectiveUnitarySpan_le_permutationCommutant r n
      (tensorPowMatrixPi_mem_collectiveUnitarySpan n ρ)) σ
  change Matrix.kronecker (tensorPowMatrixPi ρ n) ω *
      Matrix.kronecker (permMatrix n σ) (1 : CMatrix R) =
    Matrix.kronecker (permMatrix n σ) (1 : CMatrix R) *
      Matrix.kronecker (tensorPowMatrixPi ρ n) ω
  unfold Matrix.kronecker
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, hc]

/-- Specialization of the decoding estimate to a collective representation.
Only the intertwining contraction and the reference-valued cancellation identity
are inputs from the representation and state construction. Failure may have
support outside the target space. -/
theorem collective_decoding_error_le {b e z : Type} [Fintype b] [DecidableEq b]
    [Fintype e] [DecidableEq e] [Fintype z] [DecidableEq z]
    (ρ : CMatrix (Fin r)) (α : State (Fin n → Fin r))
    (hα : α.matrix = tensorPowMatrixPi ρ n) (ω : State R) (Ω : State (b × R))
    (L : Matrix.unitaryGroup (Fin r) ℂ →* Matrix.unitaryGroup b ℂ)
    (J : Matrix (((Fin n → Fin r) × R) × e) (b × R) ℂ) (hJ : Jᴴ * J ≤ 1)
    (hint : ∀ V (C : CMatrix R),
      Matrix.kronecker (Matrix.kronecker (diagUnitaryMatrix r n V) C) (1 : CMatrix e) * J =
        J * Matrix.kronecker (L V).1 C)
    (hcancel : ∀ V, partialTraceA (Matrix.kronecker (L V).1 (1 : CMatrix R) * Ω.matrix) =
      (α.matrix * diagUnitaryMatrix r n V).trace • ω.matrix)
    (D : Matrix z ((Fin n → Fin r) × R) ℂ) (hD : Dᴴ * D = 1)
    (F : CMatrix z) (hF : F.PosSemidef) {q : ℝ}
    (hq : (Ω.matrix * (1 - Jᴴ * J)).trace.re = q) (htrF : F.trace.re = q) :
    let σ := decodedSuccess (decoderShuffle (permUnitaryWithReference r n R)) J Ω.matrix
    σ ≤ (α.prod ω).matrix ∧
      traceNorm (D * σ * Dᴴ + F - D * (α.prod ω).matrix * Dᴴ) ≤ 2 * q := by
  let W := permUnitaryWithReference r n R
  let U := fun p : Matrix.unitaryGroup (Fin r) ℂ × CMatrix R ↦
    Matrix.kronecker (diagUnitaryMatrix r n p.1) p.2
  let A := fun p : Matrix.unitaryGroup (Fin r) ℂ × CMatrix R ↦
    Matrix.kronecker (L p.1).1 p.2
  have hfix : ∀ σ, Commute (α.prod ω).matrix (W σ).1 := by
    intro σ
    change Commute (Matrix.kronecker α.matrix ω.matrix) _
    rw [hα]
    exact collective_target_commute ρ ω.matrix σ
  have hmom : ∀ i j, (Ω.matrix * ((A i)ᴴ * A j)).trace =
      ((α.prod ω).matrix * ((U i)ᴴ * U j)).trace := by
    intro i j
    apply decoder_pair_moment (ρ := α.matrix) (ω := ω.matrix)
      (diagUnitaryMatrix r n i.1) (diagUnitaryMatrix r n j.1)
      (L i.1).1 (L j.1).1 i.2 j.2
    have h := hcancel (i.1⁻¹ * j.1)
    rw [map_mul, map_inv, diagUnitaryMatrix_mul, ← diagUnitaryMatrix_conjTranspose] at h
    exact h
  constructor
  · exact decodedSuccess_le (decoderShuffle_pos W) (decoderShuffle_selfAdjoint W)
      (α.prod ω).pos (decoderShuffle_fixed W _ hfix) Ω.pos J hJ U A
      (fun T _ ↦ shuffled_test_expansion T) (fun i ↦ hint i.1 i.2) hmom
  · exact decodedSuccess_error_le W (α.prod ω) hfix Ω J hJ U A
      collective_reference_expansion (fun i ↦ hint i.1 i.2) hmom D hD F hF hq htrF

end

end Decoupling.Representation
