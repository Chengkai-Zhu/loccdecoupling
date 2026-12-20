import Decoupling.LOCC.MixedRay

/-! # Repair along the maximally mixed direction on the kernel

For a singular target, a positive amount of normalized kernel noise gives
a full-rank state. Reparametrizing the ray reduces the neighborhood
criterion to removing this orthogonal noise.
-/
open QIT Matrix
open scoped ComplexOrder MatrixOrder
namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Orthogonal complement of the spectral support projector. -/
def mixedKernelProjector (σ : State a) : CMatrix a :=
  1 - psdInvSqrt σ.matrix σ.pos.isHermitian * σ.matrix * psdInvSqrt σ.matrix σ.pos.isHermitian

theorem mixedKernelProjector_pos (σ : State a) :
    (mixedKernelProjector σ).PosSemidef :=
  Matrix.le_iff.mp (psdInvSqrt_support_le_one σ.pos)

theorem mixedKernelProjector_idempotent (σ : State a) :
    mixedKernelProjector σ * mixedKernelProjector σ = mixedKernelProjector σ := by
  unfold mixedKernelProjector
  rw [sub_mul, one_mul, mul_sub, mul_one, psdInvSqrt_support_idempotent σ.pos, sub_self, sub_zero]

private theorem mixedKernelProjector_spectral (σ : State a) :
    mixedKernelProjector σ =
      (σ.pos.isHermitian.eigenvectorUnitary : CMatrix a) *
        diagonal (fun i ↦ if 0 < σ.pos.isHermitian.eigenvalues i then (0 : ℂ) else 1) *
        star (σ.pos.isHermitian.eigenvectorUnitary : CMatrix a) := by
  unfold mixedKernelProjector
  rw [psdInvSqrt_support_eq σ.pos]
  have hd : diagonal (fun i ↦ if 0 < σ.pos.isHermitian.eigenvalues i then (0 : ℂ) else 1) =
      1 - diagonal (fun i ↦ if 0 < σ.pos.isHermitian.eigenvalues i then (1 : ℂ) else 0) := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases h : 0 < σ.pos.isHermitian.eigenvalues i <;> simp [h]
    · simp [hij]
  rw [hd, mul_sub, sub_mul]
  simp

theorem mixedKernelProjector_mul (σ : State a) : mixedKernelProjector σ * σ.matrix = 0 := by
  let U : CMatrix a := σ.pos.isHermitian.eigenvectorUnitary
  let D : CMatrix a := diagonal fun i ↦ (σ.pos.isHermitian.eigenvalues i : ℂ)
  let P : CMatrix a := diagonal fun i ↦ if 0 < σ.pos.isHermitian.eigenvalues i then (0 : ℂ) else 1
  have hs : σ.matrix = U * D * star U := by
    simpa [U, D, Function.comp_def, Unitary.conjStarAlgAut_apply] using σ.pos.isHermitian.spectral_theorem
  have hp : P * D = 0 := by
    unfold P D
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      rcases (σ.pos.eigenvalues_nonneg i).eq_or_lt with h | h
      · simp [← h]
      · simp [h]
    · simp [hij]
  have hu : star U * U = 1 := by simp [U]
  rw [hs, mixedKernelProjector_spectral]
  change U * P * star U * (U * D * star U) = _
  rw [← mul_assoc, ← mul_assoc, mul_assoc (U * P) (star U), hu, mul_one,
    mul_assoc U P D, hp, mul_zero, zero_mul]

/-- Positive coefficients on both spectral sectors yield a positive definite matrix. -/
theorem mixedKernelProjector_fill (σ : State a) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ((s : ℂ) • σ.matrix + (t : ℂ) • mixedKernelProjector σ).PosDef := by
  let U := σ.pos.isHermitian.eigenvectorUnitary
  let D : CMatrix a := diagonal fun i ↦ (σ.pos.isHermitian.eigenvalues i : ℂ)
  let P : CMatrix a := diagonal fun i ↦ if 0 < σ.pos.isHermitian.eigenvalues i then (0 : ℂ) else 1
  have he : σ.matrix = (U : CMatrix a) * D * star (U : CMatrix a) := by
    simpa [U, D, Function.comp_def, Unitary.conjStarAlgAut_apply] using σ.pos.isHermitian.spectral_theorem
  have h : ((s : ℂ) • D + (t : ℂ) • P).PosDef := by
    unfold D P
    rw [← diagonal_smul, ← diagonal_smul, diagonal_add, posDef_diagonal_iff]
    intro i
    simp only [Pi.smul_apply, smul_eq_mul]
    rcases (σ.pos.eigenvalues_nonneg i).eq_or_lt with h | h
    · simp [← h, ht]
    · rw [ite_eq_left h, mul_zero, add_zero]
      exact_mod_cast mul_pos hs h
  rw [he, mixedKernelProjector_spectral]
  convert (Matrix.IsUnit.posDef_star_right_conjugate_iff
    (Unitary.isUnit_coe : IsUnit (U : CMatrix a))).mpr h using 1
  simp only [U, D, P, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem mixedKernelProjector_trace_pos (σ : State a) (hσ : ¬ σ.matrix.PosDef) :
    0 < (mixedKernelProjector σ).trace.re := by
  have h := mixedKernelProjector_pos σ
  refine lt_of_le_of_ne h.trace_nonneg.1 fun he ↦ hσ ?_
  have hz := h.trace_eq_zero_iff.mp (Complex.ext he.symm h.trace_nonneg.2.symm)
  simpa [hz] using mixedKernelProjector_fill σ one_pos one_pos

/-- The normalized projection onto the kernel is defined for singular states. -/
def mixedKernelState (σ : State a) (hσ : ¬ σ.matrix.PosDef) : State a where
  matrix := (((mixedKernelProjector σ).trace.re)⁻¹ : ℝ) • mixedKernelProjector σ
  pos := by
    rw [real_smul_cMatrix]
    exact (mixedKernelProjector_pos σ).smul (by exact_mod_cast
      (inv_pos.mpr (mixedKernelProjector_trace_pos σ hσ)).le)
  trace_eq_one := by
    have ht : (mixedKernelProjector σ).trace = ↑(mixedKernelProjector σ).trace.re :=
      Complex.ext rfl (mixedKernelProjector_pos σ).trace_nonneg.2.symm
    rw [real_smul_cMatrix, Matrix.trace_smul, smul_eq_mul]
    conv_lhs => rhs; rw [ht]
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (mixedKernelProjector_trace_pos σ hσ).ne',
      Complex.ofReal_one]

theorem mixedKernelState_mul (σ : State a) (hσ : ¬ σ.matrix.PosDef) :
    (mixedKernelState σ hσ).matrix * σ.matrix = 0 := by
  simp only [mixedKernelState, Matrix.smul_mul, mixedKernelProjector_mul, smul_zero]

theorem mixedKernelProjector_mul_state (σ : State a) (hσ : ¬ σ.matrix.PosDef) :
    mixedKernelProjector σ * (mixedKernelState σ hσ).matrix = (mixedKernelState σ hσ).matrix := by
  simp only [mixedKernelState, Matrix.mul_smul, mixedKernelProjector_idempotent]

theorem mixedKernelMix_posDef (σ : State a) (hσ : ¬ σ.matrix.PosDef) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) :
    (convexMix p p.2.1 p.2.2 σ (mixedKernelState σ hσ)).matrix.PosDef := by
  simp only [convexMix, mixedKernelState, real_smul_cMatrix, smul_smul, ← Complex.ofReal_mul]
  exact mixedKernelProjector_fill σ (sub_pos.mpr hp')
    (mul_pos hp (inv_pos.mpr (mixedKernelProjector_trace_pos σ hσ)))

/-- Reparametrize a ray by moving its endpoint halfway toward the target. -/
theorem MixedRayRepair.half {σ ξ : State (a × b)} (h : MixedRayRepair σ ξ) :
    MixedRayRepair σ (convexMix (1/2) (by norm_num) (by norm_num) σ ξ) := by
  intro η hη δ hδ
  obtain ⟨p, hp, hsmall, κ, hκ, hr⟩ := h η hη _ (show 0 < min (δ/2) (1/2) by positivity)
  obtain ⟨hd, hu⟩ := lt_min_iff.mp hsmall
  let q : unitInterval := ⟨2 * (p : ℝ), by positivity, by linarith⟩
  refine ⟨q, by change 0 < 2 * (p : ℝ); positivity, show 2 * (p : ℝ) < δ by linarith, κ, hκ, ?_⟩
  suffices he : convexMix q q.2.1 q.2.2 σ (convexMix (1/2) (by norm_num) (by norm_num) σ ξ) =
      convexMix p p.2.1 p.2.2 σ ξ by rwa [he]
  apply State.ext
  ext i j
  simp only [convexMix, q, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem schmittSutterNear_iff_kernel (σ : State (a × b)) (hσ : ¬ σ.matrix.PosDef) :
    SchmittSutterNear σ ↔ MixedRayRepair σ (mixedKernelState σ hσ) := by
  refine ⟨fun h ↦ h.ray _, fun h ↦ h.half.near ?_⟩
  exact mixedKernelMix_posDef σ hσ ⟨1/2, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)

end
end Decoupling.LOCC
