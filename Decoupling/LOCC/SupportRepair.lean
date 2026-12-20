import Decoupling.LOCC.MixedRay
import QIT.States.Schatten

/-!
# Repair in a fixed direction orthogonal to a singular target

A fixed direction supported on the entire kernel of the target suffices.
The midpoint of the two states has a positive spectral floor, so the
forward repair reaches the orthogonal mixture with twice its mixing weight.
-/

open QIT Matrix
open scoped ComplexOrder MatrixOrder

namespace Decoupling.LOCC

noncomputable section

variable {X a b : Type} [Fintype X] [DecidableEq X]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Orthogonal projector onto the support of the target. -/
def repairSupport (σ : State X) : CMatrix X :=
  positiveSpectralProjector σ.matrix σ.pos.isHermitian

theorem repairSupport_pos (σ : State X) : (repairSupport σ).PosSemidef :=
  positiveSpectralProjector_posSemidef _ _

theorem repairSupport_le_one (σ : State X) : repairSupport σ ≤ 1 :=
  positiveSpectralProjector_le_one _ _

theorem repairSupport_idem (σ : State X) : repairSupport σ * repairSupport σ = repairSupport σ :=
  positiveSpectralProjector_idempotent _ _

theorem repairSupport_fixes (σ : State X) :
    repairSupport σ * σ.matrix = σ.matrix ∧ σ.matrix * repairSupport σ = σ.matrix := by
  have h := supportProjector_fixes_of_supports σ.pos σ.pos (Matrix.Supports.refl _)
  dsimp only at h
  rw [psdInvSqrt_support_eq σ.pos] at h
  exact h

/-- The spectral gap is taken only on the support, so σ may be singular. -/
theorem repairSupport_floor (σ : State X) :
    ∃ r : ℝ, 0 < r ∧ (r : ℂ) • repairSupport σ ≤ σ.matrix := by
  let τ := psdSupportCompressedState σ σ.pos (Matrix.Supports.refl _)
  let V := psdSupportIsometry σ.matrix σ.pos
  have hv : V * Vᴴ = repairSupport σ :=
    (psdSupportIsometry_mul_conjTranspose_eq_supportProjector _ σ.pos).trans
      (psdInvSqrt_support_eq σ.pos)
  have hτ : V * τ.matrix * Vᴴ = σ.matrix := psdSupportCompress_reconstruct_self _ σ.pos
  obtain ⟨r, hr, h⟩ := mixedEigenvalueFloor τ (psdSupportCompress_self_posDef _ σ.pos)
  have hv' := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same V
  rw [Matrix.mul_sub, Matrix.sub_mul, hτ, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, hv] at hv'
  exact ⟨r, hr, Matrix.le_iff.mpr hv'⟩

theorem supportRepair_normalize_positive {A : CMatrix X} (hA : A.PosSemidef)
    (ht : 0 < A.trace.re) :
    ∃ χ : State X, A.trace.re • χ.matrix = A := by
  have hn : (A.trace.re : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  refine ⟨⟨(A.trace.re : ℂ)⁻¹ • A, hA.smul (inv_nonneg.mpr (by exact_mod_cast ht.le)),
    ?_⟩, ?_⟩
  · rw [Matrix.trace_smul, smul_eq_mul]
    exact (congrArg ((A.trace.re : ℂ)⁻¹ * ·) (posSemidef_trace_eq_re_coe hA)).trans
      (inv_mul_cancel₀ hn)
  · rw [real_smul_cMatrix, smul_inv_smul₀ hn]

def supportHalfWeight : unitInterval := ⟨1/2, by norm_num, by norm_num⟩

/-- A normalized state on the orthogonal complement makes the midpoint uniformly positive. -/
theorem exists_repair_complement (σ : State X) (hn : repairSupport σ ≠ 1) :
    ∃ χ : State X, σ.matrix * χ.matrix = 0 ∧ ∃ r : ℝ, 0 < r ∧
      (r : ℂ) • (1 : CMatrix X) ≤ (convexMix supportHalfWeight supportHalfWeight.2.1
        supportHalfWeight.2.2 σ χ).matrix := by
  let Q := 1 - repairSupport σ
  have hQ : Q.PosSemidef := Matrix.le_iff.mp (repairSupport_le_one σ)
  have ht : 0 < Q.trace.re := by
    refine lt_of_le_of_ne hQ.trace_nonneg.1 ?_
    intro h
    have hz : Q = 0 := hQ.trace_eq_zero_iff.mp
      (Complex.ext h.symm hQ.trace_nonneg.2.symm)
    exact hn (sub_eq_zero.mp hz).symm
  obtain ⟨χ, hχ⟩ := supportRepair_normalize_positive hQ ht
  obtain ⟨d, hd, hdσ⟩ := repairSupport_floor σ
  let m := min d Q.trace.re⁻¹
  refine ⟨χ, ?_, m/2, by unfold m; positivity, ?_⟩
  · have hh : σ.matrix * Q = 0 := by
      rw [show Q = 1 - repairSupport σ from rfl, Matrix.mul_sub, Matrix.mul_one,
        (repairSupport_fixes σ).2, sub_self]
    rw [← hχ, Matrix.mul_smul] at hh
    exact (smul_eq_zero.mp hh).resolve_left ht.ne'
  · rw [← real_smul_cMatrix] at hdσ
    have h1 : m • repairSupport σ ≤ σ.matrix :=
      (smul_le_smul_of_nonneg_right (min_le_left _ _) (repairSupport_pos σ).nonneg).trans hdσ
    have h2 : m • Q ≤ χ.matrix := by
      refine (smul_le_smul_of_nonneg_right (min_le_right _ _) hQ.nonneg).trans_eq ?_
      exact (congrArg (Q.trace.re⁻¹ • ·) hχ.symm).trans (inv_smul_smul₀ ht.ne' _)
    have h := smul_le_smul_of_nonneg_left (add_le_add h1 h2) (show (0 : ℝ) ≤ 1/2 by norm_num)
    rw [← smul_add, show repairSupport σ + Q = 1 by unfold Q; abel,
      smul_smul, show (1/2 : ℝ) * m = m/2 by ring, smul_add] at h
    change ((m/2 : ℝ) : ℂ) • (1 : CMatrix X) ≤
      ((1 - 1/2 : ℝ) : ℂ) • σ.matrix + ((1/2 : ℝ) : ℂ) • χ.matrix
    rw [show (1 - 1/2 : ℝ) = 1/2 by norm_num, ← real_smul_cMatrix, ← real_smul_cMatrix,
      ← real_smul_cMatrix]
    exact h

/-- A fixed orthogonal direction works at every sufficiently small weight.
The admissible distance shrinks linearly with the mixing weight. -/
theorem mixedRepair_to_orthogonal_ray (σ : State (a × b)) (hn : repairSupport σ ≠ 1) :
    ∃ χ : State (a × b), σ.matrix * χ.matrix = 0 ∧ ∃ r : ℝ, 0 < r ∧
      ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) ≤ 1/2 → ∀ μ : State (a × b),
        μ.normalizedTraceDistance σ ≤ (p : ℝ)*r →
        MixedRepair μ (convexMix p p.2.1 p.2.2 σ χ)
          (2 * (p : ℝ) * repairTeleportationCost a b) := by
  obtain ⟨χ, ho, r, hr, hf⟩ := exists_repair_complement σ hn
  refine ⟨χ, ho, 2*r, by positivity, fun p hp hhalf μ hd => ?_⟩
  let q : unitInterval := ⟨2 * (p:ℝ), by positivity, by linarith⟩
  let ξ := convexMix supportHalfWeight supportHalfWeight.2.1 supportHalfWeight.2.2 σ χ
  have he : convexMix p p.2.1 p.2.2 σ χ = convexMix q q.2.1 q.2.2 σ ξ := by
    apply State.ext
    ext i j
    simp only [convexMix, ξ, supportHalfWeight, q, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  rw [he]
  exact mixedRepair_to_ray μ σ ξ hf q (by change 0 < 2*(p:ℝ); positivity)
    (by change _ ≤ 2*(p:ℝ)*r; linarith)

/-- Sequential composition of two repairs with their summed rate. -/
theorem MixedRepair.trans {μ τ σ : State (a × b)} {κ κ' : ℝ}
    (h₁ : MixedRepair μ τ κ) (h₂ : MixedRepair τ σ κ') : MixedRepair μ σ (κ + κ') :=
  h₁.then h₂

/-- The mixing weight can be chosen directly from the normalized trace distance. -/
theorem mixedRepair_to_orthogonal_ray_of_distance (σ : State (a × b))
    (hn : repairSupport σ ≠ 1) :
    ∃ χ : State (a × b), σ.matrix * χ.matrix = 0 ∧ ∃ r : ℝ, 0 < r ∧
      ∀ μ : State (a × b), 0 < μ.normalizedTraceDistance σ →
        μ.normalizedTraceDistance σ ≤ r/2 →
        ∃ p : unitInterval, (p:ℝ) = μ.normalizedTraceDistance σ / r ∧
          MixedRepair μ (convexMix p p.2.1 p.2.2 σ χ)
            (2 * (p:ℝ) * repairTeleportationCost a b) := by
  obtain ⟨χ, ho, r, hr, hf⟩ := mixedRepair_to_orthogonal_ray σ hn
  refine ⟨χ, ho, r, hr, fun μ hd hμ => ?_⟩
  have hp := div_pos hd hr
  have hhalf : μ.normalizedTraceDistance σ / r ≤ 1/2 := (div_le_iff₀ hr).mpr (by linarith)
  let p : unitInterval := ⟨_, hp.le, hhalf.trans (by norm_num)⟩
  exact ⟨p, rfl, hf p hp hhalf μ (div_mul_cancel₀ _ hr.ne').symm.le⟩

private theorem orthogonal_repair_iff_of_radius (σ χ : State (a × b)) {r : ℝ}
    (hr : 0 < r) (hf : ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) ≤ 1/2 →
      ∀ μ : State (a × b), μ.normalizedTraceDistance σ ≤ (p : ℝ)*r →
        MixedRepair μ (convexMix p p.2.1 p.2.2 σ χ)
          (2 * (p : ℝ) * repairTeleportationCost a b)) :
    SchmittSutterNear σ ↔ MixedRayRepair σ χ := by
  refine ⟨fun h => h.ray χ, fun h η hη => ?_⟩
  obtain ⟨q, hq, hcost⟩ := mixedSmallFraction (repairTeleportationCost a b) (half_pos hη)
  obtain ⟨p, hp, hpq, κ, hκ, hχ⟩ := h _ (half_pos hη) ((q:ℝ)/2) (half_pos hq)
  have hpc := (mul_le_mul_of_nonneg_right (show 2*(p:ℝ) ≤ (q:ℝ) by linarith)
    (Nat.cast_nonneg (α := ℝ) (repairTeleportationCost a b))).trans_lt hcost
  have hhalf : (p:ℝ) ≤ 1/2 := hpq.le.trans (by linarith [q.2.2])
  refine ⟨(p:ℝ)*r, mul_pos hp hr, fun μ _ hd => ?_⟩
  have hμ := hf p hp hhalf μ (lt_min_iff.mp hd).1.le
  exact ⟨_, by linarith, (hμ.trans hχ).schmittSutterLemma21⟩

/-- For a singular target, one fixed orthogonal direction suffices. -/
theorem exists_orthogonal_repair_direction (σ : State (a × b)) (hn : repairSupport σ ≠ 1) :
    ∃ χ : State (a × b), σ.matrix * χ.matrix = 0 ∧
      (SchmittSutterNear σ ↔ MixedRayRepair σ χ) := by
  obtain ⟨χ, ho, _, hr, hf⟩ := mixedRepair_to_orthogonal_ray σ hn
  exact ⟨χ, ho, orthogonal_repair_iff_of_radius σ χ hr hf⟩

/-- It suffices to repair arbitrarily small orthogonal mixtures of a fixed target. -/
theorem schmittSutterNear_of_orthogonal (σ : State (a × b))
    (h : ∀ χ : State (a × b), σ.matrix * χ.matrix = 0 → MixedRayRepair σ χ) :
    SchmittSutterNear σ := by
  intro η hη
  by_cases hs : repairSupport σ = 1
  · obtain ⟨r, hr, hf⟩ := repairSupport_floor σ
    rw [hs] at hf
    obtain ⟨p, hp, hc⟩ := mixedSmallFraction (repairTeleportationCost a b) hη
    refine ⟨(p:ℝ)*r, mul_pos hp hr, fun μ _ hd => ?_⟩
    have hμ := mixedRepair_to_ray μ σ σ hf p hp (lt_min_iff.mp hd).1.le
    have he : convexMix p p.2.1 p.2.2 σ σ = σ := by
      apply State.ext
      change ((1 - (p:ℝ) : ℝ) : ℂ) • σ.matrix + (p:ℂ) • σ.matrix = σ.matrix
      rw [← add_smul, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_smul]
    rw [he] at hμ
    exact ⟨_, hc, hμ.schmittSutterLemma21⟩
  obtain ⟨χ, ho, r, hr, hf⟩ := mixedRepair_to_orthogonal_ray σ hs
  exact (orthogonal_repair_iff_of_radius σ χ hr hf).mpr (h χ ho) η hη

/-- The local repair criterion is equivalent to its restriction to orthogonal directions. -/
theorem schmittSutterNear_iff_orthogonal (σ : State (a × b)) :
    SchmittSutterNear σ ↔ ∀ χ : State (a × b), σ.matrix * χ.matrix = 0 → MixedRayRepair σ χ :=
  ⟨fun h χ _ => h.ray χ, schmittSutterNear_of_orthogonal σ⟩

end
end Decoupling.LOCC
