import Decoupling.LOCC.RepairSelect
import Decoupling.LOCC.RepairRank

/-!
# Low-rank approximations after projection

The normalization is by the probability of the ideal branch. A bound on
its relative error suffices even when that probability is exponentially small.
-/
open QIT Decoupling.Information Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Decoupling.LOCC.RepairSelect
noncomputable section

variable {a b r : Type} [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b]

theorem branch_approx {s d : ℕ} (ρ : State (a × b))
    (u v : r × (a × b) → ℂ) (P R : CMatrix (a × b))
    (hr : OpRankLE R d) (hv : ampNorm v ≤ 1)
    (hs : ∀ i, schmidtRank (fun x ↦ v (i,x)) ≤ s)
    {w : ℝ} (hw : 0 < w)
    (hu : partialTraceA (rankOneMatrix (applyTarget P u)) = (w:ℂ) • ρ.matrix)
    {t : ℝ} (ht : 0 < t) (ht' : 2*t < 1)
    (he : ampNormSq (applyTarget P (u-v)) ≤ t^2*w)
    (hR : ‖P-R‖ ≤ t * Real.sqrt w) :
    ∃ τ : State (a × b), schmidtNumber τ ≤ d*s ∧ traceNorm (τ.matrix - ρ.matrix) ≤ 4*t := by
  let c := (Real.sqrt w)⁻¹
  have hc : 0 < c := by unfold c; positivity
  let X := applyTarget P u
  let Y := applyTarget R v
  have hX : partialTraceA (rankOneMatrix ((c:ℂ) • X)) = ρ.matrix := by
    have heq : rankOneMatrix ((c:ℂ) • X) = ((c*c:ℝ):ℂ) • rankOneMatrix X := by
      ext i j
      simp [rankOneMatrix_apply]
      ring
    have hc' : c * c * w = 1 := by
      unfold c
      rw [← mul_inv, Real.mul_self_sqrt hw.le, inv_mul_cancel₀ hw.ne']
    rw [heq, partialTraceA_smul, show partialTraceA (rankOneMatrix X) = _ from hu, smul_smul,
      ← Complex.ofReal_mul, hc', Complex.ofReal_one, one_smul]
  have hnorm : ampNorm ((c:ℂ) • X) = 1 := by
    rw [ampNorm, ampNormSq_eq_rankOneMatrix_trace_re, ← partialTraceA_trace, hX,
      ρ.trace_eq_one, Complex.one_re, Real.sqrt_one]
  have hdist : ampNorm ((c:ℂ) • X - (c:ℂ) • Y) ≤ 2*t := by
    have h₁ := Real.sqrt_le_sqrt he
    rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le] at h₁
    have h₂ := (norm_target (P-R) v).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hR)
    have hXY : X - Y = applyTarget P (u-v) + applyTarget (P-R) v := by
      unfold X Y
      rw [applyTarget_sub]
      have hx : applyTarget P (u-v) = applyTarget P u - applyTarget P v := by
        simp only [applyTarget_eq_kronecker_mulVec, Matrix.mulVec_sub]
      rw [hx]
      abel
    rw [← smul_sub, scale_amp c hc.le, hXY]
    refine (mul_le_mul_of_nonneg_left (ampNorm_add_le _ _) hc.le).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hc.le).trans ?_
    change (Real.sqrt w)⁻¹ * (t * Real.sqrt w + t * Real.sqrt w) ≤ 2*t
    apply le_of_eq
    field_simp
    ring
  have hy (i : r) : schmidtRank (fun x ↦ ((c:ℂ) • Y) (i,x)) ≤ d*s := by
    change schmidtRank (fun x ↦ (c:ℂ) * (R *ᵥ fun z ↦ v (i,z)) x) ≤ _
    rw [schmidtRank_cmul_ne_zero (by exact_mod_cast hc.ne' : (c:ℂ) ≠ 0)]
    exact (OpRankLE.schmidtRank_mulVec hr _).trans (Nat.mul_le_mul_left _ (hs i))
  obtain ⟨τ,hτ,hd⟩ := reliabilityLiftNormalize_two ρ _ _ _ _ hX hnorm hdist ht' hy
  exact ⟨τ,hτ,hd.trans (by linarith)⟩

end
end Decoupling.LOCC.RepairSelect
