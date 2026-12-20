import Decoupling.LOCC.MixedSmallNear

/-! Uniform first stage for a possibly singular target. The output is
a small full-rank perturbation in a prescribed direction. -/
open QIT Matrix Filter
open scoped Topology ComplexOrder MatrixOrder

namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem mixedRepair_to_ray (μ σ ξ : State (a × b)) {r : ℝ}
    (hr : (r : ℂ) • (1 : CMatrix (a × b)) ≤ ξ.matrix)
    (p : unitInterval) (hp : 0 < (p : ℝ)) (hd : μ.normalizedTraceDistance σ ≤ (p : ℝ)*r) :
    MixedRepair μ (convexMix p p.2.1 p.2.2 σ ξ) ((p : ℝ)*repairTeleportationCost a b) := by
  have h₁ : ((↑p * r : ℝ) : ℂ) • (1 : CMatrix (a × b)) ≤ (p : ℂ) • ξ.matrix := by
    rw [Matrix.le_iff, Complex.ofReal_mul, ← smul_smul, ← smul_sub]
    exact (Matrix.le_iff.mp hr).smul (by exact_mod_cast hp.le)
  have h₂ := Matrix.le_iff.mp ((mixedDifferenceBound μ σ hd).trans h₁)
  have h₃ := (h₂.smul (show (0 : ℂ) ≤ ((1 - (p : ℝ) : ℝ) : ℂ) by
    exact_mod_cast sub_nonneg.mpr p.2.2)).add (ξ.pos.smul
      (show (0 : ℂ) ≤ (((p : ℝ)^2 : ℝ) : ℂ) by exact_mod_cast sq_nonneg (p : ℝ)))
  have h : ((1 - (p : ℝ) : ℝ) : ℂ) • μ.matrix ≤ (convexMix p p.2.1 p.2.2 σ ξ).matrix := by
    rw [Matrix.le_iff]
    convert h₃ using 1
    ext i j
    simp only [convexMix, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
    ring
  obtain ⟨τ,he⟩ := mixedResidual μ _ p hp h
  rw [he]
  exact mixedRepair_binary μ τ p

end
end Decoupling.LOCC
