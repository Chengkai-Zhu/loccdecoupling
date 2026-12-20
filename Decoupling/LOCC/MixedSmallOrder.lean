import Decoupling.LOCC.ReliabilityPositiveRate
import QIT.States.TraceNorm.PositivePart
import QIT.States.TraceNorm.Spectral
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

open QIT Matrix Filter
open scoped Topology ComplexOrder MatrixOrder

namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem mixedEigenvalueFloor (σ : State a) (hσ : σ.matrix.PosDef) :
    ∃ r : ℝ, 0 < r ∧ (r : ℂ) • (1 : CMatrix a) ≤ σ.matrix := by
  have : Nonempty a := by
    by_contra! hempty
    simpa [Matrix.trace] using σ.trace_eq_one
  obtain ⟨r,hr,h⟩ := (CFC.exists_pos_algebraMap_le_iff σ.matrix
    σ.pos.isHermitian.isSelfAdjoint).mpr fun _ hx ↦ hσ.isStrictlyPositive.spectrum_pos hx
  rw [Algebra.algebraMap_eq_smul_one, real_smul_cMatrix] at h
  exact ⟨r,hr,h⟩

theorem mixedDifferenceBound (μ σ : State a) {r : ℝ} (hr : μ.normalizedTraceDistance σ ≤ r) :
    μ.matrix - σ.matrix ≤ (r : ℂ) • (1 : CMatrix a) := by
  calc
    _ = (μ.matrix-σ.matrix)⁺ - (μ.matrix-σ.matrix)⁻ := State.sub_eq_posPart_sub_negPart _ _
    _ ≤ (μ.matrix-σ.matrix)⁺ := sub_le_self _ (negPart_posSemidef _).nonneg
    _ ≤ (μ.normalizedTraceDistance σ : ℂ) • (1 : CMatrix a) := by
      rw [State.normalizedTraceDistance_eq_posPart_trace]
      exact State.posSemidef_le_trace_re_smul_one (posPart_posSemidef _)
    _ ≤ _ := by
      rw [Matrix.le_iff, ← sub_smul]
      exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr (by exact_mod_cast hr))

theorem mixedResidual (μ σ : State a) (p : unitInterval) (hp : 0 < (p : ℝ))
    (h : ((1 - (p : ℝ) : ℝ) : ℂ) • μ.matrix ≤ σ.matrix) :
    ∃ τ : State a, σ = convexMix p p.2.1 p.2.2 μ τ := by
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  let τ : State a := {
    matrix := (p : ℂ)⁻¹ • (σ.matrix - ((1 - (p : ℝ) : ℝ) : ℂ) • μ.matrix)
    pos := (Matrix.le_iff.mp h).smul (inv_nonneg.mpr (by exact_mod_cast hp.le))
    trace_eq_one := by
      rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, μ.trace_eq_one, σ.trace_eq_one,
        smul_eq_mul, smul_eq_mul, mul_one, Complex.ofReal_sub, Complex.ofReal_one, sub_sub_cancel,
        inv_mul_cancel₀ hn] }
  refine ⟨τ, State.ext ?_⟩
  simp only [τ, convexMix, smul_smul, mul_inv_cancel₀ hn, one_smul, add_sub_cancel]

theorem mixedDomination (μ σ : State a) {r : ℝ}
    (hr : (r : ℂ) • (1 : CMatrix a) ≤ σ.matrix) (p : unitInterval)
    (h : μ.normalizedTraceDistance σ ≤ (p : ℝ)*r) :
    ((1 - (p : ℝ) : ℝ) : ℂ) • μ.matrix ≤ σ.matrix := by
  have h₁ : ((↑p * r : ℝ) : ℂ) • (1 : CMatrix a) ≤ (p : ℂ) • σ.matrix := by
    rw [Matrix.le_iff, Complex.ofReal_mul, ← smul_smul, ← smul_sub]
    exact (Matrix.le_iff.mp hr).smul (by exact_mod_cast p.2.1)
  have h₂ := Matrix.le_iff.mp ((mixedDifferenceBound μ σ h).trans h₁)
  have h₃ := (h₂.smul (show (0 : ℂ) ≤ ((1 - (p : ℝ) : ℝ) : ℂ) by
    exact_mod_cast sub_nonneg.mpr p.2.2)).add (σ.pos.smul
      (show (0 : ℂ) ≤ (((p : ℝ)^2 : ℝ) : ℂ) by exact_mod_cast sq_nonneg (p : ℝ)))
  rw [Matrix.le_iff]
  convert h₃ using 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  ring

end
end Decoupling.LOCC
