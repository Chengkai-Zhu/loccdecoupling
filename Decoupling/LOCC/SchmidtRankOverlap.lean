import QIT.States.MaximallyEntangled
import QIT.States.Purification.Gram
import QIT.States.Purification.ReferenceUnitary
import QIT.States.TraceNorm.Spectral
import QIT.States.TraceNorm.Variational

/-!
# Schmidt-rank bound for overlap with a maximally entangled vector

For a normalized pure vector on `a × a`, the rank of its amplitude matrix is
its Schmidt rank.  The trace-norm Cauchy--Schwarz estimate bounds its squared
overlap with the canonical maximally entangled vector by `rank / card a`.
-/

open scoped BigOperators ComplexOrder MatrixOrder

open QIT

namespace Decoupling.LOCC

noncomputable section

universe u

/-- The squared trace of a matrix is bounded by a rank bound times its
Hilbert--Schmidt square. -/
theorem normSq_trace_le_rankBound_mul_hilbertSchmidtSq
    {a : Type u} [Fintype a] [DecidableEq a] (M : CMatrix a) {r : ℝ}
    (hrank : (Module.finrank ℂ (LinearMap.range M.toEuclideanLin) : ℝ) ≤ r) :
    Complex.normSq M.trace ≤ r * hilbertSchmidtSq M := by
  have habs : ‖M.trace‖ ≤ traceNorm M := trace_abs_le_traceNorm M
  have hsq : ‖M.trace‖ ^ 2 ≤ traceNorm M ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (traceNorm_nonneg _)).2 habs
  have hmain := traceNorm_sq_le_rankBound_mul_hilbertSchmidtSq M hrank
  simpa [Complex.normSq_eq_norm_sq] using hsq.trans hmain

/-- The Hilbert--Schmidt square of the amplitude matrix of a normalized pure
vector is one. -/
theorem hilbertSchmidtSq_amplitudeMatrix {a : Type u} [Fintype a] [DecidableEq a]
    (ψ : PureVector (Prod a a)) :
    hilbertSchmidtSq ψ.amplitudeMatrix = 1 := by
  have htrace : ((star ψ.amplitudeMatrix * ψ.amplitudeMatrix).trace) = 1 := by
    calc
      (star ψ.amplitudeMatrix * ψ.amplitudeMatrix).trace =
          ∑ i : a, ∑ x : a, ψ.amp (i, x) * star (ψ.amp (i, x)) := by
        simp [Matrix.star_eq_conjTranspose, Matrix.trace, Matrix.mul_apply,
          Matrix.conjTranspose, PureVector.amplitudeMatrix, mul_comm]
      _ = (rankOneMatrix ψ.amp).trace := by
        simp [rankOneMatrix_trace, dotProduct, Fintype.sum_prod_type]
      _ = 1 := ψ.trace_rankOne_eq_one
  rw [hilbertSchmidtSq, htrace]
  simp

/-- The canonical maximally entangled overlap is the normalized trace of the
amplitude matrix. -/
theorem maximallyEntangled_overlap_eq_normalized_trace
    {a : Type u} [Fintype a] [DecidableEq a] [Nonempty a]
    (ψ : PureVector (Prod a a)) :
    (PureVector.maximallyEntangled (Equiv.refl a)).overlap ψ =
      (((Real.sqrt (Fintype.card a : ℝ) : ℝ) : ℂ)⁻¹) * ψ.amplitudeMatrix.trace := by
  classical
  let c : ℂ := (((Real.sqrt (Fintype.card a : ℝ) : ℝ) : ℂ)⁻¹)
  change (∑ z : Prod a a, star (if z.1 = z.2 then c else 0) * ψ.amp z) =
    c * ψ.amplitudeMatrix.trace
  calc
    (∑ z : Prod a a, star (if z.1 = z.2 then c else 0) * ψ.amp z) =
        ∑ i : a, c * ψ.amp (i, i) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp [c]
      · intro j _ hji
        simp [Ne.symm hji]
      · simp
    _ = c * ∑ i : a, ψ.amp (i, i) := by rw [Finset.mul_sum]
    _ = c * ψ.amplitudeMatrix.trace := by rfl

/-- The squared canonical maximally entangled overlap is exactly the squared
trace of the amplitude matrix divided by the local dimension. -/
theorem maximallyEntangled_overlapSq_eq
    {a : Type u} [Fintype a] [DecidableEq a] [Nonempty a]
    (ψ : PureVector (Prod a a)) :
    (PureVector.maximallyEntangled (Equiv.refl a)).overlapSq ψ =
      Complex.normSq ψ.amplitudeMatrix.trace / (Fintype.card a : ℝ) := by
  have hcard : 0 ≤ (Fintype.card a : ℝ) := by positivity
  have hcoeff :
      Complex.normSq (((Real.sqrt (Fintype.card a : ℝ) : ℝ) : ℂ)⁻¹) =
        (Fintype.card a : ℝ)⁻¹ := by
    rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt hcard]
  rw [PureVector.overlapSq_eq_normSq, maximallyEntangled_overlap_eq_normalized_trace,
    Complex.normSq_mul, hcoeff, div_eq_inv_mul]

/-- **Schmidt-rank overlap bound.**  A normalized pure vector whose amplitude
matrix has rank at most `r` has squared overlap at most `r / |a|` with the
canonical maximally entangled vector on `a × a`. -/
theorem maximallyEntangled_overlapSq_le_of_rankBound
    {a : Type u} [Fintype a] [DecidableEq a] [Nonempty a]
    (ψ : PureVector (Prod a a)) {r : ℝ}
    (hrank : (Module.finrank ℂ
      (LinearMap.range ψ.amplitudeMatrix.toEuclideanLin) : ℝ) ≤ r) :
    (PureVector.maximallyEntangled (Equiv.refl a)).overlapSq ψ ≤
      r / (Fintype.card a : ℝ) := by
  have hcard : 0 ≤ (Fintype.card a : ℝ) := by positivity
  have htrace := normSq_trace_le_rankBound_mul_hilbertSchmidtSq
    ψ.amplitudeMatrix hrank
  rw [hilbertSchmidtSq_amplitudeMatrix, mul_one] at htrace
  rw [maximallyEntangled_overlapSq_eq]
  simp only [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left htrace (inv_nonneg.mpr hcard)

end

end Decoupling.LOCC
