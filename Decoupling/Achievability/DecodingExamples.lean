import Decoupling.Achievability.Decoding

/-! Regression tests for the decoding estimate, including both endpoint failure masses. -/

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix QIT

namespace Decoupling.Achievability

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- With no failure the linear estimate has zero right-hand side. -/
example (Θ : State a) :
    traceNorm (Θ.matrix + 0 - Θ.matrix) ≤ 0 := by
  simpa only [mul_zero] using traceNorm_le_two_mul_failure
    (σ := Θ.matrix) (Θ := Θ.matrix) (F := 0) (q := 0) le_rfl
    Matrix.PosSemidef.zero (by rw [Θ.trace_eq_one, Complex.one_re])
    (by rw [Θ.trace_eq_one, Complex.one_re, sub_zero]) (by simp)

/-- A rectangular contraction interpreting total failure needs no inverse. -/
example (Θ F : State a) :
    traceNorm (F.matrix - Θ.matrix) ≤ 2 := by
  let W : Unit →* Matrix.unitaryGroup a ℂ := 1
  let J : Matrix (a × Unit) a ℂ := 0
  have hfix : ∀ g, Commute Θ.matrix (W g).1 := fun _ ↦ Commute.one_right _
  have hJ : Jᴴ * J ≤ 1 := by
    simp only [J, Matrix.conjTranspose_zero, Matrix.zero_mul]
    exact Matrix.PosSemidef.one.nonneg
  have h := decodedSuccess_error_le W Θ hfix Θ J hJ
    (fun B : CMatrix a ↦ B) (fun B ↦ B)
    (fun B _ ↦ ⟨1, fun _ ↦ B, by simp⟩) (by simp [J])
    (by intro i j; rfl) 1 (by simp) F.matrix F.pos (q := 1)
    (by simp [J, Θ.trace_eq_one]) (by simp [F.trace_eq_one])
  have hzero : partialTraceB (0 : CMatrix (a × Unit)) = 0 := by
    ext i j
    simp [partialTraceB]
  simpa [decodedSuccess, J, decoderShuffle, hzero] using h

/-- The constant two is attained by a complete failure between orthogonal pure states. -/
example : traceNorm (Matrix.diagonal ![(-1 : ℂ), 1]) = 2 := by
  let H : CMatrix (Fin 2) := Matrix.diagonal ![(-1 : ℂ), 1]
  have hH : Hᴴ * H = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [H, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, Fin.sum_univ_two]
  have hs : psdSqrt (1 : CMatrix (Fin 2)) = 1 := by
    apply CFC.sqrt_unique
    · exact Matrix.one_mul _
    · exact Matrix.PosSemidef.one.nonneg
  change (psdSqrt (Hᴴ * H)).trace.re = 2
  rw [hH, hs]
  norm_num [Matrix.trace, Fin.sum_univ_two]

/-- Shuffling is the identity for the trivial action. -/
example (X : CMatrix a) : decoderShuffle (1 : Unit →* Matrix.unitaryGroup a ℂ) X = X :=
  decoderShuffle_fixed _ X (fun _ ↦ Commute.one_right _)

/-- An arbitrary operator on a system with a reference admits a finite product expansion. -/
example (B : CMatrix (a × b)) :
    ∃ (m : ℕ) (f : Fin m → CMatrix a × CMatrix b),
      B = ∑ i, Matrix.kronecker (f i).1 (f i).2 :=
  decoder_reference_expansion (fun _ : Empty ↦ (1 : CMatrix a)) id
    (fun A _ ↦ Submodule.subset_span ⟨A, rfl⟩) B (fun g ↦ g.elim)

/-- Pairwise equality suffices even if the chosen summands are redundant. -/
example (Θ : CMatrix a) (Ω : CMatrix b) (U : CMatrix a) (L : CMatrix b)
    (hm : (Ω * (Lᴴ * L)).trace = (Θ * (Uᴴ * U)).trace) :
    (Ω * ((L + L)ᴴ * (L + L))).trace = (Θ * ((U + U)ᴴ * (U + U))).trace := by
  simpa only [Fin.sum_univ_two] using decoder_square_moment (Ω := Ω) (Θ := Θ)
    (fun _ : Fin 2 ↦ U) (fun _ ↦ L) (fun _ _ ↦ hm)

#print axioms traceNorm_le_two_mul_failure
#print axioms decoder_le_of_positive_tests
#print axioms decoder_pair_moment
#print axioms decoder_square_moment
#print axioms decoder_compression_le
#print axioms decodedSuccess
#print axioms decodedSuccess_pos
#print axioms decodedSuccess_trace
#print axioms decoder_reference_expansion
#print axioms decodedSuccess_le
#print axioms decoderShuffle
#print axioms decoderShuffle_pos
#print axioms decoderShuffle_selfAdjoint
#print axioms decoderShuffle_fixed
#print axioms decoderShuffle_trace
#print axioms decoderShuffle_commute
#print axioms decoderShuffle_psdSqrt_commute
#print axioms decodedSuccess_error_le

end Decoupling.Achievability
