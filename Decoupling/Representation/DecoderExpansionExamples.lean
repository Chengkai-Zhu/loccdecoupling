import Decoupling.Representation.DecoderExpansion

/-! Regression checks for the collective test expansion with a reference. -/

open Matrix QIT QIT.TensorPower Decoupling.Achievability

namespace Decoupling.Representation

example (r n : ℕ) (R : Type) [Fintype R] [DecidableEq R]
    (B : CMatrix ((Fin n → Fin r) × R))
    (h : ∀ σ, Commute B (Matrix.kronecker (permMatrix n σ) (1 : CMatrix R))) :
    ∃ (m : ℕ) (f : Fin m → Matrix.unitaryGroup (Fin r) ℂ × CMatrix R),
      B = ∑ i, Matrix.kronecker (diagUnitaryMatrix r n (f i).1) (f i).2 :=
  collective_reference_expansion B h

example (T : CMatrix ((Fin 3 → Fin 2) × Fin 5)) :
    ∃ (m : ℕ) (f : Fin m → Matrix.unitaryGroup (Fin 2) ℂ × CMatrix (Fin 5)),
      psdSqrt (decoderShuffle (permUnitaryWithReference 2 3 (Fin 5)) T) =
        ∑ i, Matrix.kronecker (diagUnitaryMatrix 2 3 (f i).1) (f i).2 :=
  shuffled_test_expansion T

example (r n : ℕ) (R : Type) [Fintype R] [DecidableEq R]
    (ρ : CMatrix (Fin r)) (ω : CMatrix R) :
    decoderShuffle (permUnitaryWithReference r n R)
      (Matrix.kronecker (tensorPowMatrixPi ρ n) ω) =
        Matrix.kronecker (tensorPowMatrixPi ρ n) ω :=
  decoderShuffle_fixed _ _ (collective_target_commute ρ ω)

#print axioms permUnitaryWithReference
#print axioms collective_reference_expansion
#print axioms shuffled_test_expansion
#print axioms collective_target_commute
#print axioms collective_decoding_error_le

end Decoupling.Representation
