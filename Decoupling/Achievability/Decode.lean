import Decoupling.Representation.OccupiedChannel

/-!
# Subnormalized success with the full physical fallback

The success state lives on the support word and the reference. The ambient
isometry only embeds the word. The failure state can have support elsewhere.
-/

open scoped MatrixOrder ComplexOrder
open Matrix QIT QIT.TensorPower Decoupling.Representation

namespace Decoupling.Achievability

variable {r s h : ℕ} {Z R : Type} [Fintype Z] [DecidableEq Z] [Fintype R] [DecidableEq R]

/-- A single channel realizes both branches. It acts on the data with no
access to the reference. All traces and errors refer to its unconditional
output. -/
theorem decode (hr : 2 ≤ r) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (D : Mat r) (hD : D.PosSemidef) (ht : (D * D).trace = 1)
    (C : PolarControl r) (E : Matrix Z (Word r (s+h)) ℂ) (hE : Eᴴ * E = 1)
    (τ : State Z) (ω : State (Word r s × R))
    (hω : ω.marginalA.matrix = tensorPowMatrixPi (D * D) s) :
    let Θ := Matrix.kronecker (tensorPowMatrixPi (D * D) (s+h)) ω.marginalB.matrix
    let σ := occupiedSuccess h D C ω
    let q := occupiedFailure h D C ω
    let L := Matrix.kronecker E (1 : CMatrix R)
    let Y := ((occupiedChannel s h D C E hE τ).prod (Channel.idChannel R)).map
      (omegaMat r s h D C ω)
    0 ≤ σ ∧ σ ≤ Θ ∧ σ.trace = ((1 - q : ℝ) : ℂ) ∧
      (∃ F : CMatrix (Z × R), 0 ≤ F ∧ F.trace = (q : ℂ) ∧ Y = L * σ * Lᴴ + F) ∧
      traceNorm (Y - L * Θ * Lᴴ) ≤ 2 * q := by
  intro Θ σ q L Y
  let Ω := occupiedInput hr hh hs D hD ht C ω hω
  let J := occupiedDecoder s h D C
  let A := vacancyDecoder s J
  let F := MatrixMap.kron (decoderFallback A τ) (Channel.idChannel R).map Ω.matrix
  have hf : F.PosSemidef := MatrixMap.isCompletelyPositive_mapsPositive _
    (MatrixMap.isCompletelyPositive_kron _ _ (decoderFallback_cp A τ)
      (Channel.idChannel R).completelyPositive) _ Ω.pos
  have hJ : Jᴴ * J ≤ 1 :=
    decoderProjection_le_one (occupiedShift s h D C) (diagUnitaryGroupHom r h)
  have hy : Y = L * σ * Lᴴ + F :=
    decoderChannel_reference (permUnitaryGroupHom (Fin r) (s+h)) A
      (vacancyDecoder_contraction s J hJ) E hE τ (permUnitaryWithReference r (s+h) R)
      (fun _ ↦ rfl) (liftDecoder s R J) (fun _ _ _ _ _ ↦ rfl) Ω.matrix
  have hL : Lᴴ * L = 1 := by
    unfold L Matrix.kronecker
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hE, Matrix.one_mul, Matrix.one_kronecker_one]
  have hytr : Y.trace = 1 :=
    (((occupiedChannel s h D C E hE τ).prod (Channel.idChannel R)).tracePreserving
      Ω.matrix).trans Ω.trace_eq_one
  rw [hy, Matrix.trace_add, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hL, Matrix.one_mul] at hytr
  have hq : F.trace.re = q := by
    have hm := liftDecoder_failure_trace J Ω.matrix
    rw [mul_sub, Matrix.mul_one, Matrix.trace_sub, Ω.trace_eq_one,
      ← decodedSuccess_trace (decoderShuffle_trace (permUnitaryWithReference r (s+h) R))] at hm
    change 1 - σ.trace = _ at hm
    rw [← eq_sub_of_add_eq' hytr] at hm
    exact congrArg Complex.re hm
  have hfq : F.trace = (q : ℂ) := Complex.ext hq hf.trace_nonneg.2.symm
  obtain ⟨hσ, hdom, herr⟩ := occupiedDecoder_error_le hr hh hs D hD ht C ω hω L hL F hf hq
  refine ⟨hσ, hdom, ?_, ⟨F, hf.nonneg, hfq, hy⟩, ?_⟩
  · rw [Complex.ofReal_sub, Complex.ofReal_one, ← hfq]
    exact eq_sub_of_add_eq hytr
  rw [hy]
  exact herr

end Decoupling.Achievability
