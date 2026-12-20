import Decoupling.Achievability.RegisterLayout

/-!
# Exact support reduction with a reference

A bipartite state supported on the range of an isometry in one marginal
admits a normalized compression of the whole extension. This reduction
only identifies the input state for analysis. The preprocessing channel
acts on the original physical systems.
-/

open QIT Matrix Decoupling.LOCC
open scoped ComplexOrder MatrixOrder

namespace Decoupling.Achievability
noncomputable section

variable {X Z R : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype R] [DecidableEq R]

private theorem compression_lossless (τ : State X) (U : Matrix X Z ℂ)
    (hu : Uᴴ * U = 1) (ht : (Uᴴ * τ.matrix * U).trace = 1) :
    U * (Uᴴ * τ.matrix * U) * Uᴴ = τ.matrix := by
  let P := U * Uᴴ
  have hp : P * P = P := by
    unfold P
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hu, Matrix.one_mul]
  have hph : Pᴴ = P := by simp [P]
  have htr : (τ.matrix * P).trace = 1 := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm] at ht
    exact ht
  have hc : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hp, sub_self, sub_zero]
  let A := τ.sqrtMatrix * (1 - P)
  have ha : (Aᴴ * A).trace = 0 := by
    simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hph, τ.sqrtMatrix_isHermitian.eq]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc τ.sqrtMatrix, τ.sqrtMatrix_mul_self,
      Matrix.trace_mul_comm, Matrix.mul_assoc, hc, Matrix.mul_sub, Matrix.mul_one,
      Matrix.trace_sub, τ.trace_eq_one, htr, sub_self]
  have ha' : A = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ha
  unfold A at ha'
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at ha'
  have ha'' : τ.sqrtMatrix = P * τ.sqrtMatrix := by
    simpa only [Matrix.conjTranspose_mul, hph, τ.sqrtMatrix_isHermitian.eq] using
      congrArg Matrix.conjTranspose ha'
  calc
    _ = P * τ.matrix * P := by simp only [P, Matrix.mul_assoc]
    _ = τ.matrix := by
      rw [← τ.sqrtMatrix_mul_self, ← Matrix.mul_assoc P, Matrix.mul_assoc _ τ.sqrtMatrix P,
        ← ha'', ← ha']

private theorem compressed_slice (τ : State (R × X)) (E : Matrix X Z ℂ)
    (i j : R) (u v : Z) :
    let U := Matrix.kronecker E (1 : CMatrix R)
    let S := τ.reindex (Equiv.prodComm R X)
    (Uᴴ * S.matrix * U) (u,i) (v,j) =
      (Eᴴ * (Matrix.of fun x y ↦ τ.matrix (i,x) (j,y)) * E) u v := by
  intro U S
  have ht := present_apply Eᴴ S.matrix (i,u) (j,v)
  rw [present, reindex_map_apply] at ht
  simp only [U, Matrix.kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one] at ht ⊢
  exact ht

private theorem compressed_marginal (τ : State (R × X)) (E : Matrix X Z ℂ) :
    let U := Matrix.kronecker E (1 : CMatrix R)
    let S := τ.reindex (Equiv.prodComm R X)
    partialTraceB (Uᴴ * S.matrix * U) = Eᴴ * τ.marginalB.matrix * E := by
  intro U S
  have h : τ.marginalB.matrix =
      ∑ i, Matrix.of fun x y ↦ τ.matrix (i,x) (i,y) := by
    ext x y
    rw [Matrix.sum_apply]
    rfl
  rw [h, Matrix.mul_sum, Matrix.sum_mul]
  ext u v
  rw [Matrix.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ compressed_slice τ E i i u v

private theorem present_marginal (τ : State (R × X)) (E : Matrix X Z ℂ) (hE : Eᴴ * E = 1)
    (ω : State (Z × R)) (he : τ.matrix = present E ω.matrix) :
    ω.marginalB = τ.marginalA := by
  apply State.ext
  ext i j
  change _ = ∑ x, τ.matrix (i,x) (j,x)
  simp only [he, present_apply]
  let W := Matrix.of fun u v ↦ ω.matrix (u,i) (v,j)
  change W.trace = (E * W * Eᴴ).trace
  rw [Matrix.trace_mul_cycle, hE, Matrix.one_mul]

/-- Extract an extension on the support, leaving the reference marginal unchanged.
No invertibility assumption is made on the supported marginal. -/
theorem exists_input_compression (τ : State (R × X)) (E : Matrix X Z ℂ) (hE : Eᴴ * E = 1)
    (D : CMatrix Z) (hτ : τ.marginalB.matrix = E * D * Eᴴ) :
    ∃ ω : State (Z × R), ω.marginalA.matrix = D ∧ ω.marginalB = τ.marginalA ∧
      τ.matrix = present E ω.matrix := by
  let U := Matrix.kronecker E (1 : CMatrix R)
  let S := τ.reindex (Equiv.prodComm R X)
  have hu : Uᴴ * U = 1 := by
    unfold U Matrix.kronecker
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hE, Matrix.one_mul, Matrix.one_kronecker_one]
  have hm : partialTraceB (Uᴴ * S.matrix * U) = D := by
    rw [compressed_marginal τ E, hτ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hE,
      Matrix.one_mul, Matrix.mul_assoc, hE, Matrix.mul_one]
  have ht : (Uᴴ * S.matrix * U).trace = 1 := by
    rw [← partialTraceB_trace, hm]
    have h := τ.marginalB.trace_eq_one
    rw [hτ, Matrix.trace_mul_cycle, hE, Matrix.one_mul] at h
    exact h
  let ω : State (Z × R) := ⟨_, S.pos.conjTranspose_mul_mul_same U, ht⟩
  have he : τ.matrix = present E ω.matrix := by
    have hs : U * ω.matrix * Uᴴ = S.matrix := compression_lossless S U hu ht
    ext i j
    rw [present, reindex_map_apply, hs]
    rfl
  exact ⟨ω, hm, present_marginal τ E hE ω he, he⟩

end
end Decoupling.Achievability
