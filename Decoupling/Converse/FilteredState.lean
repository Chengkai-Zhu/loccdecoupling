import Decoupling.Converse.ProjectedState

/-! # Normalized filtering with a positive contraction -/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open QIT Matrix

namespace Decoupling.Converse

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Positive filtering costs at most the square root of the failure probability
in purified distance, including the renormalization of the successful branch. -/
theorem exists_filtered_state (α : State X) (G : CMatrix X) (hG : 0 ≤ G) (hG1 : G ≤ 1)
    (hp : 0 < payoff α (G * G)) :
    ∃ ξ : State X, ξ.matrix = (payoff α (G * G))⁻¹ • (G * α.matrix * G) ∧
      ξ.purifiedDistance α ≤ Real.sqrt (1 - payoff α (G * G)) := by
  obtain ⟨ξ, hξ, hf⟩ := exists_filtered_state_exact α G hG hp
  have hle : 0 ≤ G - G * G := by
    have h := (Matrix.le_iff.mp hG1).mul_mul_conjTranspose_same (psdSqrt G)
    have hs := psdSqrt_mul_self_of_posSemidef (Matrix.nonneg_iff_posSemidef.mp hG)
    have he : psdSqrt G * G * psdSqrt G = G * G := by
      calc
        _ = psdSqrt G * (psdSqrt G * psdSqrt G) * psdSqrt G := by rw [hs]
        _ = _ := by rw [← Matrix.mul_assoc, hs, Matrix.mul_assoc, hs]
    rw [(psdSqrt_isHermitian G).eq, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul, hs, he] at h
    exact h.nonneg
  have hacc : payoff α (G * G) ≤ payoff α G := by
    have h := payoff_nonneg α hle
    rwa [payoff, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] at h
  refine ⟨ξ, hξ, ?_⟩
  rw [State.purifiedDistance_eq, hf]
  apply Real.sqrt_le_sqrt
  apply sub_le_sub_left
  rw [le_div_iff₀ hp, ← sq]
  exact pow_le_pow_left₀ hp.le hacc _

end Decoupling.Converse
