import QIT.Core.Pure
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Exact two-dimensional amplitude amplification

The marked and unmarked components need not be chosen as coordinates.
The initial vector and the marked direction suffice, even for complex
amplitudes. Keeping the common cosine factor avoids dividing during the
recurrence.
-/

open QIT Matrix

namespace Decoupling.LOCC.RepairGrover
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Reflection about the initial vector, independent of the marked set. -/
def diffusion (ψ : PureVector X) : CMatrix X :=
  (2 : ℂ) • rankOneMatrix ψ.amp - 1

private theorem overlap_self (ψ : PureVector X) : star ψ.amp ⬝ᵥ ψ.amp = 1 := by
  rw [dotProduct_comm]
  change ψ.amp ⬝ᵥ (fun i ↦ star (ψ.amp i)) = 1
  rw [← rankOneMatrix_trace, ψ.trace_rankOne_eq_one]

private theorem rankOne_idempotent (ψ : PureVector X) :
    rankOneMatrix ψ.amp * rankOneMatrix ψ.amp = rankOneMatrix ψ.amp := by
  ext i j
  rw [Matrix.mul_apply, rankOneMatrix_apply, ← one_mul (star (ψ.amp j)), ← overlap_self ψ]
  simp only [dotProduct, Pi.star_apply, rankOneMatrix_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

theorem diffusion_adjoint (ψ : PureVector X) : (diffusion ψ)ᴴ = diffusion ψ := by
  simp [diffusion, Matrix.conjTranspose_smul]

theorem diffusion_unitary (ψ : PureVector X) : diffusion ψ ∈ Matrix.unitaryGroup X ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, diffusion_adjoint, diffusion,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, rankOne_idempotent]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem diffusion_apply (ψ : PureVector X) (v : X → ℂ) :
    diffusion ψ *ᵥ v = (2 * (star ψ.amp ⬝ᵥ v)) • ψ.amp - v := by
  rw [diffusion, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, mul_smul]
  congr 2
  funext i
  simp only [Matrix.mulVec, dotProduct, rankOneMatrix_apply, Pi.star_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem diffusion_fixes (ψ : PureVector X) : diffusion ψ *ᵥ ψ.amp = ψ.amp := by
  rw [diffusion_apply, overlap_self, mul_one, two_smul, add_sub_cancel_right]

private def c (θ : ℝ) (n : ℕ) : ℂ := (Real.cos ((2*n+1)*θ) : ℝ)
private def s (θ : ℝ) (n : ℕ) : ℂ := (Real.sin ((2*n)*θ) : ℝ)

private theorem s_step (θ : ℝ) (n : ℕ) :
    s θ (n+1) = s θ n + 2 * Real.sin θ * c θ n := by
  have he := Real.sin_sub_sin ((2*((n:ℝ)+1))*θ) ((2*n)*θ)
  rw [show (2*((n:ℝ)+1)*θ - 2*n*θ)/2 = θ by ring,
    show (2*((n:ℝ)+1)*θ + 2*n*θ)/2 = (2*n+1)*θ by ring] at he
  unfold s c
  push_cast
  exact_mod_cast (show Real.sin (2*((n:ℝ)+1)*θ) =
    Real.sin (2*n*θ) + 2 * Real.sin θ * Real.cos ((2*n+1)*θ) by linarith)

private theorem c_step (θ : ℝ) (n : ℕ) :
    c θ (n+1) = c θ n - 2 * Real.sin θ * s θ (n+1) := by
  have he := Real.cos_sub_cos ((2*((n:ℝ)+1)+1)*θ) ((2*n+1)*θ)
  rw [show ((2*((n:ℝ)+1)+1)*θ + (2*n+1)*θ)/2 = 2*(n+1)*θ by ring,
    show ((2*((n:ℝ)+1)+1)*θ - (2*n+1)*θ)/2 = θ by ring] at he
  unfold c s
  push_cast
  exact_mod_cast (show Real.cos ((2*((n:ℝ)+1)+1)*θ) =
    Real.cos ((2*n+1)*θ) - 2 * Real.sin θ * Real.sin (2*(n+1)*θ) by linarith)

private theorem one_step (ψ : PureVector X) (O : CMatrix X) (g : X → ℂ) (θ : ℝ)
    (hov : star ψ.amp ⬝ᵥ g = Real.sin θ) (hog : O *ᵥ g = -g)
    (hop : O *ᵥ ψ.amp = ψ.amp - (2 * (Real.sin θ : ℂ)) • g) (n : ℕ) :
    (diffusion ψ * O) *ᵥ (c θ n • ψ.amp + s θ n • g) =
      c θ (n+1) • ψ.amp + s θ (n+1) • g := by
  have hu : O *ᵥ (c θ n • ψ.amp + s θ n • g) =
      c θ n • ψ.amp - s θ (n+1) • g := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hop, hog, s_step]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
    ring
  rw [← Matrix.mulVec_mulVec, hu, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_smul, diffusion_fixes, diffusion_apply, hov, c_step]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- Exact amplification after k queries at angle π/(4k+2). -/
theorem amplification (ψ : PureVector X) (O : CMatrix X) (g : X → ℂ) (θ : ℝ)
    (hov : star ψ.amp ⬝ᵥ g = Real.sin θ) (hog : O *ᵥ g = -g)
    (hop : O *ᵥ ψ.amp = ψ.amp - (2 * (Real.sin θ : ℂ)) • g) (k : ℕ)
    (hk : (2*(k:ℝ)+1)*θ = Real.pi/2) (hc : Real.cos θ ≠ 0) :
    (diffusion ψ * O)^k *ᵥ ψ.amp = g := by
  have h (n : ℕ) : (diffusion ψ * O)^n *ᵥ ((Real.cos θ : ℂ) • ψ.amp) =
      c θ n • ψ.amp + s θ n • g := by
    induction n with
    | zero => simp [c,s]
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, one_step ψ O g θ hov hog hop]
  have h' := h k
  rw [Matrix.mulVec_smul, c, s, hk, Real.cos_pi_div_two, Complex.ofReal_zero, zero_smul,
    zero_add, show 2*(k:ℝ)*θ = Real.pi/2 - θ by linarith, Real.sin_pi_div_two_sub] at h'
  exact smul_right_injective _ (by exact_mod_cast hc : (Real.cos θ : ℂ) ≠ 0) h'

end
end Decoupling.LOCC.RepairGrover
