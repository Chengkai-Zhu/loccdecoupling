import Decoupling.LOCC.GateSimulation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Exact exponential formula for involution rotation gates

This module proves the closed-form/matrix-exponential connection used by the
weak-gate simulation lemma. For `K² = 1`, the exponential series splits into its
even and odd terms and is exactly `cos x • 1 + I sin x • K`. In particular,
`rotationGate_eq_exp` identifies `rotationGate x A B` with the matrix
exponential of `I x A ⊗ B`, without requiring Hermiticity for this algebraic
identity. The remaining `hLie` obligations in `GateSimulation` are the Lie
product formula and the Hermitian-involution expansion, not this identity.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix Matrix.Norms.L2Operator Nat

open QIT

namespace Decoupling.LOCC

noncomputable section

private lemma involution_pow_two_mul {s : Type} [Fintype s] [DecidableEq s]
    (K : CMatrix s) (hK : K * K = 1) (n : ℕ) : K ^ (2 * n) = 1 := by
  rw [pow_mul, pow_two, hK, one_pow]

private lemma involution_pow_two_mul_add_one {s : Type} [Fintype s] [DecidableEq s]
    (K : CMatrix s) (hK : K * K = 1) (n : ℕ) : K ^ (2 * n + 1) = K := by
  rw [pow_succ, involution_pow_two_mul K hK n, one_mul]

/-- The exponential of a real scalar multiple of `I` times an involution. -/
theorem exp_involution (s : Type) [Fintype s] [DecidableEq s]
    (x : ℝ) (K : CMatrix s) (hK : K * K = 1) :
    NormedSpace.exp ((Complex.I * (x : ℂ)) • K) =
      (Real.cos x : ℂ) • 1 +
        (Complex.I * (Real.sin x : ℂ)) • K := by
  let +nondep : NormedAlgebra ℚ (CMatrix s) :=
    NormedAlgebra.restrictScalars ℚ ℂ (CMatrix s)
  let c : ℂ := Complex.I * (x : ℂ)
  let q : ℂ := (x : ℂ) * Complex.I
  have hc : c = q := by
    dsimp [c, q]
    ring
  have hexp : HasSum (fun n : ℕ => (n !⁻¹ : ℂ) • (c • K) ^ n)
      (NormedSpace.exp (c • K)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • K)
  have hsplit := (Nat.divModEquiv 2).symm.hasSum_iff.mpr hexp
  dsimp [Function.comp_def] at hsplit
  have hpair : HasSum (fun n : ℕ =>
      ((2 * n) !⁻¹ : ℂ) • (c • K) ^ (2 * n) +
        ((2 * n + 1) !⁻¹ : ℂ) • (c • K) ^ (2 * n + 1))
      (NormedSpace.exp (c • K)) := by
    refine hsplit.prod_fiberwise fun k => ?_
    convert! hasSum_fintype (_ : Fin 2 → CMatrix s) using 1
    rw [Fin.sum_univ_two]
    simp [Nat.divModEquiv, mul_comm]
  have hcos : HasSum
      (fun n : ℕ => (q ^ (2 * n) / ((2 * n)! : ℂ)) • (1 : CMatrix s))
      ((Real.cos x : ℂ) • 1) := by
    simpa only [Complex.ofReal_cos, q] using
      (Complex.hasSum_cos' (x : ℂ)).smul_const (1 : CMatrix s)
  have hsin : HasSum
      (fun n : ℕ =>
        (Complex.I * (q ^ (2 * n + 1) / ((2 * n + 1)! : ℂ) / Complex.I)) • K)
      ((Complex.I * (Real.sin x : ℂ)) • K) := by
    simpa only [smul_eq_mul, Complex.ofReal_sin, q] using
      ((Complex.hasSum_sin' (x : ℂ)).const_smul Complex.I).smul_const K
  have heven (n : ℕ) :
      ((2 * n) !⁻¹ : ℂ) • (c • K) ^ (2 * n) =
        (q ^ (2 * n) / ((2 * n)! : ℂ)) • (1 : CMatrix s) := by
    rw [smul_pow, involution_pow_two_mul K hK n, smul_smul]
    congr 1
    rw [hc]
    simp [div_eq_mul_inv, mul_comm]
  have hodd (n : ℕ) :
      ((2 * n + 1) !⁻¹ : ℂ) • (c • K) ^ (2 * n + 1) =
        (Complex.I * (q ^ (2 * n + 1) / ((2 * n + 1)! : ℂ) / Complex.I)) • K := by
    rw [smul_pow, involution_pow_two_mul_add_one K hK n, smul_smul]
    congr 1
    rw [hc]
    calc
      ((2 * n + 1)! : ℂ)⁻¹ * q ^ (2 * n + 1) =
          -((Complex.I * Complex.I) *
            (q ^ (2 * n + 1) * ((2 * n + 1)! : ℂ)⁻¹)) := by
              rw [Complex.I_mul_I]
              ring
      _ = Complex.I *
          (q ^ (2 * n + 1) / ((2 * n + 1)! : ℂ) / Complex.I) := by
              rw [Complex.div_I]
              simp only [div_eq_mul_inv]
              ring
  have hpair' : HasSum (fun n : ℕ =>
      (q ^ (2 * n) / ((2 * n)! : ℂ)) • (1 : CMatrix s) +
        (Complex.I * (q ^ (2 * n + 1) / ((2 * n + 1)! : ℂ) / Complex.I)) • K)
      (NormedSpace.exp (c • K)) := by
    simpa only [heven, hodd] using hpair
  exact hpair'.unique (hcos.add hsin)

/-- The closed-form rotation gate is exactly the matrix exponential. -/
theorem rotationGate_eq_exp (a b : Type) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (x : ℝ) (A : CMatrix a) (B : CMatrix b)
    (hA2 : A * A = 1) (hB2 : B * B = 1) :
    NormedSpace.exp
        ((Complex.I * (x : ℂ)) • Matrix.kronecker A B) =
      rotationGate x A B := by
  have hK : Matrix.kronecker A B * Matrix.kronecker A B = 1 := by
    simp only [Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, hA2, hB2, Matrix.one_kronecker_one]
  unfold rotationGate
  exact exp_involution (Prod a b) x (Matrix.kronecker A B) hK

end

end Decoupling.LOCC
