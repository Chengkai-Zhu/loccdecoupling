/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Decoupling.Achievability.DirectionMarginals
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Fourier inversion for the compatible count law

The sampling period is `n + s + 1`. Positivity follows by averaging
the powers of a phase times a unitary of finite order.
-/

open scoped MatrixOrder ComplexOrder Matrix
open QIT Decoupling.Flagged

namespace Decoupling.Achievability

noncomputable section

namespace DirectionFourier

def angle (m l : ℕ) : ℝ := 2 * Real.pi * (l:ℝ) / m

def phase (m : ℕ) (k : ℤ) (l : ℕ) : ℂ :=
  Complex.exp (-((((2 * Real.pi : ℝ) : ℂ) * Complex.I * (k : ℂ) * (l : ℂ)) / (m:ℂ)))

private def ζ (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)

private theorem ζ_primitive {m : ℕ} (hm : 0 < m) : IsPrimitiveRoot (ζ m) m :=
  Complex.isPrimitiveRoot_exp m hm.ne'

theorem phase_sub (m l : ℕ) (k : ℤ) (j : ℕ) :
    phase m (k - j) l = phase m k l * Complex.exp (angle m l * Complex.I)^j := by
  unfold angle phase
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_mul (m : ℕ) (k : ℤ) (l : ℕ) :
    phase m k l = (phase m k 1)^l := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem phase_nat (m l k : ℕ) : phase m k l = ((ζ m)^k)⁻¹ ^ l := by
  rw [phase_mul]
  congr 1
  unfold phase ζ
  rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

private theorem exp_angle (m l : ℕ) : Complex.exp (angle m l * Complex.I) = ζ m ^ l := by
  unfold angle ζ
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem geometric {z : ℂ} {m : ℕ} (h : z^m = 1) (hne : z ≠ 1) :
    ∑ l ∈ Finset.range m, z^l = 0 := by
  have g := geom_sum_mul z m
  rw [h, sub_self] at g
  exact (mul_eq_zero.mp g).resolve_right (sub_ne_zero.mpr hne)

theorem orthogonal {m i j : ℕ} (hm : 0 < m) (hi : i < m) (hj : j < m) :
    ∑ l ∈ Finset.range m, phase m i l * Complex.exp (angle m l * Complex.I)^j =
      if i = j then (m:ℂ) else 0 := by
  have hp := ζ_primitive hm
  have hz : ζ m ≠ 0 := Complex.exp_ne_zero _
  simp_rw [phase_nat, exp_angle, pow_right_comm (ζ m) _ j, ← mul_pow]
  by_cases h : i = j
  · subst j
    simp [hz]
  · rw [ite_eq_right h]
    apply geometric
    · rw [mul_pow, inv_pow, pow_right_comm, hp.pow_eq_one, pow_right_comm,
        hp.pow_eq_one, one_pow, one_pow, inv_one, one_mul]
    · intro H
      have he := (inv_mul_eq_one₀ (pow_ne_zero i hz)).mp H
      exact h (hp.pow_inj hi hj he)

/-- Recover the individual masses from the sampled binomial characteristic
function. -/
theorem binomial_inversion {n m i : ℕ} (hn : n < m) (hi : i ≤ n) (p : ℝ) :
    (m:ℂ)⁻¹ * ∑ l ∈ Finset.range m, phase m i l *
      (1 - (p:ℂ) + (p:ℂ) * Complex.exp (angle m l * Complex.I)) ^ n =
        (binomialWeight n p i : ℂ) := by
  have hm : 0 < m := by omega
  have hexp (l : ℕ) :
      (1 - (p:ℂ) + (p:ℂ) * Complex.exp (angle m l * Complex.I)) ^ n =
      ∑ j ∈ Finset.range (n+1), (binomialWeight n p j : ℂ) *
        Complex.exp (angle m l * Complex.I)^j := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [binomialWeight, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow,
      Complex.ofReal_sub, Complex.ofReal_one, mul_pow]
    ring
  conv_lhs =>
    rhs
    simp only [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (j : ℕ) (hj : j ∈ Finset.range (n+1)) :
      (∑ l ∈ Finset.range m, phase m i l *
        ((binomialWeight n p j : ℂ) * Complex.exp (angle m l * Complex.I)^j)) =
      (binomialWeight n p j : ℂ) * (if i = j then (m:ℂ) else 0) := by
    rw [← orthogonal hm (by omega : i < m) (by simp at hj; omega : j < m), Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _
  rw [Finset.sum_congr rfl he]
  simp [hi, hm.ne', mul_comm]

theorem phase_sum {n s l : ℕ} (hl : l < n+s+1) :
    ∑ k ∈ Finset.Icc (-(s:ℤ)) n, phase (n+s+1) k l =
      if l = 0 then ((n+s+1:ℕ):ℂ) else 0 := by
  let m := n+s+1
  have he : ∑ k ∈ Finset.Icc (-(s:ℤ)) n, phase m k l =
      ∑ j ∈ Finset.range m, phase m ((j:ℤ)-s) l := by
    refine Finset.sum_bij' (fun k _ => (k+s).toNat) (fun j _ => (j:ℤ)-s)
      ?_ ?_ ?_ ?_ ?_ <;> intro x hx <;> simp only [Finset.mem_range, Finset.mem_Icc, m] at *
    · omega
    · omega
    · omega
    · omega
    · congr 1; omega
  have hcomm (j : ℕ) : phase m j l = phase m l j := by
    unfold phase
    congr 1
    push_cast
    ring
  have ho := orthogonal (m := m) (i := l) (j := 0) (by omega) hl (by omega)
  simp only [pow_zero, mul_one] at ho
  rw [he]
  simp_rw [phase_sub, hcomm]
  rw [← Finset.sum_mul, ho]
  split
  · subst l
    simp [angle, m]
  · rw [zero_mul]

private theorem cyclic_average_pos {X : Type} [Fintype X] [DecidableEq X]
    (U : CMatrix X) (hU : Uᴴ * U = 1) {m : ℕ} (hm : 0 < m) (hpow : U^m = 1) :
    ((m:ℂ)⁻¹ • ∑ l ∈ Finset.range m, U^l).PosSemidef := by
  let G := (m:ℂ)⁻¹ • ∑ l ∈ Finset.range m, U^l
  have hfix : U * G = G := by
    have h := mul_geom_sum U m
    rw [hpow, sub_self, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
    unfold G
    rw [Matrix.mul_smul, h]
  have hstar : Uᴴ * G = G := by
    calc
      _ = Uᴴ * (U * G) := by rw [hfix]
      _ = G := by rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hstar_pow (l : ℕ) : Uᴴ^l * G = G := by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ, Matrix.mul_assoc, hstar, ih]
  have heq : Gᴴ * G = G := by
    change ((m:ℂ)⁻¹ • ∑ l ∈ Finset.range m, U^l)ᴴ * G = G
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, Matrix.smul_mul, Matrix.sum_mul]
    simp only [Matrix.conjTranspose_pow, hstar_pow, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    simp [hm.ne']
  have hh := Matrix.posSemidef_conjTranspose_mul_self G
  rw [heq] at hh
  exact hh

end DirectionFourier

open DirectionFourier

private theorem shiftMatE_exp_zero {r n s : ℕ} (D : Mat r) (C : PolarControl r) (v : UnitVec r) :
    shiftMatE r n s D C (expUnitary v 0) = 1 := by
  let U := shiftMatE r n s D C (expUnitary v 0)
  have hU : Uᴴ * U = 1 := (shiftMatE_mem_unitaryGroup r n s D C _).1
  have hmul : U * U = U := by
    unfold U
    rw [← shiftMatE_mul, ← expUnitary_add, zero_add]
  calc
    _ = Uᴴ * U * U := by rw [hU, Matrix.one_mul]
    _ = 1 := by rw [Matrix.mul_assoc, hmul, hU]

/-- Positivity of the existing finite Fourier projections on the occupied
register. The argument uses the shift representation directly. -/
theorem genProjE_pos {r n s : ℕ} (D : Mat r) (C : PolarControl r) (v : UnitVec r) (k : ℤ) :
    (genProjE r n s D C v k).PosSemidef := by
  let m := n+s+1
  have hm : 0 < m := Nat.succ_pos _
  let A (l : ℕ) := shiftMatE r n s D C (expUnitary v (angle m l))
  let U := phase m k 1 • A 1
  have hA (l : ℕ) : A 1 ^ l = A l := by
    induction l with
    | zero =>
      rw [pow_zero]
      simp only [A, angle, Nat.cast_zero, mul_zero, zero_div, shiftMatE_exp_zero]
    | succ l ih =>
      rw [pow_succ, ih]
      unfold A
      rw [← shiftMatE_mul, ← expUnitary_add]
      congr 2
      unfold angle
      push_cast
      ring
  have hpow (l : ℕ) : U ^ l = phase m k l • A l := by
    unfold U
    rw [smul_pow, hA, ← phase_mul]
  have hU : Uᴴ * U = 1 := by
    have hz : star (phase m k 1) * phase m k 1 = 1 := by
      rw [Complex.star_def, Complex.conj_mul']
      have h1 : ‖phase m k 1‖ = 1 := by
        rw [phase, Complex.norm_exp]
        simp
      simp [h1]
    have hA1 : (A 1)ᴴ * A 1 = 1 := (shiftMatE_mem_unitaryGroup r n s D C _).1
    unfold U
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hz, hA1, one_smul]
  have hmU : U^m = 1 := by
    have he : phase m k m = 1 := by
      unfold phase
      rw [mul_div_cancel_right₀ _ (by exact_mod_cast hm.ne' : (m:ℂ) ≠ 0)]
      convert Complex.exp_int_mul_two_pi_mul_I (-k) using 2
      push_cast
      ring
    have ha : angle m m = 2 * Real.pi := by
      unfold angle
      rw [mul_div_cancel_right₀ _ (by positivity)]
    have ha' : A m = A 0 := by
      have h0 : expUnitary v 0 = 1 := by
        apply Subtype.ext
        simp [expUnitary_val]
      unfold A
      rw [ha, expUnitary_two_pi]
      simp [angle, h0]
    rw [hpow, he, ha', ← hA 0, pow_zero, one_smul]
  have hh := cyclic_average_pos U hU hm hmU
  simp_rw [hpow] at hh
  exact hh

/-- The Fourier projections sum to the identity over the full shift window. -/
theorem sum_genProjE {r n s : ℕ} (D : Mat r) (C : PolarControl r) (v : UnitVec r) :
    (∑ k ∈ Finset.Icc (-(s:ℤ)) n, genProjE r n s D C v k) = 1 := by
  let m := n+s+1
  let A (l : ℕ) := shiftMatE r n s D C (expUnitary v (angle m l))
  change (∑ k ∈ Finset.Icc (-(s:ℤ)) n, (m:ℂ)⁻¹ • ∑ l ∈ Finset.range m,
    phase m k l • A l) = 1
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · rw [phase_sum (Nat.succ_pos _), ite_eq_left rfl, smul_smul]
    have hm : (m:ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n+s))
    change ((m:ℂ)⁻¹ * (m:ℂ)) • A 0 = _
    rw [inv_mul_cancel₀ hm, one_smul]
    simp [A, angle, shiftMatE_exp_zero]
  · intro l hl hne
    rw [phase_sum (Finset.mem_range.mp hl), ite_eq_right hne, zero_smul]

end

end Decoupling.Achievability
