import Decoupling.Achievability.DirectionControlled

/-!
# A uniform one-direction estimate

The constants are fixed before the retained length, the vacancy count, the
control, the reference and the direction. The two auxiliary Hoeffding bounds
also give the individual exponents used in the split-tail argument.
-/

open QIT QIT.TensorPower Decoupling.Representation Decoupling.Flagged

namespace Decoupling.Achievability

variable {r : ℕ}

/-- Uniform version of the one-direction estimate on the actual register. -/
theorem oneDirection (hr : 2 ≤ r) (ρ : State (Fin r))
    (hp : 0 < stateLeastEigenvalue ρ (Nat.lt_of_lt_of_le Nat.zero_lt_two hr)) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ s h : ℕ, 1 ≤ s → 1 ≤ h →
      ∀ (C : PolarControl r) (R : Type) [Fintype R] [DecidableEq R]
        (ω : State (Word r s × R)), ω.marginalA.matrix = tensorPowMatrixPi ρ.matrix s →
        ∀ v : UnitVec r,
          let p := stateLeastEigenvalue ρ (Nat.lt_of_lt_of_le Nat.zero_lt_two hr)
          let D := psdSqrt ρ.matrix
          (omegaRegister h D C ω * genProjE_le r (s+h) s D C v (p/2*h)).trace.re ≤
            A * Real.exp (-c * (h:ℝ)^2 / ((s+h:ℕ):ℝ)) := by
  let p := stateLeastEigenvalue ρ (Nat.lt_of_lt_of_le Nat.zero_lt_two hr)
  refine ⟨1 + 2^(r*r-1), p^3/4096, by positivity, ?_, ?_⟩
  · unfold p
    positivity
  intro s h hs hh C R _ _ ω hω v
  have he : -(p^3/4096) * (h:ℝ)^2 / ((s+h:ℕ):ℝ) =
      -(p^3 * (h:ℝ)^2 / (4096 * ((s+h:ℕ):ℝ))) := by ring
  rw [he]
  exact direction_controlled hr hh hs ρ hp C ω hω v

/-- The lower tail of the total count at displacement p h / 4. -/
theorem directionTotalHoeffding {n : ℕ} (hn : 0 < n) {q p h : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hp : 0 ≤ p) (hh : 0 ≤ h) :
    (∑ j : Fin (n+1), if (j:ℝ) ≤ n*q - p*h/4 then binomialWeight n q j else 0) ≤
      Real.exp (-(p^2*h^2 / (8*n))) := by
  let t := -(p*h / n)
  refine le_trans ?_ ((binomial_tilt_bound (le_refl n) hq hq' t (n*q-p*h/4)).trans_eq ?_)
  · refine Finset.sum_le_sum fun j _ ↦ ?_
    split
    · rename_i hj
      exact le_mul_of_one_le_right (binomialWeight_nonneg hq hq')
        (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity))
          (sub_nonpos.mpr hj)))
    exact mul_nonneg (binomialWeight_nonneg hq hq') (Real.exp_pos _).le
  congr 1
  unfold t
  field_simp
  ring

/-- The conditional upper tail of the retained count at displacement p h / 8. -/
theorem directionRetainedHoeffding {n s : ℕ} (hn : 0 < n) (hs : s ≤ n) {q p h : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hp : 0 ≤ p) (hh : 0 ≤ h) :
    (∑ j : Fin (s+1), if s*q + p*h/8 ≤ (j:ℝ) then binomialWeight s q j else 0) ≤
      Real.exp (-(p^2*h^2 / (32*n))) := by
  let t := p*h / (2*n)
  refine le_trans ?_ ((binomial_tilt_bound hs hq hq' t (s*q+p*h/8)).trans_eq ?_)
  · refine Finset.sum_le_sum fun j _ ↦ ?_
    split
    · rename_i hj
      exact le_mul_of_one_le_right (binomialWeight_nonneg hq hq')
        (Real.one_le_exp (mul_nonneg (by unfold t; positivity) (sub_nonneg.mpr hj)))
    exact mul_nonneg (binomialWeight_nonneg hq hq') (Real.exp_pos _).le
  congr 1
  unfold t
  field_simp
  ring

end Decoupling.Achievability
