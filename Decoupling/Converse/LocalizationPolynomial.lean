import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A shifted Chebyshev filter for fixed accuracy

At `n ≥ 1`, adding `1/n` moves the all-pass eigenvalue from `1` to
`1 + 1/n` while the other eigenvalues in `[0, 1 - 1/n]` stay in `[-1, 1]`.
Degree `⌈√(n/ε)⌉` suffices for a normalized response at most `ε` on the
latter interval. The multiplicative degree constant depends on the fixed
accuracy, as permitted for the dimension-dependent estimate in S34.
-/

namespace Decoupling.Converse.LocalizationPolynomial

noncomputable section

/-- First-kind Chebyshev polynomial evaluated at a real argument. -/
def f (k : ℕ) (t : ℝ) : ℝ := (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t

@[simp] theorem f_zero (t : ℝ) : f 0 t = 1 := by
  simp [f]

@[simp] theorem f_one (t : ℝ) : f 1 t = t := by
  simp [f]

theorem f_add_two (k : ℕ) (t : ℝ) :
    f (k + 2) t = 2 * t * f (k + 1) t - f k t := by
  simp only [f, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
    Polynomial.Chebyshev.T_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X]

theorem abs_f_le_one (k : ℕ) {t : ℝ} (hl : -1 ≤ t) (hu : t ≤ 1) : |f k t| ≤ 1 :=
  Polynomial.Chebyshev.abs_eval_T_real_le_one _ (abs_le.mpr ⟨hl, hu⟩)

/-- The first differences grow by at least `2x` at each step above the endpoint. -/
theorem difference_ge (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (2 * (k : ℝ) + 1) * x ≤ f (k + 1) (1 + x) - f k (1 + x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 1 ≤ f (k + 1) (1 + x) :=
      Polynomial.Chebyshev.one_le_eval_T_real _ (by linarith : 1 ≤ 1 + x)
    rw [f_add_two]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h hx]

/-- Quadratic growth outside the approximation interval. -/
theorem quadratic_lower (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1 + (k : ℝ) ^ 2 * x ≤ f k (1 + x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hd := difference_ge k hx
    push_cast
    nlinarith

/-- An explicit degree bound, uniform over all positive input lengths for fixed `ε`. -/
theorem degree_bounds {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    let k := ⌈Real.sqrt ((n : ℝ) / ε)⌉₊
    (k : ℝ) ≤ (1 / Real.sqrt ε + 1) * Real.sqrt n ∧
    1 ≤ f k (1 + 1 / (n : ℝ)) ∧ 1 ≤ ε * f k (1 + 1 / (n : ℝ)) := by
  let k := ⌈Real.sqrt ((n : ℝ) / ε)⌉₊
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hquad := quadratic_lower k (show 0 ≤ 1 / (n : ℝ) by positivity)
  refine ⟨?_, le_trans (le_add_of_nonneg_right (by positivity)) hquad, ?_⟩
  · have hc := Nat.ceil_lt_add_one (Real.sqrt_nonneg ((n : ℝ) / ε))
    apply (show (k : ℝ) < _ from hc).le.trans
    rw [Real.sqrt_div hn0.le, add_mul, one_mul, div_mul_eq_mul_div, one_mul]
    exact add_le_add_right (Real.one_le_sqrt.mpr hn1) _
  · have hk : (n : ℝ) / ε ≤ (k : ℝ) ^ 2 :=
      (Real.sqrt_le_iff.mp (Nat.le_ceil (Real.sqrt ((n : ℝ) / ε)))).2
    apply (div_le_iff₀' hε).mp
    apply le_trans _ hquad
    rw [← div_eq_mul_one_div]
    exact le_add_of_nonneg_of_le zero_le_one
      ((le_div_iff₀ hn0).mpr (by rwa [one_div, inv_mul_eq_div]))

theorem exists_degree {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, (k : ℝ) ≤ C * Real.sqrt n ∧
      1 ≤ f k (1 + 1 / (n : ℝ)) ∧ 1 ≤ ε * f k (1 + 1 / (n : ℝ)) :=
  ⟨1 / Real.sqrt ε + 1, by positivity, fun _ hn ↦ ⟨_, degree_bounds hε hn⟩⟩

/-- The normalized filter is exactly one at the all-pass eigenvalue. -/
theorem normalized_at_one (k n : ℕ) :
    f k (1 + 1 / (n : ℝ)) / f k (1 + 1 / (n : ℝ)) = 1 := by
  have h := quadratic_lower k (show 0 ≤ 1 / (n : ℝ) by positivity)
  exact div_self (lt_of_lt_of_le (by positivity) h).ne'

/-- Suppression on all eigenvalues separated from the all-pass value by `1/n`. -/
theorem abs_normalized_le {k n : ℕ} {ε t : ℝ} (ht : 0 ≤ t)
    (ht' : t ≤ 1 - 1 / (n : ℝ)) (hk : 1 ≤ ε * f k (1 + 1 / (n : ℝ))) :
    |f k (t + 1 / (n : ℝ)) / f k (1 + 1 / (n : ℝ))| ≤ ε := by
  have h := quadratic_lower k (show 0 ≤ 1 / (n : ℝ) by positivity)
  have hp := lt_of_lt_of_le (by positivity) h
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact (abs_f_le_one _ (by linarith [show 0 ≤ 1 / (n : ℝ) by positivity])
    (by linarith)).trans hk

end
end Decoupling.Converse.LocalizationPolynomial
