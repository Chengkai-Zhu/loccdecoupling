/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Decoupling.Converse.SequentialTest
import Decoupling.Flagged.Basic

/-!
# Compatible counts in the one-direction estimate

This is the probabilistic part of Lemma `sm:lem:direction`. The total and
retained counts have specified marginals, with no independence requirement.
The retained mixture is estimated by its exponential moment under the packet.
-/

open MeasureTheory Decoupling.Flagged

namespace Decoupling.Achievability

noncomputable section

/-- The moment generating function of a binomial law. -/
theorem binomial_mgf (n : ℕ) (p t : ℝ) :
    (∑ i : Fin (n+1), binomialWeight n p i * Real.exp (t * i)) =
      (p * Real.exp t + (1 - p)) ^ n := by
  rw [Fin.sum_univ_eq_sum_range (f := fun i => binomialWeight n p i * Real.exp (t * i)),
    add_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [binomialWeight, mul_comm t, Real.exp_nat_mul, mul_pow]
  ring

/-- Hoeffding's centered exponential moment for one Bernoulli trial. -/
theorem bernoulli_mgf_le {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (t : ℝ) :
    p * Real.exp t + (1 - p) ≤ Real.exp (t * p + t^2 / 8) := by
  have h := Converse.SequentialTest.weighted_hoeffding_of_mean
    ![p, 1-p] (by intro i; fin_cases i <;> simp [hp, hp'])
    ![(1:ℝ), 0] (by intro i; fin_cases i <;> simp)
    (by intro i; fin_cases i <;> simp) p (by simp [Fin.sum_univ_two]) t
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [show p + (1-p) = 1 by ring, one_mul] at h
  have H := mul_le_mul_of_nonneg_left h (Real.exp_pos (t*p)).le
  rw [mul_add, mul_left_comm _ p, mul_left_comm _ (1-p),
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    show t*p+t*(1-p) = t by ring, show t*p+t*(0-p) = 0 by ring, Real.exp_zero, mul_one] at H
  exact H

/-- Hoeffding's inequality with a common upper bound `n` on both sample sizes.
The free tilt parameter accommodates either tail. -/
theorem binomial_tilt_bound {s n : ℕ} (hs : s ≤ n) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (t b : ℝ) :
    (∑ i : Fin (s+1), binomialWeight s p i * Real.exp (t * (i - b))) ≤
      Real.exp (t * (s * p - b) + n * t^2 / 8) := by
  have heq : (∑ i : Fin (s+1), binomialWeight s p i * Real.exp (t * (i - b))) =
      Real.exp (-(t*b)) * (p * Real.exp t + (1-p))^s := by
    rw [← binomial_mgf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  rw [heq]
  have hpow := pow_le_pow_left₀ (by nlinarith [mul_nonneg hp (Real.exp_pos t).le] :
    0 ≤ p * Real.exp t + (1-p)) (bernoulli_mgf_le hp hp' t) s
  refine (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right (show (s:ℝ) ≤ n by exact_mod_cast hs) (sq_nonneg t)]

/-- A single tilt suffices for both marginals. The quadratic packet weight
absorbs the shift of the retained Bernoulli parameter. -/
private theorem tilt_absorb {p h n s δ q x : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hh : 0 ≤ h) (hn : 0 < n) (hs : 0 ≤ s) (hsn : s ≤ n)
    (hδ : 0 ≤ δ) (hx : x - q ≤ 2 * δ) :
    let t := p^2 * h / (128 * n)
    t * (s * x - (s * q + p * h / 4)) + n * t^2 / 8 ≤
      -(p^3 * h^2 / (4096 * n)) + n * p * δ^2 / 16 := by
  let t := p^2 * h / (128*n)
  have ht : 0 ≤ t := by unfold t; positivity
  have hshift : t * (s * x - s * q) ≤ t * (n * (2*δ)) := by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hx hs).trans (mul_le_mul_of_nonneg_right hsn (by positivity))) ht
  have hyoung : 2 * t * n * δ ≤ n * p * δ^2 / 16 + 16 * (n * t^2 / p) := by
    field_simp
    nlinarith [mul_nonneg hn.le (sq_nonneg (p*δ-16*t))]
  have heq : t * p * h / 4 = 32 * (n * t^2 / p) := by unfold t; field_simp; ring
  have heq' : p^3 * h^2 / (4096 * n) = 4 * (n * t^2 / p) := by unfold t; field_simp; ring
  have hscale : n * t^2 ≤ n * t^2 / p :=
    le_div_self (by positivity) hp hp1
  change t * (s * x - (s * q + p * h / 4)) + n * t^2 / 8 ≤ _
  linarith [show 0 ≤ n * t^2 by positivity]

/-- Joint event of interest, written directly on the two compatible outcomes. -/
def directionMass {n s : ℕ} (w : Fin (n+1) → Fin (s+1) → ℝ) (b : ℝ) : ℝ :=
  ∑ i : Fin (n+1), ∑ j : Fin (s+1), if (i : ℝ) - (j : ℝ) ≤ b then w i j else 0

private theorem directionMass_le {n s : ℕ} {w : Fin (n+1) → Fin (s+1) → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) {t b u v : ℝ} (ht : 0 ≤ t) (hb : b ≤ u - v) :
    directionMass w b ≤
      (∑ i, (∑ j, w i j) * Real.exp (-t * (i - u))) +
      (∑ j, (∑ i, w i j) * Real.exp (t * (j - v))) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (f := fun j i => w i j * Real.exp (t * (j - v))),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hij := hw i j
  rw [← mul_add]
  split
  · rename_i h
    refine le_mul_of_one_le_right hij ?_
    by_cases hi : (i:ℝ) ≤ u
    · exact (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (sub_nonpos.mpr hi))).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · exact (Real.one_le_exp (mul_nonneg ht (by linarith : (0:ℝ) ≤ j - v))).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
  · positivity

/-- The Gaussian envelope used for a single direction. -/
def directionRate (p h : ℝ) (n : ℕ) : ℝ := Real.exp (-(p^3 * h^2 / (4096 * n)))

private theorem retained_tilt_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {s n : ℕ} (hs : s ≤ n) (hn : 1 ≤ n) {p h q : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hh : 0 ≤ h)
    {x δ : α → ℝ} (hx : Measurable x) (hx0 : ∀ a, 0 ≤ x a) (hx1 : ∀ a, x a ≤ 1)
    (hδ : ∀ a, 0 ≤ δ a) (hshift : ∀ a, x a - q ≤ 2 * δ a)
    (hint : Integrable (fun a => Real.exp (n * p * (δ a)^2 / 16)) μ) :
    let t := p^2 * h / (128*n)
    let v := s*q + p*h/4
    (∑ j : Fin (s+1), (∫ a, binomialWeight s (x a) j ∂μ) * Real.exp (t * (j - v))) ≤
      directionRate p h n * ∫ a, Real.exp (n * p * (δ a)^2 / 16) ∂μ := by
  let t := p^2 * h / (128*n)
  let v := s*q + p*h/4
  have hI (j : Fin (s+1)) : Integrable (fun a => binomialWeight s (x a) j) μ := by
    refine Integrable.of_bound (by unfold binomialWeight; fun_prop) 1 (Filter.Eventually.of_forall
      fun a => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (binomialWeight_nonneg (hx0 a) (hx1 a))]
    exact (Finset.single_le_sum (f := fun j : Fin (s+1) => binomialWeight s (x a) j)
      (fun _ _ => binomialWeight_nonneg (hx0 a) (hx1 a)) (Finset.mem_univ j)).trans_eq
      (sum_binomialWeight s (x a))
  dsimp only
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ (fun j _ => (hI j).mul_const (Real.exp (t * (j - v)))),
    ← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun a =>
    Finset.sum_nonneg fun j _ => mul_nonneg (binomialWeight_nonneg (hx0 a) (hx1 a))
      (Real.exp_pos _).le) (hint.const_mul _) (Filter.Eventually.of_forall fun a => ?_)
  refine (binomial_tilt_bound hs (hx0 a) (hx1 a) t v).trans ?_
  simp only [directionRate, ← Real.exp_add, Real.exp_le_exp]
  exact tilt_absorb hp hp1 hh (by positivity : (0:ℝ) < n) (Nat.cast_nonneg s)
    (by exact_mod_cast hs) (hδ a) (hshift a)

/-- One-direction tail under the two marginal laws. The packet can be an
arbitrary finite measure with the stated exponential concentration. -/
theorem direction_counts_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {s n : ℕ} (hs : s ≤ n) (hn : 1 ≤ n) {p h q M : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ 1) (hh : 0 ≤ h) (hsize : n = (s:ℝ) + h)
    {x δ : α → ℝ} (hx : Measurable x) (hx0 : ∀ a, 0 ≤ x a) (hx1 : ∀ a, x a ≤ 1)
    (hδ : ∀ a, 0 ≤ δ a) (hshift : ∀ a, x a - q ≤ 2 * δ a)
    (hint : Integrable (fun a => Real.exp (n * p * (δ a)^2 / 16)) μ)
    (hpacket : (∫ a, Real.exp (n * p * (δ a)^2 / 16) ∂μ) ≤ M)
    {w : Fin (n+1) → Fin (s+1) → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (hN : ∀ i, (∑ j, w i j) = binomialWeight n q i)
    (hK : ∀ j, (∑ i, w i j) = ∫ a, binomialWeight s (x a) j ∂μ) :
    directionMass w (p/2*h) ≤ (1 + M) * directionRate p h n := by
  let t := p^2 * h / (128*n)
  let u := n*q - p*h/4
  let v := s*q + p*h/4
  have hb : p/2*h ≤ u-v := by
    unfold u v
    rw [hsize]
    nlinarith
  refine (directionMass_le hw (by unfold t; positivity : 0 ≤ t) hb).trans ?_
  simp_rw [hN, hK]
  rw [add_mul, one_mul, mul_comm M]
  apply add_le_add
  · refine (binomial_tilt_bound le_rfl (hp.le.trans hpq) hq (-t) u).trans ?_
    have he := tilt_absorb hp (hpq.trans hq) hh (by positivity : (0:ℝ) < n)
      (s := 0) (δ := 0) (q := 0) (x := 0) le_rfl (by positivity) le_rfl (by norm_num)
    unfold directionRate
    rw [Real.exp_le_exp]
    change t * _ + (n:ℝ) * t^2 / 8 ≤ _ at he
    unfold u
    linarith
  · exact (retained_tilt_bound hs hn hp (hpq.trans hq) hh hx hx0 hx1 hδ hshift hint).trans
      (mul_le_mul_of_nonneg_left hpacket (Real.exp_pos _).le)

end

end Decoupling.Achievability
