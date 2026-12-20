import Decoupling.LOCC.FlaggedPreparation
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Entanglement cost upper bound for the flagged qutrit state

This module proves the constructive upper-bound half of the paper's flagged
entanglement-cost statement, `E_C(ω_p) ≤ p`, for
`ω_p = p |Φ⟩⟨Φ| + (1 - p) |22⟩⟨22|`, without claiming any converse.

The preparation protocol of `Decoupling.LOCC.FlaggedPreparation` has error at
most `2 · Pr(|Y| > b)` where `|Y|` is the number of ones in an IID Bernoulli-`p`
flag string and `b` is the deterministic Bell-pair budget.  We prove an
elementary Chebyshev bound for `Pr(|Y| > b)` and choose the explicit integer
budgets

`b_n = ⌈ n p + √n · √(√n) ⌉`.

Then `b_n / n → p` and `Pr(|Y| > b_n) → 0`, so the preparation error tends to
zero with asymptotic rate `p`.  At the endpoints, `p = 0` gives zero cost and
`p = 1` gives cost at most one.
-/

open scoped BigOperators ComplexOrder MatrixOrder ENNReal Topology

open scoped Classical

open Filter QIT

namespace Decoupling.LOCC

noncomputable section

/-! ## Moments of the binomial flag count -/

/-- The indicator that coordinate `t` of a flag string is `1`. -/
def flaggedBit {n : ℕ} (x : Fin n → Fin 2) (t : Fin n) : ℝ :=
  if x t = 1 then 1 else 0

theorem bellFlagCount_eq_sum_flaggedBit {n : ℕ} (x : Fin n → Fin 2) :
    (bellFlagCount x : ℝ) = ∑ t : Fin n, flaggedBit x t := by
  classical
  unfold bellFlagCount flaggedBit
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : x t = 1 <;> simp [h]

theorem sum_flaggedWeight_mul_prod_bit (p : unitInterval) (n : ℕ) (S : Finset (Fin n)) :
    (∑ x : Fin n → Fin 2, flaggedWeight p x *
      (∏ i ∈ S, if x i = 1 then (1 : ℝ) else 0)) =
      (p : ℝ) ^ S.card := by
  classical
  let g : Fin n → Fin 2 → ℝ := fun i c =>
    (if c = 1 then (p : ℝ) else 1 - (p : ℝ)) *
      (if i ∈ S then (if c = 1 then (1 : ℝ) else 0) else 1)
  have hfun : ∀ x : Fin n → Fin 2,
      flaggedWeight p x * (∏ i ∈ S, if x i = 1 then (1 : ℝ) else 0) =
        ∏ i : Fin n, g i (x i) := by
    intro x
    show (∏ i : Fin n, (if x i = 1 then (p : ℝ) else 1 - (p : ℝ))) *
        (∏ i ∈ S, if x i = 1 then (1 : ℝ) else 0) =
      ∏ i : Fin n, (if x i = 1 then (p : ℝ) else 1 - (p : ℝ)) *
        (if i ∈ S then (if x i = 1 then (1 : ℝ) else 0) else 1)
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_mem]
  calc
    (∑ x : Fin n → Fin 2, flaggedWeight p x *
        (∏ i ∈ S, if x i = 1 then (1 : ℝ) else 0))
        = ∑ x : Fin n → Fin 2, ∏ i : Fin n, g i (x i) := by
            apply Finset.sum_congr rfl
            intro x _
            exact hfun x
    _ = ∏ i : Fin n, ∑ c : Fin 2, g i c := (Fintype.prod_sum g).symm
    _ = ∏ i : Fin n, (if i ∈ S then (p : ℝ) else 1) := by
            apply Finset.prod_congr rfl
            intro i _
            dsimp only [g]
            have h0 : ¬ ((0 : Fin 2) = 1) := by decide
            by_cases hi : i ∈ S
            · simp [hi]
            · simp [hi, h0, Fin.sum_univ_two]
    _ = (p : ℝ) ^ S.card := by
            rw [Fintype.prod_ite_mem]
            rw [Finset.prod_const]

theorem sum_flaggedWeight_mul_count (p : unitInterval) (n : ℕ) :
    (∑ x : Fin n → Fin 2, flaggedWeight p x * (bellFlagCount x : ℝ)) =
      (n : ℝ) * (p : ℝ) := by
  classical
  calc
    (∑ x : Fin n → Fin 2, flaggedWeight p x * (bellFlagCount x : ℝ))
        = ∑ x : Fin n → Fin 2,
            flaggedWeight p x * ∑ t : Fin n, flaggedBit x t := by
            apply Finset.sum_congr rfl
            intro x _
            rw [bellFlagCount_eq_sum_flaggedBit x]
    _ = ∑ x : Fin n → Fin 2, ∑ t : Fin n,
            flaggedWeight p x * flaggedBit x t := by
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.mul_sum]
    _ = ∑ t : Fin n, ∑ x : Fin n → Fin 2,
            flaggedWeight p x * flaggedBit x t := Finset.sum_comm
    _ = ∑ t : Fin n, (p : ℝ) := by
            apply Finset.sum_congr rfl
            intro t _
            have h := sum_flaggedWeight_mul_prod_bit p n {t}
            simpa [flaggedBit] using h
    _ = (n : ℝ) * (p : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem sum_flaggedWeight_mul_count_sq (p : unitInterval) (n : ℕ) :
    (∑ x : Fin n → Fin 2, flaggedWeight p x * (bellFlagCount x : ℝ) ^ 2) =
      (n : ℝ) * (p : ℝ) + (n : ℝ) * ((n : ℝ) - 1) * (p : ℝ) ^ 2 := by
  classical
  have hst : ∀ s t : Fin n,
      (∑ x : Fin n → Fin 2, flaggedWeight p x * (flaggedBit x s * flaggedBit x t)) =
        if s = t then (p : ℝ) else (p : ℝ) ^ 2 := by
    intro s t
    by_cases hst : s = t
    · subst s
      have hb : ∀ x : Fin n → Fin 2, flaggedBit x t * flaggedBit x t = flaggedBit x t := by
        intro x
        unfold flaggedBit
        by_cases h : x t = 1 <;> simp [h]
      simp_rw [hb]
      have h := sum_flaggedWeight_mul_prod_bit p n {t}
      simpa [flaggedBit] using h
    · have hprod : ∀ x : Fin n → Fin 2,
          flaggedBit x s * flaggedBit x t =
            ∏ i ∈ ({s, t} : Finset (Fin n)), (if x i = 1 then (1 : ℝ) else 0) := by
        intro x
        rw [Finset.prod_pair hst]
        rfl
      have h := sum_flaggedWeight_mul_prod_bit p n {s, t}
      have h' : (∑ x : Fin n → Fin 2,
            flaggedWeight p x * (flaggedBit x s * flaggedBit x t)) =
          (p : ℝ) ^ ({s, t} : Finset (Fin n)).card := by
        calc
          (∑ x : Fin n → Fin 2, flaggedWeight p x * (flaggedBit x s * flaggedBit x t))
              = ∑ x : Fin n → Fin 2, flaggedWeight p x *
                  (∏ i ∈ ({s, t} : Finset (Fin n)), (if x i = 1 then (1 : ℝ) else 0)) := by
                  apply Finset.sum_congr rfl
                  intro x _
                  rw [hprod x]
          _ = (p : ℝ) ^ ({s, t} : Finset (Fin n)).card := h
      rw [h', ite_eq_right hst, Finset.card_pair hst]
  have hsquare : ∀ x : Fin n → Fin 2, (bellFlagCount x : ℝ) ^ 2 =
      ∑ s : Fin n, ∑ t : Fin n, flaggedBit x s * flaggedBit x t := by
    intro x
    rw [bellFlagCount_eq_sum_flaggedBit x, sq, Finset.sum_mul_sum]
  calc
    (∑ x : Fin n → Fin 2, flaggedWeight p x * (bellFlagCount x : ℝ) ^ 2)
        = ∑ x : Fin n → Fin 2, ∑ s : Fin n, ∑ t : Fin n,
            flaggedWeight p x * (flaggedBit x s * flaggedBit x t) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [hsquare x, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro s _
            rw [Finset.mul_sum]
    _ = ∑ s : Fin n, ∑ t : Fin n, ∑ x : Fin n → Fin 2,
            flaggedWeight p x * (flaggedBit x s * flaggedBit x t) := by
            calc
              (∑ x : Fin n → Fin 2, ∑ s : Fin n, ∑ t : Fin n,
                  flaggedWeight p x * (flaggedBit x s * flaggedBit x t))
                  = ∑ s : Fin n, ∑ x : Fin n → Fin 2, ∑ t : Fin n,
                      flaggedWeight p x * (flaggedBit x s * flaggedBit x t) :=
                    Finset.sum_comm
              _ = ∑ s : Fin n, ∑ t : Fin n, ∑ x : Fin n → Fin 2,
                      flaggedWeight p x * (flaggedBit x s * flaggedBit x t) := by
                    apply Finset.sum_congr rfl
                    intro s _
                    exact Finset.sum_comm
    _ = ∑ s : Fin n, ∑ t : Fin n,
            (if s = t then (p : ℝ) else (p : ℝ) ^ 2) := by
            apply Finset.sum_congr rfl
            intro s _
            apply Finset.sum_congr rfl
            intro t _
            exact hst s t
    _ = (n : ℝ) * (p : ℝ) + (n : ℝ) * ((n : ℝ) - 1) * (p : ℝ) ^ 2 := by
            have hinner : ∀ s : Fin n,
                (∑ t : Fin n, (if s = t then (p : ℝ) else (p : ℝ) ^ 2)) =
                  (p : ℝ) + ((n : ℝ) - 1) * (p : ℝ) ^ 2 := by
              intro s
              have hrew : (fun t : Fin n => (if s = t then (p : ℝ) else (p : ℝ) ^ 2)) =
                  fun t => (p : ℝ) ^ 2 +
                    (if s = t then (p : ℝ) - (p : ℝ) ^ 2 else 0) := by
                funext t
                by_cases h : s = t <;> simp [h]
              rw [hrew, Finset.sum_add_distrib, Finset.sum_const,
                Fintype.sum_ite_eq]
              simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
            simp_rw [hinner]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring

theorem sum_flaggedWeight_variance (p : unitInterval) (n : ℕ) :
    (∑ x : Fin n → Fin 2,
      flaggedWeight p x * ((bellFlagCount x : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2) =
      (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  have h1 := sum_flaggedWeight_mul_count p n
  have h2 := sum_flaggedWeight_mul_count_sq p n
  have hw := sum_flaggedWeight p n
  let μ : ℝ := (n : ℝ) * (p : ℝ)
  calc
    (∑ x : Fin n → Fin 2,
        flaggedWeight p x * ((bellFlagCount x : ℝ) - μ) ^ 2)
        = ∑ x : Fin n → Fin 2,
            ((flaggedWeight p x * (bellFlagCount x : ℝ) ^ 2)
              - (2 * μ) * (flaggedWeight p x * (bellFlagCount x : ℝ))
              + (μ ^ 2) * flaggedWeight p x) := by
            apply Finset.sum_congr rfl
            intro x _
            ring
    _ = (∑ x : Fin n → Fin 2, flaggedWeight p x * (bellFlagCount x : ℝ) ^ 2)
          - (2 * μ) * (∑ x : Fin n → Fin 2, flaggedWeight p x * (bellFlagCount x : ℝ))
          + (μ ^ 2) * (∑ x : Fin n → Fin 2, flaggedWeight p x) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
            simp only [← Finset.mul_sum]
    _ = (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
            rw [h2, h1, hw]
            dsimp [μ]
            ring

/-- Finite Chebyshev bound for the upper tail of the binomial flag count. -/
theorem flaggedTailWeight_le_chebyshev (p : unitInterval) (n b : ℕ)
    (hb : (n : ℝ) * (p : ℝ) ≤ (b : ℝ)) :
    flaggedTailWeight p n b ≤
      (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) /
        (((b : ℝ) + 1 - (n : ℝ) * (p : ℝ)) ^ 2) := by
  let t : ℝ := ((b : ℝ) + 1) - (n : ℝ) * (p : ℝ)
  have ht : 0 < t := by dsimp [t]; linarith
  have hmarkov : t ^ 2 * flaggedTailWeight p n b ≤
      ∑ x : Fin n → Fin 2,
        flaggedWeight p x * ((bellFlagCount x : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2 := by
    unfold flaggedTailWeight
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : b < bellFlagCount x
    · rw [ite_eq_left hx]
      have hc : ((b : ℝ) + 1) ≤ (bellFlagCount x : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hx
      have hdiff : t ≤ (bellFlagCount x : ℝ) - (n : ℝ) * (p : ℝ) := by
        dsimp [t]
        linarith
      have hsq : t ^ 2 ≤ ((bellFlagCount x : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2 :=
        pow_le_pow_left₀ ht.le hdiff 2
      have hw := flaggedWeight_nonneg p x
      calc
        t ^ 2 * flaggedWeight p x ≤
            ((bellFlagCount x : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2 * flaggedWeight p x :=
          mul_le_mul_of_nonneg_right hsq hw
        _ = flaggedWeight p x * ((bellFlagCount x : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2 := by
          ring
    · rw [ite_eq_right hx]
      have hw := flaggedWeight_nonneg p x
      have hsq : 0 ≤ ((bellFlagCount x : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2 := sq_nonneg _
      rw [mul_zero]
      exact mul_nonneg hw hsq
  have hvar := sum_flaggedWeight_variance p n
  rw [hvar] at hmarkov
  change flaggedTailWeight p n b ≤
    ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) / t ^ 2
  rw [le_div_iff₀ (sq_pos_of_pos ht)]
  calc
    flaggedTailWeight p n b * t ^ 2 = t ^ 2 * flaggedTailWeight p n b := by ring
    _ ≤ (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := hmarkov

/-! ## The explicit budget sequence -/

/-- The super-square-root, sublinear budget padding `√n · √(√n)`. -/
def flaggedBudgetPad (n : ℕ) : ℝ :=
  Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))

theorem flaggedBudgetPad_nonneg (n : ℕ) : 0 ≤ flaggedBudgetPad n := by
  unfold flaggedBudgetPad
  positivity

/-- The deterministic Bell-pair budget `⌈n p + √n · √(√n)⌉`. -/
def flaggedPreparationBudget (p : unitInterval) (n : ℕ) : ℕ :=
  Nat.ceil ((n : ℝ) * (p : ℝ) + flaggedBudgetPad n)

theorem le_flaggedPreparationBudget (p : unitInterval) (n : ℕ) :
    (n : ℝ) * (p : ℝ) ≤ (flaggedPreparationBudget p n : ℝ) := by
  have hxnonneg : 0 ≤ (n : ℝ) * (p : ℝ) + flaggedBudgetPad n :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg n) p.2.1) (flaggedBudgetPad_nonneg n)
  have hceil : (n : ℝ) * (p : ℝ) + flaggedBudgetPad n ≤
      (flaggedPreparationBudget p n : ℝ) :=
    (Nat.ceil_le (a := (n : ℝ) * (p : ℝ) + flaggedBudgetPad n)
      (n := flaggedPreparationBudget p n)).mp le_rfl
  linarith [hceil, flaggedBudgetPad_nonneg n]

theorem flaggedPreparationBudget_lt_upper (p : unitInterval) (n : ℕ) :
    (flaggedPreparationBudget p n : ℝ) <
      (n : ℝ) * (p : ℝ) + flaggedBudgetPad n + 1 := by
  have hxnonneg : 0 ≤ (n : ℝ) * (p : ℝ) + flaggedBudgetPad n :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg n) p.2.1) (flaggedBudgetPad_nonneg n)
  show (Nat.ceil ((n : ℝ) * (p : ℝ) + flaggedBudgetPad n) : ℝ) <
    (n : ℝ) * (p : ℝ) + flaggedBudgetPad n + 1
  exact Nat.ceil_lt_add_one hxnonneg

theorem flaggedBudgetPad_sq (n : ℕ) :
    (flaggedBudgetPad n) ^ 2 = (n : ℝ) * Real.sqrt (n : ℝ) := by
  unfold flaggedBudgetPad
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
    Real.sq_sqrt (Real.sqrt_nonneg (n : ℝ))]

theorem tendsto_flaggedBudgetPad_div_nat :
    Tendsto (fun n : ℕ => flaggedBudgetPad n / (n : ℝ)) atTop (𝓝 0) := by
  have hroot : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hreal : Tendsto (fun x : ℝ => Real.sqrt x / x) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun x : ℝ => (1 : ℝ) / Real.sqrt x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hsqrt : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have hx_eq : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx.le).symm
    have hxne : x ≠ 0 := hx.ne'
    field_simp [hsqrt, hxne]
    simpa [sq] using hx_eq
  have hcomp := hreal.comp hroot
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  let s : ℝ := Real.sqrt (n : ℝ)
  let t : ℝ := Real.sqrt s
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hnreal).ne'
  have hn_sq : (n : ℝ) = s * s := (Real.mul_self_sqrt hnreal.le).symm
  dsimp [flaggedBudgetPad]
  change t / s = (s * t) / (n : ℝ)
  rw [hn_sq]
  field_simp [hs]

theorem tendsto_flaggedBudgetPad_add_one_div_nat :
    Tendsto (fun n : ℕ => (flaggedBudgetPad n + 1) / (n : ℝ)) atTop (𝓝 0) := by
  have h1 := tendsto_flaggedBudgetPad_div_nat
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum := h1.add hinv
  have hzero : (0 : ℝ) + 0 = 0 := by norm_num
  rw [hzero] at hsum
  refine hsum.congr' ?_
  filter_upwards with n
  ring

/-- The budget-exceeded probability vanishes for the chosen budget. -/
theorem tendsto_flaggedTailWeight (p : unitInterval) :
    Tendsto (fun n : ℕ => flaggedTailWeight p n (flaggedPreparationBudget p n))
      atTop (𝓝 0) := by
  have hroot : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinvroot : Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hroot
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ : ℕ => (0 : ℝ))
    (h := fun n => (1 : ℝ) / Real.sqrt (n : ℝ))
    tendsto_const_nhds hinvroot
  · filter_upwards with n
    exact flaggedTailWeight_nonneg p n (flaggedPreparationBudget p n)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
    have hcheb := flaggedTailWeight_le_chebyshev p n (flaggedPreparationBudget p n)
      (le_flaggedPreparationBudget p n)
    have hceil : (n : ℝ) * (p : ℝ) + flaggedBudgetPad n ≤
        (flaggedPreparationBudget p n : ℝ) :=
      (Nat.ceil_le (a := (n : ℝ) * (p : ℝ) + flaggedBudgetPad n)
        (n := flaggedPreparationBudget p n)).mp le_rfl
    have ht_ge : flaggedBudgetPad n ≤
        (flaggedPreparationBudget p n : ℝ) + 1 - (n : ℝ) * (p : ℝ) := by
      linarith [hceil]
    have ht_pos : 0 ≤ (flaggedPreparationBudget p n : ℝ) + 1 - (n : ℝ) * (p : ℝ) :=
      le_trans (flaggedBudgetPad_nonneg n) ht_ge
    have hden_ge : (n : ℝ) * Real.sqrt (n : ℝ) ≤
        (((flaggedPreparationBudget p n : ℝ) + 1 - (n : ℝ) * (p : ℝ)) ^ 2) := by
      calc
        (n : ℝ) * Real.sqrt (n : ℝ) = (flaggedBudgetPad n) ^ 2 :=
          (flaggedBudgetPad_sq n).symm
        _ ≤ (((flaggedPreparationBudget p n : ℝ) + 1 - (n : ℝ) * (p : ℝ)) ^ 2) :=
          pow_le_pow_left₀ (flaggedBudgetPad_nonneg n) ht_ge 2
    have hnum_le : (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ≤ (n : ℝ) := by
      have hp1 : (p : ℝ) * (1 - (p : ℝ)) ≤ 1 := by
        nlinarith [sq_nonneg (p : ℝ), p.2.1, p.2.2]
      calc
        (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) = (n : ℝ) * ((p : ℝ) * (1 - (p : ℝ))) := by
          ring
        _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg n)
        _ = (n : ℝ) := by ring
    have hden_pos : 0 < (((flaggedPreparationBudget p n : ℝ) + 1 -
        (n : ℝ) * (p : ℝ)) ^ 2) := by
      have hpos2 : 0 < (flaggedPreparationBudget p n : ℝ) + 1 - (n : ℝ) * (p : ℝ) := by
        linarith [le_flaggedPreparationBudget p n]
      exact sq_pos_of_pos hpos2
    have hprod_pos : 0 < (n : ℝ) * Real.sqrt (n : ℝ) :=
      mul_pos hpos (Real.sqrt_pos.mpr hpos)
    have hright_nonneg : 0 ≤ (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) p.2.1) (sub_nonneg.mpr p.2.2)
    calc
      flaggedTailWeight p n (flaggedPreparationBudget p n)
          ≤ ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) /
              (((flaggedPreparationBudget p n : ℝ) + 1 - (n : ℝ) * (p : ℝ)) ^ 2) := hcheb
      _ ≤ (n : ℝ) /
              (((flaggedPreparationBudget p n : ℝ) + 1 - (n : ℝ) * (p : ℝ)) ^ 2) :=
            div_le_div_of_nonneg_right hnum_le hden_pos.le
      _ ≤ (n : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg n) hprod_pos hden_ge
      _ = 1 / Real.sqrt (n : ℝ) := by
            field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']

/-- For every positive tolerance `ε`, the chosen budget is eventually at most
`(p + ε) n`. -/
theorem flaggedPreparationBudget_eventually_le (p : unitInterval) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (flaggedPreparationBudget p n : ℝ) ≤ ((p : ℝ) + ε) * (n : ℝ) := by
  have hlt : ∀ᶠ n : ℕ in atTop, (flaggedBudgetPad n + 1) / (n : ℝ) < ε :=
    tendsto_flaggedBudgetPad_add_one_div_nat.eventually_lt_const hε
  filter_upwards [hlt, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hmul : flaggedBudgetPad n + 1 < ε * (n : ℝ) := by
    rwa [div_lt_iff₀ hnreal] at hn
  have hupper := flaggedPreparationBudget_lt_upper p n
  nlinarith [hupper, hmul]

/-! ## Main upper bound and endpoints -/

/-- Constructive entanglement-cost upper bound `E_C(ω_p) ≤ p`. -/
theorem entanglementCost_flaggedQutritState_le (p : unitInterval) :
    entanglementCost (flaggedQutritState p) ≤ ENNReal.ofReal (p : ℝ) := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  let r : ℝ := (p : ℝ) + (ε : ℝ)
  have hε0 : 0 ≤ (ε : ℝ) := by exact_mod_cast hε.le
  have hr_nonneg : 0 ≤ r := add_nonneg p.2.1 hε0
  have herr : Tendsto (fun n : ℕ =>
      preparationError (flaggedPreparationBudget p n)
        (flaggedPreparationProtocol n (flaggedPreparationBudget p n) p)
        ((flaggedQutritState p).tensorPowerBipartite n)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ =>
        2 * flaggedTailWeight p n (flaggedPreparationBudget p n)) atTop (𝓝 (2 * 0)) :=
      (tendsto_flaggedTailWeight p).const_mul 2
    have hlim0 : Tendsto (fun n : ℕ =>
        2 * flaggedTailWeight p n (flaggedPreparationBudget p n)) atTop (𝓝 0) := by
      simpa using hlim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ : ℕ => (0 : ℝ))
      (h := fun n : ℕ => 2 * flaggedTailWeight p n (flaggedPreparationBudget p n))
      tendsto_const_nhds hlim0
    · filter_upwards with n
      exact preparationError_nonneg _ _ _
    · filter_upwards with n
      exact preparationError_flaggedPreparationProtocol_le_two_tail n
        (flaggedPreparationBudget p n) p
  have hrate : ∀ᶠ n : ℕ in atTop,
      (flaggedPreparationBudget p n : ℝ) ≤ r * (n : ℝ) :=
    flaggedPreparationBudget_eventually_le p (ε := (ε : ℝ)) (by exact_mod_cast hε)
  have hcost : entanglementCost (flaggedQutritState p) ≤ ENNReal.ofReal r :=
    entanglementCost_le_of_protocols_ofReal
      (a := Fin 3) (b := Fin 3) (ρ := flaggedQutritState p)
      (budget := flaggedPreparationBudget p)
      (P := fun n => flaggedPreparationProtocol n (flaggedPreparationBudget p n) p)
      herr hr_nonneg hrate
  have hr_eq : ENNReal.ofReal r = ENNReal.ofReal (p : ℝ) + (ε : ℝ≥0∞) := by
    have : r = (p : ℝ) + (ε : ℝ) := rfl
    rw [this, ENNReal.ofReal_add p.2.1 hε0]
    congr 1
    exact ENNReal.ofReal_coe_nnreal (p := ε)
  rw [hr_eq] at hcost
  exact hcost

/-- Endpoint `p = 0`: the computational product state has zero entanglement
cost. -/
theorem entanglementCost_flaggedQutritState_zero :
    entanglementCost (flaggedQutritState 0) = 0 := by
  apply le_antisymm
  · have h := entanglementCost_flaggedQutritState_le (0 : unitInterval)
    have h0 : (((0 : unitInterval) : ℝ)) = 0 := rfl
    rw [h0, ENNReal.ofReal_zero] at h
    exact h
  · exact entanglementCost_nonneg _

/-- Endpoint `p = 1`: the embedded Bell state has entanglement cost at most
one. -/
theorem entanglementCost_flaggedQutritState_one_le :
    entanglementCost (flaggedQutritState 1) ≤ 1 := by
  have h := entanglementCost_flaggedQutritState_le (1 : unitInterval)
  have h1 : (((1 : unitInterval) : ℝ)) = 1 := rfl
  rwa [h1, ENNReal.ofReal_one] at h

end

end Decoupling.LOCC
