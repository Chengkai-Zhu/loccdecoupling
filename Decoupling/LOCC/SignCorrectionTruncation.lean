import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Rényi truncation of the reserved weak pairs

This is the probability calculation in step 4 of Lemma `sm:lem:simulation` (#41).
The product distribution lives on the weak slots only. The teleportation pairs
are paid for separately. The final estimate holds for any finite cutoff on
the group index, including zero.

The constant 1700 bounds the base-two logarithm of the power sum. The order-3/4
Rényi entropy is four times that logarithm. We therefore truncate at
`2^(-4 · 2500 · M)` and give the physical budget explicitly. State preparation
and propagation of the error through the adaptive channel are separate steps.
-/

namespace Decoupling.LOCC.WeakStock

noncomputable section

/-- Retain a Schmidt probability exactly at the threshold. -/
def kept {ι : Type*} [Fintype ι] (p : ι → ℝ) (B : ℝ) : Finset ι :=
  Finset.univ.filter fun i ↦ (2 : ℝ) ^ (-B) ≤ p i

/-- Total probability of the discarded indices. -/
def discarded {ι : Type*} [Fintype ι] (p : ι → ℝ) (B : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ (2 : ℝ) ^ (-B) ≤ p i), p i

section Truncation

variable {ι : Type*} [Fintype ι] (p : ι → ℝ) (B : ℝ)

theorem kept_add_discarded :
    ∑ i ∈ kept p B, p i + discarded p B = ∑ i, p i := by
  exact Finset.sum_filter_add_sum_filter_not _ (fun i ↦ (2 : ℝ) ^ (-B) ≤ p i) p

theorem card_kept_le (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    (kept p B).card ≤ 2 ^ ⌈B⌉₊ := by
  have hd : 0 ≤ discarded p B := Finset.sum_nonneg fun i _ ↦ hp i
  have ht : ((kept p B).card : ℝ) * 2 ^ (-B) ≤ 1 := by
    calc
      _ = ∑ _i ∈ kept p B, (2 : ℝ) ^ (-B) := by simp
      _ ≤ ∑ i ∈ kept p B, p i := Finset.sum_le_sum fun _ hi ↦ (Finset.mem_filter.mp hi).2
      _ ≤ 1 := by linarith [kept_add_discarded p B]
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv,
    div_le_iff₀ (by positivity), one_mul] at ht
  have h := ht.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil B))
  rw [Real.rpow_natCast] at h
  exact_mod_cast h

/-- Order-3/4 power-sum estimate on all discarded probabilities, including zeros. -/
theorem discarded_le (hp : ∀ i, 0 ≤ p i) :
    discarded p B ≤ (2 : ℝ) ^ (-B / 4) * ∑ i, p i ^ (3 / 4 : ℝ) := by
  let t := Finset.univ.filter fun i ↦ ¬ (2 : ℝ) ^ (-B) ≤ p i
  calc
    discarded p B ≤ (2 : ℝ) ^ (-B / 4) * ∑ i ∈ t, p i ^ (3 / 4 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi' : p i ≤ (2 : ℝ) ^ (-B) := (lt_of_not_ge (Finset.mem_filter.mp hi).2).le
      have h := Real.rpow_le_rpow (hp i) hi' (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), show -B * (1 / 4) = -B / 4 by ring] at h
      calc
        p i = p i ^ (1 / 4 : ℝ) * p i ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add' (hp i) (by norm_num : (1 / 4 : ℝ) + 3 / 4 ≠ 0)]
          norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (hp i) _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ t)
        fun i _ _ ↦ Real.rpow_nonneg (hp i) _) (by positivity)

/-- The normalized restriction of the probability vector. -/
def normalized (i : ι) : ℝ :=
  if (2 : ℝ) ^ (-B) ≤ p i then p i / (1 - discarded p B) else 0

theorem normalized_nonneg (hp : ∀ i, 0 ≤ p i) (hd : discarded p B < 1) (i : ι) :
    0 ≤ normalized p B i := by
  unfold normalized
  split
  · exact div_nonneg (hp _) (sub_nonneg.mpr hd.le)
  · exact le_rfl

theorem card_normalized_le (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    (Finset.univ.filter (fun i ↦ normalized p B i ≠ 0)).card ≤ 2 ^ ⌈B⌉₊ := by
  refine (Finset.card_le_card ?_).trans (card_kept_le p B hp hs)
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  by_contra h
  exact (Finset.mem_filter.mp hi).2 (ite_eq_right h)

theorem sum_normalized (hs : ∑ i, p i = 1) (hd : discarded p B < 1) :
    ∑ i, normalized p B i = 1 := by
  unfold normalized
  rw [← Finset.sum_filter, ← Finset.sum_div]
  have he : ∑ i ∈ kept p B, p i = 1 - discarded p B := by
    linarith [kept_add_discarded p B]
  change (∑ i ∈ kept p B, p i) / _ = _
  rw [he, div_self (by linarith)]

/-- Squared overlap of the original and normalized Schmidt amplitudes. -/
theorem overlap_sq (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hd : discarded p B < 1) :
    (∑ i, Real.sqrt (p i) * Real.sqrt (normalized p B i)) ^ 2 = 1 - discarded p B := by
  have hpos : 0 < 1 - discarded p B := by linarith
  have he : ∑ i ∈ kept p B, p i = 1 - discarded p B := by
    linarith [kept_add_discarded p B]
  have hover : (∑ i, Real.sqrt (p i) * Real.sqrt (normalized p B i)) =
      (∑ i ∈ kept p B, p i) / Real.sqrt (1 - discarded p B) := by
    rw [Finset.sum_div, kept, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold normalized
    split
    · rw [Real.sqrt_div (hp i), ← mul_div_assoc, Real.mul_self_sqrt (hp i)]
    · simp
  rw [hover, he, div_pow, Real.sq_sqrt hpos.le, sq, mul_div_cancel_right₀ _ hpos.ne']

end Truncation

/-- The two squared Schmidt amplitudes at group index `h`. -/
def pairProb (h : ℕ) (b : Fin 2) : ℝ :=
  if b = 0 then Real.cos ((1 / 2 : ℝ) ^ h) ^ 2 else Real.sin ((1 / 2 : ℝ) ^ h) ^ 2

/-- Product of the squared Schmidt amplitudes on the weak slots. -/
def prob (l : List ℕ) (s : Fin l.length → Fin 2) : ℝ :=
  ∏ i, pairProb (l.get i) (s i)

private theorem pairProb_nonneg (h : ℕ) (b : Fin 2) : 0 ≤ pairProb h b := by
  unfold pairProb
  split <;> exact sq_nonneg _

theorem prob_nonneg (l : List ℕ) (s : Fin l.length → Fin 2) : 0 ≤ prob l s :=
  Finset.prod_nonneg fun _ _ ↦ pairProb_nonneg _ _

theorem sum_prob (l : List ℕ) : ∑ s, prob l s = 1 := by
  have hpair (h : ℕ) : ∑ b, pairProb h b = 1 := by
    simp [Fin.sum_univ_two, pairProb, Real.cos_sq_add_sin_sq]
  unfold prob
  rw [← Fintype.prod_sum (fun (i : Fin l.length) (b : Fin 2) ↦ pairProb (l.get i) b)]
  simp [hpair]

private theorem pair_sum_le (h : ℕ) :
    ∑ b, pairProb h b ^ (3 / 4 : ℝ) ≤ 1 + (5 / 14 : ℝ) ^ h := by
  have hcos : Real.cos ((1 / 2 : ℝ) ^ h) ^ 2 ≤ 1 := by
    nlinarith [Real.cos_sq_add_sin_sq ((1 / 2 : ℝ) ^ h),
      sq_nonneg (Real.sin ((1 / 2 : ℝ) ^ h))]
  have hbase : (1 / 4 : ℝ) ^ (3 / 4 : ℝ) ≤ 5 / 14 := by
    have hfour : ((1 / 4 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (1 / 4 : ℝ) ^ 3 := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      norm_num
    by_contra! h
    have := pow_lt_pow_left₀ h (by norm_num) (by decide : (4 : ℕ) ≠ 0)
    linarith
  simp only [Fin.sum_univ_two, pairProb, ite_true, one_ne_zero, ite_false]
  refine add_le_add (Real.rpow_le_one (sq_nonneg _) hcos (by norm_num)) ?_
  calc
    _ ≤ (((1 / 2 : ℝ) ^ h) ^ 2) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow (sq_nonneg _) Real.sin_sq_le_sq (by norm_num)
    _ = ((1 / 4 : ℝ) ^ (3 / 4 : ℝ)) ^ h := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num,
        ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 4), mul_comm (h : ℝ),
        Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hbase _

private theorem power_sum_le_exp (l : List ℕ) :
    ∑ s, prob l s ^ (3 / 4 : ℝ) ≤ Real.exp (l.map (fun h ↦ (5 / 14 : ℝ) ^ h)).sum := by
  calc
    _ = ∏ i : Fin l.length, ∑ b, pairProb (l.get i) b ^ (3 / 4 : ℝ) := by
      rw [Fintype.prod_sum (fun (i : Fin l.length) (b : Fin 2) ↦
        pairProb (l.get i) b ^ (3 / 4 : ℝ))]
      exact Finset.sum_congr rfl fun s _ ↦
        (Real.finsetProd_rpow _ (fun i ↦ pairProb (l.get i) (s i))
          (fun _ _ ↦ pairProb_nonneg _ _) _).symm
    _ ≤ ∏ i : Fin l.length, (1 + (5 / 14 : ℝ) ^ l.get i) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (pairProb_nonneg _ _) _) (fun _ _ ↦ pair_sum_le _)
    _ ≤ Real.exp (∑ i : Fin l.length, (5 / 14 : ℝ) ^ l.get i) :=
      Real.prod_one_add_le_exp_sum _ (fun _ ↦ by positivity)
    _ = _ := congrArg Real.exp (Fin.sum_univ_fun_getElem l (fun h ↦ (5 / 14 : ℝ) ^ h))

/-- Unfolded `stockList` with `H = hmax gates`. Keeping the cutoff arbitrary
makes the dimension-independent bound explicit. -/
def groups (M : ℝ) (H : ℕ) : List ℕ :=
  (List.range H).flatMap fun i ↦ List.replicate ⌈400 * M * (2 : ℝ) ^ (i + 1)⌉₊ (i + 1)

private theorem group_cost_le {M : ℝ} (hM : 1 / 32 ≤ M) (h : ℕ) :
    (⌈400 * M * (2 : ℝ) ^ (h + 1)⌉₊ : ℝ) * (5 / 14 : ℝ) ^ (h + 1) ≤
      416 * M * (5 / 7 : ℝ) ^ (h + 1) := by
  have hM0 : 0 ≤ M := by linarith
  have hp : (2 : ℝ) ≤ 2 ^ (h + 1) := by
    rw [pow_succ]
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := h)]
  have hmp : 1 / 16 ≤ M * 2 ^ (h + 1) := by
    have := mul_le_mul hM hp (by norm_num) hM0
    linarith
  have hceil : (⌈400 * M * (2 : ℝ) ^ (h + 1)⌉₊ : ℝ) ≤ 416 * M * 2 ^ (h + 1) := by
    linarith [Nat.ceil_lt_add_one
      (by positivity : 0 ≤ 400 * M * (2 : ℝ) ^ (h + 1))]
  calc
    _ ≤ 416 * M * 2 ^ (h + 1) * (5 / 14 : ℝ) ^ (h + 1) :=
      mul_le_mul_of_nonneg_right hceil (by positivity)
    _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num

private theorem group_sum_le {M : ℝ} (hM : 1 / 32 ≤ M) (H : ℕ) :
    ((groups M H).map (fun h ↦ (5 / 14 : ℝ) ^ h)).sum ≤
      1040 * M * (1 - (5 / 7 : ℝ) ^ H) := by
  induction H with
  | zero => simp [groups]
  | succ n ih =>
    have he : groups M (n + 1) = groups M n ++
        List.replicate ⌈400 * M * (2 : ℝ) ^ (n + 1)⌉₊ (n + 1) := by
      simp [groups, List.range_succ]
    rw [he, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    refine (add_le_add ih (group_cost_le hM n)).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ring)

/-- Uniform bound on the order-3/4 power sum of the reserved weak pairs. -/
theorem power_sum_le {M : ℝ} (hM : 1 / 32 ≤ M) (H : ℕ) :
    ∑ s, prob (groups M H) s ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1700 * M) := by
  have hM0 : 0 ≤ M := by linarith
  apply (power_sum_le_exp _).trans
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
  calc
    _ ≤ _ := group_sum_le hM H
    _ ≤ 1040 * M := mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (by positivity))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hM0]

/-- Discarding all probabilities strictly below `2^(-10000 M)` costs exponentially
little mass. No lower bound on the angles of the gates is needed. -/
theorem discarded_groups_le {M : ℝ} (hM : 1 / 32 ≤ M) (H : ℕ) :
    discarded (prob (groups M H)) (10000 * M) ≤ (2 : ℝ) ^ (-800 * M) := by
  apply (discarded_le _ _ (prob_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_left (power_sum_le hM H) (by positivity)).trans
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact le_of_eq (by congr 1; ring)

theorem discarded_groups_lt_one {M : ℝ} (hM : 1 / 32 ≤ M) (H : ℕ) :
    discarded (prob (groups M H)) (10000 * M) < 1 := by
  exact (discarded_groups_le hM H).trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

/-- The scalar pure-state error estimate leaves half the error for overflow. -/
theorem truncation_error_le {M δ : ℝ} (hM : 1 / 32 ≤ M) (hδ : 0 < δ)
    (hlog : Real.logb 2 (1 / δ) ≤ M) (H : ℕ) :
    2 * Real.sqrt (discarded (prob (groups M H)) (10000 * M)) ≤ δ / 2 := by
  have hb : (2 : ℝ) ^ (-Real.logb 2 (1 / δ)) = δ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (by positivity)]
    simp
  calc
    _ ≤ 2 * Real.sqrt ((2 : ℝ) ^ (-800 * M)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (discarded_groups_le hM H)) (by norm_num)
    _ = (2 : ℝ) ^ (1 - 400 * M) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show 1 - 400 * M = 1 + (-800 * M * (1 / 2)) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    _ ≤ (2 : ℝ) ^ (-Real.logb 2 (1 / δ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), hb, Real.rpow_one]

/-- Combining the weak-stock rank budget with two Bell pairs per teleportation
reservation still requires only a numerical constant times `M`. -/
theorem total_budget_le {M : ℝ} (hM : 1 / 32 ≤ M) :
    ⌈10000 * M⌉₊ + 2 * ⌈400 * M⌉₊ ≤ ⌈11000 * M⌉₊ := by
  have hM0 : 0 ≤ M := by linarith
  have hc₁ := Nat.ceil_lt_add_one (by positivity : 0 ≤ 10000 * M)
  have hc₂ := Nat.ceil_lt_add_one (by positivity : 0 ≤ 400 * M)
  have h : (⌈10000 * M⌉₊ : ℝ) + 2 * (⌈400 * M⌉₊ : ℝ) ≤ (⌈11000 * M⌉₊ : ℝ) := by
    linarith [Nat.le_ceil (11000 * M)]
  exact_mod_cast h

/-- A normalized Schmidt distribution of bounded support with the required overlap.
The complete expression for `groups` is definitionally the reserved list at cutoff `H`. -/
theorem exists_truncation {M δ : ℝ} (hM : 1 / 32 ≤ M) (hδ : 0 < δ)
    (hlog : Real.logb 2 (1 / δ) ≤ M) (H : ℕ) :
    ∃ q : (Fin (groups M H).length → Fin 2) → ℝ,
      (∀ s, 0 ≤ q s) ∧ (∑ s, q s) = 1 ∧
      (Finset.univ.filter (fun s ↦ q s ≠ 0)).card ≤ 2 ^ ⌈10000 * M⌉₊ ∧
      2 * Real.sqrt (1 - (∑ s, Real.sqrt (prob (groups M H) s) * Real.sqrt (q s)) ^ 2) ≤
        δ / 2 := by
  have hd := discarded_groups_lt_one hM H
  refine ⟨normalized (prob (groups M H)) (10000 * M),
    normalized_nonneg _ _ (prob_nonneg _) hd, sum_normalized _ _ (sum_prob _) hd,
    card_normalized_le _ _ (prob_nonneg _) (sum_prob _), ?_⟩
  rw [overlap_sq _ _ (prob_nonneg _) (sum_prob _) hd, sub_sub_cancel]
  exact truncation_error_le hM hδ hlog H

end
end Decoupling.LOCC.WeakStock
