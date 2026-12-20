import Decoupling.Probability.FiniteFlagModel

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

noncomputable section

/-- The moment generating function of one increment. -/
def flagSampleMGF (p : ℝ) (t : ℝ) : ℝ :=
  ∑ x, flagSampleWeight p x * Real.exp (t * flagSampleValue x)

/-- Enumerate the four possible outcomes of one copy. -/
private lemma sum_flagSample (f : FlagSample → ℝ) :
    ∑ x, f x = f ![False, False] + f ![False, True] +
      f ![True, False] + f ![True, True] := by
  classical
  calc
    ∑ x, f x = ∑ q : Prop × Prop, f ((finTwoArrowEquiv Prop).symm q) :=
      ((finTwoArrowEquiv Prop).symm.sum_comp f).symm
    _ = ∑ a : Prop, ∑ b : Prop, f ![a, b] := by
      rw [Fintype.sum_prod_type]
      rfl
    _ = f ![False, False] + f ![False, True] +
        f ![True, False] + f ![True, True] := by
      simp [Fintype.univ_Prop, add_assoc]
      ring

/-- T1 -/
theorem flagSampleMGF_eq (p : ℝ) (t : ℝ) :
    flagSampleMGF p t = 1 + p * (1 - p) * (Real.exp t + Real.exp (-t) - 2) := by
  classical
  rw [flagSampleMGF, sum_flagSample]
  simp only [flagSampleWeight, flagSampleValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    ↓reduceIte, sub_zero, zero_sub, sub_self, mul_zero, Real.exp_zero, mul_one, mul_neg]
  ring

/-- T2: the moment generating function of the sum factorizes. -/
theorem flagBlockMGF (p : ℝ) (n : ℕ) (t : ℝ) :
    (∑ ω : FlagBlock n, flagBlockWeight p ω * Real.exp (t * flagBlockSum ω)) =
      (flagSampleMGF p t) ^ n := by
  classical
  rw [flagSampleMGF, Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro ω _
  rw [flagBlockWeight, flagBlockSum, Finset.mul_sum, Real.exp_sum,
    ← Finset.prod_mul_distrib]

/-- One-copy weights are nonnegative for a probability parameter. -/
private lemma flagSampleWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : FlagSample) : 0 ≤ flagSampleWeight p x := by
  unfold flagSampleWeight
  apply mul_nonneg <;> split_ifs <;> linarith

/-- Product weights are nonnegative for a probability parameter. -/
private lemma flagBlockWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (ω : FlagBlock n) : 0 ≤ flagBlockWeight p ω := by
  unfold flagBlockWeight
  exact Finset.prod_nonneg fun i _ => flagSampleWeight_nonneg hp0 hp1 (ω i)

/-- The one-copy MGF is at least one. -/
private lemma one_le_flagSampleMGF {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    1 ≤ flagSampleMGF p t := by
  rw [flagSampleMGF_eq]
  have hv : 0 ≤ p * (1 - p) := mul_nonneg hp0 (sub_nonneg.mpr hp1)
  have hS : 2 ≤ Real.exp t + Real.exp (-t) := by
    linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]
  have hnonneg : 0 ≤ p * (1 - p) * (Real.exp t + Real.exp (-t) - 2) :=
    mul_nonneg hv (by linarith)
  linarith

/-- T3: Markov's inequality. -/
theorem flagProb_le_exp {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (b : ℝ) :
    flagProb p n (fun ω => b ≤ flagBlockSum ω) ≤
      Real.exp (-t * b) * (flagSampleMGF p t) ^ n := by
  classical
  calc
    flagProb p n (fun ω => b ≤ flagBlockSum ω) =
        ∑ ω, flagBlockWeight p ω * (if b ≤ flagBlockSum ω then 1 else 0) := rfl
    _ ≤ ∑ ω, flagBlockWeight p ω *
        (Real.exp (-t * b) * Real.exp (t * flagBlockSum ω)) := by
      apply Finset.sum_le_sum
      intro ω _
      apply mul_le_mul_of_nonneg_left _ (flagBlockWeight_nonneg hp0 hp1 ω)
      by_cases hω : b ≤ flagBlockSum ω
      · rw [ite_eq_left hω, ← Real.exp_add]
        apply Real.one_le_exp
        have hmul := mul_le_mul_of_nonneg_left hω ht
        nlinarith
      · rw [ite_eq_right hω]
        positivity
    _ = Real.exp (-t * b) *
        ∑ ω, flagBlockWeight p ω * Real.exp (t * flagBlockSum ω) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      ring
    _ = Real.exp (-t * b) * (flagSampleMGF p t) ^ n := by rw [flagBlockMGF]

/-- The weight of a sample under the exponential tilt by `t`. -/
def flagTiltWeight (p : ℝ) {n : ℕ} (t : ℝ) (ω : FlagBlock n) : ℝ :=
  flagBlockWeight p ω * Real.exp (t * flagBlockSum ω) / (flagSampleMGF p t) ^ n

/-- The probability of an event under the tilt. -/
def flagTiltProb (p : ℝ) (n : ℕ) (t : ℝ) (A : FlagBlock n → Prop) [DecidablePred A] : ℝ :=
  ∑ ω, flagTiltWeight p t ω * (if A ω then 1 else 0)

/-- The mean of one increment under the tilt. -/
def flagTiltMean (p : ℝ) (t : ℝ) : ℝ :=
  (∑ x, flagSampleWeight p x * Real.exp (t * flagSampleValue x) * flagSampleValue x) /
    flagSampleMGF p t

/-- The variance of one increment under the tilt. -/
def flagTiltVar (p : ℝ) (t : ℝ) : ℝ :=
  (∑ x, flagSampleWeight p x * Real.exp (t * flagSampleValue x) * flagSampleValue x ^ 2) /
    flagSampleMGF p t - flagTiltMean p t ^ 2

/-- T4 -/
theorem flagTiltWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} {t : ℝ}
    (ω : FlagBlock n) : 0 ≤ flagTiltWeight p t ω := by
  unfold flagTiltWeight
  apply div_nonneg
  · exact mul_nonneg (flagBlockWeight_nonneg hp0 hp1 ω) (Real.exp_nonneg _)
  · exact pow_nonneg (zero_le_one.trans (one_le_flagSampleMGF hp0 hp1 t)) n

/-- T5 -/
theorem sum_flagTiltWeight {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (t : ℝ) :
    ∑ ω : FlagBlock n, flagTiltWeight p t ω = 1 := by
  classical
  have hM : 0 < flagSampleMGF p t := zero_lt_one.trans_le (one_le_flagSampleMGF hp0 hp1 t)
  simp_rw [flagTiltWeight]
  rw [← Finset.sum_div, flagBlockMGF, div_self (pow_ne_zero n hM.ne')]

/-- T6: change of measure. -/
theorem flagProb_eq_tilt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (t : ℝ)
    (A : FlagBlock n → Prop) [DecidablePred A] :
    flagProb p n A = (flagSampleMGF p t) ^ n *
      ∑ ω, flagTiltWeight p t ω * Real.exp (-t * flagBlockSum ω) * (if A ω then 1 else 0) := by
  classical
  have hM : 0 < flagSampleMGF p t := zero_lt_one.trans_le (one_le_flagSampleMGF hp0 hp1 t)
  have hMn : (flagSampleMGF p t) ^ n ≠ 0 := pow_ne_zero n hM.ne'
  rw [flagProb, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  have hexp : Real.exp (t * flagBlockSum ω) * Real.exp (-t * flagBlockSum ω) = 1 := by
    rw [← Real.exp_add]
    have hzero : t * flagBlockSum ω + -t * flagBlockSum ω = 0 := by ring
    rw [hzero, Real.exp_zero]
  symm
  calc
    (flagSampleMGF p t) ^ n *
        (flagTiltWeight p t ω * Real.exp (-t * flagBlockSum ω) * (if A ω then 1 else 0)) =
      flagBlockWeight p ω *
        (Real.exp (t * flagBlockSum ω) * Real.exp (-t * flagBlockSum ω)) *
          (if A ω then 1 else 0) := by
        unfold flagTiltWeight
        field_simp [hMn]
    _ = flagBlockWeight p ω * (if A ω then 1 else 0) := by rw [hexp]; ring

/-- T7: a lower bound by the tilted probability of an event below `n * u`. -/
theorem flagProb_ge_tilt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} {t u : ℝ} (ht : 0 ≤ t)
    (A : FlagBlock n → Prop) [DecidablePred A]
    (hA : ∀ ω, A ω → flagBlockSum ω < n * u) :
    (flagSampleMGF p t) ^ n * Real.exp (-t * n * u) * flagTiltProb p n t A ≤ flagProb p n A := by
  classical
  rw [flagProb_eq_tilt hp0 hp1 t A, mul_assoc]
  apply mul_le_mul_of_nonneg_left _
    (pow_nonneg (zero_le_one.trans (one_le_flagSampleMGF hp0 hp1 t)) n)
  rw [flagTiltProb, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ω _
  by_cases hω : A ω
  · rw [ite_eq_left hω]
    have hsum : flagBlockSum ω ≤ n * u := (hA ω hω).le
    have hmul := mul_le_mul_of_nonneg_left hsum ht
    have hexponent : -t * n * u ≤ -t * flagBlockSum ω := by nlinarith
    have hexp := Real.exp_le_exp.mpr hexponent
    calc
      Real.exp (-t * n * u) * (flagTiltWeight p t ω * 1) =
          flagTiltWeight p t ω * Real.exp (-t * n * u) := by ring
      _ ≤ flagTiltWeight p t ω * Real.exp (-t * flagBlockSum ω) :=
        mul_le_mul_of_nonneg_left hexp (flagTiltWeight_nonneg hp0 hp1 ω)
      _ = flagTiltWeight p t ω * Real.exp (-t * flagBlockSum ω) * 1 := by ring
  · rw [ite_eq_right hω]
    simp

/-- A coordinate moment for a normalized finite product law. -/
private lemma product_coord_moment {α : Type*} [Fintype α] (q f : α → ℝ) (n : ℕ)
    (i : Fin n) (hq : ∑ x, q x = 1) :
    (∑ ω : Fin n → α, (∏ j, q (ω j)) * f (ω i)) = ∑ x, q x * f x := by
  classical
  calc
    (∑ ω : Fin n → α, (∏ j, q (ω j)) * f (ω i)) =
        ∑ ω : Fin n → α, ∏ j, q (ω j) * (if j = i then f (ω j) else 1) := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [Finset.prod_mul_distrib]
      simp
    _ = ∏ j, ∑ x, q x * (if j = i then f x else 1) := by
      rw [Fintype.prod_sum]
    _ = ∑ x, q x * f x := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji
        simp [hji, hq]
      · simp

/-- The mean of a sum under a normalized finite product law. -/
private lemma product_sum_mean {α : Type*} [Fintype α] (q f : α → ℝ) (n : ℕ)
    (hq : ∑ x, q x = 1) :
    (∑ ω : Fin n → α, (∏ j, q (ω j)) * ∑ i, f (ω i)) =
      n * ∑ x, q x * f x := by
  classical
  calc
    (∑ ω : Fin n → α, (∏ j, q (ω j)) * ∑ i, f (ω i)) =
        ∑ ω : Fin n → α, ∑ i, (∏ j, q (ω j)) * f (ω i) := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [Finset.mul_sum]
    _ = ∑ i : Fin n, ∑ ω : Fin n → α, (∏ j, q (ω j)) * f (ω i) := Finset.sum_comm
    _ = ∑ _i : Fin n, ∑ x, q x * f x := by
      apply Finset.sum_congr rfl
      intro i _
      exact product_coord_moment q f n i hq
    _ = n * ∑ x, q x * f x := by simp

/-- Tilted block weights are product weights normalized coordinatewise. -/
private lemma flagTiltWeight_eq_prod (p : ℝ) {n : ℕ} (t : ℝ) (ω : FlagBlock n) :
    flagTiltWeight p t ω = ∏ i,
      (flagSampleWeight p (ω i) * Real.exp (t * flagSampleValue (ω i)) /
        flagSampleMGF p t) := by
  classical
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [flagTiltWeight, flagBlockWeight, flagBlockSum, Finset.mul_sum, Real.exp_sum,
    ← Finset.prod_mul_distrib]

/-- T8: the tilted mean of the sum. -/
theorem flagTilt_mean {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (t : ℝ) :
    (∑ ω : FlagBlock n, flagTiltWeight p t ω * flagBlockSum ω) = n * flagTiltMean p t := by
  classical
  let q : FlagSample → ℝ := fun x =>
    flagSampleWeight p x * Real.exp (t * flagSampleValue x) / flagSampleMGF p t
  have hM : 0 < flagSampleMGF p t := zero_lt_one.trans_le (one_le_flagSampleMGF hp0 hp1 t)
  have hq : ∑ x, q x = 1 := by
    dsimp [q]
    rw [← Finset.sum_div]
    exact div_self hM.ne'
  have hm : (∑ x, q x * flagSampleValue x) = flagTiltMean p t := by
    dsimp [q]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    rfl
  simp_rw [flagTiltWeight_eq_prod]
  change (∑ ω : Fin n → FlagSample, (∏ j, q (ω j)) * ∑ i, flagSampleValue (ω i)) = _
  rw [product_sum_mean q flagSampleValue n hq, hm]

/-- A mixed moment at two distinct coordinates of a normalized product law. -/
private lemma product_pair_moment {α : Type*} [Fintype α] (q f g : α → ℝ) (n : ℕ)
    (i j : Fin n) (hij : i ≠ j) (hq : ∑ x, q x = 1) :
    (∑ ω : Fin n → α, (∏ k, q (ω k)) * f (ω i) * g (ω j)) =
      (∑ x, q x * f x) * ∑ x, q x * g x := by
  classical
  calc
    (∑ ω : Fin n → α, (∏ k, q (ω k)) * f (ω i) * g (ω j)) =
        ∑ ω : Fin n → α, ∏ k, q (ω k) * (if k = i then f (ω k) else 1) *
          (if k = j then g (ω k) else 1) := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      simp
    _ = ∏ k, ∑ x, q x * (if k = i then f x else 1) *
          (if k = j then g x else 1) := by
      rw [Fintype.prod_sum]
    _ = ∏ k, ((if k = i then ∑ x, q x * f x else 1) *
          (if k = j then ∑ x, q x * g x else 1)) := by
      apply Finset.prod_congr rfl
      intro k _
      by_cases hki : k = i
      · subst k
        simp [hij]
      · by_cases hkj : k = j
        · subst k
          simp [hki]
        · simp [hki, hkj, hq]
    _ = (∑ x, q x * f x) * ∑ x, q x * g x := by
      rw [Finset.prod_mul_distrib]
      simp

/-- The second moment of a sum of centered independent finite variables. -/
private lemma product_sum_sq_of_mean_zero {α : Type*} [Fintype α] (q g : α → ℝ) (n : ℕ)
    (hq : ∑ x, q x = 1) (hg : ∑ x, q x * g x = 0) :
    (∑ ω : Fin n → α, (∏ k, q (ω k)) * (∑ i, g (ω i)) ^ 2) =
      n * ∑ x, q x * g x ^ 2 := by
  classical
  calc
    (∑ ω : Fin n → α, (∏ k, q (ω k)) * (∑ i, g (ω i)) ^ 2) =
        ∑ ω : Fin n → α, ∑ i : Fin n, ∑ j : Fin n,
          (∏ k, q (ω k)) * g (ω i) * g (ω j) := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i : Fin n, ∑ ω : Fin n → α, ∑ j : Fin n,
          (∏ k, q (ω k)) * g (ω i) * g (ω j) := Finset.sum_comm
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ ω : Fin n → α,
          (∏ k, q (ω k)) * g (ω i) * g (ω j) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ i : Fin n, ∑ j : Fin n,
          if i = j then ∑ x, q x * g x ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i = j
      · subst j
        simp only [ite_eq_left]
        simpa only [pow_two, mul_assoc] using
          product_coord_moment q (fun x => g x * g x) n i hq
      · simp only [ite_eq_right hij]
        rw [product_pair_moment q g g n i j hij hq, hg]
        simp
    _ = n * ∑ x, q x * g x ^ 2 := by simp

/-- The variance of a sum under a normalized finite product law. -/
private lemma product_centered_second_moment {α : Type*} [Fintype α] (q f : α → ℝ)
    (m : ℝ) (n : ℕ) (hq : ∑ x, q x = 1) (hm : m = ∑ x, q x * f x) :
    (∑ ω : Fin n → α, (∏ k, q (ω k)) * (∑ i, f (ω i) - n * m) ^ 2) =
      n * ((∑ x, q x * f x ^ 2) - m ^ 2) := by
  classical
  have hg : ∑ x, q x * (f x - m) = 0 := by
    calc
      (∑ x, q x * (f x - m)) = ∑ x, (q x * f x - m * q x) := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = (∑ x, q x * f x) - ∑ x, m * q x := by rw [Finset.sum_sub_distrib]
      _ = 0 := by rw [← Finset.mul_sum, hq, ← hm]; ring
  have hident : (∑ x, q x * (f x - m) ^ 2) = (∑ x, q x * f x ^ 2) - m ^ 2 := by
    calc
      (∑ x, q x * (f x - m) ^ 2) =
          ∑ x, (q x * f x ^ 2 - 2 * m * (q x * f x) + m ^ 2 * q x) := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = (∑ x, q x * f x ^ 2) - 2 * m * (∑ x, q x * f x) +
          m ^ 2 * (∑ x, q x) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (∑ x, q x * f x ^ 2) - m ^ 2 := by rw [hq, ← hm]; ring
  calc
    (∑ ω : Fin n → α, (∏ k, q (ω k)) * (∑ i, f (ω i) - n * m) ^ 2) =
        ∑ ω : Fin n → α, (∏ k, q (ω k)) * (∑ i, (f (ω i) - m)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro ω _
      have hcenter : (∑ i, (f (ω i) - m)) = ∑ i, f (ω i) - n * m := by
        rw [Finset.sum_sub_distrib]
        simp
      rw [hcenter]
    _ = n * ∑ x, q x * (f x - m) ^ 2 :=
      product_sum_sq_of_mean_zero q (fun x => f x - m) n hq hg
    _ = n * ((∑ x, q x * f x ^ 2) - m ^ 2) := by rw [hident]

/-- T9: the tilted variance of the sum. -/
theorem flagTilt_var {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (t : ℝ) :
    (∑ ω : FlagBlock n,
        flagTiltWeight p t ω * (flagBlockSum ω - n * flagTiltMean p t) ^ 2) = n * flagTiltVar p t := by
  classical
  let q : FlagSample → ℝ := fun x =>
    flagSampleWeight p x * Real.exp (t * flagSampleValue x) / flagSampleMGF p t
  have hM : 0 < flagSampleMGF p t := zero_lt_one.trans_le (one_le_flagSampleMGF hp0 hp1 t)
  have hq : ∑ x, q x = 1 := by
    dsimp [q]
    rw [← Finset.sum_div]
    exact div_self hM.ne'
  have hm : flagTiltMean p t = ∑ x, q x * flagSampleValue x := by
    symm
    dsimp [q]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    rfl
  have hsecond : (∑ x, q x * flagSampleValue x ^ 2) =
      (∑ x, flagSampleWeight p x * Real.exp (t * flagSampleValue x) * flagSampleValue x ^ 2) /
        flagSampleMGF p t := by
    dsimp [q]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
  simp_rw [flagTiltWeight_eq_prod]
  change (∑ ω : Fin n → FlagSample,
    (∏ j, q (ω j)) * (∑ i, flagSampleValue (ω i) - n * flagTiltMean p t) ^ 2) = _
  rw [product_centered_second_moment q flagSampleValue (flagTiltMean p t) n hq hm,
    hsecond, flagTiltVar]

/-- T10: Chebyshev's inequality under the tilt. -/
theorem flagTiltProb_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (t : ℝ) {a : ℝ} (ha : 0 < a) :
    flagTiltProb p n t (fun ω => a ≤ |flagBlockSum ω - n * flagTiltMean p t|) ≤
      n * flagTiltVar p t / a ^ 2 := by
  classical
  have ha2 : 0 < a ^ 2 := pow_pos ha 2
  apply (le_div_iff₀ ha2).2
  calc
    flagTiltProb p n t (fun ω => a ≤ |flagBlockSum ω - n * flagTiltMean p t|) * a ^ 2 =
        ∑ ω, (flagTiltWeight p t ω *
          (if a ≤ |flagBlockSum ω - n * flagTiltMean p t| then 1 else 0)) * a ^ 2 := by
      rw [flagTiltProb, Finset.sum_mul]
    _ ≤ ∑ ω, flagTiltWeight p t ω * (flagBlockSum ω - n * flagTiltMean p t) ^ 2 := by
      apply Finset.sum_le_sum
      intro ω _
      by_cases hω : a ≤ |flagBlockSum ω - n * flagTiltMean p t|
      · rw [ite_eq_left hω]
        have hsq : a ^ 2 ≤ (flagBlockSum ω - n * flagTiltMean p t) ^ 2 := by
          simpa only [pow_two, abs_mul_abs_self] using mul_self_le_mul_self ha.le hω
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hsq (flagTiltWeight_nonneg hp0 hp1 ω)
      · rw [ite_eq_right hω]
        simp only [mul_zero, zero_mul]
        exact mul_nonneg (flagTiltWeight_nonneg hp0 hp1 ω) (sq_nonneg _)
    _ = n * flagTiltVar p t := flagTilt_var hp0 hp1 n t

/-- The numerator of the one-copy tilted mean. -/
private lemma flagTiltMean_numerator (p t : ℝ) :
    (∑ x, flagSampleWeight p x * Real.exp (t * flagSampleValue x) * flagSampleValue x) =
      p * (1 - p) * (Real.exp t - Real.exp (-t)) := by
  classical
  rw [sum_flagSample]
  simp only [flagSampleWeight, flagSampleValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    ↓reduceIte, sub_zero, zero_sub, sub_self, mul_zero, Real.exp_zero, mul_one, mul_neg]
  ring

/-- The numerator of the one-copy tilted second moment. -/
private lemma flagTiltSecond_numerator (p t : ℝ) :
    (∑ x, flagSampleWeight p x * Real.exp (t * flagSampleValue x) * flagSampleValue x ^ 2) =
      p * (1 - p) * (Real.exp t + Real.exp (-t)) := by
  classical
  rw [sum_flagSample]
  simp only [flagSampleWeight, flagSampleValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    ↓reduceIte, sub_zero, zero_sub, sub_self, mul_zero, Real.exp_zero, mul_one, mul_neg, pow_two]
  ring

/-- T11: closed form of the tilted mean. -/
theorem flagTiltMean_eq (p : ℝ) (t : ℝ) :
    flagTiltMean p t =
      p * (1 - p) * (Real.exp t - Real.exp (-t)) /
        (1 + p * (1 - p) * (Real.exp t + Real.exp (-t) - 2)) := by
  classical
  rw [flagTiltMean, flagTiltMean_numerator, flagSampleMGF_eq]

/-- T12: closed form of the tilted variance. -/
theorem flagTiltVar_eq (p : ℝ) (t : ℝ) :
    flagTiltVar p t =
      (p * (1 - p) * (1 - 2 * p * (1 - p)) * (Real.exp t + Real.exp (-t)) +
        4 * (p * (1 - p)) ^ 2) /
        (1 + p * (1 - p) * (Real.exp t + Real.exp (-t) - 2)) ^ 2 := by
  classical
  rw [flagTiltVar, flagTiltMean, flagTiltMean_numerator, flagTiltSecond_numerator,
    flagSampleMGF_eq]
  by_cases hD : 1 + p * (1 - p) * (Real.exp t + Real.exp (-t) - 2) = 0
  · simp [hD]
  · rw [Real.exp_neg] at hD ⊢
    field_simp [hD, Real.exp_ne_zero]
    ring

/-- T13: the tilted variance is positive. -/
theorem flagTiltVar_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (t : ℝ) : 0 < flagTiltVar p t := by
  have hv : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hv_le : p * (1 - p) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (p - 1 / 2)]
  have hv2 : 0 < 1 - 2 * p * (1 - p) := by linarith
  have hS : 0 < Real.exp t + Real.exp (-t) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hD : 0 < 1 + p * (1 - p) * (Real.exp t + Real.exp (-t) - 2) := by
    rw [← flagSampleMGF_eq]
    exact zero_lt_one.trans_le (one_le_flagSampleMGF hp0.le hp1.le t)
  rw [flagTiltVar_eq]
  apply div_pos
  · have hterm : 0 < p * (1 - p) * (1 - 2 * p * (1 - p)) *
        (Real.exp t + Real.exp (-t)) := mul_pos (mul_pos hv hv2) hS
    have hsq : 0 < 4 * (p * (1 - p)) ^ 2 := by positivity
    exact add_pos hterm hsq
  · exact sq_pos_of_pos hD

/-- T14: the tilted variance tends to `2v` at the tilt zero. -/
theorem tendsto_flagTiltVar (p : ℝ) :
    Tendsto (flagTiltVar p) (𝓝 0) (𝓝 (2 * p * (1 - p))) := by
  let F : ℝ → ℝ := fun t =>
    (p * (1 - p) * (1 - 2 * p * (1 - p)) * (Real.exp t + Real.exp (-t)) +
      4 * (p * (1 - p)) ^ 2) /
      (1 + p * (1 - p) * (Real.exp t + Real.exp (-t) - 2)) ^ 2
  have hF : ContinuousAt F 0 := by
    dsimp [F]
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · norm_num
  have hF0 : F 0 = 2 * p * (1 - p) := by
    dsimp [F]
    norm_num
    ring
  have hfun : F = flagTiltVar p := by
    funext t
    exact (flagTiltVar_eq p t).symm
  have ht := hF.tendsto
  rw [hF0, hfun] at ht
  exact ht

/-- T15: monotonicity of the tilted probability. -/
theorem flagTiltProb_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} {t : ℝ}
    {A B : FlagBlock n → Prop} [DecidablePred A] [DecidablePred B]
    (h : ∀ ω, A ω → B ω) : flagTiltProb p n t A ≤ flagTiltProb p n t B := by
  classical
  unfold flagTiltProb
  apply Finset.sum_le_sum
  intro ω _
  apply mul_le_mul_of_nonneg_left _ (flagTiltWeight_nonneg hp0 hp1 ω)
  by_cases hω : A ω
  · have hB : B ω := h ω hω
    rw [ite_eq_left hω, ite_eq_left hB]
  · rw [ite_eq_right hω]
    split_ifs <;> norm_num

end

end Decoupling.Probability
