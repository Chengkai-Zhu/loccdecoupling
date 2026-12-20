import Decoupling.LOCC.FlaggedOperational

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

noncomputable section

/-- One copy: a supplied Bell pair and a demanded one. -/
abbrev FlagSample := Fin 2 → Prop

/-- The law of one copy: each of the two outcomes has probability `p`. -/
def flagSampleWeight (p : ℝ) (x : FlagSample) : ℝ :=
  (if x 0 then p else 1 - p) * (if x 1 then p else 1 - p)

/-- The signed increment of a copy. -/
def flagSampleValue (x : FlagSample) : ℝ :=
  (if x 1 then (1 : ℝ) else 0) - (if x 0 then (1 : ℝ) else 0)

/-- `n` independent copies. -/
abbrev FlagBlock (n : ℕ) := Fin n → FlagSample

/-- The weight of a sample of `n` copies. -/
def flagBlockWeight (p : ℝ) {n : ℕ} (ω : FlagBlock n) : ℝ :=
  ∏ i, flagSampleWeight p (ω i)

/-- The sum of the signed increments. -/
def flagBlockSum {n : ℕ} (ω : FlagBlock n) : ℝ := ∑ i, flagSampleValue (ω i)

/-- The probability of an event under the product law of `n` copies. -/
def flagProb (p : ℝ) (n : ℕ) (A : FlagBlock n → Prop) [DecidablePred A] : ℝ :=
  ∑ ω, flagBlockWeight p ω * (if A ω then 1 else 0)

/-- F1 -/
theorem sum_flagSampleWeight (p : ℝ) : ∑ x, flagSampleWeight p x = 1 := by
  classical
  calc
    ∑ x, flagSampleWeight p x =
        ∑ y : Prop × Prop, flagSampleWeight p ((finTwoArrowEquiv Prop).symm y) := by
      exact ((finTwoArrowEquiv Prop).symm.sum_comp (flagSampleWeight p)).symm
    _ = 1 := by
      rw [Fintype.sum_prod_type]
      simp [flagSampleWeight]
      ring

/-- F2 -/
theorem sum_flagBlockWeight (p : ℝ) (n : ℕ) :
    ∑ ω : FlagBlock n, flagBlockWeight p ω = 1 := by
  classical
  calc
    ∑ ω : FlagBlock n, flagBlockWeight p ω =
        ∏ _i : Fin n, ∑ x, flagSampleWeight p x := by
      simpa only [flagBlockWeight] using
        (Fintype.prod_sum (fun _ : Fin n => flagSampleWeight p)).symm
    _ = 1 := by simp only [sum_flagSampleWeight, Finset.prod_const_one]

/-- The product weight of one bit in each coordinate. -/
private def bitWeight (p : ℝ) {n : ℕ} (x : Fin n → Prop) : ℝ :=
  ∏ i, if x i then p else 1 - p

/-- The number of true bits in a finite tuple. -/
private def bitCount {n : ℕ} (x : Fin n → Prop) : ℕ :=
  ∑ i, if x i then 1 else 0

/-- Separate the supply and demand bits of a finite block. -/
private def flagBlockEquiv (n : ℕ) :
    FlagBlock n ≃ (Fin n → Prop) × (Fin n → Prop) where
  toFun ω := (fun i => ω i 0, fun i => ω i 1)
  invFun z i := ![z.1 i, z.2 i]
  left_inv := by
    intro ω
    funext i s
    fin_cases s <;> rfl
  right_inv := by
    rintro ⟨x, y⟩
    rfl

/-- Block weights factor into supply and demand weights. -/
private lemma flagBlockWeight_symm (p : ℝ) {n : ℕ}
    (z : (Fin n → Prop) × (Fin n → Prop)) :
    flagBlockWeight p ((flagBlockEquiv n).symm z) =
      bitWeight p z.1 * bitWeight p z.2 := by
  classical
  simp only [flagBlockWeight, flagSampleWeight, bitWeight]
  change (∏ i, (if z.1 i then p else 1 - p) * (if z.2 i then p else 1 - p)) =
    (∏ i, if z.1 i then p else 1 - p) * ∏ i, if z.2 i then p else 1 - p
  exact Finset.prod_mul_distrib

/-- The first projected count is the supply count. -/
private lemma supplyCount_symm {n : ℕ}
    (z : (Fin n → Prop) × (Fin n → Prop)) :
    (∑ i, if (flagBlockEquiv n).symm z i 0 then (1 : ℕ) else 0) = bitCount z.1 := by
  rfl

/-- The second projected count is the demand count. -/
private lemma demandCount_symm {n : ℕ}
    (z : (Fin n → Prop) × (Fin n → Prop)) :
    (∑ i, if (flagBlockEquiv n).symm z i 1 then (1 : ℕ) else 0) = bitCount z.2 := by
  rfl

/-- Cast a bit count to a real-valued sum. -/
private lemma bitCount_cast {n : ℕ} (x : Fin n → Prop) :
    (bitCount x : ℝ) = ∑ i, if x i then (1 : ℝ) else 0 := by
  classical
  simp [bitCount]

/-- The signed block sum is demand minus supply. -/
private lemma flagBlockSum_symm {n : ℕ}
    (z : (Fin n → Prop) × (Fin n → Prop)) :
    flagBlockSum ((flagBlockEquiv n).symm z) = (bitCount z.2 : ℝ) - bitCount z.1 := by
  classical
  simp only [flagBlockSum, flagSampleValue, bitCount_cast]
  change (∑ i, ((if z.2 i then (1 : ℝ) else 0) - (if z.1 i then (1 : ℝ) else 0))) =
    (∑ i, if z.2 i then (1 : ℝ) else 0) - (∑ i, if z.1 i then (1 : ℝ) else 0)
  rw [Finset.sum_sub_distrib]

/-- The binomial weight of a fixed number of true bits. -/
private lemma sum_bitWeight_count (p : ℝ) (n j : ℕ) :
    (∑ x : Fin n → Prop, bitWeight p x * (if bitCount x = j then 1 else 0)) =
      (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) := by
  classical
  let e : (Fin n → Prop) ≃ Finset (Fin n) :=
    { toFun := fun x => Finset.univ.filter x
      invFun := fun s i => i ∈ s
      left_inv := by
        intro x
        funext i
        simp
      right_inv := by
        intro s
        ext i
        simp }
  have hcount (s : Finset (Fin n)) : bitCount (e.symm s) = s.card := by
    simp only [bitCount]
    calc
      (∑ i, if e.symm s i then (1 : ℕ) else 0) =
          ∑ i, if i ∈ s then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases his : i ∈ s
        · have he : e.symm s i := by simp [e, his]
          simp [he, his]
        · have he : ¬e.symm s i := by simp [e, his]
          simp [he, his]
      _ = s.card := (Finset.card_eq_sum_ite (Finset.subset_univ s)).symm
  have hweight (s : Finset (Fin n)) :
      bitWeight p (e.symm s) = p ^ s.card * (1 - p) ^ (n - s.card) := by
    simp only [bitWeight]
    calc
      (∏ i, if e.symm s i then p else 1 - p) =
          ∏ i, if i ∈ s then p else 1 - p := by
        apply Finset.prod_congr rfl
        intro i hi
        by_cases his : i ∈ s
        · have he : e.symm s i := by simp [e, his]
          simp [he, his]
        · have he : ¬e.symm s i := by simp [e, his]
          simp [he, his]
      _ = p ^ s.card * (1 - p) ^ (n - s.card) := by
        rw [Finset.prod_ite (s := Finset.univ) (p := fun i : Fin n => i ∈ s)
          (fun _ => p) (fun _ => 1 - p)]
        have htrue : Finset.univ.filter (fun x : Fin n => x ∈ s) = s := by
          ext x
          simp
        have hfalse : Finset.univ.filter (fun x : Fin n => x ∉ s) = sᶜ := by
          ext x
          simp
        rw [htrue, hfalse]
        simp only [Finset.prod_const, Finset.card_compl, Fintype.card_fin]
  calc
    (∑ x : Fin n → Prop, bitWeight p x * (if bitCount x = j then 1 else 0)) =
        ∑ s : Finset (Fin n), bitWeight p (e.symm s) *
          (if bitCount (e.symm s) = j then 1 else 0) := by
      exact (e.symm.sum_comp
        (fun x : Fin n → Prop => bitWeight p x * (if bitCount x = j then 1 else 0))).symm
    _ = ∑ s : Finset (Fin n),
        (p ^ s.card * (1 - p) ^ (n - s.card)) * (if s.card = j then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [hcount, hweight]
    _ = ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
        (p ^ s.card * (1 - p) ^ (n - s.card)) * (if s.card = j then 1 else 0) := by
      rw [Finset.powerset_univ]
    _ = (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite,
        Finset.sum_const_zero, add_zero]
      rw [show (Finset.univ : Finset (Fin n)).powerset.filter (fun s => s.card = j) =
          Finset.univ.powersetCard j by
        ext s
        simp]
      rw [Finset.sum_powersetCard j (Finset.univ : Finset (Fin n))
        (fun r => p ^ r * (1 - p) ^ (n - r))]
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Sum a bit-weighted function according to the number of true bits. -/
private lemma sum_bitWeight_apply_count (p : ℝ) (n : ℕ) (q : ℕ → ℝ) :
    (∑ x : Fin n → Prop, bitWeight p x * q (bitCount x)) =
      ∑ j : Fin (n + 1), Decoupling.Flagged.binomialWeight n p j * q (j : ℕ) := by
  classical
  have hle (x : Fin n → Prop) : bitCount x ≤ n := by
    unfold bitCount
    calc
      (∑ i, if x i then 1 else 0) ≤ ∑ _i : Fin n, 1 := by
        apply Finset.sum_le_sum
        intro i hi
        split_ifs <;> simp
      _ = n := by simp
  have hone (x : Fin n → Prop) :
      (∑ j : Fin (n + 1), if bitCount x = (j : ℕ) then (1 : ℝ) else 0) = 1 := by
    let jx : Fin (n + 1) := ⟨bitCount x, Nat.lt_succ_of_le (hle x)⟩
    calc
      (∑ j : Fin (n + 1), if bitCount x = (j : ℕ) then (1 : ℝ) else 0) =
          if bitCount x = (jx : ℕ) then 1 else 0 := by
        apply Finset.sum_eq_single jx
        · intro j hj hjx
          have hne : bitCount x ≠ (j : ℕ) := by
            intro heq
            apply hjx
            apply Fin.ext
            simpa [jx] using heq.symm
          simp [hne]
        · intro hj
          exact (hj (Finset.mem_univ jx)).elim
      _ = 1 := by simp [jx]
  calc
    (∑ x : Fin n → Prop, bitWeight p x * q (bitCount x)) =
        ∑ x : Fin n → Prop, ∑ j : Fin (n + 1),
          (bitWeight p x * q (bitCount x)) *
            (if bitCount x = (j : ℕ) then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.mul_sum, hone, mul_one]
    _ = ∑ j : Fin (n + 1), ∑ x : Fin n → Prop,
        (bitWeight p x * q (bitCount x)) *
          (if bitCount x = (j : ℕ) then 1 else 0) := by
      rw [Finset.sum_comm]
    _ = ∑ j : Fin (n + 1), Decoupling.Flagged.binomialWeight n p j * q (j : ℕ) := by
      apply Finset.sum_congr rfl
      intro j hj
      calc
        (∑ x : Fin n → Prop, (bitWeight p x * q (bitCount x)) *
            (if bitCount x = (j : ℕ) then 1 else 0)) =
            ∑ x : Fin n → Prop,
              (bitWeight p x * (if bitCount x = (j : ℕ) then 1 else 0)) * q (j : ℕ) := by
          apply Finset.sum_congr rfl
          intro x hx
          by_cases h : bitCount x = (j : ℕ) <;> simp [h]
        _ = (∑ x : Fin n → Prop,
            bitWeight p x * (if bitCount x = (j : ℕ) then 1 else 0)) * q (j : ℕ) := by
          rw [Finset.sum_mul]
        _ = Decoupling.Flagged.binomialWeight n p j * q (j : ℕ) := by
          rw [sum_bitWeight_count]
          rfl

/-- F3: the weight of the samples with `j` supplied and `k` demanded pairs is
the product of two binomial weights. -/
theorem flagProb_count (p : ℝ) (n j k : ℕ) :
    flagProb p n (fun ω => (∑ i, (if ω i 0 then (1 : ℕ) else 0)) = j ∧
        (∑ i, (if ω i 1 then (1 : ℕ) else 0)) = k) =
      (n.choose j : ℝ) * (n.choose k : ℝ) * p ^ (j + k) * (1 - p) ^ (2 * n - j - k) := by
  classical
  calc
    flagProb p n (fun ω => (∑ i, (if ω i 0 then (1 : ℕ) else 0)) = j ∧
        (∑ i, (if ω i 1 then (1 : ℕ) else 0)) = k) =
        ∑ z : (Fin n → Prop) × (Fin n → Prop),
          flagBlockWeight p ((flagBlockEquiv n).symm z) *
            (if (∑ i, if (flagBlockEquiv n).symm z i 0 then (1 : ℕ) else 0) = j ∧
              (∑ i, if (flagBlockEquiv n).symm z i 1 then (1 : ℕ) else 0) = k
            then 1 else 0) := by
      exact ((flagBlockEquiv n).symm.sum_comp
        (fun ω : FlagBlock n => flagBlockWeight p ω *
          (if (∑ i, (if ω i 0 then (1 : ℕ) else 0)) = j ∧
            (∑ i, (if ω i 1 then (1 : ℕ) else 0)) = k then 1 else 0))).symm
    _ = ∑ z : (Fin n → Prop) × (Fin n → Prop),
        (bitWeight p z.1 * bitWeight p z.2) *
          (if bitCount z.1 = j ∧ bitCount z.2 = k then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [flagBlockWeight_symm, supplyCount_symm, demandCount_symm]
    _ = ∑ z : (Fin n → Prop) × (Fin n → Prop),
        (bitWeight p z.1 * (if bitCount z.1 = j then 1 else 0)) *
          (bitWeight p z.2 * (if bitCount z.2 = k then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro z hz
      by_cases hj : bitCount z.1 = j <;> by_cases hk : bitCount z.2 = k <;>
        simp [hj, hk]
    _ = ∑ x : Fin n → Prop, ∑ y : Fin n → Prop,
        (bitWeight p x * (if bitCount x = j then 1 else 0)) *
          (bitWeight p y * (if bitCount y = k then 1 else 0)) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ x : Fin n → Prop,
        (bitWeight p x * (if bitCount x = j then 1 else 0)) *
          ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.mul_sum, sum_bitWeight_count]
    _ = (∑ x : Fin n → Prop, bitWeight p x * (if bitCount x = j then 1 else 0)) *
        ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by
      rw [← Finset.sum_mul]
    _ = ((n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)) *
        ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by
      rw [sum_bitWeight_count]
    _ = (n.choose j : ℝ) * (n.choose k : ℝ) * p ^ (j + k) *
        (1 - p) ^ (2 * n - j - k) := by
      by_cases hj : j ≤ n
      · by_cases hk : k ≤ n
        · have hsub : 2 * n - j - k = (n - j) + (n - k) := by omega
          rw [hsub, pow_add, pow_add]
          ring
        · have hk' : n < k := by omega
          rw [Nat.choose_eq_zero_of_lt hk']
          simp
      · have hj' : n < j := by omega
        rw [Nat.choose_eq_zero_of_lt hj']
        simp

/-- The tail condition after separating supply and demand bits. -/
private lemma tail_iff_symm {n : ℕ} (t : ℕ)
    (z : (Fin n → Prop) × (Fin n → Prop)) :
    (t : ℝ) ≤ flagBlockSum ((flagBlockEquiv n).symm z) ↔
      bitCount z.1 + t ≤ bitCount z.2 := by
  rw [flagBlockSum_symm]
  constructor
  · intro hreal
    have hreal' : ((bitCount z.1 + t : ℕ) : ℝ) ≤ (bitCount z.2 : ℕ) := by
      push_cast
      linarith
    exact_mod_cast hreal'
  · intro hnat
    have hreal : ((bitCount z.1 + t : ℕ) : ℝ) ≤ (bitCount z.2 : ℕ) := by
      exact_mod_cast hnat
    push_cast at hreal
    linarith

/-- F4: the tail of the finite model is the paper's `independentTailGE`. -/
theorem flagProb_tail_eq_independentTailGE (p : unitInterval) (n t : ℕ) :
    flagProb p n (fun ω => (t : ℝ) ≤ flagBlockSum ω) =
      Decoupling.Flagged.independentTailGE n (p : ℝ) t := by
  classical
  calc
    flagProb p n (fun ω => (t : ℝ) ≤ flagBlockSum ω) =
        ∑ z : (Fin n → Prop) × (Fin n → Prop),
          flagBlockWeight (p : ℝ) ((flagBlockEquiv n).symm z) *
            (if (t : ℝ) ≤ flagBlockSum ((flagBlockEquiv n).symm z) then 1 else 0) := by
      exact ((flagBlockEquiv n).symm.sum_comp
        (fun ω : FlagBlock n => flagBlockWeight (p : ℝ) ω *
          (if (t : ℝ) ≤ flagBlockSum ω then 1 else 0))).symm
    _ = ∑ z : (Fin n → Prop) × (Fin n → Prop),
        (bitWeight (p : ℝ) z.1 * bitWeight (p : ℝ) z.2) *
          (if bitCount z.1 + t ≤ bitCount z.2 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro z hz
      simp only [flagBlockWeight_symm, tail_iff_symm]
    _ = ∑ x : Fin n → Prop, ∑ y : Fin n → Prop,
        (bitWeight (p : ℝ) x * bitWeight (p : ℝ) y) *
          (if bitCount x + t ≤ bitCount y then 1 else 0) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ x : Fin n → Prop, bitWeight (p : ℝ) x *
        (∑ y : Fin n → Prop, bitWeight (p : ℝ) y *
          (if bitCount x + t ≤ bitCount y then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      ring
    _ = ∑ x : Fin n → Prop, bitWeight (p : ℝ) x *
        (∑ k : Fin (n + 1), Decoupling.Flagged.binomialWeight n (p : ℝ) k *
          (if bitCount x + t ≤ (k : ℕ) then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact congrArg (fun r : ℝ => bitWeight (p : ℝ) x * r)
        (sum_bitWeight_apply_count (p : ℝ) n
          (fun k => if bitCount x + t ≤ k then 1 else 0))
    _ = ∑ j : Fin (n + 1), Decoupling.Flagged.binomialWeight n (p : ℝ) j *
        (∑ k : Fin (n + 1), Decoupling.Flagged.binomialWeight n (p : ℝ) k *
          (if (j : ℕ) + t ≤ (k : ℕ) then 1 else 0)) := by
      exact sum_bitWeight_apply_count (p : ℝ) n
        (fun j => ∑ k : Fin (n + 1), Decoupling.Flagged.binomialWeight n (p : ℝ) k *
          (if j + t ≤ (k : ℕ) then 1 else 0))
    _ = Decoupling.Flagged.independentTailGE n (p : ℝ) t := by
      unfold Decoupling.Flagged.independentTailGE
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases h : (j : ℕ) + t ≤ (k : ℕ) <;> simp [h]

/-- F5: the tail is strictly positive while the threshold is at most `n`. -/
theorem flagProb_tail_pos (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {n t : ℕ} (ht : t ≤ n) : 0 < flagProb p n (fun ω => (t : ℝ) ≤ flagBlockSum ω) := by
  classical
  rw [flagProb_tail_eq_independentTailGE]
  unfold Decoupling.Flagged.independentTailGE
  apply Finset.sum_pos'
  · intro j hj
    apply Finset.sum_nonneg
    intro k hk
    split_ifs with hjk
    · exact mul_nonneg (Decoupling.Flagged.binomialWeight_nonneg hp0.le hp1.le)
        (Decoupling.Flagged.binomialWeight_nonneg hp0.le hp1.le)
    · exact le_rfl
  · refine ⟨0, Finset.mem_univ _, ?_⟩
    apply Finset.sum_pos'
    · intro k hk
      split_ifs with hjk
      · exact mul_nonneg (Decoupling.Flagged.binomialWeight_nonneg hp0.le hp1.le)
          (Decoupling.Flagged.binomialWeight_nonneg hp0.le hp1.le)
      · exact le_rfl
    · let kt : Fin (n + 1) := ⟨t, Nat.lt_succ_of_le ht⟩
      refine ⟨kt, Finset.mem_univ _, ?_⟩
      have hkt : (0 : Fin (n + 1)).val + t ≤ (kt : ℕ) := by simp [kt]
      rw [ite_eq_left hkt]
      change 0 < Decoupling.Flagged.binomialWeight n (p : ℝ) 0 *
        Decoupling.Flagged.binomialWeight n (p : ℝ) t
      apply mul_pos
      · simpa [Decoupling.Flagged.binomialWeight] using
          pow_pos (sub_pos.mpr hp1) n
      · unfold Decoupling.Flagged.binomialWeight
        exact mul_pos
          (mul_pos (by exact_mod_cast Nat.choose_pos ht) (pow_pos hp0 t))
          (pow_pos (sub_pos.mpr hp1) (n - t))

end

end Decoupling.Probability
