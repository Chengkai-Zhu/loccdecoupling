import Decoupling.Flagged.Basic
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

open scoped BigOperators ENNReal ProbabilityTheory unitInterval

open MeasureTheory ProbabilityTheory

namespace Decoupling.Probability

noncomputable section

/-- Two independent binary outcomes for each copy: left supply and right demand. -/
abbrev Bits := ℕ → Fin 2 → Prop

/-- The product Bernoulli law on one pair of binary outcomes. -/
noncomputable def coordinateMeasure (p : unitInterval) : Measure (Fin 2 → Prop) :=
  Measure.infinitePi fun _ => Ber(True, False, p)

/-- The infinite product law used for all finite blocks simultaneously. -/
noncomputable def countMeasure (p : unitInterval) : Measure Bits :=
  Measure.infinitePi fun _ => coordinateMeasure p

instance (p : unitInterval) : IsProbabilityMeasure (coordinateMeasure p) := by
  unfold coordinateMeasure
  infer_instance

instance (p : unitInterval) : IsProbabilityMeasure (countMeasure p) := by
  unfold countMeasure
  infer_instance

/-- A proposition-valued outcome as a natural-number count. -/
def bit (b : Prop) : ℕ := by
  classical
  exact if b then 1 else 0

/-- The proposition-valued coordinate at a flattened copy/side index. -/
def bitRandom (q : ℕ × Fin 2) (ω : Bits) : Prop := ω q.1 q.2

/-- Number of true outcomes in a finite proposition-valued tuple. -/
def tupleCount {ι : Type*} [Fintype ι] (f : ι → Prop) : ℕ :=
  ∑ i, bit (f i)

/-- Copy/side indices contributing to one of the two counts. -/
def sideIndices (n : ℕ) (side : Fin 2) : Finset (ℕ × Fin 2) :=
  (Finset.range n).product {side}

/-- Number of input Bell pairs in the first `n` copies. -/
def leftCount (_p : unitInterval) (n : ℕ) (ω : Bits) : ℕ :=
  tupleCount (fun q : sideIndices n 0 => bitRandom q.1 ω)

/-- Number of freshly demanded Bell pairs in the first `n` copies. -/
def rightCount (_p : unitInterval) (n : ℕ) (ω : Bits) : ℕ :=
  tupleCount (fun q : sideIndices n 1 => bitRandom q.1 ω)

/-- The signed increment `+1`, `0`, or `-1` contributed by one copy. -/
def signedValue (x : Fin 2 → Prop) : ℝ := by
  classical
  exact (if x 1 then 1 else 0) - (if x 0 then 1 else 0)

/-- The i.i.d. signed increment at copy `i`. -/
def signedIncrement (_p : unitInterval) (i : ℕ) (ω : Bits) : ℝ :=
  signedValue (ω i)

/-- Sum of the first `n` signed increments. -/
def signedCountSum (_p : unitInterval) (n : ℕ) (ω : Bits) : ℝ :=
  ∑ i ∈ Finset.range n, signedIncrement _p i ω

@[fun_prop]
lemma measurable_bitRandom (q : ℕ × Fin 2) : Measurable (bitRandom q) := by
  exact (measurable_pi_apply q.2).comp (measurable_pi_apply q.1)

@[fun_prop]
lemma measurable_tupleCount {ι : Type*} [Fintype ι] :
    Measurable (tupleCount (ι := ι)) := by
  unfold tupleCount bit
  fun_prop

lemma hasLaw_bit (p : unitInterval) (q : ℕ × Fin 2) :
    HasLaw (bitRandom q) Ber(True, False, p) (countMeasure p) where
  aemeasurable := (measurable_bitRandom q).aemeasurable
  map_eq := by
    change (countMeasure p).map
      ((fun f : Fin 2 → Prop => f q.2) ∘ (fun ω : Bits => ω q.1)) = _
    rw [← Measure.map_map (measurable_pi_apply q.2) (measurable_pi_apply q.1)]
    unfold countMeasure coordinateMeasure
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

/-- All flattened proposition-valued coordinates are mutually independent. -/
theorem iIndepFun_bit (p : unitInterval) :
    iIndepFun (fun q : ℕ × Fin 2 => bitRandom q) (countMeasure p) := by
  exact iIndepFun_uncurry_infinitePi'
    (fun _ _ => Ber(True, False, p)) (X := fun _ _ x => x) (by fun_prop)

private lemma disjoint_sideIndices (n : ℕ) :
    Disjoint (sideIndices n 0) (sideIndices n 1) := by
  classical
  simp [Finset.disjoint_left, sideIndices]

/-- Supply and demand counts are independent, not merely individually binomial. -/
theorem indepFun_leftCount_rightCount (p : unitInterval) (n : ℕ) :
    IndepFun (leftCount p n) (rightCount p n) (countMeasure p) := by
  have h := (iIndepFun_bit p).indepFun_finset
    (sideIndices n 0) (sideIndices n 1) (disjoint_sideIndices n)
    (fun q => measurable_bitRandom q)
  have hc := h.comp
    (φ := fun f : sideIndices n 0 → Prop => tupleCount f)
    (ψ := fun f : sideIndices n 1 → Prop => tupleCount f)
    measurable_tupleCount measurable_tupleCount
  change IndepFun
    (fun ω => tupleCount (fun q : sideIndices n 0 => bitRandom q.1 ω))
    (fun ω => tupleCount (fun q : sideIndices n 1 => bitRandom q.1 ω))
    (countMeasure p)
  exact hc

private lemma tupleCount_eq_ncard {ι : Type*} [Fintype ι] (f : ι → Prop) :
    tupleCount f = {i | f i}.ncard := by
  classical
  simp [tupleCount, bit]
  rw [Set.ncard_eq_toFinset_card]
  congr 1
  ext i
  simp

private lemma map_pi_tupleCount (p : unitInterval) {ι : Type*} [Fintype ι] :
    (Measure.pi fun _ : ι => Ber(True, False, p)).map tupleCount =
      Bin(Fintype.card ι, p) := by
  have hmap :
      (Measure.pi fun _ : ι => Ber(True, False, p)).map tupleCount =
        (setBer((Set.univ : Set ι), p)).map (Set.ncard : Set ι → ℕ) := by
    rw [← Measure.infinitePi_eq_pi, setBernoulli_eq_map]
    simp only [Set.mem_univ]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext f
    exact tupleCount_eq_ncard f
  rw [hmap]
  refine Measure.ext_of_measureReal_singleton fun k => ?_
  rw [map_ncard_setBernoulli_real_singleton Set.finite_univ, binomial_real_singleton]
  simp

private lemma hasLaw_sideTuple (p : unitInterval) (n : ℕ) (side : Fin 2) :
    HasLaw (fun ω (q : sideIndices n side) => bitRandom q.1 ω)
      (Measure.pi fun _ : sideIndices n side => Ber(True, False, p)) (countMeasure p) := by
  have hi : iIndepFun (fun q : sideIndices n side => bitRandom q.1) (countMeasure p) :=
    (iIndepFun_bit p).precomp (g := ((↑) : sideIndices n side → ℕ × Fin 2))
      Subtype.val_injective
  exact hi.hasLaw_pi (fun q => hasLaw_bit p q.1)

/-- The input count has the exact binomial law. -/
theorem hasLaw_leftCount (p : unitInterval) (n : ℕ) :
    HasLaw (leftCount p n) Bin(n, p) (countMeasure p) where
  aemeasurable := by
    unfold leftCount
    fun_prop
  map_eq := by
    have ht := hasLaw_sideTuple p n 0
    have hmap := map_pi_tupleCount p (ι := sideIndices n 0)
    have hcard : Fintype.card (sideIndices n 0) = n := by
      rw [Fintype.card_coe]
      simp [sideIndices]
    rw [hcard] at hmap
    change (countMeasure p).map
      (tupleCount ∘ (fun ω (q : sideIndices n 0) => bitRandom q.1 ω)) = _
    rw [← Measure.map_map measurable_tupleCount (by fun_prop), ht.map_eq]
    exact hmap

/-- The fresh demand count has the same binomial law. -/
theorem hasLaw_rightCount (p : unitInterval) (n : ℕ) :
    HasLaw (rightCount p n) Bin(n, p) (countMeasure p) where
  aemeasurable := by
    unfold rightCount
    fun_prop
  map_eq := by
    have ht := hasLaw_sideTuple p n 1
    have hmap := map_pi_tupleCount p (ι := sideIndices n 1)
    have hcard : Fintype.card (sideIndices n 1) = n := by
      rw [Fintype.card_coe]
      simp [sideIndices]
    rw [hcard] at hmap
    change (countMeasure p).map
      (tupleCount ∘ (fun ω (q : sideIndices n 1) => bitRandom q.1 ω)) = _
    rw [← Measure.map_map measurable_tupleCount (by fun_prop), ht.map_eq]
    exact hmap

/-- The joint law is exactly the product of the two binomial laws. -/
theorem hasLaw_countPair (p : unitInterval) (n : ℕ) :
    HasLaw (fun ω => (leftCount p n ω, rightCount p n ω))
      (Bin(n, p).prod Bin(n, p)) (countMeasure p) :=
  (indepFun_leftCount_rightCount p n).hasLaw_prod
    (hasLaw_leftCount p n) (hasLaw_rightCount p n)

lemma leftCount_eq_sum_range (p : unitInterval) (n : ℕ) (ω : Bits) :
    leftCount p n ω = ∑ i ∈ Finset.range n, bit (ω i 0) := by
  classical
  unfold leftCount tupleCount
  dsimp only
  calc
    _ = ∑ q ∈ sideIndices n 0, bit (bitRandom q ω) :=
      Finset.sum_coe_sort _ _
    _ = _ := by simp [sideIndices, bitRandom]

lemma rightCount_eq_sum_range (p : unitInterval) (n : ℕ) (ω : Bits) :
    rightCount p n ω = ∑ i ∈ Finset.range n, bit (ω i 1) := by
  classical
  unfold rightCount tupleCount
  dsimp only
  calc
    _ = ∑ q ∈ sideIndices n 1, bit (bitRandom q ω) :=
      Finset.sum_coe_sort _ _
    _ = _ := by simp [sideIndices, bitRandom]

lemma signedCountSum_eq_sub (p : unitInterval) (n : ℕ) (ω : Bits) :
    signedCountSum p n ω = (rightCount p n ω : ℝ) - (leftCount p n ω : ℝ) := by
  classical
  rw [leftCount_eq_sum_range, rightCount_eq_sum_range]
  simp [signedCountSum, signedIncrement, signedValue, bit, Finset.sum_sub_distrib]

private lemma independentTailGE_eq_Iic (p : ℝ) (n t : ℕ) :
    Flagged.independentTailGE n p t =
      ∑ j ∈ Finset.Iic n, ∑ k ∈ Finset.Iic n,
        if j + t ≤ k then
          Flagged.binomialWeight n p j * Flagged.binomialWeight n p k else 0 := by
  classical
  unfold Flagged.independentTailGE
  rw [Fin.sum_univ_eq_sum_range
    (fun j => ∑ k : Fin (n + 1),
      if j + t ≤ (k : ℕ) then
        Flagged.binomialWeight n p j * Flagged.binomialWeight n p k else 0)
    (n + 1)]
  simp only [Nat.range_succ_eq_Iic]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Fin.sum_univ_eq_sum_range
    (fun k => if j + t ≤ k then
      Flagged.binomialWeight n p j * Flagged.binomialWeight n p k else 0)
    (n + 1)]
  simp only [Nat.range_succ_eq_Iic] at hj ⊢

private def tailFun (t : ℕ) (jk : ℕ × ℕ) : ℝ :=
  if jk.1 + t ≤ jk.2 then 1 else 0

private lemma binomial_prod_tail (p : unitInterval) (n t : ℕ) :
    (Bin(n, p).prod Bin(n, p)).real {jk | jk.1 + t ≤ jk.2} =
      Flagged.independentTailGE n (p : ℝ) t := by
  classical
  rw [← integral_indicator_one (by measurability)]
  have hfun : (fun x : ℕ × ℕ =>
      {jk | jk.1 + t ≤ jk.2}.indicator (1 : ℕ × ℕ → ℝ) x) = tailFun t := by
    funext x
    simp [tailFun, Set.indicator]
  rw [hfun]
  change (∫ jk, tailFun t jk ∂(Bin(n, p).prod Bin(n, p))) = _
  have hInt : Integrable (tailFun t) (Bin(n, p).prod Bin(n, p)) := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards with x
    unfold tailFun
    split_ifs <;> norm_num
  rw [integral_prod _ hInt]
  simp_rw [integral_binomial]
  rw [independentTailGE_eq_Iic]
  simp [tailFun, Flagged.binomialWeight, smul_eq_mul, Finset.mul_sum]

/-- The original finite double sum is exactly the signed-count tail probability. -/
theorem independentTailGE_eq_measure_signedCountSum (p : unitInterval) (n t : ℕ) :
    Flagged.independentTailGE n (p : ℝ) t =
      (countMeasure p).real {ω | (t : ℝ) ≤ signedCountSum p n ω} := by
  have h := (hasLaw_countPair p n).measureReal_eq
    (p := fun jk : ℕ × ℕ => jk.1 + t ≤ jk.2) (by measurability)
  rw [binomial_prod_tail] at h
  rw [← h]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, signedCountSum_eq_sub]
  constructor
  · intro hnat
    have hreal : ((leftCount p n ω + t : ℕ) : ℝ) ≤ (rightCount p n ω : ℕ) := by
      exact_mod_cast hnat
    push_cast at hreal
    linarith
  · intro hreal
    have hreal' : ((leftCount p n ω + t : ℕ) : ℝ) ≤ (rightCount p n ω : ℕ) := by
      push_cast
      linarith
    exact_mod_cast hreal'

end

end Decoupling.Probability
