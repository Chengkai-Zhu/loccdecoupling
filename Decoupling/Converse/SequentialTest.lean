import Mathlib.Probability.Moments.SubGaussian

/-!
# Sequential conditional-Hoeffding concentration (issue #21 component)

This file proves the unconditional analytic core of the sequential local test of
Lemma `sm:lem:gain`: a finite-alphabet, finite-horizon concentration bound for a
sequential instrument with subnormalized leaf weights.  The main results are

* `weighted_hoeffding`: the one-step weighted Hoeffding inequality;
* `expMoment_le`: the exponential-moment bound for the centred score of a leaf
  (proved without any hypothesis on the conditional means);
* `typeI_error`, `typeII_error`: the two error bounds of the test
  `k (a − Δ/2) ≤ score`, under the conditional-mean hypotheses
  `μ v = a` and `μ v ≤ a − Δ` at every prefix of positive mass;
* `exp_neg_half_eq_two_rpow` and the `…_baseTwo` variants: the same bounds in
  base two.

Nothing here touches instruments, Piani conditioning, the separating measurement
or the composite effect; it is a statement about finite sums over outcome
sequences.  Leaf weights are real and nonnegative but not assumed normalized, and
the value of the conditional mean at prefixes of zero mass is an arbitrary
parameter `z`, so every exported statement is robust to that choice.

This is one analytic component of Lemma `sm:lem:gain` (issue #21).  Connecting the
model to concrete local instruments, the separating measurement, the composite
effect and the final additional-copies inequality remain open; issue #21 is not
closed by this module.

`take` is defined locally as `fun j => u (Fin.castLE h j)`, which is the function
Mathlib's `Fin.take` specializes to; the pinned Mathlib build carries an object
file for `Mathlib.Data.Fin.Tuple.Take` that this toolchain cannot load, and no
module of the project imports it.
-/

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

namespace Decoupling.Converse.SequentialTest

noncomputable section

/-! ### One-step weighted Hoeffding inequality -/

/-- **One-step weighted Hoeffding inequality.**  For nonnegative weights `p` on a finite
alphabet with total mass `P = ∑ o, p o` (not assumed positive) and values `x o ∈ [0, 1]`,
the weighted exponential moment of the centred values is at most `P · exp (s² / 8)`.

The proof cites Mathlib's Hoeffding lemma `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`
applied to the finite probability measure `∑ o, (p o / P) • dirac o` (when `P > 0`); the
case `P = 0` is handled separately, so no division by zero occurs. -/
theorem weighted_hoeffding {m : ℕ} (p : Fin m → ℝ) (hp : ∀ o, 0 ≤ p o)
    (x : Fin m → ℝ) (hx0 : ∀ o, 0 ≤ x o) (hx1 : ∀ o, x o ≤ 1) (s : ℝ) :
    ∑ o, p o * Real.exp (s * (x o - (∑ o, p o * x o) / ∑ o, p o)) ≤
      (∑ o, p o) * Real.exp (s ^ 2 / 8) := by
  by_cases hP : (∑ o, p o) = 0
  · have hp0 : ∀ o, p o = 0 :=
      fun o => (Finset.sum_eq_zero_iff_of_nonneg fun o' _ => hp o').1 hP o (Finset.mem_univ o)
    simp [hp0]
  · have hPpos : 0 < ∑ o, p o :=
      lt_of_le_of_ne (Finset.sum_nonneg fun o _ => hp o) (Ne.symm hP)
    set P := ∑ o, p o
    let c : Fin m → ℝ≥0∞ := fun o => ENNReal.ofReal (p o / P)
    let μP : Measure (Fin m) := Measure.sum fun o => c o • Measure.dirac o
    have hto : ∀ o, (c o).toReal = p o / P := fun o =>
      ENNReal.toReal_ofReal (div_nonneg (hp o) hPpos.le)
    have hprob : IsProbabilityMeasure μP := by
      refine ⟨?_⟩
      change (Measure.sum fun o => c o • Measure.dirac o) Set.univ = 1
      rw [Measure.sum_apply_of_countable]
      have h1 : ∀ o, (c o • Measure.dirac o) Set.univ = c o := fun o => by
        rw [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ o), smul_eq_mul,
          mul_one]
      simp_rw [h1]
      rw [tsum_fintype]
      simp only [c, ← ENNReal.ofReal_sum_of_nonneg (fun o _ => div_nonneg (hp o) hPpos.le)]
      rw [← Finset.sum_div, div_self hPpos.ne', ENNReal.ofReal_one]
    have hmean : ∫ ω, x ω ∂μP = (∑ o, p o * x o) / P := by
      rw [MeasureTheory.integral_sum_dirac (c := c) (x := fun o => o)
        (fun o => ENNReal.ofReal_ne_top), tsum_fintype]
      simp_rw [hto, smul_eq_mul]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun o _ => ?_
      ring
    have hsub : HasSubgaussianMGF (fun ω => x ω - ∫ ω', x ω' ∂μP)
        ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μP :=
      ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
        (Measurable.of_discrete : Measurable x).aemeasurable
        (Filter.Eventually.of_forall fun ω => ⟨hx0 ω, hx1 ω⟩)
    have hmgf := hsub.mgf_le s
    rw [ProbabilityTheory.mgf, MeasureTheory.integral_sum_dirac (c := c) (x := fun o => o)
      (fun o => ENNReal.ofReal_ne_top), tsum_fintype, hmean] at hmgf
    simp_rw [hto, smul_eq_mul] at hmgf
    have hexp : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) * s ^ 2 / 2 = s ^ 2 / 8 := by
      have h1 : (‖(1 : ℝ) - 0‖₊ : ℝ≥0) = 1 := by simp
      rw [h1]
      push_cast
      ring
    rw [hexp] at hmgf
    have hmul : (∑ o, p o * Real.exp (s * (x o - (∑ o, p o * x o) / P))) =
        P * ∑ o, (p o / P) * Real.exp (s * (x o - (∑ o, p o * x o) / P)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      field_simp [hPpos.ne']
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hmgf hPpos.le

/-! ### The model

An outcome sequence of length `n` over the alphabet `Fin m` is a function `Fin n → Fin m`.
A prefix of length `i ≤ n` is a function `Fin i → Fin m`, and `take i h u` is the length-`i`
prefix of `u`. -/

open scoped Classical  -- decidability of the prefix test `take i h u = v` in `mass`

/-- The length-`i` prefix of a length-`k` outcome sequence (`i ≤ k`). -/
def take {m : ℕ} {k : ℕ} (i : ℕ) (h : i ≤ k) (u : Fin k → Fin m) : Fin i → Fin m :=
  fun j => u (Fin.castLE h j)

/-- The mass of a prefix `v` of length `i ≤ k`: the total leaf weight of the length-`k`
sequences extending it.  Leaf weights are not assumed normalized. -/
def mass {m : ℕ} (k : ℕ) (w : (Fin k → Fin m) → ℝ) {i : ℕ} (h : i ≤ k) (v : Fin i → Fin m) : ℝ :=
  ∑ u : Fin k → Fin m, if take i h u = v then w u else 0

/-- The conditional mean of the next score at a prefix `v` of length `i < k`.  At prefixes of
zero mass the value is the arbitrary real number `z`: every exported statement below holds for
every `z`, so the value at zero mass is irrelevant. -/
def condMean {m : ℕ} (k : ℕ) (w : (Fin k → Fin m) → ℝ)
    (X : ∀ i : ℕ, (Fin (i + 1) → Fin m) → ℝ) (z : ℝ) {i : ℕ} (h : i < k) (v : Fin i → Fin m) : ℝ :=
  if mass k w h.le v = 0 then z
  else (∑ o : Fin m, mass k w (Nat.succ_le_of_lt h) (Fin.snoc v o) * X i (Fin.snoc v o)) /
    mass k w h.le v

/-- The score of a leaf: `∑ i < k, X (take (i+1) u)`. -/
def score {m : ℕ} (k : ℕ) (X : ∀ i : ℕ, (Fin (i + 1) → Fin m) → ℝ) (u : Fin k → Fin m) : ℝ :=
  ∑ i : Fin k, X i.1 (take (i.1 + 1) (Nat.succ_le_of_lt i.2) u)

/-- The centred score of a leaf: `∑ i < k, (X (take (i+1) u) − μ (take i u))`. -/
def centredScore {m : ℕ} (k : ℕ) (w : (Fin k → Fin m) → ℝ)
    (X : ∀ i : ℕ, (Fin (i + 1) → Fin m) → ℝ) (z : ℝ) (u : Fin k → Fin m) : ℝ :=
  ∑ i : Fin k, (X i.1 (take (i.1 + 1) (Nat.succ_le_of_lt i.2) u) -
    condMean k w X z i.2 (take i.1 i.2.le u))

/-! ### Structural lemmas -/

/-- The prefix of a sequence of its own length is the sequence itself. -/
private lemma take_self {m : ℕ} {k : ℕ} (h : k ≤ k) (u : Fin k → Fin m) : take k h u = u := rfl

/-- Taking a prefix of length `i ≤ k` of a sequence `snoc u' o` gives the same prefix of `u'`. -/
private lemma take_snoc {m : ℕ} {i k : ℕ} (h : i ≤ k) (h' : i ≤ k + 1)
    (u' : Fin k → Fin m) (o : Fin m) :
    take i h' (Fin.snoc u' o) = take i h u' := by
  ext j
  simp only [take]
  have hh : Fin.castLE h' j = Fin.castSucc (Fin.castLE h j) := rfl
  rw [hh, Fin.snoc_castSucc]

/-- Sums over length-`(k+1)` sequences split into a sum over the last outcome and the
length-`k` initial segment. -/
private lemma sum_snoc {m : ℕ} {k : ℕ} (f : (Fin (k + 1) → Fin m) → ℝ) :
    ∑ u : Fin (k + 1) → Fin m, f u = ∑ u' : Fin k → Fin m, ∑ o : Fin m, f (Fin.snoc u' o) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (k + 1) => Fin m)) f, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

/-- The mass of a full-length prefix is the leaf weight. -/
private lemma mass_leaf {m : ℕ} (k : ℕ) (w : (Fin k → Fin m) → ℝ) (h : k ≤ k) (u : Fin k → Fin m) :
    mass k w h u = w u := by
  simp only [mass]
  rw [Finset.sum_eq_single u]
  · rw [ite_eq_left (take_self h u)]
  · intro u' _ hu'
    rw [ite_eq_right (by rw [take_self h u']; exact hu')]
  · intro hu
    exact absurd (Finset.mem_univ u) hu

/-- Truncating the last step does not change the mass of the shorter prefixes. -/
private lemma mass_trunc {m : ℕ} (k : ℕ) (w : (Fin (k + 1) → Fin m) → ℝ) {i : ℕ}
    (h : i ≤ k) (h' : i ≤ k + 1) (v : Fin i → Fin m) :
    mass k (fun u'' => ∑ o : Fin m, w (Fin.snoc u'' o)) h v = mass (k + 1) w h' v := by
  simp only [mass]
  rw [sum_snoc]
  refine Finset.sum_congr rfl fun u'' _ => ?_
  have ht : ∀ o : Fin m, take i h' (Fin.snoc u'' o) = take i h u'' :=
    fun o => take_snoc h h' u'' o
  simp_rw [ht]
  by_cases hv : take i h u'' = v
  · simp [hv]
  · simp [hv]

/-- The mass of a prefix of length `k` in a depth-`(k+1)` tree is the total weight of its
one-step extensions. -/
private lemma mass_snoc_last {m : ℕ} (k : ℕ) (w : (Fin (k + 1) → Fin m) → ℝ) (h : k ≤ k + 1)
    (u' : Fin k → Fin m) :
    mass (k + 1) w h u' = ∑ o : Fin m, w (Fin.snoc u' o) := by
  rw [← mass_trunc k w (Nat.le_refl k) h u', mass_leaf k _ (Nat.le_refl k) u']

/-- A leaf contributes its own weight to the mass of each of its prefixes. -/
private lemma le_mass_of_take {m : ℕ} {k i : ℕ} (w : (Fin k → Fin m) → ℝ) (hw : ∀ u, 0 ≤ w u)
    (h : i ≤ k) (u : Fin k → Fin m) :
    w u ≤ mass k w h (take i h u) := by
  simp only [mass]
  have hterm : w u = (if take i h u = take i h u then w u else 0) := by
    rw [ite_eq_left rfl]
  rw [hterm]
  exact Finset.single_le_sum
    (f := fun u' : Fin k → Fin m => if take i h u' = take i h u then w u' else 0)
    (fun u' _ => by
      by_cases hh : take i h u' = take i h u
      · rw [ite_eq_left hh]; exact hw u'
      · rw [ite_eq_right hh])
    (Finset.mem_univ u)

/-- Truncating the last step does not change the conditional mean at the shorter prefixes. -/
private lemma condMean_trunc {m : ℕ} (k : ℕ) (w : (Fin (k + 1) → Fin m) → ℝ)
    (X : ∀ i : ℕ, (Fin (i + 1) → Fin m) → ℝ) (z : ℝ) {i : ℕ} (h : i < k) (h' : i < k + 1)
    (v : Fin i → Fin m) :
    condMean (k + 1) w X z h' v =
      condMean k (fun u'' => ∑ o : Fin m, w (Fin.snoc u'' o)) X z h v := by
  simp only [condMean]
  have hm : mass k (fun u'' => ∑ o : Fin m, w (Fin.snoc u'' o)) h.le v = mass (k + 1) w h'.le v :=
    mass_trunc k w h.le h'.le v
  rw [hm]
  by_cases hc : mass (k + 1) w h'.le v = 0
  · rw [ite_eq_left hc, ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc]
    congr 1
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [mass_trunc k w (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt h') (Fin.snoc v o)]

/-- The centred score is the score minus the sum of the conditional means along the leaf. -/
private lemma centredScore_eq {m : ℕ} (k : ℕ) (w : (Fin k → Fin m) → ℝ)
    (X : ∀ i : ℕ, (Fin (i + 1) → Fin m) → ℝ) (z : ℝ) (u : Fin k → Fin m) :
    centredScore k w X z u = score k X u -
      ∑ i : Fin k, condMean k w X z i.2 (take i.1 i.2.le u) := by
  simp only [centredScore, score, Finset.sum_sub_distrib]

/-- One summand of the centred score of `snoc u' o`, for a step that is not the last one. -/
private lemma centredScore_snoc_summand {m : ℕ} {k : ℕ} (w : (Fin (k + 1) → Fin m) → ℝ)
    (X : ∀ i : ℕ, (Fin (i + 1) → Fin m) → ℝ) (z : ℝ) (u' : Fin k → Fin m) (o : Fin m)
    (i : Fin k) :
    (X (i.castSucc).1 (take ((i.castSucc).1 + 1) (Nat.succ_le_of_lt (i.castSucc).2)
        (Fin.snoc u' o)) -
      condMean (k + 1) w X z (i.castSucc).2
        (take (i.castSucc).1 (i.castSucc).2.le (Fin.snoc u' o))) =
    (X i.1 (take (i.1 + 1) (Nat.succ_le_of_lt i.2) u') -
      condMean k (fun u'' => ∑ o' : Fin m, w (Fin.snoc u'' o')) X z i.2 (take i.1 i.2.le u')) := by
  have h1 : take ((i.castSucc).1 + 1) (Nat.succ_le_of_lt (i.castSucc).2) (Fin.snoc u' o) =
      take (i.1 + 1) (Nat.succ_le_of_lt i.2) u' :=
    take_snoc (Nat.succ_le_of_lt i.2) (Nat.succ_le_of_lt (i.castSucc).2) u' o
  have h2 : take (i.castSucc).1 (i.castSucc).2.le (Fin.snoc u' o) =
      take i.1 i.2.le u' :=
    take_snoc i.2.le (i.castSucc).2.le u' o
  have h3 : condMean (k + 1) w X z (i.castSucc).2 (take i.1 i.2.le u') =
      condMean k (fun u'' => ∑ o' : Fin m, w (Fin.snoc u'' o')) X z i.2 (take i.1 i.2.le u') :=
    condMean_trunc k w X z i.2 (i.castSucc).2 (take i.1 i.2.le u')
  rw [h1, h2, h3]
  simp only [Fin.val_castSucc]

/-- The centred score of `snoc u' o` is the centred score of `u'` in the truncated tree plus
the last centred increment. -/
private lemma centredScore_snoc {m : ℕ} (k : ℕ) (w : (Fin (k + 1) → Fin m) → ℝ)
    (X : ∀ i : ℕ, (Fin (i + 1) → Fin m) → ℝ) (z : ℝ) (u' : Fin k → Fin m) (o : Fin m) :
    centredScore (k + 1) w X z (Fin.snoc u' o) =
      centredScore k (fun u'' => ∑ o' : Fin m, w (Fin.snoc u'' o')) X z u' +
        (X k (Fin.snoc u' o) - condMean (k + 1) w X z (Fin.last k).2 u') := by
  simp only [centredScore]
  rw [Fin.sum_univ_castSucc]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => centredScore_snoc_summand w X z u' o i
  · have h1 : take ((Fin.last k).1 + 1) (Nat.succ_le_of_lt (Fin.last k).2) (Fin.snoc u' o) =
        Fin.snoc u' o := take_self (Nat.le_refl (k + 1)) (Fin.snoc u' o)
    have h2 : take (Fin.last k).1 (Fin.last k).2.le (Fin.snoc u' o) = u' :=
      (take_snoc (Nat.le_refl k) (Fin.last k).2.le u' o).trans (take_self (Nat.le_refl k) u')
    rw [h1, h2]
    simp only [Fin.val_last]

/-! ### Exponential-moment bound -/

/-- Weighted Hoeffding inequality for a mean `μ` that is only required to be the weighted mean
when the total mass is nonzero; this is the form used at nodes of a sequential tree, where
`μ` is the conditional mean `condMean` (arbitrary at nodes of zero mass). -/
theorem weighted_hoeffding_of_mean {m : ℕ} (p : Fin m → ℝ) (hp : ∀ o, 0 ≤ p o)
    (x : Fin m → ℝ) (hx0 : ∀ o, 0 ≤ x o) (hx1 : ∀ o, x o ≤ 1) (μ : ℝ)
    (hμ : (∑ o, p o) ≠ 0 → μ = (∑ o, p o * x o) / ∑ o, p o) (s : ℝ) :
    ∑ o, p o * Real.exp (s * (x o - μ)) ≤ (∑ o, p o) * Real.exp (s ^ 2 / 8) := by
  by_cases hP : (∑ o, p o) = 0
  · have hp0 : ∀ o, p o = 0 := fun o =>
      (Finset.sum_eq_zero_iff_of_nonneg fun o' _ => hp o').1 hP o (Finset.mem_univ o)
    simp [hp0]
  · rw [hμ hP]
    exact weighted_hoeffding p hp x hx0 hx1 s

/-- **Exponential-moment bound.**  For any nonnegative leaf weights and any score table with
values in `[0, 1]`, the weighted exponential moment of the centred score of a leaf is at most
`(∑ u, w u) · exp (k s² / 8)`.  No hypothesis on the conditional means is needed: at every
prefix of positive mass `condMean` is by definition the weighted mean of the next scores, and
prefixes of zero mass contribute nothing.  This is stronger than the statement required by the
brief, which assumes one of the two conditional-mean hypotheses.  The real number `z` is the
value taken by `condMean` at prefixes of zero mass; the bound holds for every `z`. -/
theorem expMoment_le {m : ℕ} (k : ℕ) (w : (Fin k → Fin m) → ℝ) (hw : ∀ u, 0 ≤ w u)
    (X : ∀ i : ℕ, (Fin (i + 1) → Fin m) → ℝ) (hX0 : ∀ i v, 0 ≤ X i v) (hX1 : ∀ i v, X i v ≤ 1)
    (z : ℝ) (s : ℝ) :
    ∑ u : Fin k → Fin m, w u * Real.exp (s * centredScore k w X z u) ≤
      (∑ u : Fin k → Fin m, w u) * Real.exp ((k : ℝ) * s ^ 2 / 8) := by
  induction k with
  | zero =>
    simp [centredScore]
  | succ k ih =>
    let w' : (Fin k → Fin m) → ℝ := fun u' => ∑ o : Fin m, w (Fin.snoc u' o)
    have hw' : ∀ u', 0 ≤ w' u' := fun u' => Finset.sum_nonneg fun o _ => hw _
    have hstep : ∀ u' : Fin k → Fin m,
        (∑ o : Fin m, w (Fin.snoc u' o) * Real.exp (s * (X k (Fin.snoc u' o) -
          condMean (k + 1) w X z (Fin.last k).2 u'))) ≤ w' u' * Real.exp (s ^ 2 / 8) := by
      intro u'
      have hmean : (∑ o : Fin m, w (Fin.snoc u' o)) ≠ 0 →
          condMean (k + 1) w X z (Fin.last k).2 u' =
            (∑ o : Fin m, w (Fin.snoc u' o) * X k (Fin.snoc u' o)) /
              ∑ o : Fin m, w (Fin.snoc u' o) := by
        intro hne
        simp only [condMean]
        rw [ite_eq_right (by rw [mass_snoc_last k w (Fin.last k).2.le u']; exact hne)]
        rw [mass_snoc_last k w (Fin.last k).2.le u']
        congr 1
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [mass_leaf (k + 1) w (Nat.succ_le_of_lt (Fin.last k).2) (Fin.snoc u' o)]
        simp only [Fin.val_last]
      have h := weighted_hoeffding_of_mean (fun o => w (Fin.snoc u' o)) (fun o => hw _)
        (fun o => X k (Fin.snoc u' o)) (fun o => hX0 k _) (fun o => hX1 k _)
        (condMean (k + 1) w X z (Fin.last k).2 u') hmean s
      simpa [w'] using h
    have hmain : (∑ u : Fin (k + 1) → Fin m,
          w u * Real.exp (s * centredScore (k + 1) w X z u)) ≤
        Real.exp (s ^ 2 / 8) *
          ∑ u' : Fin k → Fin m, w' u' * Real.exp (s * centredScore k w' X z u') := by
      rw [sum_snoc, Finset.mul_sum]
      refine Finset.sum_le_sum fun u' _ => ?_
      have hcs : ∀ o : Fin m, centredScore (k + 1) w X z (Fin.snoc u' o) =
          centredScore k w' X z u' + (X k (Fin.snoc u' o) -
            condMean (k + 1) w X z (Fin.last k).2 u') :=
        fun o => centredScore_snoc k w X z u' o
      have h1 : (∑ o : Fin m, w (Fin.snoc u' o) *
            Real.exp (s * centredScore (k + 1) w X z (Fin.snoc u' o))) =
          Real.exp (s * centredScore k w' X z u') *
            ∑ o : Fin m, w (Fin.snoc u' o) * Real.exp (s * (X k (Fin.snoc u' o) -
              condMean (k + 1) w X z (Fin.last k).2 u')) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [hcs o, mul_add, Real.exp_add]
        ring
      rw [h1]
      calc Real.exp (s * centredScore k w' X z u') *
            ∑ o : Fin m, w (Fin.snoc u' o) * Real.exp (s * (X k (Fin.snoc u' o) -
              condMean (k + 1) w X z (Fin.last k).2 u'))
          ≤ Real.exp (s * centredScore k w' X z u') * (w' u' * Real.exp (s ^ 2 / 8)) :=
            mul_le_mul_of_nonneg_left (hstep u') (Real.exp_pos _).le
        _ = Real.exp (s ^ 2 / 8) * (w' u' * Real.exp (s * centredScore k w' X z u')) := by ring
    calc (∑ u : Fin (k + 1) → Fin m, w u * Real.exp (s * centredScore (k + 1) w X z u))
        ≤ Real.exp (s ^ 2 / 8) *
            ∑ u' : Fin k → Fin m, w' u' * Real.exp (s * centredScore k w' X z u') := hmain
      _ ≤ Real.exp (s ^ 2 / 8) *
            ((∑ u' : Fin k → Fin m, w' u') * Real.exp ((k : ℝ) * s ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left (ih w' hw') (Real.exp_pos _).le
      _ = (∑ u : Fin (k + 1) → Fin m, w u) * Real.exp (((k + 1 : ℕ) : ℝ) * s ^ 2 / 8) := by
          have hsum : (∑ u' : Fin k → Fin m, w' u') = ∑ u : Fin (k + 1) → Fin m, w u := by
            rw [sum_snoc]
          rw [hsum]
          calc Real.exp (s ^ 2 / 8) * ((∑ u : Fin (k + 1) → Fin m, w u) * Real.exp ((k : ℝ) * s ^ 2 / 8))
              = (∑ u : Fin (k + 1) → Fin m, w u) *
                  (Real.exp (s ^ 2 / 8) * Real.exp ((k : ℝ) * s ^ 2 / 8)) := by ring
            _ = (∑ u : Fin (k + 1) → Fin m, w u) *
                  Real.exp (((k + 1 : ℕ) : ℝ) * s ^ 2 / 8) := by
                rw [← Real.exp_add]
                congr 2
                push_cast
                ring

/-- The exponential-moment bound under the hypothesis `μ v = a` at every prefix of positive
mass (the `ρ` case); it is a special case of `expMoment_le`. -/
theorem expMoment_le_of_condMean_eq {m : ℕ} (k : ℕ) (w : (Fin k → Fin m) → ℝ) (hw : ∀ u, 0 ≤ w u)
    (X : ∀ i : ℕ, (Fin (i + 1) → Fin m) → ℝ) (hX0 : ∀ i v, 0 ≤ X i v) (hX1 : ∀ i v, X i v ≤ 1)
    (a z : ℝ)
    (_ : ∀ (i : ℕ) (h : i < k) (v : Fin i → Fin m),
      mass k w h.le v ≠ 0 → condMean k w X z h v = a)
    (s : ℝ) :
    ∑ u : Fin k → Fin m, w u * Real.exp (s * centredScore k w X z u) ≤
      (∑ u : Fin k → Fin m, w u) * Real.exp ((k : ℝ) * s ^ 2 / 8) :=
  expMoment_le k w hw X hX0 hX1 z s

/-- The exponential-moment bound under the hypothesis `μ v ≤ a − Δ` at every prefix of
positive mass (the separable case); it is a special case of `expMoment_le`. -/
theorem expMoment_le_of_condMean_le {m : ℕ} (k : ℕ) (w : (Fin k → Fin m) → ℝ) (hw : ∀ u, 0 ≤ w u)
    (X : ∀ i : ℕ, (Fin (i + 1) → Fin m) → ℝ) (hX0 : ∀ i v, 0 ≤ X i v) (hX1 : ∀ i v, X i v ≤ 1)
    (a Δ z : ℝ)
    (_ : ∀ (i : ℕ) (h : i < k) (v : Fin i → Fin m),
      mass k w h.le v ≠ 0 → condMean k w X z h v ≤ a - Δ)
    (s : ℝ) :
    ∑ u : Fin k → Fin m, w u * Real.exp (s * centredScore k w X z u) ≤
      (∑ u : Fin k → Fin m, w u) * Real.exp ((k : ℝ) * s ^ 2 / 8) :=
  expMoment_le k w hw X hX0 hX1 z s

/-! ### Type-I and type-II error -/

/-- Along a leaf of positive weight, if `μ v = a` at every prefix of positive mass, then the
conditional means along the leaf sum to `k · a`. -/
private lemma sum_condMean_eq {m : ℕ} {k : ℕ} (w : (Fin k → Fin m) → ℝ) (hw : ∀ u, 0 ≤ w u)
    (X : ∀ i : ℕ, (Fin (i + 1) → Fin m) → ℝ) (a z : ℝ)
    (hμ : ∀ (i : ℕ) (h : i < k) (v : Fin i → Fin m),
      mass k w h.le v ≠ 0 → condMean k w X z h v = a)
    (u : Fin k → Fin m) (hu : 0 < w u) :
    ∑ i : Fin k, condMean k w X z i.2 (take i.1 i.2.le u) = (k : ℝ) * a := by
  have h1 : ∀ i : Fin k, condMean k w X z i.2 (take i.1 i.2.le u) = a := fun i =>
    hμ i.1 i.2 (take i.1 i.2.le u)
      (ne_of_gt (lt_of_lt_of_le hu (le_mass_of_take w hw i.2.le u)))
  simp [h1]

/-- Along a leaf of positive weight, if `μ v ≤ a − Δ` at every prefix of positive mass, then
the conditional means along the leaf sum to at most `k · (a − Δ)`. -/
private lemma sum_condMean_le {m : ℕ} {k : ℕ} (w : (Fin k → Fin m) → ℝ) (hw : ∀ u, 0 ≤ w u)
    (X : ∀ i : ℕ, (Fin (i + 1) → Fin m) → ℝ) (a Δ z : ℝ)
    (hμ : ∀ (i : ℕ) (h : i < k) (v : Fin i → Fin m),
      mass k w h.le v ≠ 0 → condMean k w X z h v ≤ a - Δ)
    (u : Fin k → Fin m) (hu : 0 < w u) :
    ∑ i : Fin k, condMean k w X z i.2 (take i.1 i.2.le u) ≤ (k : ℝ) * (a - Δ) := by
  have h1 : ∀ i : Fin k, condMean k w X z i.2 (take i.1 i.2.le u) ≤ a - Δ := fun i =>
    hμ i.1 i.2 (take i.1 i.2.le u)
      (ne_of_gt (lt_of_lt_of_le hu (le_mass_of_take w hw i.2.le u)))
  calc ∑ i : Fin k, condMean k w X z i.2 (take i.1 i.2.le u)
      ≤ ∑ _i : Fin k, (a - Δ) := Finset.sum_le_sum fun i _ => h1 i
    _ = (k : ℝ) * (a - Δ) := by simp; ring

/-- **Type-I error (the `ρ` case).**  If `μ v = a` at every prefix of positive mass, then the
total weight of the leaves rejected by the test `k (a − Δ/2) ≤ score` is at most
`(∑ u, w u) · exp (−k Δ²/2)`. -/
theorem typeI_error {m : ℕ} (k : ℕ) (w : (Fin k → Fin m) → ℝ) (hw : ∀ u, 0 ≤ w u)
    (X : ∀ i : ℕ, (Fin (i + 1) → Fin m) → ℝ) (hX0 : ∀ i v, 0 ≤ X i v) (hX1 : ∀ i v, X i v ≤ 1)
    (a z : ℝ)
    (hμ : ∀ (i : ℕ) (h : i < k) (v : Fin i → Fin m),
      mass k w h.le v ≠ 0 → condMean k w X z h v = a)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    ∑ u : Fin k → Fin m, w u * (if score k X u < (k : ℝ) * (a - Δ / 2) then 1 else 0) ≤
      (∑ u : Fin k → Fin m, w u) * Real.exp (-(k : ℝ) * Δ ^ 2 / 2) := by
  have hpoint : ∀ u : Fin k → Fin m,
      w u * (if score k X u < (k : ℝ) * (a - Δ / 2) then 1 else 0) ≤
        w u * Real.exp ((-2 * Δ) * centredScore k w X z u) * Real.exp (-(k : ℝ) * Δ ^ 2) := by
    intro u
    by_cases hu0 : w u = 0
    · rw [hu0]
      simp
    · have hu : 0 < w u := lt_of_le_of_ne (hw u) (Ne.symm hu0)
      by_cases hs : score k X u < (k : ℝ) * (a - Δ / 2)
      · rw [ite_eq_left hs, mul_one]
        have hcs : centredScore k w X z u = score k X u - (k : ℝ) * a := by
          rw [centredScore_eq, sum_condMean_eq w hw X a z hμ u hu]
        have hexp : (k : ℝ) * Δ ^ 2 ≤ (-2 * Δ) * centredScore k w X z u := by
          rw [hcs]
          have hA : (-2 * Δ) * ((k : ℝ) * (a - Δ / 2)) < (-2 * Δ) * score k X u :=
            mul_lt_mul_of_neg_left hs (by linarith)
          have hB : (-2 * Δ) * ((k : ℝ) * (a - Δ / 2)) =
              (-2 * Δ) * ((k : ℝ) * a) + (k : ℝ) * Δ ^ 2 := by ring
          have hC : (-2 * Δ) * (score k X u - (k : ℝ) * a) =
              (-2 * Δ) * score k X u - (-2 * Δ) * ((k : ℝ) * a) := by ring
          linarith
        calc w u = w u * Real.exp 0 := by simp
          _ = w u * (Real.exp ((k : ℝ) * Δ ^ 2) * Real.exp (-(k : ℝ) * Δ ^ 2)) := by
              rw [← Real.exp_add]
              congr 2
              ring
          _ ≤ w u * (Real.exp ((-2 * Δ) * centredScore k w X z u) *
                Real.exp (-(k : ℝ) * Δ ^ 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ (hw u)
              exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le
          _ = w u * Real.exp ((-2 * Δ) * centredScore k w X z u) *
                Real.exp (-(k : ℝ) * Δ ^ 2) := by rw [← mul_assoc]
      · rw [ite_eq_right hs, mul_zero]
        exact mul_nonneg (mul_nonneg (hw u) (Real.exp_pos _).le) (Real.exp_pos _).le
  calc ∑ u : Fin k → Fin m, w u * (if score k X u < (k : ℝ) * (a - Δ / 2) then 1 else 0)
      ≤ ∑ u : Fin k → Fin m,
          w u * Real.exp ((-2 * Δ) * centredScore k w X z u) * Real.exp (-(k : ℝ) * Δ ^ 2) :=
        Finset.sum_le_sum fun u _ => hpoint u
    _ = (∑ u : Fin k → Fin m, w u * Real.exp ((-2 * Δ) * centredScore k w X z u)) *
          Real.exp (-(k : ℝ) * Δ ^ 2) := by rw [Finset.sum_mul]
    _ ≤ (∑ u : Fin k → Fin m, w u) * Real.exp ((k : ℝ) * (-2 * Δ) ^ 2 / 8) *
          Real.exp (-(k : ℝ) * Δ ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact expMoment_le k w hw X hX0 hX1 z (-2 * Δ)
    _ = (∑ u : Fin k → Fin m, w u) * Real.exp (-(k : ℝ) * Δ ^ 2 / 2) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- **Type-II error (the separable case).**  If `μ v ≤ a − Δ` at every prefix of positive mass,
then the total weight of the leaves accepted by the test `k (a − Δ/2) ≤ score` is at most
`(∑ u, w u) · exp (−k Δ²/2)`. -/
theorem typeII_error {m : ℕ} (k : ℕ) (w : (Fin k → Fin m) → ℝ) (hw : ∀ u, 0 ≤ w u)
    (X : ∀ i : ℕ, (Fin (i + 1) → Fin m) → ℝ) (hX0 : ∀ i v, 0 ≤ X i v) (hX1 : ∀ i v, X i v ≤ 1)
    (a z : ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hμ : ∀ (i : ℕ) (h : i < k) (v : Fin i → Fin m),
      mass k w h.le v ≠ 0 → condMean k w X z h v ≤ a - Δ) :
    ∑ u : Fin k → Fin m, w u * (if (k : ℝ) * (a - Δ / 2) ≤ score k X u then 1 else 0) ≤
      (∑ u : Fin k → Fin m, w u) * Real.exp (-(k : ℝ) * Δ ^ 2 / 2) := by
  have hpoint : ∀ u : Fin k → Fin m,
      w u * (if (k : ℝ) * (a - Δ / 2) ≤ score k X u then 1 else 0) ≤
        w u * Real.exp ((2 * Δ) * centredScore k w X z u) * Real.exp (-(k : ℝ) * Δ ^ 2) := by
    intro u
    by_cases hu0 : w u = 0
    · rw [hu0]
      simp
    · have hu : 0 < w u := lt_of_le_of_ne (hw u) (Ne.symm hu0)
      by_cases hs : (k : ℝ) * (a - Δ / 2) ≤ score k X u
      · rw [ite_eq_left hs, mul_one]
        have hS := sum_condMean_le w hw X a Δ z hμ u hu
        have hcs_ge : (k : ℝ) * Δ / 2 ≤ centredScore k w X z u := by
          rw [centredScore_eq]
          have hA : (k : ℝ) * (a - Δ / 2) - (k : ℝ) * (a - Δ) ≤
              score k X u - ∑ i : Fin k, condMean k w X z i.2 (take i.1 i.2.le u) := by
            linarith [hs, hS]
          have hB : (k : ℝ) * (a - Δ / 2) - (k : ℝ) * (a - Δ) = (k : ℝ) * Δ / 2 := by ring
          linarith
        have hexp : (k : ℝ) * Δ ^ 2 ≤ (2 * Δ) * centredScore k w X z u := by
          have hC : (2 * Δ) * ((k : ℝ) * Δ / 2) = (k : ℝ) * Δ ^ 2 := by ring
          have hD : (2 * Δ) * ((k : ℝ) * Δ / 2) ≤ (2 * Δ) * centredScore k w X z u :=
            mul_le_mul_of_nonneg_left hcs_ge (by linarith)
          linarith
        calc w u = w u * Real.exp 0 := by simp
          _ = w u * (Real.exp ((k : ℝ) * Δ ^ 2) * Real.exp (-(k : ℝ) * Δ ^ 2)) := by
              rw [← Real.exp_add]
              congr 2
              ring
          _ ≤ w u * (Real.exp ((2 * Δ) * centredScore k w X z u) *
                Real.exp (-(k : ℝ) * Δ ^ 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ (hw u)
              exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le
          _ = w u * Real.exp ((2 * Δ) * centredScore k w X z u) *
                Real.exp (-(k : ℝ) * Δ ^ 2) := by rw [← mul_assoc]
      · rw [ite_eq_right hs, mul_zero]
        exact mul_nonneg (mul_nonneg (hw u) (Real.exp_pos _).le) (Real.exp_pos _).le
  calc ∑ u : Fin k → Fin m, w u * (if (k : ℝ) * (a - Δ / 2) ≤ score k X u then 1 else 0)
      ≤ ∑ u : Fin k → Fin m,
          w u * Real.exp ((2 * Δ) * centredScore k w X z u) * Real.exp (-(k : ℝ) * Δ ^ 2) :=
        Finset.sum_le_sum fun u _ => hpoint u
    _ = (∑ u : Fin k → Fin m, w u * Real.exp ((2 * Δ) * centredScore k w X z u)) *
          Real.exp (-(k : ℝ) * Δ ^ 2) := by rw [Finset.sum_mul]
    _ ≤ (∑ u : Fin k → Fin m, w u) * Real.exp ((k : ℝ) * (2 * Δ) ^ 2 / 8) *
          Real.exp (-(k : ℝ) * Δ ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact expMoment_le k w hw X hX0 hX1 z (2 * Δ)
    _ = (∑ u : Fin k → Fin m, w u) * Real.exp (-(k : ℝ) * Δ ^ 2 / 2) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-! ### Base two -/

/-- `exp (−k Δ²/2) = 2 ^ (−k · Δ² / (2 ln 2))`, so that both error bounds are at most
`2 ^ (−k u)` with `u = Δ² / (2 ln 2)`. -/
theorem exp_neg_half_eq_two_rpow (k : ℕ) (Δ : ℝ) :
    Real.exp (-(k : ℝ) * Δ ^ 2 / 2) =
      (2 : ℝ) ^ (-(k : ℝ) * (Δ ^ 2 / (2 * Real.log 2))) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp

/-- The type-I error bound in base two. -/
theorem typeI_error_baseTwo {m : ℕ} (k : ℕ) (w : (Fin k → Fin m) → ℝ) (hw : ∀ u, 0 ≤ w u)
    (X : ∀ i : ℕ, (Fin (i + 1) → Fin m) → ℝ) (hX0 : ∀ i v, 0 ≤ X i v) (hX1 : ∀ i v, X i v ≤ 1)
    (a z : ℝ)
    (hμ : ∀ (i : ℕ) (h : i < k) (v : Fin i → Fin m),
      mass k w h.le v ≠ 0 → condMean k w X z h v = a)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    ∑ u : Fin k → Fin m, w u * (if score k X u < (k : ℝ) * (a - Δ / 2) then 1 else 0) ≤
      (∑ u : Fin k → Fin m, w u) * (2 : ℝ) ^ (-(k : ℝ) * (Δ ^ 2 / (2 * Real.log 2))) := by
  rw [← exp_neg_half_eq_two_rpow k Δ]
  exact typeI_error k w hw X hX0 hX1 a z hμ hΔ

/-- The type-II error bound in base two. -/
theorem typeII_error_baseTwo {m : ℕ} (k : ℕ) (w : (Fin k → Fin m) → ℝ) (hw : ∀ u, 0 ≤ w u)
    (X : ∀ i : ℕ, (Fin (i + 1) → Fin m) → ℝ) (hX0 : ∀ i v, 0 ≤ X i v) (hX1 : ∀ i v, X i v ≤ 1)
    (a z : ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hμ : ∀ (i : ℕ) (h : i < k) (v : Fin i → Fin m),
      mass k w h.le v ≠ 0 → condMean k w X z h v ≤ a - Δ) :
    ∑ u : Fin k → Fin m, w u * (if (k : ℝ) * (a - Δ / 2) ≤ score k X u then 1 else 0) ≤
      (∑ u : Fin k → Fin m, w u) * (2 : ℝ) ^ (-(k : ℝ) * (Δ ^ 2 / (2 * Real.log 2))) := by
  rw [← exp_neg_half_eq_two_rpow k Δ]
  exact typeII_error k w hw X hX0 hX1 a z hΔ hμ

end

end Decoupling.Converse.SequentialTest
