import Decoupling.LOCC.FlaggedMeasurementTensor
import Decoupling.Flagged.Basic

/-!
# Bell-count law obtained from the local physical flag measurements

The joint string outcomes are coarse-grained into either a mismatched outcome
`none` or an aligned bit string `some x`.  A second coarse-graining records the
number of ones.  The resulting `some j` Born probability is exactly the
binomial weight used by the paper's finite flagged variational expression.
-/

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

universe u v w

/-- Coarse-grain POVM outcomes by a deterministic classical function. -/
def povmCoarseGrain {x : Type u} {a : Type v} {y : Type w}
    [Fintype x] [DecidableEq x] [Fintype a] [DecidableEq a]
    [Fintype y] [DecidableEq y] (M : POVM x a) (f : x → y) : POVM y a where
  effects v := ∑ u ∈ Finset.univ with f u = v, M.effects u
  pos v := Matrix.posSemidef_sum _ fun u _ => M.pos u
  sum_eq_one := by
    calc
      (∑ v, ∑ u ∈ Finset.univ with f u = v, M.effects u) =
          ∑ u, M.effects u := Finset.sum_fiberwise Finset.univ f M.effects
      _ = 1 := M.sum_eq_one

/-- Born probabilities under deterministic outcome coarse-graining are the
sums of the probabilities in the corresponding fiber. -/
theorem povmCoarseGrain_prob {x : Type u} {a : Type v} {y : Type w}
    [Fintype x] [DecidableEq x] [Fintype a] [DecidableEq a]
    [Fintype y] [DecidableEq y] (M : POVM x a) (f : x → y) (ρ : State a) (v : y) :
    ((povmCoarseGrain M f).prob ρ v : ℝ) =
      ∑ u ∈ Finset.univ with f u = v, (M.prob ρ u : ℝ) := by
  simp only [POVM.prob_eq_trace_re]
  change Complex.re ((ρ.matrix *
    (∑ u ∈ Finset.univ with f u = v, M.effects u)).trace) = _
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

/-- The aligned pair-of-flags outcome associated with an ordinary bit string. -/
def alignedFlagOutcome {n : ℕ} (x : Fin n → Fin 2) : TensorPower (Fin 2 × Fin 2) n :=
  (tensorPowerEquiv n).symm fun i => (x i, x i)

/-- The number of ones in a finite bit string, represented by its support. -/
def bellFlagCount {n : ℕ} (x : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter fun i => x i = 1).card

/-- The Bell count as an element of `{0, ..., n}`. -/
def bellFlagCountFin {n : ℕ} (x : Fin n → Fin 2) : Fin (n + 1) :=
  ⟨bellFlagCount x, Nat.lt_succ_of_le (by
    simpa [bellFlagCount] using
      (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => x i = 1)))⟩

/-- The exact probability of one aligned physical flag string. -/
theorem flaggedStringPOVM_prob_aligned (p : unitInterval) (n : ℕ) (x : Fin n → Fin 2) :
    ((flaggedStringPOVM n).prob ((flaggedQutritState p).tensorPower n)
      (alignedFlagOutcome x) : ℝ) =
        (p : ℝ) ^ bellFlagCount x * (1 - (p : ℝ)) ^ (n - bellFlagCount x) := by
  classical
  rw [flaggedStringPOVM_prob]
  simp only [alignedFlagOutcome, Equiv.apply_symm_apply]
  have hfactor : ∀ i : Fin n,
      (if (x i, x i) = (1, 1) then (p : ℝ)
        else if (x i, x i) = (0, 0) then 1 - (p : ℝ) else 0) =
      if x i = 1 then (p : ℝ) else 1 - (p : ℝ) := by
    intro i
    generalize h : x i = b
    fin_cases b <;> simp
  simp_rw [hfactor]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  have hcard :
      (Finset.univ.filter fun i : Fin n => x i = 1).card +
        (Finset.univ.filter fun i : Fin n => ¬x i = 1).card = n := by
    simpa using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun i => x i = 1)
  have hcomplement :
      (Finset.univ.filter fun i : Fin n => ¬x i = 1).card =
        n - bellFlagCount x := by
    unfold bellFlagCount
    omega
  change (p : ℝ) ^ bellFlagCount x *
    (1 - (p : ℝ)) ^ (Finset.univ.filter fun i : Fin n => ¬x i = 1).card = _
  rw [hcomplement]

/-- Alice's (equivalently, on aligned outcomes, Bob's) flag string. -/
def firstFlagString {n : ℕ} (y : TensorPower (Fin 2 × Fin 2) n) : Fin n → Fin 2 :=
  fun i => (tensorPowerEquiv n y i).1

/-- Whether Alice's and Bob's flags agree in every coordinate. -/
def flagsAligned {n : ℕ} (y : TensorPower (Fin 2 × Fin 2) n) : Prop :=
  ∀ i, (tensorPowerEquiv n y i).2 = (tensorPowerEquiv n y i).1

/-- Classify a joint flag outcome as an aligned string or as a mismatch. -/
def flagOutcomeClass {n : ℕ} (y : TensorPower (Fin 2 × Fin 2) n) :
    Option (Fin n → Fin 2) := by
  classical
  exact if flagsAligned y then some (firstFlagString y) else none

@[simp] theorem flagOutcomeClass_aligned {n : ℕ} (x : Fin n → Fin 2) :
    flagOutcomeClass (alignedFlagOutcome x) = some x := by
  have ha : flagsAligned (alignedFlagOutcome x) := by
    intro i
    simp [alignedFlagOutcome]
  have hf : firstFlagString (alignedFlagOutcome x) = x := by
    funext i
    simp [firstFlagString, alignedFlagOutcome]
  simp [flagOutcomeClass, ha, hf]

private theorem eq_alignedFlagOutcome_of_class_some {n : ℕ}
    {y : TensorPower (Fin 2 × Fin 2) n} {x : Fin n → Fin 2}
    (h : flagOutcomeClass y = some x) : y = alignedFlagOutcome x := by
  classical
  unfold flagOutcomeClass at h
  split at h
  next ha =>
    have hf : firstFlagString y = x := Option.some.inj h
    apply (tensorPowerEquiv n).injective
    funext i
    have hfirst : (tensorPowerEquiv n y i).1 = x i := by
      simpa [firstFlagString] using congrFun hf i
    have hsecond : (tensorPowerEquiv n y i).2 = x i := (ha i).trans hfirst
    simp only [alignedFlagOutcome, Equiv.apply_symm_apply]
    exact Prod.ext hfirst hsecond
  next => contradiction

/-- The first coarse-grained measurement, with aligned strings and one
mismatch outcome. -/
def flaggedClassPOVM (n : ℕ) : POVM (Option (Fin n → Fin 2))
    (TensorPower (Fin 3 × Fin 3) n) :=
  povmCoarseGrain (flaggedStringPOVM n) flagOutcomeClass

/-- Each aligned class has exactly the expected independent-string weight. -/
theorem flaggedClassPOVM_prob_some (p : unitInterval) (n : ℕ) (x : Fin n → Fin 2) :
    ((flaggedClassPOVM n).prob ((flaggedQutritState p).tensorPower n) (some x) : ℝ) =
      (p : ℝ) ^ bellFlagCount x * (1 - (p : ℝ)) ^ (n - bellFlagCount x) := by
  classical
  rw [flaggedClassPOVM, povmCoarseGrain_prob]
  rw [Finset.sum_eq_single (alignedFlagOutcome x)]
  · exact flaggedStringPOVM_prob_aligned p n x
  · intro y hy hne
    have hclass := (Finset.mem_filter.1 hy).2
    exact (hne (eq_alignedFlagOutcome_of_class_some hclass)).elim
  · intro hnot
    simp [flagOutcomeClass_aligned] at hnot

/-- The mismatched class has zero probability on the physical flagged state. -/
theorem flaggedClassPOVM_prob_none (p : unitInterval) (n : ℕ) :
    ((flaggedClassPOVM n).prob ((flaggedQutritState p).tensorPower n) none : ℝ) = 0 := by
  classical
  rw [flaggedClassPOVM, povmCoarseGrain_prob]
  apply Finset.sum_eq_zero
  intro y hy
  have hnone := (Finset.mem_filter.1 hy).2
  have hnot : ¬flagsAligned y := by
    intro ha
    simp [flagOutcomeClass, ha] at hnone
  rw [flaggedStringPOVM_prob]
  unfold flagsAligned at hnot
  push Not at hnot
  rcases hnot with ⟨i, hi⟩
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  generalize hz : tensorPowerEquiv n y i = z at hi ⊢
  rcases z with ⟨u, v⟩
  fin_cases u <;> fin_cases v <;> simp_all

/-- The second coarse-graining records either a Bell count or a mismatch. -/
def flaggedCountPOVM (n : ℕ) : POVM (Option (Fin (n + 1)))
    (TensorPower (Fin 3 × Fin 3) n) :=
  povmCoarseGrain (flaggedClassPOVM n) (Option.map bellFlagCountFin)

/-- Bit strings are equivalent to the subsets indicating their one entries. -/
private def bitStringFinsetEquiv (n : ℕ) : (Fin n → Fin 2) ≃ Finset (Fin n) where
  toFun x := Finset.univ.filter fun i => x i = 1
  invFun s := fun i => if i ∈ s then 1 else 0
  left_inv x := by
    funext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    generalize h : x i = b
    fin_cases b <;> simp
  right_inv s := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : i ∈ s <;> simp [h]

theorem card_bitString_count (n : ℕ) (j : Fin (n + 1)) :
    (Finset.univ.filter fun x : Fin n → Fin 2 => bellFlagCount x = (j : ℕ)).card =
      n.choose (j : ℕ) := by
  classical
  let e := bitStringFinsetEquiv n
  calc
    (Finset.univ.filter fun x : Fin n → Fin 2 => bellFlagCount x = (j : ℕ)).card =
        (Finset.powersetCard (j : ℕ) (Finset.univ : Finset (Fin n))).card := by
      apply Finset.card_bij (fun x _ => e x)
      · intro x hx
        have hcount := (Finset.mem_filter.1 hx).2
        apply Finset.mem_powersetCard.2
        refine ⟨Finset.subset_univ _, ?_⟩
        simpa [e, bitStringFinsetEquiv, bellFlagCount] using hcount
      · intro x hx y hy hxy
        exact e.injective hxy
      · intro s hs
        refine ⟨e.symm s, ?_, ?_⟩
        · apply Finset.mem_filter.2
          refine ⟨Finset.mem_univ _, ?_⟩
          have hcard := (Finset.mem_powersetCard.1 hs).2
          calc
            bellFlagCount (e.symm s) = (e (e.symm s)).card := by rfl
            _ = s.card := congrArg Finset.card (e.apply_symm_apply s)
            _ = (j : ℕ) := hcard
        · exact e.apply_symm_apply s
    _ = n.choose (j : ℕ) := by simp

/-- The Born probability of Bell count `j` is exactly the paper's binomial
weight `choose n j * p^j * (1-p)^(n-j)`. -/
theorem flaggedCountPOVM_prob_some (p : unitInterval) (n : ℕ) (j : Fin (n + 1)) :
    ((flaggedCountPOVM n).prob ((flaggedQutritState p).tensorPower n) (some j) : ℝ) =
      Decoupling.Flagged.binomialWeight n (p : ℝ) j := by
  classical
  rw [flaggedCountPOVM, povmCoarseGrain_prob]
  simp only [Finset.sum_filter, Fintype.sum_option, Option.map_none, Option.map_some,
    Option.some.injEq]
  simp
  simp_rw [flaggedClassPOVM_prob_some]
  let weight : (Fin n → Fin 2) → ℝ := fun x =>
    (p : ℝ) ^ bellFlagCount x * (1 - (p : ℝ)) ^ (n - bellFlagCount x)
  change (∑ x : Fin n → Fin 2,
    if bellFlagCountFin x = j then weight x else 0) = _
  have hsum :
      (∑ x : Fin n → Fin 2, if bellFlagCountFin x = j then weight x else 0) =
        ∑ x ∈ Finset.univ with bellFlagCount x = (j : ℕ), weight x := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : bellFlagCount x = (j : ℕ)
    · have hfin : bellFlagCountFin x = j := Fin.ext h
      simp [h, hfin]
    · have hfin : bellFlagCountFin x ≠ j := by
        intro heq
        exact h (congrArg Fin.val heq)
      simp [h, hfin]
  rw [hsum]
  have hconstant :
      (∑ x ∈ Finset.univ with bellFlagCount x = (j : ℕ), weight x) =
        ∑ x ∈ (Finset.univ : Finset (Fin n → Fin 2)) with bellFlagCount x = (j : ℕ),
          ((p : ℝ) ^ (j : ℕ) * (1 - (p : ℝ)) ^ (n - (j : ℕ))) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hcount := (Finset.mem_filter.1 hx).2
    simp [weight, hcount]
  rw [hconstant, Finset.sum_const, card_bitString_count]
  simp [Decoupling.Flagged.binomialWeight]
  ring

/-- The mismatch outcome remains zero after counting. -/
theorem flaggedCountPOVM_prob_none (p : unitInterval) (n : ℕ) :
    ((flaggedCountPOVM n).prob ((flaggedQutritState p).tensorPower n) none : ℝ) = 0 := by
  classical
  rw [flaggedCountPOVM, povmCoarseGrain_prob]
  apply Finset.sum_eq_zero
  intro c hc
  cases c with
  | none => exact flaggedClassPOVM_prob_none p n
  | some x =>
      have hmap := (Finset.mem_filter.1 hc).2
      simp at hmap

end

end Decoupling.LOCC
