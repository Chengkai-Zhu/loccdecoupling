import Decoupling.LOCC.FlaggedConverse

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

variable {n : ℕ}

/-- The real ray weight is the real part of `⟨u|X|u⟩`. -/
example {S : Type} [Fintype S] [DecidableEq S]
    (u : PureVector S) (X : CMatrix S) :
    rayWeightRe u X = (rayWeight u X).re := rfl

/-- The target state's weight on a flagged ray is its independent-string weight. -/
example (p : unitInterval) (y : Fin n → Fin 2) :
    rayWeight (flaggedPureVector n y)
      ((flaggedQutritState p).tensorPowerBipartite n).matrix =
      ((flaggedWeight p y : ℝ) : ℂ) :=
  rayWeight_flaggedTarget p y

example (p : unitInterval) (y : Fin n → Fin 2) :
    rayWeightRe (flaggedPureVector n y)
      ((flaggedQutritState p).tensorPowerBipartite n).matrix = flaggedWeight p y :=
  rayWeightRe_flaggedTarget p y

/-- A Schmidt-class operator has real nonnegative ray weights. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {D : ℕ} (u : PureVector (a × b)) {X : CMatrix (a × b)} (hX : SchmidtClass D X) :
    0 ≤ (rayWeight u X).re ∧ (rayWeight u X).im = 0 :=
  rayWeight_schmidtClass_nonneg_real u hX

/-- Positive parts convert a sum of minima into a sum of ray deficits. -/
example {ι : Type} [Fintype ι] (w t : ι → ℝ) (hw : ∑ i, w i = 1) :
    1 - ∑ i, min (w i) (t i) = ∑ i, max (w i - t i) 0 :=
  one_sub_sum_min_eq_sum_max_sub_zero w t hw

/-- The flagged reflection converse at the individual-ray level. -/
example (p : unitInterval) {D : ℕ} (ν : State (QutritString n × QutritString n))
    (hν : SchmidtClass D ν.matrix) :
    2 * (1 - ∑ y : Fin n → Fin 2,
      min (flaggedWeight p y) (rayWeightRe (flaggedPureVector n y) ν.matrix)) ≤
        traceNorm (ν.matrix - ((flaggedQutritState p).tensorPowerBipartite n).matrix) :=
  two_mul_one_sub_sum_min_flaggedRayWeight_le p ν hν

/-- Sector masses of a positive state are nonnegative. -/
example (ν : State (QutritString n × QutritString n)) (y : Fin n → Fin 2) :
    0 ≤ sectorWeight y ν.matrix :=
  sectorWeight_state_nonneg ν y

/-- Summing all sectors leaves precisely the diagonal entries on which the two
registers carry the same flag string. -/
example (X : CMatrix (QutritString n × QutritString n)) :
    (∑ y : Fin n → Fin 2, sectorWeight y X) =
      ∑ s, if stringFlags s.1 = stringFlags s.2 then (X s s).re else 0 :=
  sum_sectorWeight X

/-- The sector masses of a state have total mass at most one. -/
example (ν : State (QutritString n × QutritString n)) :
    (∑ y : Fin n → Fin 2, sectorWeight y ν.matrix) ≤ 1 :=
  sum_sectorWeight_state_le_one ν

/-- Output count masses built from the sector masses. -/
example (ν : State (QutritString n × QutritString n)) (k : Fin (n + 1)) :
    0 ≤ sectorCountMass ν k :=
  sectorCountMass_nonneg ν k

example (ν : State (QutritString n × QutritString n)) :
    (∑ k : Fin (n + 1), sectorCountMass ν k) ≤ 1 :=
  sum_sectorCountMass_le_one ν

/-- Flagged weights on a count fiber sum to the binomial weight. -/
example (p : unitInterval) (k : Fin (n + 1)) :
    (∑ y ∈ Finset.univ with bellFlagCountFin y = k, flaggedWeight p y) =
      Decoupling.Flagged.binomialWeight n (p : ℝ) k :=
  sum_flaggedWeight_fiber p n k

/-- The flagged weights on all fibers sum to one. -/
example (p : unitInterval) :
    (∑ k : Fin (n + 1), ∑ y ∈ Finset.univ with bellFlagCountFin y = k,
      flaggedWeight p y) = 1 := by
  simp_rw [sum_flaggedWeight_fiber p n]
  exact Decoupling.Flagged.sum_binomialWeight n (p : ℝ)

/-- Completing a sub-probability vector at count zero gives a probability
vector dominating the original. -/
example {q : Fin (n + 1) → ℝ} (hq0 : ∀ k, 0 ≤ q k) (hq1 : (∑ k, q k) ≤ 1) :
    completeCountMass q ∈ Decoupling.Flagged.ProbabilitySimplex n ∧
      ∀ k, q k ≤ completeCountMass q k :=
  ⟨completeCountMass_mem_probabilitySimplex hq0 hq1, fun k => completeCountMass_ge hq1 k⟩

/-- For a Schmidt-class output at input count `j`, the ray minima are at most
the optimal conditional score. -/
example (p : unitInterval) (j : Fin (n + 1)) (b : ℕ)
    (ν : State (QutritString n × QutritString n))
    (hν : SchmidtClass (2 ^ ((j : ℕ) + b)) ν.matrix) :
    (∑ y : Fin n → Fin 2,
      min (flaggedWeight p y) (rayWeightRe (flaggedPureVector n y) ν.matrix)) ≤
      Decoupling.Flagged.conditionalOptimum n (p : ℝ) b j :=
  sum_min_flaggedRayWeight_le_conditionalOptimum p j b ν hν

/-- Per-output-state converse at fixed input count. -/
example (p : unitInterval) (j : Fin (n + 1)) (b : ℕ)
    (ν : State (QutritString n × QutritString n))
    (hν : SchmidtClass (2 ^ ((j : ℕ) + b)) ν.matrix) :
    2 * (1 - Decoupling.Flagged.conditionalOptimum n (p : ℝ) b j) ≤
      traceNorm (ν.matrix - ((flaggedQutritState p).tensorPowerBipartite n).matrix) :=
  two_mul_one_sub_conditionalOptimum_le_traceNorm p j b ν hν

/-- Any channel whose flagged outputs lie in the Schmidt class `2^(|x|+b)` has
average conditional error at least the flagged variational error. -/
example (p : unitInterval) (b : ℕ)
    (R : Channel (QutritString n × QutritString n) (QutritString n × QutritString n))
    (hR : ∀ x : Fin n → Fin 2, SchmidtClass (2 ^ (bellFlagCount x + b))
      ((R.applyState (flaggedPureVector n x).state).matrix)) :
    Decoupling.Flagged.flaggedError n (p : ℝ) b ≤ flaggedConditionalError p n R :=
  flaggedError_le_flaggedConditionalError p n b R hR

/-- Operational converse: the flagged variational error lower-bounds the IID
LOCC operational error with a deterministic Bell-pair cap. -/
example (p : unitInterval) (b : ℕ) :
    Decoupling.Flagged.flaggedError n (p : ℝ) b ≤
      iidOperationalError n b (flaggedQutritState p) :=
  flaggedError_le_iidOperationalError p n b

/-- Regression: the target has zero error and unit total flagged weight. -/
example (p : unitInterval) :
    2 * (1 - ∑ y : Fin n → Fin 2,
      min (flaggedWeight p y)
        (rayWeightRe (flaggedPureVector n y)
          ((flaggedQutritState p).tensorPowerBipartite n).matrix)) = 0 := by
  simp only [rayWeightRe_flaggedTarget, min_self]
  rw [sum_flaggedWeight]
  norm_num

end

end Decoupling.LOCC
