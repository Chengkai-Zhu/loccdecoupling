import Decoupling.LOCC.FlaggedCount

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

example (x a y : Type) [Fintype x] [DecidableEq x] [Fintype a] [DecidableEq a]
    [Fintype y] [DecidableEq y] (M : POVM x a) (f : x → y) (ρ : State a) (v : y) :
    ((povmCoarseGrain M f).prob ρ v : ℝ) =
      ∑ u ∈ Finset.univ with f u = v, (M.prob ρ u : ℝ) := by
  exact povmCoarseGrain_prob M f ρ v

example (p : unitInterval) (n : ℕ) (x : Fin n → Fin 2) :
    ((flaggedStringPOVM n).prob ((flaggedQutritState p).tensorPower n)
      (alignedFlagOutcome x) : ℝ) =
        (p : ℝ) ^ bellFlagCount x * (1 - (p : ℝ)) ^ (n - bellFlagCount x) := by
  exact flaggedStringPOVM_prob_aligned p n x

example (p : unitInterval) (n : ℕ) (x : Fin n → Fin 2) :
    ((flaggedClassPOVM n).prob ((flaggedQutritState p).tensorPower n) (some x) : ℝ) =
      (p : ℝ) ^ bellFlagCount x * (1 - (p : ℝ)) ^ (n - bellFlagCount x) := by
  exact flaggedClassPOVM_prob_some p n x

example (p : unitInterval) (n : ℕ) :
    ((flaggedClassPOVM n).prob ((flaggedQutritState p).tensorPower n) none : ℝ) = 0 := by
  exact flaggedClassPOVM_prob_none p n

example (p : unitInterval) (n : ℕ) (j : Fin (n + 1)) :
    ((flaggedCountPOVM n).prob ((flaggedQutritState p).tensorPower n) (some j) : ℝ) =
      Decoupling.Flagged.binomialWeight n (p : ℝ) j := by
  exact flaggedCountPOVM_prob_some p n j

example (p : unitInterval) (n : ℕ) :
    ((flaggedCountPOVM n).prob ((flaggedQutritState p).tensorPower n) none : ℝ) = 0 := by
  exact flaggedCountPOVM_prob_none p n

end

end Decoupling.LOCC
