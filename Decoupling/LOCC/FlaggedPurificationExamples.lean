import Decoupling.LOCC.FlaggedPurification

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

section Examples

variable (p : unitInterval) (n : ℕ)

/-- The square root weight squares to the flagged weight. -/
example (x : Fin n → Fin 2) : flagRootWeight p x ^ 2 = flaggedWeight p x :=
  flagRootWeight_sq p x

/-- The flagged weights are nonnegative and sum to one. -/
example (x : Fin n → Fin 2) : 0 ≤ flaggedWeight p x := flaggedWeight_nonneg p x

example : (∑ x : Fin n → Fin 2, flaggedWeight p x) = 1 := sum_flaggedWeight p n

/-- Regression: for `n = 2` and `p = 1/2`, each flag string of weight one has
weight `1/4`, and there are exactly two such strings. -/
example (x : Fin 2 → Fin 2) (hx : x = ![1, 0] ∨ x = ![0, 1]) :
    flaggedWeight (⟨1 / 2, by norm_num⟩ : unitInterval) x = (1 / 4 : ℝ) := by
  rcases hx with rfl | rfl <;> norm_num [flaggedWeight]

example : Fintype.card {x : Fin 2 → Fin 2 // bellFlagCount x = 1} = 2 := by decide

/-- The flagged purification purifies the IID flagged state: the reference
stores the flag string. -/
example :
    (flaggedPurification p n).Purifies ((flaggedQutritState p).tensorPowerBipartite n) :=
  flaggedPurification_purifies p n

/-- The reference marginal is the flagged weight law in the computational basis. -/
example (x y : Fin n → Fin 2) :
    (flaggedPurification p n).state.marginalA.matrix x y =
      if x = y then ((flaggedWeight p x : ℝ) : ℂ) else 0 :=
  flaggedPurification_marginalA_matrix p n x y

/-- The ideal output is block diagonal with the target state in every block. -/
example :
    (flaggedPurification p n).state.marginalA.prod ((flaggedQutritState p).tensorPowerBipartite n) =
      blockState (flaggedWeight p) (fun _ : Fin n → Fin 2 => (flaggedQutritState p).tensorPowerBipartite n)
        (flaggedWeight_nonneg p) (sum_flaggedWeight p n) :=
  flaggedTarget_eq_blockState p n

/-- The flag-conditional block of the output of a channel. -/
example (R : Channel (QutritString n × QutritString n) (QutritString n × QutritString n))
    (x : Fin n → Fin 2) :
    stateBlock (((Channel.idChannel (Fin n → Fin 2)).prod R).applyState
      (flaggedPurification p n).state) x =
      ((flaggedWeight p x : ℝ) : ℂ) • (R.applyState (flaggedPureVector n x).state).matrix :=
  flaggedOutput_block p n R x

/-- Lower bound valid for every channel: the average flag-conditional error is
at most the worst-case reference error. -/
example (R : Channel (QutritString n × QutritString n) (QutritString n × QutritString n)) :
    flaggedConditionalError p n R ≤
      extensionError R ((flaggedQutritState p).tensorPowerBipartite n) (flaggedPurification p n).state :=
  flaggedConditionalError_le p n R

/-- If different flag strings never leak into each other, the output is block
diagonal. -/
example (R : Channel (QutritString n × QutritString n) (QutritString n × QutritString n))
    (h : ∀ x y : Fin n → Fin 2, x ≠ y → ∀ i i' : QutritString n × QutritString n,
      ((((Channel.idChannel (Fin n → Fin 2)).prod R).applyState
        (flaggedPurification p n).state).matrix) (x, i) (y, i') = 0) :
    ((Channel.idChannel (Fin n → Fin 2)).prod R).applyState (flaggedPurification p n).state =
      blockState (flaggedWeight p) (fun x => R.applyState (flaggedPureVector n x).state)
        (flaggedWeight_nonneg p) (sum_flaggedWeight p n) :=
  flaggedOutput_eq_blockState p n R h

/-- In that case the reference error is exactly the average conditional error. -/
example (R : Channel (QutritString n × QutritString n) (QutritString n × QutritString n))
    (h : ∀ x y : Fin n → Fin 2, x ≠ y → ∀ i i' : QutritString n × QutritString n,
      ((((Channel.idChannel (Fin n → Fin 2)).prod R).applyState
        (flaggedPurification p n).state).matrix) (x, i) (y, i') = 0) :
    extensionError R ((flaggedQutritState p).tensorPowerBipartite n) (flaggedPurification p n).state =
      flaggedConditionalError p n R :=
  extensionError_eq_flaggedConditionalError p n R h

/-- A concrete channel satisfying the hypothesis: the replacer never mixes
different flag strings. -/
example {x y : Fin n → Fin 2} (hxy : x ≠ y) (i i' : QutritString n × QutritString n) :
    (((Channel.idChannel (Fin n → Fin 2)).prod
      (Channel.replacer ((flaggedQutritState p).tensorPowerBipartite n))).applyState
        (flaggedPurification p n).state).matrix (x, i) (y, i') = 0 :=
  flaggedReplacer_offDiagonal p n hxy i i'

/-- For the replacer, the reference error equals the flag-conditional error. -/
example :
    extensionError (Channel.replacer ((flaggedQutritState p).tensorPowerBipartite n))
        ((flaggedQutritState p).tensorPowerBipartite n) (flaggedPurification p n).state =
      flaggedConditionalError p n
        (Channel.replacer ((flaggedQutritState p).tensorPowerBipartite n)) :=
  extensionError_replacer_eq_flaggedConditionalError p n

/-- Regression: preparing the target makes the conditional error zero. -/
example :
    flaggedConditionalError p n (Channel.replacer ((flaggedQutritState p).tensorPowerBipartite n)) = 0 := by
  simp [flaggedConditionalError]

/-- Regression: for a single copy with `p = 0` the purification is the product of
the reference flag string `00…0` with the source `|22⟩⟨22|`. -/
example (s : QutritString 1 × QutritString 1) :
    (flaggedPurification 0 1).amp ((fun _ => 0), s) =
      flagAmp 0 (tensorPowerEquiv 1 s.1 0) (tensorPowerEquiv 1 s.2 0) := by
  simp [flaggedPurification, flagRootWeight, flaggedPureAmp]

end Examples

end Decoupling.LOCC
