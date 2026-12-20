import Decoupling.LOCC.FlaggedInput

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

section Examples

/-- Regression: the supplied Bell pairs are the canonical maximally entangled
state on the two halves. -/
example (budget : ℕ) :
    bellResource budget = (bellPureVector budget).state :=
  bellResource_eq_bellPureVector budget

/-- The amplitude of a flagged string together with the supplied Bell pairs. -/
example (n : ℕ) (x : Fin n → Fin 2) (budget : ℕ)
    (z : (QutritString n × BellHalf budget) × (QutritString n × BellHalf budget)) :
    flaggedBellAmp n x budget z =
      flaggedPureAmp n x (z.1.1, z.2.1) * (bellPureVector budget).amp (z.1.2, z.2.2) := rfl

/-- Appending the physical Bell resource to a flagged string gives the pure
state with amplitude `flaggedBellAmp`. -/
example (n : ℕ) (x : Fin n → Fin 2) (budget : ℕ) :
    (appendBellResource (a := QutritString n) (b := QutritString n) budget).applyState
      (flaggedPureVector n x).state = (flaggedBellPureVector n x budget).state :=
  appendBellResource_flagged n x budget

example (n : ℕ) (x : Fin n → Fin 2) (budget : ℕ) :
    (flaggedBellPureVector n x budget).amp = flaggedBellAmp n x budget := rfl

/-- The flagged string with the supplied Bell pairs has Schmidt rank at most
`2 ^ (|x| + budget)`. -/
example (n : ℕ) (x : Fin n → Fin 2) (budget : ℕ) :
    schmidtRank (flaggedBellAmp n x budget) ≤ 2 ^ (bellFlagCount x + budget) :=
  flaggedBellAmp_rank n x budget

/-- Every multi-round LOCC protocol with `budget` Bell pairs maps the flagged
string `x` into the Schmidt class `2 ^ (|x| + budget)`. -/
example (n : ℕ) (x : Fin n → Fin 2) (budget : ℕ)
    (P : MultiRoundLOCC (Prod (QutritString n) (BellHalf budget))
      (Prod (QutritString n) (BellHalf budget)) (QutritString n) (QutritString n)) :
    SchmidtClass (2 ^ (bellFlagCount x + budget))
      ((effectiveChannel budget P).applyState (flaggedPureVector n x).state).matrix :=
  effectiveChannel_flagged_schmidtClass budget P x

/-- Regression: the cardinality of a sector paired with the Bell halves. -/
example (n : ℕ) (x : Fin n → Fin 2) (budget : ℕ) :
    Fintype.card {z : QutritString n × BellHalf budget // stringFlags z.1 = x} =
      2 ^ (bellFlagCount x + budget) :=
  card_flagSectorProd n x budget

/-- Regression: with no Bell pairs the bound is the sector size; for the
all-`22` string the amplitude is the indicator of a single string. -/
example : schmidtRank (flaggedBellAmp 2 ![0, 0] 0) ≤ 1 :=
  flaggedBellAmp_rank 2 ![0, 0] 0

example : schmidtRank (flaggedBellAmp 2 ![1, 1] 3) ≤ 32 :=
  flaggedBellAmp_rank 2 ![1, 1] 3

end Examples

end Decoupling.LOCC
