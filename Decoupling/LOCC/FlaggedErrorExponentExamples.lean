import Decoupling.LOCC.FlaggedErrorExponent

open scoped BigOperators NNReal ProbabilityTheory unitInterval Topology ComplexOrder MatrixOrder

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.LOCC

#check independentTail_succ_le_iidOperationalError
#check tendsto_iidOperationalError_flagged_neg_log_div_of_independentTail

example (p : unitInterval) (n b : ℕ) :
    Decoupling.Flagged.independentTailGE n (p : ℝ) (b + 1) ≤
      iidOperationalError n b (flaggedQutritState p) :=
  independentTail_succ_le_iidOperationalError p n b

end Decoupling.LOCC
