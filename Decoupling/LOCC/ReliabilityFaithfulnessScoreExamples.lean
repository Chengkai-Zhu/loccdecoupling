import Decoupling.LOCC.ReliabilityFaithfulnessScore

open QIT Decoupling.Converse
namespace Decoupling.LOCC

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (a × b)} (S : SeparatingMeasurement a b ρ) :
    0 < (entanglementCost ρ).toReal := by
  apply lt_of_lt_of_le _ (reliabilityScore_le_entanglementCost S)
  exact div_pos (sq_pos_of_pos S.score.hgap) (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

#print axioms reliabilityTestingValue_le
#print axioms reliabilityScore_le_entanglementCost

end Decoupling.LOCC
