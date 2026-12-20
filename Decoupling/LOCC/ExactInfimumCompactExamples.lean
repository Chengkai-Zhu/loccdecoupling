import Decoupling.LOCC.ExactInfimumCompact

open QIT
namespace Decoupling.LOCC

example : IsCompact {ξ : State (Fin 3 × Fin 2) | schmidtNumber ξ ≤ 1} :=
  isCompact_schmidtNumber_le 1

example : IsClosed {v : Fin 3 × Fin 3 → ℂ | schmidtRank v ≤ 2} :=
  isClosed_schmidtRank_le 2

#print axioms isClosed_schmidtRank_le
#print axioms isCompact_schmidtNumber_le
#print axioms exists_positive_schmidtNumber_min

end Decoupling.LOCC
