import Decoupling.Achievability.ExactCases

open QIT Decoupling.LOCC
namespace Decoupling.Achievability

example (ψ : PureVector (Fin 3 × Fin 2)) : eqFree ψ.state := eqFree_pure ψ

example (ρ : State (Fin 2 × Fin 4)) (h : schmidtNumber ρ ≤ 1) : eqFree ρ :=
  eqFree_of_schmidtNumber_le_one ρ h

#print axioms identity_error_pure
#print axioms eqFree_pure
#print axioms eqFree_of_schmidtNumber_le_one

end Decoupling.Achievability
