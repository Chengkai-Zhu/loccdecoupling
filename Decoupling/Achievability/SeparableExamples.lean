import Decoupling.Achievability.Separable

open QIT Decoupling.LOCC
namespace Decoupling.Achievability

example (ρ : State (Fin 4 × Fin 7)) (hs : QIT.IsSeparable.{0, 0, 0} ρ) : eqFree ρ :=
  eqFree_separable ρ hs

#print axioms eqFree_separable
end Decoupling.Achievability
