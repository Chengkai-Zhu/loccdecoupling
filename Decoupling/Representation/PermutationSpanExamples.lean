import Decoupling.Representation.PermutationSpan

/-! Regression checks for the second commutant identity. -/

open Matrix QIT

namespace Decoupling.Representation

example (r n : ℕ) (X : CMatrix (Fin n → Fin r))
    (hX : ∀ U, diagUnitaryMatrix r n U * X = X * diagUnitaryMatrix r n U) :
    X ∈ Submodule.span ℂ (Set.range (permMatrix (α := Fin r) n)) :=
  unitaryCommutant_le_permutationSpan r n ((mem_unitaryCommutant_iff r n).mpr hX)

example : permutationSpan (Fin 0) 0 = (unitaryCommutant 0 0).toSubmodule :=
  permutationSpan_eq_unitaryCommutant 0 0

/-- Degree greater than dimension, where the permutation matrices need not be independent. -/
example : permutationSubalgebra (Fin 2) 5 = unitaryCommutant 2 5 :=
  permutationSubalgebra_eq_unitaryCommutant 2 5

/-- The same argument handles a nonfaithful finite group representation. -/
example (a : Type) [Fintype a] [DecidableEq a] (X : CMatrix a)
    (hX : ∀ B : CMatrix a, B * X = X * B) :
    X ∈ Submodule.span ℂ (Set.range (1 : Equiv.Perm (Fin 3) →* CMatrix a)) :=
  mem_span_range_of_commute_commutant _ _ (fun B _ ↦ hX B)

#print axioms mem_span_range_of_commute_commutant
#print axioms unitaryCommutant_le_permutationSpan
#print axioms permutationSpan_eq_unitaryCommutant
#print axioms permutationSubalgebra_eq_unitaryCommutant

end Decoupling.Representation
