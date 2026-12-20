import Decoupling.Representation.CollectiveSpan

/-! Regression checks for the unrestricted-degree permutation commutant identity. -/

open Matrix QIT QIT.TensorPower

namespace Decoupling.Representation

example (r n : ℕ) (B : CMatrix (Fin n → Fin r))
    (hc : ∀ σ : Equiv.Perm (Fin n),
      B * permMatrix n σ = permMatrix n σ * B) :
    B ∈ Submodule.span ℂ (Set.range (diagUnitaryMatrix r n)) :=
  permutationCommutant_le_collectiveUnitarySpan r n
    ((mem_permutationCommutant_iff n).mpr fun σ ↦ (hc σ).symm)

example : collectiveUnitarySpan 0 0 = (permutationCommutant (Fin 0) 0).toSubmodule :=
  collectiveUnitarySpan_eq_permutationCommutant 0 0

example : collectiveUnitarySubalgebra 2 4 = permutationCommutant (Fin 2) 4 :=
  collectiveUnitarySubalgebra_eq_permutationCommutant 2 4

/-- No normality or invertibility is needed for the matrix being raised to a tensor power. -/
example (n : ℕ) :
    tensorPowMatrixPi (Matrix.single (0 : Fin 2) 1 (1 : ℂ)) n ∈ collectiveUnitarySpan 2 n :=
  tensorPowMatrixPi_mem_collectiveUnitarySpan n _

/-- Equality of all joint letter counts forces equality of entries. -/
example {r n : ℕ} {B : CMatrix (Fin n → Fin r)} (hB : B ∈ permutationCommutant (Fin r) n)
    (x y u v : Fin n → Fin r)
    (hc : ∀ z : Fin r × Fin r, Fintype.card {i // (x i, y i) = z} =
      Fintype.card {i // (u i, v i) = z}) : B x y = B u v := by
  apply permutationCommutant_entry_of_jointWordProfile_eq hB
  ext z
  rw [jointWordProfile_apply, jointWordProfile_apply, hc]

#print axioms jointWordProfile
#print axioms jointWordProfile_apply
#print axioms exists_permuteWord_of_jointWordProfile_eq
#print axioms permutationCommutant_entry_permuteWord
#print axioms permutationCommutant_entry_of_jointWordProfile_eq
#print axioms permutationCommutant_le_tensorPowSpan
#print axioms tensorPowMatrixPi_diagonal_mem_collectiveUnitarySpan
#print axioms tensorPowMatrixPi_hermitian_mem_collectiveUnitarySpan
#print axioms tensorPowMatrixPi_mem_collectiveUnitarySpan
#print axioms permutationCommutant_le_collectiveUnitarySpan
#print axioms collectiveUnitarySpan_eq_permutationCommutant
#print axioms collectiveUnitarySubalgebra_eq_permutationCommutant

end Decoupling.Representation
