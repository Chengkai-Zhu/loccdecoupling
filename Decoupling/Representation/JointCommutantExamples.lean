import Decoupling.Representation.JointCommutant

/-! Regression checks on qubits, and on a non-Hermitian combination of sectors. -/

open QIT Matrix

namespace Decoupling.Representation

example (A : CMatrix (Fin 2 → Fin 2)) (hu : A ∈ unitaryCommutant 2 2)
    (hp : A ∈ permutationCommutant (Fin 2) 2) :
    ∃! c : BoundedYoungDiagram 2 2 → ℂ, A = ∑ Y, c Y • spechtProjection Y :=
  jointCommutant_iff.mp ⟨hu, hp⟩

example {r n : ℕ} (Y : BoundedYoungDiagram r n) :
    (Complex.I • spechtProjection Y) ∈ unitaryCommutant r n ∧
      (Complex.I • spechtProjection Y) ∈ permutationCommutant (Fin r) n :=
  ⟨Subalgebra.smul_mem _ (spechtProjection_isotypic Y).unitaryComm _,
    Subalgebra.smul_mem _ (spechtProjection_isotypic Y).permComm _⟩

#print axioms spechtProjection_scalar
#print axioms jointCommutant_iff
end Decoupling.Representation
