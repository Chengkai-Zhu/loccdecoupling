import Decoupling.Achievability.Decode

/-! One retained qubit, one vacant qubit and a qubit reference. -/

open scoped MatrixOrder ComplexOrder
open Matrix QIT QIT.TensorPower Decoupling.Representation

namespace Decoupling.Achievability

example (D : Mat 2) (C : PolarControl 2) (V : Matrix.unitaryGroup (Fin 2) ℂ) :
    Matrix.kronecker (diagUnitaryGroupHom 2 1 V).1 (1 : CMatrix (OccupiedLabel 1 1 D C)) *
        occupiedDecoder 1 1 D C =
      occupiedDecoder 1 1 D C * (occupiedShift 1 1 D C V).1 :=
  maximalDecoder_intertwines (occupiedShift 1 1 D C) (diagUnitaryGroupHom 2 1) V

example (D : Mat 2) (hD : D.PosSemidef) (ht : (D * D).trace = 1) (C : PolarControl 2)
    (ω : State (Word 2 1 × Fin 2)) (hω : ω.marginalA.matrix = tensorPowMatrixPi (D * D) 1) :
    let σ := occupiedSuccess 1 D C ω
    0 ≤ σ ∧ σ ≤ Matrix.kronecker (tensorPowMatrixPi (D * D) 2) ω.marginalB.matrix ∧
      σ.trace = ((1 - occupiedFailure 1 D C ω : ℝ) : ℂ) := by
  obtain ⟨hp,hd,hm,_⟩ := decode (by decide : 2 ≤ 2) (by decide : 1 ≤ 1) (by decide)
    D hD ht C 1 (by simp) (decoderTarget 2 D hD ht) ω hω
  exact ⟨hp, hd, hm⟩

#print axioms decode
end Decoupling.Achievability
