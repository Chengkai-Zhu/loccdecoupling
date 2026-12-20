import Decoupling.LOCC.HighAngleBranch

/-!
Regression checks for the exact high-angle branch: the public interface, the
main theorems restated verbatim, and a concrete qubit instance with
`A = B = diag(1, −1)` and `x = 3/4` (above the `1/2` cutoff).
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix

open QIT

namespace Decoupling.LOCC

#check coherentRotationCircuit_eq_unitaryChannel
#check highAngleProtocol_maxBellCost_le
#check highAngleProtocol_effectiveChannel
#check highAngleProtocol_effectiveChannel_map
#check highAngleProtocol_effectiveChannel_reference

/-- The abstract coherent circuit is the target unitary channel. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (x : ℝ) (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    coherentRotationCircuit x A B hA hA2 hB hB2 =
      unitaryChannel (rotationGate x A B)
        (rotationGate_mem_unitaryGroup x A B hA hA2 hB hB2) :=
  coherentRotationCircuit_eq_unitaryChannel x A B hA hA2 hB hB2

/-- The physical two-Bell effective channel of the adaptive tree is the target
unitary channel, restated verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (x : ℝ) (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    effectiveChannel 2 (highAngleProtocol x A B hA hA2 hB hB2) =
      unitaryChannel (rotationGate x A B)
        (rotationGate_mem_unitaryGroup x A B hA hA2 hB hB2) :=
  highAngleProtocol_effectiveChannel x A B hA hA2 hB hB2

/-- The cost of the tree is at most the two physically supplied Bell pairs. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (x : ℝ) (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    (highAngleProtocol x A B hA hA2 hB hB2).maxBellCost ≤ 2 :=
  highAngleProtocol_maxBellCost_le x A B hA hA2 hB hB2

private theorem weakSignPhase_isHermitian : weakSignPhase.IsHermitian := by
  rw [weakSignPhase, Matrix.isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp [IsSelfAdjoint]

private theorem weakSignPhase_mul_self : weakSignPhase * weakSignPhase = 1 := by
  rw [weakSignPhase, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp

/-- A concrete high-angle instance on two qubits: `A = B = diag(1, −1)`,
`x = 3/4`. -/
example :
    effectiveChannel 2 (highAngleProtocol (3 / 4) weakSignPhase weakSignPhase
      weakSignPhase_isHermitian weakSignPhase_mul_self
      weakSignPhase_isHermitian weakSignPhase_mul_self) =
      unitaryChannel (rotationGate (3 / 4) weakSignPhase weakSignPhase)
        (rotationGate_mem_unitaryGroup (3 / 4) weakSignPhase weakSignPhase
          weakSignPhase_isHermitian weakSignPhase_mul_self
          weakSignPhase_isHermitian weakSignPhase_mul_self) :=
  highAngleProtocol_effectiveChannel (3 / 4) weakSignPhase weakSignPhase
    weakSignPhase_isHermitian weakSignPhase_mul_self
    weakSignPhase_isHermitian weakSignPhase_mul_self

/-- The matrix action on the concrete instance. -/
example (X : CMatrix (Fin 2 × Fin 2)) :
    (effectiveChannel 2 (highAngleProtocol (3 / 4) weakSignPhase weakSignPhase
      weakSignPhase_isHermitian weakSignPhase_mul_self
      weakSignPhase_isHermitian weakSignPhase_mul_self)).map X =
      rotationGate (3 / 4) weakSignPhase weakSignPhase * X *
        (rotationGate (3 / 4) weakSignPhase weakSignPhase)ᴴ :=
  highAngleProtocol_effectiveChannel_map (3 / 4) weakSignPhase weakSignPhase
    weakSignPhase_isHermitian weakSignPhase_mul_self
    weakSignPhase_isHermitian weakSignPhase_mul_self X

/-- The concrete tree spends at most two Bell pairs. -/
example :
    (highAngleProtocol (3 / 4) weakSignPhase weakSignPhase
      weakSignPhase_isHermitian weakSignPhase_mul_self
      weakSignPhase_isHermitian weakSignPhase_mul_self).maxBellCost ≤ 2 :=
  highAngleProtocol_maxBellCost_le (3 / 4) weakSignPhase weakSignPhase
    weakSignPhase_isHermitian weakSignPhase_mul_self
    weakSignPhase_isHermitian weakSignPhase_mul_self

end Decoupling.LOCC
