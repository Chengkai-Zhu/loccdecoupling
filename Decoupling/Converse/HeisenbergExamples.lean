import Decoupling.Converse.Heisenberg
import Decoupling.LOCC.SignCorrectionStage

/-!
Regression checks for the Heisenberg image of an effect: the public interface,
the main statements restated verbatim, and concrete instances on qubits.
-/

open scoped BigOperators ComplexOrder MatrixOrder NNReal

open QIT Decoupling.LOCC

namespace Decoupling.Converse

#check heisenberg
#check channelOperation
#check trace_mul_heisenberg
#check heisenberg_pos
#check heisenberg_le_one
#check heisenberg_mono
#check heisenberg_add
#check heisenberg_smul
#check heisenberg_one
#check heisenberg_eq_of_trace_dual
#check sum_heisenberg_branch_one

/-- Trace duality, restated verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {Φ : MatrixMap a b} (hΦ : MatrixMap.TraceNonincreasingCP Φ) (X : CMatrix a) (E : CMatrix b) :
    (X * heisenberg hΦ E).trace = (Φ X * E).trace :=
  trace_mul_heisenberg hΦ X E

/-- The Heisenberg image of an effect is an effect. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {Φ : MatrixMap a b} (hΦ : MatrixMap.TraceNonincreasingCP Φ) {E : CMatrix b} (hE : 0 ≤ E) :
    0 ≤ heisenberg hΦ E :=
  heisenberg_pos hΦ hE

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {Φ : MatrixMap a b} (hΦ : MatrixMap.TraceNonincreasingCP Φ) {E : CMatrix b} (hE : E ≤ 1) :
    heisenberg hΦ E ≤ 1 :=
  heisenberg_le_one hΦ hE

/-- The Heisenberg image is determined by trace duality. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {Φ : MatrixMap a b} (hΦ : MatrixMap.TraceNonincreasingCP Φ) (E : CMatrix b)
    {Y : CMatrix a} (h : ∀ X : CMatrix a, (X * Y).trace = (Φ X * E).trace) :
    Y = heisenberg hΦ E :=
  heisenberg_eq_of_trace_dual hΦ E h

/-- Summing the Heisenberg images of the unit over the branches of an
instrument gives back the unit. -/
example {a b o : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype o]
    (M : FiniteInstrument a b o) :
    (∑ r : o, heisenberg (M.branchTraceNonincreasingCP r) (1 : CMatrix b)) = 1 :=
  sum_heisenberg_branch_one M

/-- A concrete channel: the identity on a qubit has unital Heisenberg image. -/
example :
    heisenberg (channelOperation (Channel.idChannel (Fin 2))) (1 : CMatrix (Fin 2)) = 1 :=
  heisenberg_one (Channel.idChannel (Fin 2))

/-- A concrete instrument: the two branches of the controlled-involution
instrument of the sign-correction stage sum to the unit in the Heisenberg
image. -/
example (A : CMatrix (Fin 2)) (hA : A.IsHermitian) (hA2 : A * A = 1) :
    (∑ r : Fin 2, heisenberg ((controlledXInstrument A hA hA2).branchTraceNonincreasingCP r)
      (1 : CMatrix (Fin 2))) = 1 :=
  sum_heisenberg_branch_one (controlledXInstrument A hA hA2)

end Decoupling.Converse
