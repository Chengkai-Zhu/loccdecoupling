import Decoupling.Achievability.TailSchur

/-! Scalar action on the trivial zero block is covered as well. -/

open scoped MatrixOrder ComplexOrder Matrix
open QIT Decoupling.Representation

namespace Decoupling.Achievability

example {G X : Type} [Fintype X] (L : G → CMatrix X) :
    OrbitIrreducible L 0 := by
  intro x hx hfix
  exact False.elim (hx (by simpa using hfix.symm))

#print axioms OrbitIrreducible.scalar
#print axioms tailAverage_scalar
#print axioms OccupiedTailBlocks.ofIrreducible

end Decoupling.Achievability
