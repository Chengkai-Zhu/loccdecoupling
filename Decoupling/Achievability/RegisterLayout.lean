import Decoupling.Achievability.FiniteCut
import Decoupling.LOCC.BellComposition

/-!
# Reference and control register conventions

Represent a supported matrix in the physical basis with the reference
first. The embedding may be rectangular and need not be surjective.
-/

open QIT Matrix Decoupling.LOCC Decoupling.Representation

namespace Decoupling.Achievability
noncomputable section

variable {X Z R : Type} [Fintype X] [DecidableEq X] [Fintype Z]
  [Fintype R] [DecidableEq R] {M r s : ℕ}

/-- Embed the support and place the reference at the front. -/
def present (E : Matrix X Z ℂ) (Y : CMatrix (Z × R)) : CMatrix (R × X) :=
  (Channel.reindex (Equiv.prodComm X R)).map
    (Matrix.kronecker E (1 : CMatrix R) * Y * (Matrix.kronecker E (1 : CMatrix R))ᴴ)

/-- Before the controlled rotation, in the register order of the decoder. -/
def packetInput (g : PureVector (Fin M)) (ω : State (Word r s × R)) :
    CMatrix ((Fin M × Word r s) × R) :=
  let e := (Equiv.prodAssoc (Fin M) (Word r s) R).symm
  Matrix.reindex e e (Matrix.kronecker g.state.matrix ω.matrix)

theorem present_apply (E : Matrix X Z ℂ) (Y : CMatrix (Z × R)) (i j : R × X) :
    present E Y i j = (E * (Matrix.of fun z t ↦ Y (z,i.1) (t,j.1)) * Eᴴ) i.2 j.2 := by
  rw [present, reindex_map_apply]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker, Matrix.one_apply,
    Matrix.conjTranspose_apply, ite_mul, apply_ite]

end
end Decoupling.Achievability
