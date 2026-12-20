import Decoupling.Achievability.TailDecomposition

/-! The identity on a nonempty space needs at least one constituent.
If the decoder covers the occupied space, there are no bad blocks. -/

open scoped MatrixOrder ComplexOrder Matrix
open QIT Decoupling.Representation

namespace Decoupling.Achievability

example {G X : Type} [Group G] [Fintype X] [Nonempty X] [DecidableEq X]
    (L : G →* Matrix.unitaryGroup X ℂ) :
    ∃ (m : ℕ) (B : Fin m → CMatrix X), 0 < m ∧ (∑ i, B i) = 1 ∧
      ∀ i, OrbitIrreducible (fun g => (L g).1) (B i) := by
  obtain ⟨m,B,h,hB⟩ := invariant_projection_decomposition L 1 Matrix.PosSemidef.one.nonneg
    (Matrix.one_mul _) (fun _ => Commute.one_left _)
  refine ⟨m,B,?_,h,fun i => (hB i).2.2.2.2.2⟩
  cases m with
  | zero => simp at h
  | succ m => exact Nat.succ_pos _

example {r : ℕ} (hr : 2 ≤ r) (s h : ℕ) (D : Mat r) (C : PolarControl r) (a : ℝ)
    (hfull : occupiedProjection s h D C = 1) :
    ∃ m : ℕ, Nonempty (OccupiedTailBlocks hr s h D C a (Fin m)) := by
  apply occupiedTailBlocks_nonempty
  intro P _ _ hne hsub
  rw [hfull, sub_self, Matrix.zero_mul] at hsub
  exact False.elim (hne hsub.symm)

#print axioms invariant_projection_decomposition
#print axioms occupied_failure_decomposition
#print axioms occupiedTailBlocks_nonempty

end Decoupling.Achievability
