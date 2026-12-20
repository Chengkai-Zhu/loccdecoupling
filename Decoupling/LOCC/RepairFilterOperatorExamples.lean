import Decoupling.LOCC.RepairFilterOperator

open QIT Matrix Decoupling.LOCC
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- A single-site projector needs no assumption on the rank. -/
example {X : Type} [Fintype X] [DecidableEq X] (P : CMatrix X)
    (hh : P.IsHermitian) (hi : P * P = P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : Polynomial ℝ, ‖Polynomial.aeval (1 - P) p - P‖ ≤ δ := by
  obtain ⟨_, _, h⟩ := exists_repairFilter hδ
  obtain ⟨p, _, hp⟩ := h 1 le_rfl
  refine ⟨p, ?_⟩
  simpa [Decoupling.Converse.projectionIntersection] using
    (hp (fun _ => P) (fun _ => hh) (fun _ => hi) (fun _ _ => Commute.refl P)).2.2

#print axioms Decoupling.LOCC.repairFilter_order
#print axioms Decoupling.LOCC.exists_repairFilter
