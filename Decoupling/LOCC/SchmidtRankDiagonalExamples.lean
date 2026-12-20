import Decoupling.LOCC.SchmidtRankDiagonal

open scoped BigOperators ComplexOrder MatrixOrder

open QIT

namespace Decoupling.LOCC

section Examples

/-- Restriction to a subset is surjective. -/
example {T : Type} (P : T → Prop) [DecidablePred P] :
    Function.Surjective (restrictLinear P) :=
  restrictLinear_surjective P

/-- Extension by zero is injective. -/
example {T : Type} [Fintype T] [DecidableEq T] (P : T → Prop) [DecidablePred P] :
    Function.Injective (extendLinear P) :=
  extendLinear_injective P

/-- Extending the restriction of a vector zeros out exactly the complement. -/
example {T : Type} [Fintype T] [DecidableEq T] (P : T → Prop) [DecidablePred P]
    (x : T → ℂ) (i : T) :
    extendLinear P (restrictLinear P x) i = if P i then x i else 0 :=
  restrictExtend P x i

/-- The Schmidt rank of the diagonal indicator of a subset is the size of the
subset. -/
example {T : Type} [Fintype T] [DecidableEq T] (P : T → Prop) [DecidablePred P] :
    schmidtRank (fun x : T × T => if P x.1 ∧ x.1 = x.2 then (1 : ℂ) else 0) =
      Fintype.card {z : T // P z} :=
  schmidtRank_indicator P

/-- Regression: a one-element subset gives rank one. -/
example :
    schmidtRank (fun x : Fin 3 × Fin 3 => if x.1 = 1 ∧ x.1 = x.2 then (1 : ℂ) else 0) = 1 := by
  rw [schmidtRank_indicator (P := fun z : Fin 3 => z = 1)]
  simp

/-- Regression: restricting to the three strings with first coordinate `1`
gives rank three. -/
example :
    schmidtRank (fun x : (Fin 2 × Fin 3) × (Fin 2 × Fin 3) =>
      if x.1.1 = 1 ∧ x.1 = x.2 then (1 : ℂ) else 0) = 3 := by
  classical
  rw [schmidtRank_indicator (P := fun z : Fin 2 × Fin 3 => z.1 = 1)]
  decide

/-- Regression: restricting to the two strings with second coordinate `1` gives
rank two. -/
example :
    schmidtRank (fun x : (Fin 2 × Fin 3) × (Fin 2 × Fin 3) =>
      if x.1.2 = 1 ∧ x.1 = x.2 then (1 : ℂ) else 0) = 2 := by
  classical
  rw [schmidtRank_indicator (P := fun z : Fin 2 × Fin 3 => z.2 = 1)]
  decide

/-- Regression: the empty subset gives rank zero. -/
example :
    schmidtRank (fun x : Fin 2 × Fin 2 => if (False : Prop) ∧ x.1 = x.2 then (1 : ℂ) else 0) = 0 := by
  rw [schmidtRank_indicator (P := fun _ : Fin 2 => False)]
  simp

/-- The indicator amplitude of the full set has full rank, consistently with
`schmidtRank_identity`. -/
example {T : Type} [Fintype T] [DecidableEq T] :
    schmidtRank (fun x : T × T => if (True : Prop) ∧ x.1 = x.2 then (1 : ℂ) else 0) =
      Fintype.card T := by
  rw [schmidtRank_indicator (P := fun _ : T => True)]
  simp

/-- Regression: the zero indicator has rank zero, and it is the indicator of the
empty subset. -/
example {T : Type} [Fintype T] [DecidableEq T] :
    schmidtRank (fun x : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
      if (x.1.1 = x.1.2 ∧ x.1.1 ≠ x.1.2) ∧ x.1 = x.2 then (1 : ℂ) else 0) = 0 := by
  classical
  rw [schmidtRank_indicator (P := fun z : Fin 2 × Fin 2 => z.1 = z.2 ∧ z.1 ≠ z.2)]
  simp

end Examples

end Decoupling.LOCC
