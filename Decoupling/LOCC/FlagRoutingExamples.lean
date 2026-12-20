import Decoupling.LOCC.FlagRouting

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

/-- A routing is determined by its field data: this is the structure
definition, so the field projections hold by `rfl`. -/
example {n b : ℕ} {x y : Fin n → Fin 2} (R : Routing n b x y) :
    Routing.S R = R.S := rfl

example {n b : ℕ} {x y : Fin n → Fin 2} (R : Routing n b x y) :
    Routing.e R = R.e := rfl

/-- The input slots and the resource qubits together staff exactly the output
slots of a routing. -/
example {n b : ℕ} {x y : Fin n → Fin 2} (R : Routing n b x y) :
    R.Tin.card + R.Tres.card = R.S.card :=
  Routing.card_add R

/-- A routing uses at most `bellFlagCount x` input slots and at most `b`
resource qubits. -/
example {n b : ℕ} {x y : Fin n → Fin 2} (R : Routing n b x y) :
    R.Tin.card ≤ bellFlagCount x ∧ R.Tres.card ≤ b :=
  Routing.cards_le R

/-- A routing exists for every input flags, output flags and budget. -/
example (n b : ℕ) (x y : Fin n → Fin 2) : Nonempty (Routing n b x y) :=
  exists_Routing n b x y

/-- The routing produced by `exists_Routing` satisfies the same cardinality
identities as every other routing. -/
example (n b : ℕ) (x y : Fin n → Fin 2) :
    (Classical.choice (exists_Routing n b x y)).Tin.card +
        (Classical.choice (exists_Routing n b x y)).Tres.card =
      (Classical.choice (exists_Routing n b x y)).S.card :=
  Routing.card_add _

/-- A concrete routing for `n = 2`, `b = 1`: input flags `x = 10` (one input
Bell pair at slot `0`), output flags `y = 11` (both output slots want a Bell
pair). The budget is one, so `min (|x| + b) |y| = min 2 2 = 2`: slot `0` is fed
by the input Bell pair and slot `1` by the resource pair. -/
private def routing10_11 : Routing 2 1 ![1, 0] ![1, 1] where
  S := {0, 1}
  Tin := {0}
  Tres := {0}
  e := Fintype.equivOfCardEq (by decide)
  hS := fun i _ => by fin_cases i <;> rfl
  hTin := fun t ht => by
    rw [Finset.mem_singleton.mp ht]
    rfl
  hcard := by decide

/-- Regression: the concrete routing has two output slots, one input slot and
one resource qubit, and its cardinality identity reads `1 + 1 = 2`. -/
example : routing10_11.Tin.card = 1 ∧ routing10_11.Tres.card = 2 - 1 ∧
    routing10_11.S.card = 2 := by
  decide

/-- Regression: the routing's count equation is `2 = min (1 + 1) 2`. -/
example :
    routing10_11.S.card = min (bellFlagCount ![1, 0] + 1) (bellFlagCount ![1, 1]) := by
  decide

/-- Regression: the concrete routing meets the general bounds
`Routing.cards_le` with equality on both counts. -/
example :
    routing10_11.Tin.card = bellFlagCount ![1, 0] ∧ routing10_11.Tres.card = 1 := by
  decide

/-- Regression: a routing with empty budget and no output Bell slot routes
nothing (`n = 1`, `b = 0`, `x = 1`, `y = 0`). -/
private def routing1_0 : Routing 1 0 ![1] ![0] where
  S := ∅
  Tin := ∅
  Tres := ∅
  e := Fintype.equivOfCardEq (by decide)
  hS := fun i hi => absurd hi (by simp)
  hTin := fun t ht => absurd ht (by simp)
  hcard := by decide

/-- Regression: the empty routing has cardinality zero on both sides. -/
example : routing1_0.Tin.card + routing1_0.Tres.card = routing1_0.S.card := by
  decide

end

end Decoupling.LOCC
