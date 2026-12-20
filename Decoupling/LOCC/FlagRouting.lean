import Decoupling.LOCC.SectorStates
import Decoupling.LOCC.FlaggedConverse

/-!
# Routing of Bell pairs for the flagged achievability protocol

For input flags `x`, output flags `y` and a budget of `b` Bell pairs, a routing
says which output slots receive a Bell pair (`S`), and whether each of them is
fed by an input Bell pair of `|φ_x⟩` (a slot of `Tin`) or by a resource pair (a
qubit of `Tres`). The number of routed pairs is `min (|x| + b) |y|`: the
smallest of the number of available pairs and the number of output slots that
should carry one.
-/

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

/-- A routing for input flags `x` and output flags `y` with budget `b`: output
slots `S` receive Bell pairs from the input slots `Tin` and the resource qubits
`Tres`. -/
structure Routing (n b : ℕ) (x y : Fin n → Fin 2) where
  S : Finset (Fin n)
  Tin : Finset (Fin n)
  Tres : Finset (Fin b)
  e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres})
  hS : ∀ i ∈ S, y i = 1
  hTin : ∀ t ∈ Tin, x t = 1
  hcard : S.card = min (bellFlagCount x + b) (bellFlagCount y)

theorem Routing.card_add {n b : ℕ} {x y : Fin n → Fin 2} (R : Routing n b x y) :
    R.Tin.card + R.Tres.card = R.S.card := by
  have h := Fintype.card_congr R.e
  simp only [Fintype.card_sum, Fintype.card_coe] at h
  exact h.symm

/-- Convenience bound downstream: a routing uses at most `bellFlagCount x` input
slots and at most `b` resource qubits. -/
theorem Routing.cards_le {n b : ℕ} {x y : Fin n → Fin 2} (R : Routing n b x y) :
    R.Tin.card ≤ bellFlagCount x ∧ R.Tres.card ≤ b := by
  have hTin : R.Tin.card ≤ bellFlagCount x := by
    have hsub : R.Tin ⊆ Finset.univ.filter fun i => x i = 1 := fun t ht =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ t, R.hTin t ht⟩
    calc R.Tin.card ≤ (Finset.univ.filter fun i => x i = 1).card := Finset.card_le_card hsub
      _ = bellFlagCount x := rfl
  have hTres : R.Tres.card ≤ b := by
    calc R.Tres.card ≤ (Finset.univ : Finset (Fin b)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = b := by rw [Finset.card_univ, Fintype.card_fin]
  exact ⟨hTin, hTres⟩

theorem exists_Routing (n b : ℕ) (x y : Fin n → Fin 2) : Nonempty (Routing n b x y) := by
  -- The number of Bell pairs we can route.
  have hx : (Finset.univ.filter fun i => x i = 1).card = bellFlagCount x := rfl
  have hy : (Finset.univ.filter fun i => y i = 1).card = bellFlagCount y := rfl
  -- Output slots: `m` slots with flag `y i = 1`.
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq
    (n := min (bellFlagCount x + b) (bellFlagCount y))
    (s := (Finset.univ : Finset (Fin n)).filter fun i => y i = 1)
    (by rw [hy]; exact min_le_right _ _)
  -- Input slots: `min j m` slots with flag `x t = 1`.
  obtain ⟨Tin, hTinsub, hTincard⟩ := Finset.exists_subset_card_eq
    (n := min (bellFlagCount x) (min (bellFlagCount x + b) (bellFlagCount y)))
    (s := (Finset.univ : Finset (Fin n)).filter fun i => x i = 1)
    (by rw [hx]; exact min_le_left _ _)
  -- Resource qubits: the remainder `m - min j m ≤ b`.
  obtain ⟨Tres, hTressub, hTrescard⟩ := Finset.exists_subset_card_eq
    (n := min (bellFlagCount x + b) (bellFlagCount y) -
      min (bellFlagCount x) (min (bellFlagCount x + b) (bellFlagCount y)))
    (s := (Finset.univ : Finset (Fin b)))
    (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  -- Both sides of the routing have `m` elements.
  have hcard : Fintype.card {i // i ∈ S} =
      Fintype.card ({t // t ∈ Tin} ⊕ {r // r ∈ Tres}) := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
      hScard, hTincard, hTrescard]
    omega
  refine ⟨⟨S, Tin, Tres, Fintype.equivOfCardEq hcard, ?_, ?_, hScard⟩⟩
  · intro i hi
    exact (Finset.mem_filter.mp (hSsub hi)).2
  · intro t ht
    exact (Finset.mem_filter.mp (hTinsub ht)).2

end

end Decoupling.LOCC
