import Decoupling.Achievability.UniversalExtension

/-! Regression tests for unequal local dimensions and Bell budgets. -/

open QIT Decoupling.LOCC Decoupling.Achievability

example (ρ : State (Fin 3 × Fin 2)) (n : ℕ) :
    ∃ P : MultiRoundLOCC (TensorPower (Fin 3) n × BellHalf n)
      (TensorPower (Fin 2) n × BellHalf n) (TensorPower (Fin 3) n) (TensorPower (Fin 2) n),
      P.maxBellCost = 0 ∧ protocolError n P (ρ.tensorPowerBipartite n) = 0 := by
  apply exact_protocol_of_min_card_le
  rw [tensorPower_card, tensorPower_card, Fintype.card_fin, Fintype.card_fin]
  exact min_le_right _ _

example (ρ : State (Fin 2 × Fin 3)) (h : eqFree (ρ.reindex (Equiv.prodComm _ _))) :
    eqFree ρ := (eqFree_swap ρ).mp h

#print axioms operationalError_swap
#print axioms iidOperationalError_swap
#print axioms eqFree_swap
#print axioms eqFree_of_ordered_dimensions
#print axioms exact_protocol_of_min_card_le
#print axioms exact_protocol_at_endpoint
