import Decoupling.Achievability.UniversalExtensionSwap
import Decoupling.LOCC.ProductOptimality
import Decoupling.LOCC.ExactReplacement

/-!
# Symmetry reduction and the full-budget endpoint of universal decoupling

The protocol may be constructed with the smaller laboratory as Bob. At
the endpoint the logarithm of the smaller local dimension gives an explicit
Bell budget, without any representation-theoretic assumptions.
-/

open QIT Decoupling.LOCC
namespace Decoupling.Achievability

noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

private theorem operationalError_swap_le (m : ℕ) (ρ : State (a × b)) :
    operationalError m (ρ.reindex (Equiv.prodComm a b)) ≤ operationalError m ρ := by
  apply le_operationalError
  intro P
  rw [← protocolError_swap]
  exact operationalError_le_protocolError _ _ _

/-- Swapping the laboratories preserves the infimum over all adaptive protocols. -/
theorem operationalError_swap (m : ℕ) (ρ : State (a × b)) :
    operationalError m (ρ.reindex (Equiv.prodComm a b)) = operationalError m ρ :=
  le_antisymm (operationalError_swap_le m ρ)
    (operationalError_swap_le m (ρ.reindex (Equiv.prodComm a b)))

theorem iidOperationalError_swap (n m : ℕ) (ρ : State (a × b)) :
    iidOperationalError n m (ρ.reindex (Equiv.prodComm a b)) = iidOperationalError n m ρ := by
  unfold iidOperationalError
  rw [tensorPowerBipartite_swap, operationalError_swap]

private theorem eqFree_exchange (ρ : State (a × b)) (h : eqFree ρ) :
    eqFree (ρ.reindex (Equiv.prodComm a b)) := by
  obtain ⟨K,C,c,hC,hc,hP⟩ := h
  refine ⟨K,C,c,hC,hc,fun n j hj hn => ?_⟩
  obtain ⟨P,hE⟩ := hP n j hj hn
  refine ⟨swapProtocol P, ?_⟩
  rw [tensorPowerBipartite_swap, protocolError_swap]
  exact hE

/-- The same constants work after exchanging the parties. -/
theorem eqFree_swap (ρ : State (a × b)) :
    eqFree (ρ.reindex (Equiv.prodComm a b)) ↔ eqFree ρ :=
  ⟨eqFree_exchange _, eqFree_exchange _⟩

/-- In the universal theorem it suffices to treat the ordering `dim B ≤ dim A`. -/
theorem eqFree_of_ordered_dimensions (ρ : State (a × b))
    (h : ∀ {x y : Type} [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y],
      Fintype.card y ≤ Fintype.card x → ∀ σ : State (x × y), eqFree σ) : eqFree ρ := by
  rcases le_total (Fintype.card b) (Fintype.card a) with hba | hab
  · exact h hba ρ
  · exact (eqFree_swap ρ).mp (h hab _)

private theorem exact_protocol_of_left_card_le (ρ : State (a × b)) (m : ℕ)
    (h : Fintype.card a ≤ 2 ^ m) :
    ∃ P : MultiRoundLOCC (a × BellHalf m) (b × BellHalf m) a b,
      P.maxBellCost = 0 ∧ protocolError m P ρ = 0 := by
  obtain ⟨P,hP,hE⟩ := exists_compressedTeleportationProtocol_zeroCost m ρ
    (schmidtNumber_le_of_schmidtClass (posSemidef_mem_schmidtClass ρ.pos h))
  exact ⟨P,hP,protocolError_eq_zero_of_effectiveChannel_eq_replacer _ _ _ hE⟩

/-- Exact preparation via compressed teleportation with the smaller local dimension. -/
theorem exact_protocol_of_min_card_le (ρ : State (a × b)) (m : ℕ)
    (h : min (Fintype.card a) (Fintype.card b) ≤ 2 ^ m) :
    ∃ P : MultiRoundLOCC (a × BellHalf m) (b × BellHalf m) a b,
      P.maxBellCost = 0 ∧ protocolError m P ρ = 0 := by
  rcases min_le_iff.mp h with ha | hb
  · exact exact_protocol_of_left_card_le ρ m ha
  obtain ⟨P,hP,hE⟩ := exact_protocol_of_left_card_le (ρ.reindex (Equiv.prodComm a b)) m hb
  refine ⟨swapProtocol P, (swapProtocol_maxBellCost P).trans hP, ?_⟩
  have hswap := protocolError_swap m P (ρ.reindex (Equiv.prodComm a b))
  have he : (ρ.reindex (Equiv.prodComm a b)).reindex (Equiv.prodComm b a) = ρ := by
    apply State.ext
    rfl
  rw [he] at hswap
  exact hswap.trans hE

/-- The case `h = n`, using `K` qubit pairs per copy for any `K` that covers the
smaller local dimension. The zero branch label counts no additional cost. -/
theorem exact_protocol_at_endpoint (ρ : State (a × b)) (n K : ℕ)
    (hK : ceilLog2 (min (Fintype.card a) (Fintype.card b)) ≤ K) :
    ∃ P : MultiRoundLOCC (TensorPower a n × BellHalf (K*n))
      (TensorPower b n × BellHalf (K*n)) (TensorPower a n) (TensorPower b n),
      P.maxBellCost = 0 ∧ protocolError (K*n) P (ρ.tensorPowerBipartite n) = 0 := by
  apply exact_protocol_of_min_card_le
  rw [tensorPower_card, tensorPower_card, pow_mul]
  rcases min_le_iff.mp (ceilLog2_le_iff.mp hK) with ha | hb
  · exact min_le_of_left_le (Nat.pow_le_pow_left ha n)
  · exact min_le_of_right_le (Nat.pow_le_pow_left hb n)

end
end Decoupling.Achievability
