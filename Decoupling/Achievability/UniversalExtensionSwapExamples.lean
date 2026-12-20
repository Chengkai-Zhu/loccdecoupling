import Decoupling.Achievability.UniversalExtensionSwap

/-! Regression tests for the protocol relabeling with an explicit Bell input. -/

open QIT Decoupling.LOCC Decoupling.Achievability

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example {m k : ℕ} (P : MultiRoundLOCC (a × BellHalf m) (b × BellHalf m) a b) :
    (swapProtocol P).WithinBellBudget k ↔ P.WithinBellBudget k := by
  simp [MultiRoundLOCC.WithinBellBudget]

example (m : ℕ) (P : MultiRoundLOCC (a × BellHalf m) (b × BellHalf m) a b)
    (ρ : State (a × b)) :
    protocolError m (swapProtocol (swapProtocol P)) ρ = protocolError m P ρ :=
  (protocolError_swap m (swapProtocol P) (ρ.reindex (Equiv.prodComm a b))).trans
    (protocolError_swap m P ρ)

#print axioms swapProtocol_maxBellCost
#print axioms swapProtocol_realization
#print axioms tensorPowerBipartite_swap
#print axioms bellResource_swap
#print axioms appendBellResource_swap
#print axioms effectiveChannel_swap
#print axioms extensionError_swap
#print axioms protocolError_swap
