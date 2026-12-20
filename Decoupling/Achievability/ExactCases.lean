import Decoupling.LOCC.ExactInfimumComponent
import Decoupling.LOCC.ProductOptimality

/-!
# Zero-resource instances of the universal estimate

For a pure target one may leave the input untouched. For targets of
Schmidt number at most one a local preparation tree suffices. In both
cases the deterministic budget and the full reference error vanish.
-/

open QIT Decoupling.LOCC

namespace Decoupling.Achievability
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The product purification makes the triviality of the reference explicit. -/
theorem identity_error_pure (ψ : PureVector (a × b)) (k : ℕ) :
    protocolError k (identityProtocol k) ψ.state = 0 := by
  have hp : (ψ.prod ψ).Purifies ψ.state := by
    rw [PureVector.Purifies, PureVector.prod_state, State.partialTraceA_prod]
  have hm : (ψ.state.prod ψ.state).marginalA = ψ.state :=
    State.ext (State.partialTraceB_prod _ _)
  rw [protocolError, ← extensionError_eq_canonicalPurificationError_of_purifies _ _ _ hp,
    extensionError, PureVector.prod_state, Channel.applyState_prod,
    State.idChannel_applyState, identityProtocol_effectiveChannel_applyState, hm, sub_self]
  simp

/-- Eq. `eq:free` holds unconditionally for every pure state, including
entangled states, with physical Bell coefficient zero. -/
theorem eqFree_pure (ψ : PureVector (a × b)) : eqFree ψ.state := by
  refine ⟨0,1,1,one_pos,one_pos,fun n h _ _ ↦ ⟨identityProtocol _,?_⟩⟩
  rw [State.tensorPowerBipartite, ← PureVector.tensorPower_state, ← PureVector.reindex_state,
    identity_error_pure]
  positivity

/-- Every target of Schmidt number at most one admits a zero-budget
replacer on all tensor powers. -/
theorem eqFree_of_schmidtNumber_le_one (ρ : State (a × b)) (hr : schmidtNumber ρ ≤ 1) :
    eqFree ρ := by
  refine ⟨0,1,1,one_pos,one_pos,fun n h _ _ ↦ ?_⟩
  have hd : schmidtNumber (ρ.tensorPowerBipartite n) ≤ 2 ^ (0*h) := by
    simpa using (schmidtNumber_tensorPowerBipartite_le_pow ρ n).trans (Nat.pow_le_pow_left hr n)
  obtain ⟨P,_,he⟩ := exists_compressedTeleportationProtocol_zeroCost _ _ hd
  exact ⟨P,(protocolError_eq_zero_of_effectiveChannel_eq_replacer _ _ _ he).le.trans
    (by positivity)⟩

end
end Decoupling.Achievability
