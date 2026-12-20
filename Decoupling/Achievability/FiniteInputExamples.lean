import Decoupling.Achievability.FiniteInput

open QIT Matrix QIT.TensorPower Decoupling.Achievability Decoupling.Representation

-- The canonical purification used in the operational objective.
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {r M : ℕ}
    (ρ : State (a × b)) (E : Matrix (a × b) (Fin r) ℂ) (hE : Eᴴ * E = 1) (D : Mat r)
    (hD : E * (D * D) * Eᴴ = ρ.matrix) (s h : ℕ) (g : PureVector (Fin M)) :
    let σ := (ρ.tensorPowerBipartite (s+h)).canonicalPurification.state
    let R := TensorPower a (s+h) × TensorPower b (s+h)
    ∃ ω : State (Word r s × R), ω.marginalA.matrix = tensorPowMatrixPi (D * D) s ∧
      ω.marginalB = σ.marginalA ∧ ((Channel.idChannel R).prod (finitePre a b s h g)).map
        σ.matrix = present (controlEmbedding E s M) (packetInput g ω) :=
  exists_finiteInput ρ E hE D hD s h g _ (State.ext
    (ρ.tensorPowerBipartite (s+h)).canonicalPurification_purifies)

#print axioms attachPacket_present
#print axioms exists_finiteInput
