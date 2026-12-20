import Decoupling.Achievability.Universal
import Decoupling.Achievability.UniversalExtension
import Decoupling.Achievability.UniversalPower

open QIT Decoupling.LOCC Decoupling.Representation
open scoped MatrixOrder ComplexOrder

namespace Decoupling.Achievability

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (a × b)) : eqFree ρ := eqFree_general ρ

example (ρ : State (Fin 2)) :
    HasTailBlocks (by decide) ρ (sphereControl_polarControl 2) :=
  hasTailBlocks_of_weights _ _ _ (fun s h _ _ _ => badBlockWeights _ s h _ _)

-- The tree and constants are chosen before the reference and its state.
example (ρ : State (Fin 2 × Fin 3)) :
    ∃ (K : ℕ) (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ n h : ℕ, 1 ≤ h → h ≤ n →
      ∃ P : MultiRoundLOCC (TensorPower (Fin 2) n × BellHalf (K*h))
          (TensorPower (Fin 3) n × BellHalf (K*h))
          (TensorPower (Fin 2) n) (TensorPower (Fin 3) n),
        iidOperationalError n (K*h) ρ ≤ C * Real.exp (-c*(h : ℝ)^2/n) ∧
        ∀ (R : Type) [Fintype R] [DecidableEq R]
          (τ : State (R × (TensorPower (Fin 2) n × TensorPower (Fin 3) n))),
          τ.marginalB = ρ.tensorPowerBipartite n →
          extensionError (effectiveChannel (K*h) P) (ρ.tensorPowerBipartite n) τ ≤
            C * Real.exp (-c*(h : ℝ)^2/n) := by
  obtain ⟨K,C,c,hC,hc,h⟩ := eqFree_general ρ
  refine ⟨K,C,c,hC,hc,fun n t ht hn ↦ ?_⟩
  obtain ⟨P,hP⟩ := h n t ht hn
  exact ⟨P,(operationalError_le_protocolError _ P _).trans hP,fun _ _ _ τ hτ ↦
    (extensionError_le_canonicalPurificationError _ _ τ hτ).trans hP⟩

-- Endpoint h = n = 2 with exactly two physical Bell pairs available.
example (ρ : State (Fin 3 × Fin 2)) :
    ∃ P : MultiRoundLOCC (TensorPower (Fin 3) 2 × BellHalf 2)
      (TensorPower (Fin 2) 2 × BellHalf 2) (TensorPower (Fin 3) 2) (TensorPower (Fin 2) 2),
      P.maxBellCost = 0 ∧ protocolError 2 P (ρ.tensorPowerBipartite 2) = 0 := by
  apply exact_protocol_of_min_card_le
  rw [tensorPower_card, tensorPower_card, Fintype.card_fin, Fintype.card_fin]
  exact min_le_right _ _

-- The pure case has no physical Bell input, even for an entangled vector.
example (ψ : PureVector (Fin 2 × Fin 2)) :
    protocolError 0 (identityProtocol 0) (ψ.state.tensorPowerBipartite 2) = 0 := by
  rw [State.tensorPowerBipartite, ← PureVector.tensorPower_state, ← PureVector.reindex_state,
    identity_error_pure]

-- At n = 3, h = 2, the dyadic gate allowance is 1/8.
example {D : Mat 2} {C : PolarControl 2} {p q A : ℝ} (F : FiniteControl 2 3 1 D C p)
    (hp : 0 < p) (hA : 0 ≤ A) (hq : q ≤ A * directionRate p 2 3) :
    2 * q + 4 * Real.sqrt (F.cutMass 2) + 1/8 ≤
      (2*A + 4*Real.sqrt 8 + 1) * Real.exp (-min (decoderRate p) (Real.log 2) * 4 / 3) := by
  have he := finite_power_rate F hp (by decide) (by decide) hA hq
  norm_num at he ⊢
  exact he

#print axioms finiteControl_power
#print axioms finite_power_rate
#print axioms failure_negative_frequency
#print axioms badBlockWeights
#print axioms eqFree_general

end Decoupling.Achievability
