import Decoupling.Achievability.Universal
import Decoupling.LOCC.ConversionPhysical

/-! # Universal decoupling with the physical supply and branch bound explicit -/

open QIT Decoupling.LOCC

namespace Decoupling.Achievability

/-- The protocol is fixed before the reference. Each laboratory receives
its half of the same `K*h` Bell pairs. The node-label bound is additional
bookkeeping and does not change the physical input or effective channel. -/
theorem eqFree_general_budget {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (a × b)) :
    ∃ (K : ℕ) (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ n h : ℕ, 1 ≤ h → h ≤ n →
      ∃ P : MultiRoundLOCC (TensorPower a n × BellHalf (K*h))
        (TensorPower b n × BellHalf (K*h)) (TensorPower a n) (TensorPower b n),
        P.maxBellCost ≤ K*h ∧
        protocolError (K*h) P (ρ.tensorPowerBipartite n) ≤ C * Real.exp (-c*(h : ℝ)^2/n) ∧
        iidOperationalError n (K*h) ρ ≤ C * Real.exp (-c*(h : ℝ)^2/n) ∧
        ∀ (R : Type) [Fintype R] [DecidableEq R]
          (τ : State (R × (TensorPower a n × TensorPower b n))),
          τ.marginalB = ρ.tensorPowerBipartite n →
          extensionError (effectiveChannel (K*h) P) (ρ.tensorPowerBipartite n) τ ≤
            C * Real.exp (-c*(h : ℝ)^2/n) := by
  obtain ⟨K,C,c,hC,hc,hs⟩ := eqFree_general ρ
  refine ⟨K,C,c,hC,hc,fun n h hh hn ↦ ?_⟩
  obtain ⟨Q,hQ⟩ := hs n h hh hn
  obtain ⟨P,hP,he⟩ := (protocolEffectiveChannel_realizable Q).protocol le_rfl
  have herr : protocolError (K*h) P (ρ.tensorPowerBipartite n) ≤
      C * Real.exp (-c*(h : ℝ)^2/n) := by
    rw [protocolError, he]
    exact hQ
  exact ⟨P,hP,herr,(operationalError_le_protocolError _ P _).trans herr,fun _ _ _ τ hτ ↦
    (extensionError_le_canonicalPurificationError _ _ τ hτ).trans herr⟩

end Decoupling.Achievability
