import Decoupling.Achievability.ControlAction
import Decoupling.Achievability.FiniteRate
import Decoupling.Representation.ShuffleSupport

/-!
# From supported decoder identities to a finite physical protocol

Only the preprocessor and the postprocessor on the supported input are
specified. The local phase and the single simulated nonlocal gate are
inserted here. The estimate on the occupied projection is used just once.
-/

open QIT QIT.TensorPower Matrix Decoupling.LOCC Decoupling.Representation
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Decoupling.Achievability
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {r h s t : ℕ} {D : Mat r} {C : PolarControl r} {p : ℝ}

/-- The two supported-input equations concern exact matrix actions.
The simulated gate is allowed to leave the support. -/
theorem supported_protocol (ρ : State (a × b)) (E : Matrix (a × b) (Fin r) ℂ)
    (hE : Eᴴ * E = 1) (hρ : E * (D * D) * Eᴴ = ρ.matrix)
    (hr : 2 ≤ r) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (hD : D.PosSemidef) (ht : (D * D).trace = 1) (hp : 0 < p)
    (F : FiniteControl r (s+h) s D C p)
    (τ : State (TensorPower a (s+h) × TensorPower b (s+h)))
    (ω : State (Word r s × (TensorPower a (s+h) × TensorPower b (s+h))))
    (hω : ω.marginalA.matrix = tensorPowMatrixPi (D * D) s)
    (hR : ω.marginalB = (ρ.tensorPowerBipartite (s+h)).canonicalPurification.state.marginalA)
    {A : ℝ} (hA : 0 ≤ A)
    (hq : occupiedFailure h D C ω ≤ A * directionRate p h (s+h))
    (pre : Channel (TensorPower a (s+h) × TensorPower b (s+h))
      ((Fin F.M × (Fin s → a)) × (Fin s → b)))
    (post : Channel ((Fin F.M × (Fin s → a)) × (Fin s → b))
      (TensorPower a (s+h) × TensorPower b (s+h)))
    (hp₀ : BellRealizable 0 pre) (hp₁ : BellRealizable t post)
    (hin : ((Channel.idChannel _).prod pre).map
      (ρ.tensorPowerBipartite (s+h)).canonicalPurification.state.matrix =
      present (controlEmbedding E s F.M) (packetInput F.g ω))
    (hout : ∀ Y : CMatrix ((Fin F.M × Word r s) × (TensorPower a (s+h) × TensorPower b (s+h))),
      ((Channel.idChannel _).prod post).map (present (controlEmbedding E s F.M) Y) =
        (Channel.reindex (Equiv.prodComm _ _)).map
          (((finiteDecoder F (physicalSupport (s+h) E) (physicalSupport_isometry _ E hE) τ).prod
            (Channel.idChannel (TensorPower a (s+h) × TensorPower b (s+h)))).map Y)) :
    FiniteControlEstimate (ρ.tensorPowerBipartite (s+h)) t (controlCost a b * h)
      ((2*A + 4*Real.sqrt ((2 : ℝ)^(r*r-1))) *
        Real.exp (-decoderRate p * (h : ℝ)^2 / ((s+h : ℕ) : ℝ))) := by
  obtain ⟨H,L,hhH,hb,hl,he⟩ := cut_action E hE F.x (n := s+h) (h := h)
    (by omega) (by omega) s
  have hpost : BellRealizable t (post.comp L) := by
    simpa only [zero_add] using hl.thenChannel hp₁
  refine finiteControlEstimate_of_generator _ (by omega) (by omega) H hhH hb
    pre (post.comp L) hp₀ hpost ?_
  dsimp only
  rw [id_prod_comp_map]
  unfold controlledOutput
  dsimp only
  simp only [Channel.applyState, hin]
  rw [he _ F.g ω, hout]
  have hfinal := finiteDecoder_reference_rate hr hh hs hD ht hp F (physicalSupport (s+h) E)
    (physicalSupport_isometry _ E hE) τ ω hω hA hq
  dsimp only at hfinal
  rw [physicalSupport_target _ E ρ _ hρ, hR] at hfinal
  exact hfinal

end
end Decoupling.Achievability
