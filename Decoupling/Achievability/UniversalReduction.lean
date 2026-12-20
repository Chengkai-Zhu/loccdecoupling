import Decoupling.Achievability.PhysicalCriterion
import Decoupling.Achievability.SupportReduction
import Decoupling.Achievability.ExactCases
import Decoupling.Representation.ShuffleDecoder

/-!
# General achievability from detection of the failing subspace

No channel, probability distribution or gate expansion is supplied by the
caller. The remaining operator inequality concerns the occupied shift on
the support of a single copy. One may instead give a decomposition of the
failure projection into detected blocks.
-/

open QIT Matrix Decoupling.LOCC Decoupling.Representation

namespace Decoupling.Achievability
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {r s h : ℕ} {D : Mat r} {C : PolarControl r} {p : ℝ}

/-- Only the quantum payload uses the physical Bell supply. The failure
announcement and the shared permutation use classical communication. -/
theorem decoderWiring_exists (ρ : State (a × b)) (E : Matrix (a × b) (Fin r) ℂ)
    (hE : Eᴴ * E = 1) (hh : 1 ≤ h) (F : FiniteControl r (s+h) s D C p) :
    ∃ t ≤ (ceilLog2 (Fintype.card b))*h, DecoderWiring E hE F t := by
  obtain ⟨τ,post,hp,he⟩ := exists_finiteDecoder_post F hh E hE
    (ρ.tensorPowerBipartite (s+h)).marginalA (ρ.tensorPowerBipartite (s+h)).marginalB
  exact ⟨_,(Nat.mul_comm _ _).le,τ,post,hp,fun _ ↦ he _⟩

/-- The direct Haar comparison suffices for a given support representation. -/
theorem eqFree_of_support_detection (ρ : State (a × b)) (hr : 2 ≤ r) (σ : State (Fin r))
    (E : Matrix (a × b) (Fin r) ℂ) (hE : Eᴴ * E = 1) (hρ : E * σ.matrix * Eᴴ = ρ.matrix)
    (hp : 0 < stateLeastEigenvalue σ (by omega)) (C : PolarControl r)
    (hd : DetectsFailure hr σ C) : eqFree ρ :=
  eqFree_of_detection_and_wiring ρ hr σ E hE hρ hp C hd (ceilLog2 (Fintype.card b))
    (fun _ _ _ hh _ F ↦ decoderWiring_exists ρ E hE hh F)

/-- The block version supplies the same protocol on the physical registers. -/
theorem eqFree_of_support_blocks (ρ : State (a × b)) (hr : 2 ≤ r) (σ : State (Fin r))
    (E : Matrix (a × b) (Fin r) ℂ) (hE : Eᴴ * E = 1) (hρ : E * σ.matrix * Eᴴ = ρ.matrix)
    (hp : 0 < stateLeastEigenvalue σ (by omega)) (C : PolarControl r)
    (hb : HasTailBlocks hr σ C) : eqFree ρ :=
  eqFree_of_blocks_and_wiring ρ hr σ E hE hρ hp C hb (ceilLog2 (Fintype.card b))
    (fun _ _ _ hh _ F ↦ decoderWiring_exists ρ E hE hh F)

/-- Reduction for all physical states, including rank-deficient inputs.
The control may depend on the compressed state. -/
theorem eqFree_of_detection (ρ : State (a × b))
    (hd : ∀ (r : ℕ) (hr : 2 ≤ r) (σ : State (Fin r)), 0 < stateLeastEigenvalue σ (by omega) →
      ∃ C : PolarControl r, DetectsFailure hr σ C) : eqFree ρ := by
  rcases support_reduction ρ with ⟨ψ,rfl⟩ | ⟨r,hr,σ,E,hE,hρ,hp⟩
  · exact eqFree_pure ψ
  obtain ⟨C,hc⟩ := hd r hr σ hp
  exact eqFree_of_support_detection ρ hr σ E hE hρ hp C hc

/-- A second route through the finite witness data for each length. -/
theorem eqFree_of_tailBlocks (ρ : State (a × b))
    (hb : ∀ (r : ℕ) (hr : 2 ≤ r) (σ : State (Fin r)), 0 < stateLeastEigenvalue σ (by omega) →
      ∃ C : PolarControl r, HasTailBlocks hr σ C) : eqFree ρ := by
  rcases support_reduction ρ with ⟨ψ,rfl⟩ | ⟨r,hr,σ,E,hE,hρ,hp⟩
  · exact eqFree_pure ψ
  obtain ⟨C,hc⟩ := hb r hr σ hp
  exact eqFree_of_support_blocks ρ hr σ E hE hρ hp C hc

end
end Decoupling.Achievability
