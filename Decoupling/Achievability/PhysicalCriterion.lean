import Decoupling.Achievability.SupportedProtocol
import Decoupling.Achievability.TailControlled
import Decoupling.Achievability.FiniteInput

/-!
# A criterion for the universal estimate on the support of the state

The only external data here are a decomposition detecting the complement
of the maximal decoder and the physical realization of its output stage.
All probability estimates, input compression, coherent control, rounding
and the choice of a common budget are internal to the proof.
-/

open QIT QIT.TensorPower Matrix Decoupling.LOCC Decoupling.Representation
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Decoupling.Achievability
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {r s h : ℕ} {D : Mat r} {C : PolarControl r} {p : ℝ}

/-- Agreement is required on the embedded register only. The physical
channel must still be trace preserving on every input. -/
def DecoderWiring (E : Matrix (a × b) (Fin r) ℂ) (hE : Eᴴ * E = 1)
    (F : FiniteControl r (s+h) s D C p) (t : ℕ) : Prop :=
  ∃ (τ : State (TensorPower a (s+h) × TensorPower b (s+h)))
    (post : Channel ((Fin F.M × (Fin s → a)) × (Fin s → b))
      (TensorPower a (s+h) × TensorPower b (s+h))),
    BellRealizable t post ∧
    ∀ Y : CMatrix ((Fin F.M × Word r s) × (TensorPower a (s+h) × TensorPower b (s+h))),
      ((Channel.idChannel _).prod post).map (present (controlEmbedding E s F.M) Y) =
        (Channel.reindex (Equiv.prodComm _ _)).map
          (((finiteDecoder F (physicalSupport (s+h) E) (physicalSupport_isometry _ E hE) τ).prod
            (Channel.idChannel (TensorPower a (s+h) × TensorPower b (s+h)))).map Y)

/-- The finite bad blocks may vary with the number of sites. -/
def HasTailBlocks (hr : 2 ≤ r) (σ : State (Fin r)) (C : PolarControl r) : Prop :=
  ∀ s h : ℕ, 1 ≤ s → 1 ≤ h → s+h < h^2 →
    ∃ (ι : Type) (_ : Fintype ι),
      Nonempty (OccupiedTailBlocks hr s h (psdSqrt σ.matrix) C
        (stateLeastEigenvalue σ (by omega)/2) ι)

/-- Direct operator comparison, with no irreducible decomposition in
the statement. Only the nontrivial range of lengths is needed. -/
def DetectsFailure (hr : 2 ≤ r) (σ : State (Fin r)) (C : PolarControl r) : Prop :=
  let p := stateLeastEigenvalue σ (by omega)
  let D := psdSqrt σ.matrix
  ∀ s h : ℕ, 1 ≤ s → 1 ≤ h → s+h < h^2 →
    ((1/2 : ℝ)*(p/4)^(r-1)) • (1 - occupiedProjection s h D C) ≤
      tailAverage s h D C (p/2)

/-- Reduction for arbitrary supports. All constants are chosen before n,h.
In particular there is no assumption about the sizes of the finite controls. -/
private theorem eqFree_of_bound (ρ : State (a × b)) (hr : 2 ≤ r) (σ : State (Fin r))
    (E : Matrix (a × b) (Fin r) ℂ) (hE : Eᴴ * E = 1) (hρ : E * σ.matrix * Eᴴ = ρ.matrix)
    (hp : 0 < stateLeastEigenvalue σ (by omega)) (C : PolarControl r)
    (hb : ∀ s h : ℕ, 1 ≤ s → 1 ≤ h → s+h < h^2 →
      ∀ (ω : State (Word r s × (TensorPower a (s+h) × TensorPower b (s+h)))),
        ω.marginalA.matrix = tensorPowMatrixPi σ.matrix s →
        let p := stateLeastEigenvalue σ (by omega)
        occupiedFailure h (psdSqrt σ.matrix) C ω ≤ tailPrefactor r p * directionRate p h (s+h)) (T : ℕ)
    (hw : ∀ s h : ℕ, 1 ≤ s → 1 ≤ h → s+h < h^2 →
      ∀ F : FiniteControl r (s+h) s (psdSqrt σ.matrix) C (stateLeastEigenvalue σ (by omega)),
        ∃ t ≤ T*h, DecoderWiring E hE F t) : eqFree ρ := by
  let p := stateLeastEigenvalue σ (by omega)
  let A := tailPrefactor r p
  have ha : 0 < A := tailPrefactor_pos r hp
  apply eqFree_of_finiteControl ρ (controlCost a b) T
    (C := 2*A + 4*Real.sqrt ((2 : ℝ)^(r*r-1))) (by positivity) (decoderRate_pos hp)
  intro n h hh hn hsq
  obtain ⟨s,hs,he⟩ : ∃ s : ℕ, 1 ≤ s ∧ n = s+h := ⟨n-h,by omega,by omega⟩
  subst n
  let D := psdSqrt σ.matrix
  have hd : D * D = σ.matrix := psdSqrt_mul_self_of_posSemidef σ.pos
  have ht : (D * D).trace = 1 := hd ▸ σ.trace_eq_one
  have he : E * (D * D) * Eᴴ = ρ.matrix := by rw [hd,hρ]
  obtain ⟨F⟩ := exists_finiteControl (by omega : 0 < r) (by omega : 1 ≤ s+h)
    s D C (psdSqrt_pos _) ht p hp (sqrt_smul_one_le_psdSqrt_state_matrix σ _ hp)
  obtain ⟨t,hT,τ,post,hpost,hout⟩ := hw s h hs hh hsq F
  let ξ := ρ.tensorPowerBipartite (s+h)
  obtain ⟨ω,hω,hR,hin⟩ := exists_finiteInput ρ E hE D he s h F.g ξ.canonicalPurification.state
    (State.ext ξ.canonicalPurification_purifies)
  have hq := hb s h hs hh hsq ω (by rw [hω,hd])
  exact ⟨t,hT,supported_protocol ρ E hE he hr hh hs (psdSqrt_pos _) ht hp F τ ω hω hR ha.le hq
    _ post (finitePre_free a b s h F.g) hpost hin hout⟩

/-- A lower bound on the Haar average suffices on the actual failure space. -/
theorem eqFree_of_detection_and_wiring (ρ : State (a × b)) (hr : 2 ≤ r) (σ : State (Fin r))
    (E : Matrix (a × b) (Fin r) ℂ) (hE : Eᴴ * E = 1) (hρ : E * σ.matrix * Eᴴ = ρ.matrix)
    (hp : 0 < stateLeastEigenvalue σ (by omega)) (C : PolarControl r)
    (hb : DetectsFailure hr σ C) (T : ℕ)
    (hw : ∀ s h : ℕ, 1 ≤ s → 1 ≤ h → s+h < h^2 →
      ∀ F : FiniteControl r (s+h) s (psdSqrt σ.matrix) C (stateLeastEigenvalue σ (by omega)),
        ∃ t ≤ T*h, DecoderWiring E hE F t) : eqFree ρ := by
  refine eqFree_of_bound ρ hr σ E hE hρ hp C ?_ T hw
  intro s h hs hh hsq ω hω
  exact tail_controlled_of_detect hr hh hs σ hp C ω hω _ (hb s h hs hh hsq)

/-- It also suffices to provide finite bad-block witnesses. -/
theorem eqFree_of_blocks_and_wiring (ρ : State (a × b)) (hr : 2 ≤ r) (σ : State (Fin r))
    (E : Matrix (a × b) (Fin r) ℂ) (hE : Eᴴ * E = 1) (hρ : E * σ.matrix * Eᴴ = ρ.matrix)
    (hp : 0 < stateLeastEigenvalue σ (by omega)) (C : PolarControl r)
    (hb : HasTailBlocks hr σ C) (T : ℕ)
    (hw : ∀ s h : ℕ, 1 ≤ s → 1 ≤ h → s+h < h^2 →
      ∀ F : FiniteControl r (s+h) s (psdSqrt σ.matrix) C (stateLeastEigenvalue σ (by omega)),
        ∃ t ≤ T*h, DecoderWiring E hE F t) : eqFree ρ := by
  refine eqFree_of_bound ρ hr σ E hE hρ hp C ?_ T hw
  intro s h hs hh hsq ω hω
  obtain ⟨ι,fι,⟨B⟩⟩ := hb s h hs hh hsq
  exact tail_controlled hr hh hs σ hp C ω hω B

end
end Decoupling.Achievability
