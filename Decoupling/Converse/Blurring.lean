import Decoupling.Converse.AdditiveDefect
import Decoupling.Converse.SmoothingTesting

/-!
# Reduction of the remaining smoothing input to one-shot blurring

`IIDBlurring` supplies `BlurringBound`, a separability-preserving channel
with a positive-part defect bound for each initial smoothing witness. The
channel may include the initial permutation twirl. This is the operational
content required through Grinko–Lami (S47), with the maximally mixed reference,
for which (S48) costs nothing.

Given this input, channel monotonicity gives (S49), normalized filtering gives
(S50), and the testing argument supplies the required consequence of (S33).
-/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open QIT Matrix

namespace Decoupling.Converse

noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Transfer a positive-part defect through an operator majorant of the input
state. The two independent costs add in the base-two exponent. -/
theorem channel_positive_defect_of_majorant {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (Φ : Channel X Y) (α : State Y) (ξ σ : State X)
    {l r : ℝ} (h : ξ.matrix ≤ (2 ^ l : ℝ) • σ.matrix) :
    ((α.matrix - (2 ^ (l + r) : ℝ) • (Φ.applyState σ).matrix)⁺).trace.re ≤
      ((α.matrix - (2 ^ r : ℝ) • (Φ.applyState ξ).matrix)⁺).trace.re := by
  have hΦ : Φ.map ξ.matrix ≤ Φ.map ((2 ^ l : ℝ) • σ.matrix) := by
    rw [Matrix.le_iff, ← map_sub]
    exact MatrixMap.isCompletelyPositive_mapsPositive Φ.map Φ.completelyPositive _
      (Matrix.le_iff.mp h)
  rw [LinearMap.map_smul_of_tower] at hΦ
  refine trace_posPart_mono
    (α.pos.isHermitian.sub ((Φ.applyState σ).pos.isHermitian.smul (star_trivial _)))
    (α.pos.isHermitian.sub ((Φ.applyState ξ).pos.isHermitian.smul (star_trivial _))) ?_
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_comm, mul_smul]
  exact sub_le_sub_left (smul_le_smul_of_nonneg_left hΦ (by positivity)) _

/-- The channel estimate needed from (S47) at fixed dimension and uniform constant.
No assertion about the existence of this channel is assumed elsewhere in this file. -/
def BlurringBound (d : ℕ) (K : ℝ) : Prop :=
  ∀ (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)), dimAB a b = d → ∀ j : ℕ, smoothingThreshold d ≤ j →
      ∀ ξ : State (Prod (TensorPower a j) (TensorPower b j)),
        ξ.purifiedDistance (ρ.tensorPowerBipartite j) ≤ Real.sqrt (1 - etaOf d) →
          ∃ Φ : Channel (Prod (TensorPower a j) (TensorPower b j))
              (Prod (TensorPower a j) (TensorPower b j)),
            (∀ σ, IsSeparable σ → IsSeparable (Φ.applyState σ)) ∧
            (((ρ.tensorPowerBipartite j).matrix -
              (2 ^ (K * Real.sqrt ((j : ℝ) * Real.logb 2 (1 / etaOf d))) : ℝ) •
                (Φ.applyState ξ).matrix)⁺).trace.re ≤ 2 * etaOf d

/-- (S47) implies (S34), including singular and one-dimensional systems. -/
theorem smoothingEstimate_S34_of_blurring {d : ℕ} {K : ℝ} (hblur : BlurringBound d K)
    (ρ : State (Prod a b)) (hd : dimAB a b = d) (j : ℕ) (hj : smoothingThreshold d ≤ j) :
    smoothingExponent a b ρ j (Real.sqrt (2 * etaOf d)) ≤
      smoothingExponent a b ρ j (Real.sqrt (1 - etaOf d)) +
        K * Real.sqrt ((j : ℝ) * Real.logb 2 (1 / etaOf d)) +
        Real.logb 2 (1 / (1 - 2 * etaOf d)) := by
  have ha : Nonempty a := Nonempty.map Prod.fst (State.nonempty ρ)
  have hb : Nonempty b := Nonempty.map Prod.snd (State.nonempty ρ)
  obtain ⟨ξ, σ, l, hσ, hle, hξ, hl⟩ :=
    exists_smoothingExponent_eq a b ρ j (Real.sqrt_nonneg (1 - etaOf d))
  obtain ⟨Φ, hsep, hdef⟩ := hblur a b ρ hd j hj ξ hξ
  have hδ : 2 * etaOf d < 1 := by
    have hn : 2 ≤ (d ^ 2 + 2) ^ 2 := by nlinarith
    have hh : (2 : ℝ) ^ 2 ≤ 2 ^ ((d ^ 2 + 2) ^ 2 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) hn
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 2 ^ 2) hh
    unfold etaOf
    norm_num at hinv
    linarith
  rw [hl]
  exact smoothingExponent_le_of_positive_defect ρ j _ (hsep σ hσ) hδ
    ((channel_positive_defect_of_majorant Φ (ρ.tensorPowerBipartite j) ξ σ hle).trans hdef)

/-- Construct the complete input to the converse from the blurring bound alone. -/
def glSmoothingEstimate_of_blurring {d : ℕ} (K : ℝ) (hK : 0 ≤ K) (hblur : BlurringBound d K) :
    GLSmoothingEstimate d :=
  glSmoothingEstimate_of_S34 K hK
    (fun _ _ _ _ _ _ ρ hd j hj ↦ smoothingEstimate_S34_of_blurring hblur ρ hd j hj)

end

end Decoupling.Converse
