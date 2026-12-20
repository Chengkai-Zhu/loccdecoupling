/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Decoupling.Achievability.DirectionControlled
import Decoupling.Achievability.Tail
import Decoupling.Representation.OccupiedDecoder

/-!
# Failure tail in the actual controlled state

The only inputs beyond those of `direction_controlled` concern detection of
inadmissible blocks. No marginal, characteristic function or joint law has
to be supplied by the caller.
-/

open scoped MatrixOrder ComplexOrder Matrix Matrix.Norms.L2Operator
open QIT QIT.TensorPower Decoupling.Representation MeasureTheory

namespace Decoupling.Achievability

noncomputable section

variable {r s h : ℕ} {R : Type} [Fintype R] [DecidableEq R]

/-- The average low-generator effect in the occupied space. -/
def tailAverage (s h : ℕ) (D : Mat r) (C : PolarControl r) (a : ℝ) :
    CMatrix (EIndex r (s+h) s D C) :=
  ∫ v, genProjE_le r (s+h) s D C v (a*h) ∂haarVec r

/-- From the operator detection inequality to the actual failure probability. -/
theorem tail_controlled_of_detect (hr : 2 ≤ r) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (ρ : State (Fin r)) (hp : 0 < stateLeastEigenvalue ρ (by omega))
    (C : PolarControl r) (ω : State (Word r s × R))
    (hω : ω.marginalA.matrix = tensorPowMatrixPi ρ.matrix s)
    (P : CMatrix (EIndex r (s+h) s (psdSqrt ρ.matrix) C))
    (hdetect : let p := stateLeastEigenvalue ρ (by omega)
               ((1/2)*(p/4)^(r-1)) • P ≤ tailAverage s h (psdSqrt ρ.matrix) C (p/2)) :
    let p := stateLeastEigenvalue ρ (by omega)
    (omegaRegister h (psdSqrt ρ.matrix) C ω * P).trace.re ≤
      ((1 + 2^(r*r - 1)) / ((1/2)*(p/4)^(r-1))) * directionRate p h (s+h) := by
  let D := psdSqrt ρ.matrix
  let p := stateLeastEigenvalue ρ (by omega)
  let c := (1/2)*(p/4)^(r-1)
  let T := fun v => genProjE_le r (s+h) s D C v (p/2*h)
  have hc : 0 < c := by unfold c p; positivity
  have hD := psdSqrt_mul_self_of_posSemidef ρ.pos
  let σ : State (EIndex r (s+h) s D C) :=
    ⟨omegaRegister h D C ω, omegaRegister_pos h D C ω,
      omegaRegister_trace hr hh hs D (psdSqrt_pos _) (by unfold D; rw [hD, ρ.trace_eq_one])
        C ω (by unfold D; rw [hD, hω])⟩
  change c • P ≤ ∫ v, T v ∂haarVec r at hdetect
  dsimp only
  rw [div_mul_eq_mul_div]
  by_cases hT : Integrable T (haarVec r)
  · exact tail_trace_bound (by omega) σ P T hT hc hdetect
      (direction_controlled hr hh hs ρ hp C ω hω)
  · rw [integral_undef hT] at hdetect
    have hP := (smul_le_smul_iff_of_pos_left hc).mp (show c • P ≤ c • 0 by
      rw [smul_zero]; exact hdetect)
    have hz := trace_mul_posSemidef_re_nonneg σ.pos (Matrix.le_iff.mp hP)
    rw [zero_sub, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re, neg_nonneg] at hz
    exact hz.trans (div_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) hc.le)

/-- Controlled-state version of Lemma `sm:lem:tail` from the decomposition
of the Haar average into the bad blocks and the positive residual term. -/
theorem tail_controlled_of_schur {ι : Type} [Fintype ι]
    (hr : 2 ≤ r) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (ρ : State (Fin r)) (hp : 0 < stateLeastEigenvalue ρ (by omega))
    (C : PolarControl r) (ω : State (Word r s × R))
    (hω : ω.marginalA.matrix = tensorPowMatrixPi ρ.matrix s)
    (W : ι → TailWitness hr (s+h) s h)
    (P : ι → CMatrix (EIndex r (s+h) s (psdSqrt ρ.matrix) C))
    (hP : ∀ i, 0 ≤ P i) {G : CMatrix (EIndex r (s+h) s (psdSqrt ρ.matrix) C)} (hG : 0 ≤ G)
    (hSchur : let a := stateLeastEigenvalue ρ (by omega)/2
              tailAverage s h (psdSqrt ρ.matrix) C a =
                G + ∑ i, (∫ v, (W i).detect a v ∂haarVec r) • P i) :
    let p := stateLeastEigenvalue ρ (by omega)
    (omegaRegister h (psdSqrt ρ.matrix) C ω * ∑ i, P i).trace.re ≤
      ((1 + 2^(r*r - 1)) / ((1/2)*(p/4)^(r-1))) * directionRate p h (s+h) := by
  refine tail_controlled_of_detect hr hh hs ρ hp C ω hω _ ?_
  have hr' : 0 < r := by omega
  let p := stateLeastEigenvalue ρ hr'
  have hpr : (r:ℝ) * (p/2) ≤ 1 := by
    have hle := p_le_one_div_r hr' (psdSqrt ρ.matrix) (psdSqrt_pos _)
      (by rw [psdSqrt_mul_self_of_posSemidef ρ.pos, ρ.trace_eq_one]) p hp
      (sqrt_smul_one_le_psdSqrt_state_matrix ρ hr' hp)
    rw [le_div_iff₀ (by positivity)] at hle
    nlinarith
  have hd := tail_detect W (by positivity) hpr P hP
    (fun v => genProjE_le r (s+h) s (psdSqrt ρ.matrix) C v (p/2*h)) hG hSchur
  rw [show p/2/2 = p/4 by ring] at hd
  exact hd

/-- Interface for the remaining representation theory. The blocks resolve
the actual failure subspace of the maximal intertwining decoder. The scalar
Haar coefficients are determined by the highest-weight witnesses.
This data does not depend on the retained state or its reference. -/
structure OccupiedTailBlocks (hr : 2 ≤ r) (s h : ℕ) (D : Mat r) (C : PolarControl r)
    (a : ℝ) (ι : Type) [Fintype ι] where
  witness : ι → TailWitness hr (s+h) s h
  block : ι → CMatrix (EIndex r (s+h) s D C)
  nonneg : ∀ i, 0 ≤ block i
  resolution : ∑ i, block i = 1 - occupiedProjection s h D C
  good : CMatrix (EIndex r (s+h) s D C)
  good_nonneg : 0 ≤ good
  schur : tailAverage s h D C a =
    good + ∑ i, (∫ v, (witness i).detect a v ∂haarVec r) • block i

/-- Explicit failure prefactor, independent of both sample sizes. -/
def tailPrefactor (r : ℕ) (p : ℝ) : ℝ := (1 + 2^(r*r - 1)) / ((1/2)*(p/4)^(r-1))

theorem tailPrefactor_pos (r : ℕ) {p : ℝ} (hp : 0 < p) : 0 < tailPrefactor r p := by
  unfold tailPrefactor
  positivity

/-- The actual failure probability of the occupied-register decoder. -/
theorem tail_controlled {ι : Type} [Fintype ι]
    (hr : 2 ≤ r) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (ρ : State (Fin r)) (hp : 0 < stateLeastEigenvalue ρ (by omega))
    (C : PolarControl r) (ω : State (Word r s × R))
    (hω : ω.marginalA.matrix = tensorPowMatrixPi ρ.matrix s)
    (B : OccupiedTailBlocks hr s h (psdSqrt ρ.matrix) C (stateLeastEigenvalue ρ (by omega)/2) ι) :
    let p := stateLeastEigenvalue ρ (by omega)
    occupiedFailure h (psdSqrt ρ.matrix) C ω ≤
      tailPrefactor r p * directionRate p h (s+h) := by
  have he := tail_controlled_of_schur hr hh hs ρ hp C ω hω B.witness B.block B.nonneg
    B.good_nonneg B.schur
  rw [B.resolution] at he
  exact he

end

end Decoupling.Achievability
