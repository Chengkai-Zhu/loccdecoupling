/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Decoupling.Achievability.DirectionJoint

/-!
# Lemma `sm:lem:direction` in the actual controlled state

The joint distribution is constructed on the occupied register and the
bare retained sites. The proof first identifies the mass on the strip
`0 ≤ J + K ≤ n`, then applies the estimate on compatible counts.
-/

open scoped MatrixOrder ComplexOrder Matrix
open QIT QIT.TensorPower Decoupling.Flagged Decoupling.Representation MeasureTheory

namespace Decoupling.Achievability

noncomputable section

variable {r s h : ℕ} {R : Type} [Fintype R] [DecidableEq R]

/-- The occupied-register marginal of the controlled state. -/
def omegaRegister (h : ℕ) (D : Mat r) (C : PolarControl r) (ω : State (Word r s × R)) :
    CMatrix (EIndex r (s+h) s D C) :=
  partialTraceB (partialTraceB (omegaMat r s h D C ω))

theorem omegaRegister_pos (h : ℕ) (D : Mat r) (C : PolarControl r) (ω : State (Word r s × R)) :
    (omegaRegister h D C ω).PosSemidef :=
  partialTraceB_posSemidef (partialTraceB_posSemidef (omegaMat_pos h D C ω))

theorem omegaRegister_trace (hr : 2 ≤ r) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (D : Mat r) (hD : D.PosSemidef) (htr : (D * D).trace = 1) (C : PolarControl r)
    (ω : State (Word r s × R)) (hω : ω.marginalA.matrix = tensorPowMatrixPi (D * D) s) :
    (omegaRegister h D C ω).trace = 1 := by
  rw [omegaRegister, partialTraceB_trace, partialTraceB_trace, ← partialTraceA_trace,
    traceEXs_eq_omegaR hr hh hs D hD htr C ω hω, ω.marginalB.trace_eq_one]

/-- Joint law of the total and retained counts. -/
def directionLaw (h : ℕ) (D : Mat r) (C : PolarControl r) (ω : State (Word r s × R))
    (v : UnitVec r) (i : Fin (s+h+1)) (j : Fin (s+1)) : ℝ :=
  jointWeight h D C ω v ((i:ℤ)-j) j

/-- The two binomial marginals and the threshold identity hold
simultaneously for the same joint law. -/
theorem directionLaw_spec (hr : 2 ≤ r) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (D : Mat r) (hD : D.PosSemidef) (htr : (D * D).trace = 1) (C : PolarControl r)
    (ω : State (Word r s × R)) (hω : ω.marginalA.matrix = tensorPowMatrixPi (D * D) s)
    (v : UnitVec r) :
    let w := directionLaw h D C ω v
    (∀ i j, 0 ≤ w i j) ∧
    (∀ i, ∑ j, w i j = binomialWeight (s+h) (pv D v.1) i) ∧
    (∀ j, ∑ i, w i j = ∫ A, binomialWeight s (pvX D C v.1 A) j ∂packetMeasure (s+h) D) ∧
    (∀ b : ℝ, (omegaRegister h D C ω * genProjE_le r (s+h) s D C v b).trace.re =
      directionMass w b) := by
  let q := jointWeight h D C ω v
  let w := directionLaw h D C ω v
  have hq := jointWeight_nonneg h D C ω v
  have hN (i : Fin (s+h+1)) : ∑ j, w i j = binomialWeight (s+h) (pv D v.1) i :=
    jointWeight_N hr hh hs D hD htr C ω hω v i
  have hw : ∑ i, ∑ j, w i j = 1 := by
    simp_rw [hN]
    exact sum_binomialWeight _ _
  have he := fun j => @shift_count_eq s (s+h) q hq
    (jointWeight_sum hr hh hs D hD htr C ω hω v) hw j
  refine ⟨fun i j => hq _ j, hN, ?_, ?_⟩
  · intro j
    refine (he j (f := fun k => q k j) (fun k => hq k j) (fun _ => le_rfl)).trans ?_
    unfold q
    rw [jointWeight_K, retained_marginal (by omega) D hD htr C ω hω v, Complex.ofReal_re]
  · intro b
    rw [genProjE_le, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    unfold omegaRegister
    simp_rw [← jointWeight_J]
    rw [Finset.sum_comm, directionMass, Finset.sum_comm (f := fun (i : Fin (s+h+1))
      (j : Fin (s+1)) => if (i:ℝ) - j ≤ b then directionLaw h D C ω v i j else 0)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_filter]
    have H := he j (f := fun k => if (k:ℝ) ≤ b then q k j else 0)
      (fun k => by split; exact hq k j; exact le_rfl)
      (fun k => by split; exact le_rfl; exact hq k j)
    simpa only [Int.cast_sub, Int.cast_natCast, q, directionLaw] using H.symm

/-- Lemma `sm:lem:direction`. For every input extension and direction,
the occupied-register probability satisfies the uniform exponential bound. -/
theorem direction_controlled (hr : 2 ≤ r) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (ρ : State (Fin r)) (hp : 0 < stateLeastEigenvalue ρ (by omega))
    (C : PolarControl r) (ω : State (Word r s × R))
    (hω : ω.marginalA.matrix = tensorPowMatrixPi ρ.matrix s) (v : UnitVec r) :
    let p := stateLeastEigenvalue ρ (by omega)
    let D := psdSqrt ρ.matrix
    (omegaRegister h D C ω * genProjE_le r (s+h) s D C v (p/2*h)).trace.re ≤
      (1 + 2^(r*r - 1)) * directionRate p h (s+h) := by
  have hD := psdSqrt_mul_self_of_posSemidef ρ.pos
  obtain ⟨hw,hN,hK,hJ⟩ := directionLaw_spec hr hh hs _ (psdSqrt_pos ρ.matrix)
    (by rw [hD, ρ.trace_eq_one]) C ω (by rw [hD, hω]) v
  dsimp only
  rw [hJ]
  exact direction_bound (by omega) (by omega) rfl ρ hp C v hw hN hK

end

end Decoupling.Achievability
