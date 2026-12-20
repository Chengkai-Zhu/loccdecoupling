import Decoupling.Achievability.Direction

/-! Specialization to the canonical polar control. -/

open QIT MeasureTheory Decoupling.Flagged

namespace Decoupling.Achievability

example {r s h : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h)
    (ρ : State (Fin r)) (hp : 0 < stateLeastEigenvalue ρ (by omega))
    (v : UnitVec r) (w : Fin (s+h+1) → Fin (s+1) → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hN : ∀ i, (∑ j, w i j) = binomialWeight (s+h) (pv (psdSqrt ρ.matrix) v.1) i)
    (hK : ∀ j, (∑ i, w i j) = ∫ A, binomialWeight s
      (pvX (psdSqrt ρ.matrix) (sphereControl_polarControl r) v.1 A) j
      ∂packetMeasure (s+h) (psdSqrt ρ.matrix)) :
    directionMass w (stateLeastEigenvalue ρ (by omega) / 2 * h) ≤
      (1 + 2^(r*r - 1)) * directionRate (stateLeastEigenvalue ρ (by omega)) h (s+h) :=
  direction_bound (by omega) (by omega) rfl ρ hp (sphereControl_polarControl r) v hw hN hK

#print axioms pvX_sub_pv_le
#print axioms pv_bounds
#print axioms pvX_bounds
#print axioms measurable_pvX
#print axioms integrable_packet_exp
#print axioms direction_bound

end Decoupling.Achievability
