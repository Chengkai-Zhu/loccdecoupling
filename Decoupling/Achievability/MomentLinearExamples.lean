import Decoupling.Achievability.MomentLinear

open Decoupling.Achievability

example {r : ℕ} (s h : ℕ) (D : Mat r) (C : PolarControl r)
    (v : Fin r → UnitVec r) (hv : (∑ i, projMat (v i).1) = 1) :
    (∑ i, JvMat r (s+h) s D C (v i)) = (h:ℂ) • 1 := by
  obtain ⟨L, hL, hJ⟩ := exists_momentMap s h D C
  simp_rw [← hJ]
  rw [← map_sum, hv, hL]

#print axioms Decoupling.Achievability.Moment.exists_polyMap
#print axioms Decoupling.Achievability.exists_momentMap
