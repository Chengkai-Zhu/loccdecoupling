import Decoupling.Achievability.TailSchur

/-!
# From weights of the occupied shift to a detection witness

The finite Fourier projections are periodic in the integer index. We use
their probabilities only in the fundamental window [-s,s+h] and extend by
zero outside. Normalization and measurability then follow from the actual
measurement.
-/

open QIT Decoupling.Representation MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Decoupling.Achievability
noncomputable section

variable {r s h : ℕ} {D : Mat r} {C : PolarControl r}

/-- Representation data still required for an individual bad block. -/
structure OccupiedWeightData (hr : 2 ≤ r) (s h : ℕ) (D : Mat r) (C : PolarControl r)
    (σ : State (EIndex r (s+h) s D C)) where
  ν : Fin r → ℤ
  sum : ∑ j, (ν j : ℝ) = h
  minimal : ∀ j, ν ⟨r-1, by omega⟩ ≤ ν j
  negative : ν ⟨r-1, by omega⟩ < 0
  support : ∀ v : UnitVec r, ∀ k ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ),
    k < ν ⟨r-1, by omega⟩ → (σ.matrix * genProjE r (s+h) s D C v k).trace.re = 0
  moment : ∀ v : UnitVec r,
    (∑ k ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ),
      ((k:ℝ) - ν ⟨r-1, by omega⟩) * (σ.matrix * genProjE r (s+h) s D C v k).trace.re) =
      ∑ j, ((ν j:ℝ) - ν ⟨r-1, by omega⟩) * ‖v.1.ofLp j‖^2

variable {hr : 2 ≤ r} {σ : State (EIndex r (s+h) s D C)}

/-- The witness uses the measured distribution, without assumptions on
regularity, positivity, normalization or the weights outside the window. -/
def OccupiedWeightData.witness (B : OccupiedWeightData hr s h D C σ) :
    TailWitness hr (s+h) s h where
  ν := B.ν
  hsum := B.sum
  hmin := B.minimal
  hneg := B.negative
  w v k := if k ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ) then
    (σ.matrix * genProjE r (s+h) s D C v k).trace.re else 0
  hmeas := by
    intro k
    by_cases hk : k ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ)
    · simp only [ite_eq_left hk]
      have hc : Continuous (fun X : CMatrix (EIndex r (s+h) s D C) ↦
          (σ.matrix * X).trace.re) :=
        Complex.continuous_re.comp ((continuous_const (y := σ.matrix)).matrix_mul continuous_id).matrix_trace
      exact hc.measurable.comp (measurable_genProjE (s+h) s D C k)
    · simp only [ite_eq_right hk]
      exact measurable_const
  hpos := by
    intro v k
    split
    · exact trace_mul_posSemidef_re_nonneg σ.pos (genProjE_pos D C v k)
    · exact le_rfl
  hnorm := by
    intro v
    trans ∑ k ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ),
      (σ.matrix * genProjE r (s+h) s D C v k).trace.re
    · exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left hk
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, sum_genProjE,
      Matrix.mul_one, σ.trace_eq_one, Complex.one_re]
  hsupp := by
    intro v k hk
    split
    · exact B.support v k (by assumption) hk
    · rfl
  hmean := by
    intro v
    refine Eq.trans (Finset.sum_congr rfl ?_) (B.moment v)
    exact fun k hk ↦ by rw [ite_eq_left hk]

theorem OccupiedWeightData.witness_eq (B : OccupiedWeightData hr s h D C σ)
    (v : UnitVec r) (k : ℤ) (hk : k ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ)) :
    B.witness.w v k = (σ.matrix * genProjE r (s+h) s D C v k).trace.re :=
  ite_eq_left hk

end
end Decoupling.Achievability
