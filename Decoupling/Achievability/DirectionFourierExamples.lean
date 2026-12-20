import Decoupling.Achievability.DirectionFourier

/-! Checks for both a one-point grid and a grid with a negative endpoint. -/

namespace Decoupling.Achievability

open DirectionFourier

example (p : ℝ) :
    (∑ l ∈ Finset.range 1, phase 1 0 l *
      (1 - (p:ℂ) + (p:ℂ) * Complex.exp (angle 1 l * Complex.I))^0) = 1 := by
  simpa [Flagged.binomialWeight] using binomial_inversion (n := 0) (m := 1) (i := 0)
    (by decide) (by decide) p

example : (∑ k ∈ Finset.Icc (-1:ℤ) 2, phase 4 k 3) = 0 :=
  phase_sum (n := 2) (s := 1) (l := 3) (by decide)

#print axioms phase_sub
#print axioms phase_mul
#print axioms orthogonal
#print axioms binomial_inversion
#print axioms phase_sum
#print axioms genProjE_pos
#print axioms sum_genProjE

end Decoupling.Achievability
