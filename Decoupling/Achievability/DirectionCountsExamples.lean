import Decoupling.Achievability.DirectionCounts

/-! Checks for compatible counts, including perfectly correlated outcomes. -/

namespace Decoupling.Achievability

example : directionMass (n := 1) (s := 1)
    (fun i j => if i = j then (1:ℝ)/2 else 0) 0 = 1 := by
  simp only [directionMass, Fin.sum_univ_succ]
  norm_num

example (p : ℝ) (t : ℝ) :
    (∑ i : Fin 1, Decoupling.Flagged.binomialWeight 0 p i * Real.exp (t * i)) = 1 := by
  simpa only [pow_zero] using binomial_mgf 0 p t

#print axioms binomial_mgf
#print axioms bernoulli_mgf_le
#print axioms binomial_tilt_bound
#print axioms direction_counts_bound

end Decoupling.Achievability
