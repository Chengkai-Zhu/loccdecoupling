import Decoupling.Converse.IIDBlurring

open QIT Matrix
open scoped ComplexOrder MatrixOrder

namespace Decoupling.Converse

-- S33 holds at zero copies and has no additive loss.
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (a × b)) (d : ℕ) :
    smoothingExponent a b ρ 0 (Real.sqrt (1 - etaOf d)) ≤
      -Real.logb 2 (dualTestingValue a b ρ 0 (etaOf d)) :=
  smoothingEstimate_S33 d a b ρ 0

-- The fixed dimension is chosen before the state and the block length.
example (d : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ BlurringBound d K :=
  exists_blurringBound d

example (d : ℕ) {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (a × b)) (hd : dimAB a b = d) (j : ℕ) (hj : smoothingThreshold d ≤ j) :
    smoothingExponent a b ρ j (Real.sqrt (2 * etaOf d)) ≤
      smoothingExponent a b ρ j (Real.sqrt (1 - etaOf d)) +
        (iidSmoothingEstimate d).K * Real.sqrt ((j : ℝ) * Real.logb 2 (1 / etaOf d)) +
        Real.logb 2 (1 / (1 - 2 * etaOf d)) :=
  (iidSmoothingEstimate d).eqS34 a b ρ hd j hj

#print axioms exists_iid_site
#print axioms exists_iid_blurring
#print axioms exists_blurringBound
#print axioms iidSmoothingEstimate

end Decoupling.Converse
