import Decoupling.Representation.WeylShuffle

/-! Boundary and low-rank checks of the Weyl bound. -/

namespace Decoupling.Representation

example (n : ℕ) (p : DominantWeight 1 n) : Module.finrank ℂ (WeylSpace p) = 1 :=
  le_antisymm (by simpa using weyl_dimension_le p) (weyl_dimension_pos p)

example (n : ℕ) (p : DominantWeight 2 n) : Module.finrank ℂ (WeylSpace p) ≤ n + 1 := by
  simpa using weyl_dimension_le p

example (n : ℕ) (Y : BoundedYoungDiagram 3 n) :
    Module.finrank ℂ (DiagramMultiplicity Y) ≤ (n + 1) ^ 3 :=
  (diagramMultiplicity_bounds Y).2

example (r : ℕ) (Y : BoundedYoungDiagram r 0) :
    Module.finrank ℂ (DiagramMultiplicity Y) = 1 := by
  obtain ⟨h₁,h₂⟩ := diagramMultiplicity_bounds Y
  exact le_antisymm (by simpa using h₂) h₁

example (n : ℕ) :
    Real.logb 2 (Fintype.card (BoundedYoungDiagram 2 n) : ℝ) +
      2 * (⨆ Y : BoundedYoungDiagram 2 n,
        Real.logb 2 (Module.finrank ℂ (DiagramMultiplicity Y) : ℝ)) ≤
      3 * Real.logb 2 ((n : ℝ) + 1) := by
  convert shuffle_dimension_log_le 2 n (by decide) using 2
  norm_num

#print axioms weyl_irreducible
#print axioms upper_mulVec_polytabloid_weight
#print axioms lower_orbit_finrank_le
#print axioms polynomial_zero_of_lower_upper
#print axioms range_weylEvaluation
#print axioms weyl_dimension_le
#print axioms diagramMultiplicity_bounds
#print axioms shuffle_dimension_log_le

end Decoupling.Representation
