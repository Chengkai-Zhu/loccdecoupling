import Decoupling.Achievability.DirectionJoint

/-! A real-valued test restricted to a fixed retained count. -/

namespace Decoupling.Achievability

example {s n : ℕ} {w : ℤ → Fin (s+1) → ℝ} (hw : ∀ k j, 0 ≤ w k j)
    (hfull : ∑ j, ∑ k ∈ Finset.Icc (-(s:ℤ)) n, w k j = 1)
    (hstrip : ∑ i : Fin (n+1), ∑ j : Fin (s+1), w ((i:ℤ)-j) j = 1)
    (j : Fin (s+1)) :
    ∑ i : Fin (n+1), w ((i:ℤ)-j) j = ∑ k ∈ Finset.Icc (-(s:ℤ)) n, w k j :=
  shift_count_eq hw hfull hstrip j (fun k => hw k j) (fun _ => le_rfl)

#print axioms omegaMat_pos
#print axioms bidegMatHS_pos
#print axioms jointWeight_nonneg
#print axioms jointWeight_J
#print axioms jointWeight_K
#print axioms total_count_effect
#print axioms jointWeight_N
#print axioms jointWeight_sum
#print axioms shift_count_eq

end Decoupling.Achievability
