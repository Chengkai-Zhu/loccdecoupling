import Decoupling.LOCC.RepairGrover

/-! Regression checks for exact search with one extra address. -/

open QIT Matrix
namespace Decoupling.LOCC.RepairGrover

-- A unique marked address is recovered as a basis vector.
example (i : Fin 5) :
    search (by decide : 0 < 1) (by simp : 1 ≤ Fintype.card (Fin 5)) {i} *ᵥ
      (initial (Fin 5) 1 (by decide) (by simp)).amp = Pi.single (some i) 1 :=
  search_singleton _ i

-- For an empty block the phase test fixes any vector, including workspace
-- states other than the prescribed initial vector.
example (v : Option (Fin 8) → ℂ) :
    detect (by decide : 0 < 3) (by simp : 3 ≤ Fintype.card (Fin 8)) ∅ *ᵥ v = v := by
  rw [detect_empty, Matrix.one_mulVec]

#print axioms Decoupling.LOCC.RepairGrover.diffusion
#print axioms Decoupling.LOCC.RepairGrover.diffusion_adjoint
#print axioms Decoupling.LOCC.RepairGrover.diffusion_unitary
#print axioms Decoupling.LOCC.RepairGrover.diffusion_apply
#print axioms Decoupling.LOCC.RepairGrover.diffusion_fixes
#print axioms Decoupling.LOCC.RepairGrover.amplification
#print axioms Decoupling.LOCC.RepairGrover.iterations
#print axioms Decoupling.LOCC.RepairGrover.phaseCost
#print axioms Decoupling.LOCC.RepairGrover.angle
#print axioms Decoupling.LOCC.RepairGrover.amplitude
#print axioms Decoupling.LOCC.RepairGrover.phaseCost_le
#print axioms Decoupling.LOCC.RepairGrover.angle_exact
#print axioms Decoupling.LOCC.RepairGrover.angle_cos_ne
#print axioms Decoupling.LOCC.RepairGrover.amplitude_mass_le
#print axioms Decoupling.LOCC.RepairGrover.initialAmp
#print axioms Decoupling.LOCC.RepairGrover.initial
#print axioms Decoupling.LOCC.RepairGrover.markedAmp
#print axioms Decoupling.LOCC.RepairGrover.sign
#print axioms Decoupling.LOCC.RepairGrover.oracle
#print axioms Decoupling.LOCC.RepairGrover.oracle_adjoint
#print axioms Decoupling.LOCC.RepairGrover.oracle_unitary
#print axioms Decoupling.LOCC.RepairGrover.oracle_empty
#print axioms Decoupling.LOCC.RepairGrover.oracle_marked
#print axioms Decoupling.LOCC.RepairGrover.oracle_initial
#print axioms Decoupling.LOCC.RepairGrover.initial_overlap
#print axioms Decoupling.LOCC.RepairGrover.Uses
#print axioms Decoupling.LOCC.RepairGrover.Uses.unitary
#print axioms Decoupling.LOCC.RepairGrover.Uses.reverse
#print axioms Decoupling.LOCC.RepairGrover.Uses.repeat
#print axioms Decoupling.LOCC.RepairGrover.search
#print axioms Decoupling.LOCC.RepairGrover.detect
#print axioms Decoupling.LOCC.RepairGrover.search_uses
#print axioms Decoupling.LOCC.RepairGrover.detect_uses
#print axioms Decoupling.LOCC.RepairGrover.search_unitary
#print axioms Decoupling.LOCC.RepairGrover.detect_unitary
#print axioms Decoupling.LOCC.RepairGrover.detect_adjoint
#print axioms Decoupling.LOCC.RepairGrover.search_exact
#print axioms Decoupling.LOCC.RepairGrover.search_singleton
#print axioms Decoupling.LOCC.RepairGrover.search_empty
#print axioms Decoupling.LOCC.RepairGrover.detect_empty
#print axioms Decoupling.LOCC.RepairGrover.detect_exact
#print axioms Decoupling.LOCC.RepairGrover.detect_promise

end Decoupling.LOCC.RepairGrover
