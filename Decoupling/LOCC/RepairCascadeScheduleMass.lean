import Decoupling.LOCC.RepairCascadeScheduleWeight
import Decoupling.LOCC.RepairReadoutGentle

/-!
# Mass of the good projection on an arbitrary IID state

No commutation of the single-site state with the projection is needed.
The embeddings may overlap across tests.
-/

open QIT Matrix
open scoped ComplexOrder MatrixOrder

namespace Decoupling.LOCC

variable {f : ℕ → ℕ} {g : ℝ} {a b : Type}
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Trace of the projector accepting every requested subword. -/
theorem cascadeGoodSet_mass (S : RepairCascadeSchedule f g) (i : ℕ) {n t : ℕ}
    (e : Fin t → (Fin (S.m i) ↪ Fin n)) (P : CMatrix (a × b))
    (hP : P.IsHermitian) (hi : P * P = P) (ω : State (a × b))
    (hω : ((1-P) * ω.matrix).trace.re ≤ S.q 0) :
    1 - (t:ℝ) * S.q i ≤
      (repairGoodProjection P (cascadeGoodSet S i e) *
        (ω.tensorPowerBipartite n).matrix).trace.re := by
  let w (x : Fin 2) := if x = 1 then ((1-P) * ω.matrix).trace.re else (P * ω.matrix).trace.re
  have hw (x) : 0 ≤ w x := by
    have hp : P.PosSemidef := by
      have h := Matrix.posSemidef_conjTranspose_mul_self P
      rwa [hP.eq, hi] at h
    have hq : (1-P).PosSemidef := by
      have h := Matrix.posSemidef_conjTranspose_mul_self (1-P)
      rwa [(Matrix.isHermitian_one.sub hP).eq, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_one, hi, sub_self, sub_zero] at h
    unfold w
    split
    · exact trace_mul_posSemidef_re_nonneg hq ω.pos
    · exact trace_mul_posSemidef_re_nonneg hp ω.pos
  have hsum : ∑ j, w j = 1 := by
    rw [Fin.sum_univ_two]
    simp [w, Matrix.sub_mul, ω.trace_eq_one]
  rw [repairGoodProjection_trace]
  simp_rw [repairPattern_trace_iid P hP ω]
  exact cascadeGoodSet_weight S i e w hw hsum (by simpa [w] using hω)

end Decoupling.LOCC
