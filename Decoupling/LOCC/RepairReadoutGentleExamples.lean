import Decoupling.LOCC.RepairReadoutGentle

/-! Normalization of the good label mass and the vanishing-error limit. -/

open QIT Matrix Filter Decoupling.LOCC
open scoped Topology

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (P : CMatrix (a × b)) (hp : P.IsHermitian) (hi : P * P = P)
    (ω : State (a × b)) (n : ℕ) :
    (∑ x : Fin n → Fin 2, (repairPattern P x * (ω.tensorPowerBipartite n).matrix).trace.re) = 1 := by
  rw [← repairGoodProjection_trace, repairGoodProjection_univ P hp hi,
    one_mul, State.trace_eq_one, Complex.one_re]

example (P : CMatrix (a × b)) (hp : P.IsHermitian) (hi : P * P = P)
    (ω : State (a × b)) (n : ℕ) :
    (∑ x : Fin n → Fin 2, ∏ i, if x i = 1 then ((1-P)*ω.matrix).trace.re
      else (P*ω.matrix).trace.re) = 1 := by
  simp_rw [← repairPattern_trace_iid P hp ω]
  rw [← repairGoodProjection_trace, repairGoodProjection_univ P hp hi,
    one_mul, State.trace_eq_one, Complex.one_re]

example {δ : ℕ → ℝ} (h : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n ↦ 2 * Real.sqrt (δ n) + δ n) atTop (𝓝 0) := by
  simpa using (h.sqrt.const_mul 2).add h

#print axioms repairPattern_mul_of_ne
#print axioms repairGoodProjection_star
#print axioms repairPattern_mul_good
#print axioms repairGoodProjection_idempotent
#print axioms repairGoodProjection_pos
#print axioms repairGoodProjection_trace
#print axioms repairPattern_trace_iid
#print axioms repairGoodProjection_univ
#print axioms iidContinuation_omitted
#print axioms iidContinuation_gentle
#print axioms iidReadoutAt_of_good
