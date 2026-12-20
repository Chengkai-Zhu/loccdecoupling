import Decoupling.LOCC.RepairRankWord

/-! Regression checks for the word approximation and the operational witness. -/

open QIT Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

-- The promise can be satisfied with zero projector and exact local approximation.
example {j d : ℕ} (hd : Fintype.card a ≤ 2^d) (x : Fin (1*j) → Fin 2) :
    ∃ T : CMatrix (TensorPower a (1*j) × TensorPower b (1*j)),
      OpRankLE T (2^((0+2)*(1*j)+2*d*j)) ∧
      ‖repairPattern 0 x - T‖ ≤ (1/4:ℝ)^(1*j) :=
  repairPattern_approx (a := a) (b := b) (e := 0) (L := 1) le_rfl 0 0 le_rfl zero_le_one (by norm_num)
    (OpRankLE.zero a b (2^0)) hd x

-- A witness can be taken beyond any prescribed finite threshold.
example (ρ : State (a × b)) {u ε : ℝ}
    (hu : (entanglementCost ρ).toReal < u) (hε : 0 < ε) (N : ℕ) :
    ∃ m : ℕ, N < m ∧ ∃ s : ℕ, (s:ℝ) ≤ u*m ∧
      ∃ τ : State (TensorPower a m × TensorPower b m), schmidtNumber τ ≤ 2^s ∧
        traceNorm (τ.matrix - (ρ.tensorPowerBipartite m).matrix) ≤ ε :=
  ((eventually_gt_atTop N).and (repairRank_eventually ρ hu hε)).exists

#print axioms repairPattern_approx
#print axioms repairRank_eventually

end Decoupling.LOCC
