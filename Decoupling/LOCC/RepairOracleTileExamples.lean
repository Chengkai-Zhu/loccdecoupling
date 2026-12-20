import Decoupling.LOCC.RepairOracleTile

open Filter QIT
open scoped Topology
namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  (μ σ : State (a × b))

example {q k : ℕ} {g : ℝ} (hq : 0 < q) (hg : 0 < g) (hk : (k : ℝ) ≤ g * q)
    (h : ConversionStep k 0 (μ.tensorPowerBipartite q) (σ.tensorPowerBipartite q)) :
    MixedRepair μ σ g := by
  refine repairOracleTile μ σ g hg (fun _ ↦ q) (fun _ ↦ k) (fun _ ↦ 0)
    (fun _ ↦ hq) (fun _ ↦ hk) ?_ ?_ (fun _ ↦ h)
  · exact (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop _
  · simp

#print axioms ConversionStep.tileCopies
#print axioms repairOracleTile_finite
#print axioms repairOracleTile

end Decoupling.LOCC
