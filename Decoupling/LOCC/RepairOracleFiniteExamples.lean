import Decoupling.LOCC.RepairOracleFinite

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    ∃ L : ℕ, 0 < L ∧ ∀ ρ σ : State (a × b), ρ.matrix * σ.matrix = 0 →
      ∀ p : unitInterval, (p:ℝ) ≤ repairTailDelta L → ∀ M : ℕ, 0 < M →
      let j := repairTailIndex L M
      ConversionStep (⌈(1/100 : ℝ)*M⌉₊ + repairTailQ L j * repairTeleportationCost a b)
        ((1/2 : ℝ)^j) ((convexMix p p.2.1 p.2.2 ρ σ).tensorPowerBipartite M)
          (ρ.tensorPowerBipartite M) :=
  oracleRepair_finite a b _ (by norm_num)
#print axioms oracleRepair_finite
end
end Decoupling.LOCC
