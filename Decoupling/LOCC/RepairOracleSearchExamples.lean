import Decoupling.LOCC.RepairOracleSearch

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

open RepairGrover
example {n : ℕ} (hn : 0 < n) (P : CMatrix (a × b)) (hp : P.IsHermitian) (hi : P * P = P) :
    ∃ C : Channel (TensorPower a n × TensorPower b n)
        ((Option (Fin n) × TensorPower a n) × TensorPower b n),
      BellRealizable (iterations n 1 * repairOracleBudget b n) C ∧
      ∀ ρ σ : State (a × b), P * ρ.matrix = ρ.matrix → P * σ.matrix = 0 →
      ∀ (x : Fin n → Fin 2), (repairMarked x).card = 1 → ∀ i j,
        oracleBlock (C.map (reliabilityString ρ σ n x).matrix) i j =
          rankOneMatrix (markedAmp (repairMarked x) 1) i j • (reliabilityString ρ σ n x).matrix :=
  repairOracle_search Nat.one_pos hn hp hi
#print axioms RepairGrover.Uses.initialize
#print axioms RepairGrover.Uses.strings
#print axioms repairOracle_search
end
end Decoupling.LOCC
