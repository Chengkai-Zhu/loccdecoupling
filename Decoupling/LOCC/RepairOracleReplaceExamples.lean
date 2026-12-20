import Decoupling.LOCC.RepairOracleReplace

open QIT Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (ρ : State (a × b)) :
    ∃ C : Channel (TensorPower a 2 × TensorPower b 2) (TensorPower a 2 × TensorPower b 2),
      BellRealizable (repairTeleportationCost a b) C ∧
      ∀ σ : State (a × b), C.map (reliabilityString ρ σ 2 ![1,1]).matrix =
        (reliabilityString ρ σ 2 ![1,0]).matrix := by
  obtain ⟨C,hC,he⟩ := repairOracleReplace ρ (1 : Fin 2)
  have h : Function.update (![1,1] : Fin 2 → Fin 2) 1 0 = ![1,0] := by
    funext i
    fin_cases i <;> decide
  exact ⟨C,hC,fun σ ↦ by rw [he,h]⟩

#print axioms Decoupling.LOCC.repairOracleReplace
