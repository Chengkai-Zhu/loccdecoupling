import Decoupling.Achievability.UniversalBudget

/-! The same physical tree supplies the bound on every finite reference. -/

open QIT Decoupling.LOCC Decoupling.Achievability

-- Keep the charged registers when passing back to the original statement.
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (a × b)) : eqFree ρ := by
  obtain ⟨K,C,c,hC,hc,hs⟩ := eqFree_general_budget ρ
  refine ⟨K,C,c,hC,hc,fun n h hh hn ↦ ?_⟩
  obtain ⟨P,_,he,_,_⟩ := hs n h hh hn
  exact ⟨P,he⟩

-- At unequal local dimensions the realization still consumes the indicated
-- physical supply, with one protocol chosen before all reference states.
example (ρ : State (Fin 2 × Fin 3)) :
    ∃ (K : ℕ) (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ n h : ℕ, 1 ≤ h → h ≤ n →
      ∃ P : MultiRoundLOCC (TensorPower (Fin 2) n × BellHalf (K*h))
        (TensorPower (Fin 3) n × BellHalf (K*h))
        (TensorPower (Fin 2) n) (TensorPower (Fin 3) n),
        P.maxBellCost ≤ K*h ∧ BellRealizable (K*h) (effectiveChannel (K*h) P) ∧
        iidOperationalError n (K*h) ρ ≤ C * Real.exp (-c*(h : ℝ)^2/n) ∧
        ∀ (R : Type) [Fintype R] [DecidableEq R]
          (τ : State (R × (TensorPower (Fin 2) n × TensorPower (Fin 3) n))),
          τ.marginalB = ρ.tensorPowerBipartite n →
          extensionError (effectiveChannel (K*h) P) (ρ.tensorPowerBipartite n) τ ≤
            C * Real.exp (-c*(h : ℝ)^2/n) := by
  obtain ⟨K,C,c,hC,hc,hs⟩ := eqFree_general_budget ρ
  refine ⟨K,C,c,hC,hc,fun n h hh hn ↦ ?_⟩
  obtain ⟨P,hP,_,hi,he⟩ := hs n h hh hn
  exact ⟨P,hP,BellRealizable.effective P hP,hi,he⟩

#print axioms eqFree_general_budget
