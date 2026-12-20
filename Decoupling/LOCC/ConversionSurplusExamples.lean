import Decoupling.LOCC.ConversionSurplus

/-! The truncated output may be empty, may coincide with the whole yield,
or may require a nontrivial local discard. -/

open scoped ENNReal Topology
open Filter QIT Decoupling.LOCC

example (q t : ℕ) : (discardSurplus q t).maxBellCost = 0 :=
  discardSurplus_cost q t

example (t : ℕ) :
    (discardSurplus 0 t).realization.applyState (bellResource (0 + t)) = bellResource 0 :=
  discardSurplus_bellResource 0 t

example (q : ℕ) :
    (discardSurplus q 0).realization.applyState (bellResource q) = bellResource q :=
  discardSurplus_bellResource q 0

example :
    (discardSurplus 2 3).realization.applyState (bellResource 5) = bellResource 2 :=
  discardSurplus_bellResource 2 3

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (P : MultiRoundLOCC (a × BellHalf 0) (b × BellHalf 0) (BellHalf 3) (BellHalf 3)) :
    ∃ Q : MultiRoundLOCC (a × BellHalf 0) (b × BellHalf 0) (BellHalf 1) (BellHalf 1),
      Q.maxBellCost ≤ P.maxBellCost ∧
      ∀ ρ : State (a × b), distillError 0 1 Q ρ ≤ distillError 0 3 P ρ :=
  exists_trimmed_distillation (by decide) P

example (ρ : State (a × b)) {m q : ℕ} (hm : 0 < m)
    {d κ r : ℝ} (hd : 0 < d) (hED : ENNReal.ofReal d < distillableEntanglement ρ)
    (hκ : 0 ≤ κ) (hr : 0 < r) (hrate : r < q / ((m : ℝ) + q * κ / d))
    (B : ℕ → ℕ) (hB : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, (B N : ℝ) ≤ (q * κ + ε) * N) :
    ∃ (N : ℕ → ℕ) (P : ∀ l : ℕ, MultiRoundLOCC
        (TensorPower a (distillLength B d (N l)) × BellHalf 0)
        (TensorPower b (distillLength B d (N l)) × BellHalf 0)
        (BellHalf (B (N l))) (BellHalf (B (N l)))),
      Tendsto N atTop atTop ∧
      Tendsto (fun l ↦ distillError 0 (B (N l)) (P l)
        (ρ.tensorPowerBipartite (distillLength B d (N l)))) atTop (𝓝 0) ∧
      ∀ᶠ l in atTop, conversionInputs m B d (N l) ≤ l ∧ r * l ≤ ((q * N l : ℕ) : ℝ) :=
  exists_conversion_schedule_exact ρ hm hd hED hκ hr hrate B hB

#print axioms Decoupling.LOCC.discardSurplus_cost
#print axioms Decoupling.LOCC.discardSurplus_bellResource
#print axioms Decoupling.LOCC.exists_trimmed_distillation
#print axioms Decoupling.LOCC.exists_conversion_schedule_exact
