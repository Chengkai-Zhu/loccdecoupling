import Decoupling.LOCC.FlaggedDistillation

/-! # Regression suite for `Decoupling.LOCC.FlaggedDistillation` -/

open scoped BigOperators ComplexOrder MatrixOrder ENNReal Topology unitInterval

open Filter QIT

namespace Decoupling.LOCC

noncomputable section

private def pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-! ## Concrete small-`n` flag-measurement laws -/

/-- For `n = 2` at `p = 1/2`, the count `0` has probability `(1/2)^2`. -/
example :
    ((flaggedCountPOVM 2).prob ((flaggedQutritState pHalf).tensorPower 2)
      (some ⟨0, by omega⟩) : ℝ) = (1 / 2 : ℝ) ^ 2 := by
  rw [flaggedCountPOVM_prob_some]
  norm_num [pHalf, Decoupling.Flagged.binomialWeight]

/-- For `n = 2` at `p = 1/2`, the count `1` has probability `2 * (1/2)^2`. -/
example :
    ((flaggedCountPOVM 2).prob ((flaggedQutritState pHalf).tensorPower 2)
      (some ⟨1, by omega⟩) : ℝ) = 2 * (1 / 2 : ℝ) ^ 2 := by
  rw [flaggedCountPOVM_prob_some]
  norm_num [pHalf, Decoupling.Flagged.binomialWeight]

/-- For `n = 2` at `p = 1/2`, the count `2` has probability `(1/2)^2`. -/
example :
    ((flaggedCountPOVM 2).prob ((flaggedQutritState pHalf).tensorPower 2)
      (some ⟨2, by omega⟩) : ℝ) = (1 / 2 : ℝ) ^ 2 := by
  rw [flaggedCountPOVM_prob_some]
  norm_num [pHalf, Decoupling.Flagged.binomialWeight]

/-- See `bellFlagCount_complementFlags`. -/
example (n : ℕ) (x : Fin n → Fin 2) :
    bellFlagCount (complementFlags n x) = n - bellFlagCount x :=
  bellFlagCount_complementFlags n x

/-- See `flaggedWeight_complementFlags`. -/
example (p : unitInterval) (n : ℕ) (x : Fin n → Fin 2) :
    flaggedWeight (oneMinusUnitInterval p) (complementFlags n x) = flaggedWeight p x :=
  flaggedWeight_complementFlags p n x

/-- See `sum_flaggedWeight_lt_count` at `n = 2`, `q = 1`, `p = 1/2`. -/
example :
    (∑ z : Fin 2 → Fin 2, if bellFlagCount z < 1 then flaggedWeight pHalf z else 0) =
      flaggedTailWeight (oneMinusUnitInterval pHalf) 2 1 :=
  sum_flaggedWeight_lt_count pHalf 2 1 (by norm_num)

/-- See `flaggedTailWeight_floor_bound`. -/
example (p : unitInterval) {b : ℝ} (hb0 : 0 ≤ b) (hbp : b < (p : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      flaggedTailWeight (oneMinusUnitInterval p) n
          (n - Nat.floor ((n : ℝ) * b)) ≤
        (((p : ℝ) - b)⁻¹ * ((p : ℝ) - b)⁻¹) * (1 / (n : ℝ)) :=
  flaggedTailWeight_floor_bound p hb0 hbp

/-! ## Distillation API -/

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget q : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget))
      (BellHalf q) (BellHalf q))
    (ρ : State (Prod a b)) :
    0 ≤ distillError budget q P ρ :=
  distillError_nonneg budget q P ρ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget q : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget))
      (BellHalf q) (BellHalf q))
    (ρ : State (Prod a b)) :
    distillError budget q P ρ ≤ 2 :=
  distillError_le_two budget q P ρ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {r r' : ℝ≥0∞} (hrr' : r ≤ r')
    (h : achievableDistillRate ρ r') : achievableDistillRate ρ r :=
  achievableDistillRate_mono hrr' h

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {r : ℝ≥0∞} (h : achievableDistillRate ρ r) :
    r ≤ distillableEntanglement ρ :=
  le_distillableEntanglement h

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {q : ℝ≥0∞}
    (h : ∀ r : ℝ≥0∞, achievableDistillRate ρ r → r ≤ q) :
    distillableEntanglement ρ ≤ q :=
  distillableEntanglement_le_of_forall h

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {q : ℕ → ℕ}
    {P : ∀ n : ℕ, MultiRoundLOCC
      (Prod (TensorPower a n) (BellHalf 0))
      (Prod (TensorPower b n) (BellHalf 0))
      (BellHalf (q n)) (BellHalf (q n))}
    (herr : Tendsto (fun n : ℕ => distillError 0 (q n) (P n) (ρ.tensorPowerBipartite n))
      atTop (𝓝 0))
    {r : ℝ} (hr0 : 0 ≤ r)
    (hrate : ∀ᶠ n : ℕ in atTop, r * (n : ℝ) ≤ (q n : ℝ)) :
    ENNReal.ofReal r ≤ distillableEntanglement ρ :=
  le_distillableEntanglement_ofReal herr hr0 hrate

example (h : DistillableLeEntanglementCost) {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) :
    distillableEntanglement ρ ≤ entanglementCost ρ :=
  distillableEntanglement_le_entanglementCost_of h ρ

example (p : unitInterval) :
    ENNReal.ofReal (p : ℝ) ≤ distillableEntanglement (flaggedQutritState p) :=
  distillableEntanglement_flaggedQutritState_ge p

example (h : DistillableLeEntanglementCost) (p : unitInterval) :
    distillableEntanglement (flaggedQutritState p) = ENNReal.ofReal (p : ℝ) :=
  distillableEntanglement_flaggedQutritState_eq h p

example (h : DistillableLeEntanglementCost) (p : unitInterval) :
    entanglementCost (flaggedQutritState p) = ENNReal.ofReal (p : ℝ) :=
  entanglementCost_flaggedQutritState_eq h p

example (h : DistillableLeEntanglementCost) :
    entanglementCost (flaggedQutritState 1) = 1 :=
  entanglementCost_flaggedQutritState_one_eq h

example (p : unitInterval) :
    achievableDistillRate (flaggedQutritState p) (ENNReal.ofReal (p : ℝ)) ∨
      (p : ℝ) = 0 ∨ ∀ a : ℝ, 0 ≤ a → a < (p : ℝ) →
        achievableDistillRate (flaggedQutritState p) (ENNReal.ofReal a) := by
  by_cases hp : (p : ℝ) = 0
  · exact Or.inr (Or.inl hp)
  · right; right
    intro a ha0 hap
    exact achievableDistillRate_ofReal_flagged p ha0 hap

example (n q : ℕ) :
    (flaggedDistillProtocol n q).WithinBellBudget 0 :=
  flaggedDistillProtocol_withinBellBudget n q

example (p : unitInterval) (n q : ℕ) (hq : q ≤ n) :
    distillError 0 q (flaggedDistillProtocol n q)
        ((flaggedQutritState p).tensorPowerBipartite n) ≤
      2 * flaggedTailWeight (oneMinusUnitInterval p) n (n - q) :=
  distillError_flaggedDistillProtocol_le p n q hq

example (n q : ℕ) (z : Fin n → Fin 2) (hq : q ≤ bellFlagCount z) :
    (distillBranchState n q z).matrix = (bellResource q).matrix :=
  distillBranchState_eq_target_of_le n q z hq

example (n q : ℕ) (z : Fin n → Fin 2) :
    traceNorm ((distillBranchState n q z).matrix - (bellResource q).matrix) ≤ 2 :=
  traceNorm_distillBranchState_sub_target_le_two n q z

/-! ## Axiom audit of the main results -/

#print axioms Decoupling.LOCC.distillError_le_two
#print axioms Decoupling.LOCC.le_distillableEntanglement
#print axioms Decoupling.LOCC.le_distillableEntanglement_ofReal
#print axioms Decoupling.LOCC.distillLeaf_kron_flagged_eq_bellResource
#print axioms Decoupling.LOCC.flaggedDistillProtocol_withinBellBudget
#print axioms Decoupling.LOCC.distillError_flaggedDistillProtocol_le
#print axioms Decoupling.LOCC.achievableDistillRate_ofReal_flagged
#print axioms Decoupling.LOCC.distillableEntanglement_flaggedQutritState_ge
#print axioms Decoupling.LOCC.distillation_flaggedQutritState_eq_of_le_cost
#print axioms Decoupling.LOCC.distillableEntanglement_flaggedQutritState_eq
#print axioms Decoupling.LOCC.entanglementCost_flaggedQutritState_eq
#print axioms Decoupling.LOCC.entanglementCost_flaggedQutritState_one_eq

end

end Decoupling.LOCC
