import Decoupling.LOCC.RepairReadoutQuerySearch

/-! With at most one outstanding bit on either side of a matrix block,
one search on the entire register implements the ideal measurement. -/
open QIT Matrix
namespace Decoupling.LOCC

variable {n k : ℕ} {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {P : CMatrix (a × b)}

example (hn : 0 < n) (hp : P.IsHermitian) (hi : P * P = P) (r : Fin n → Fin 2)
    (F : (Fin n → Fin 2) → Channel (TensorPower a n × TensorPower b n)
      (TensorPower a n × TensorPower b n)) (hF : ∀ s, BellRealizable k (F s)) :
    ∃ G : Channel (TensorPower a n × TensorPower b n) (TensorPower a n × TensorPower b n),
      BellRealizable ((RepairGrover.iterations n 1 * repairOracleBudget b n +
        repairOracleBudget b 1) + k) G ∧
      ∀ (x y : Fin n → Fin 2) (Z : CMatrix (TensorPower a n × TensorPower b n)),
        repairPattern P x * Z = Z → repairPattern P y * Zᴴ = Zᴴ → r ≤ x → r ≤ y →
        (∀ i j, r i ≠ x i → r j ≠ x j → i = j) →
        (∀ i j, r i ≠ y i → r j ≠ y j → i = j) →
        G.map Z = if x = y then (F x).map Z else 0 := by
  obtain ⟨G, hG, h⟩ := readoutSearch hn hp hi hn id r F hF
  refine ⟨G, hG, fun x y Z hx hy hr hs hu hv ↦ ?_⟩
  refine h x y Z _ hx hy hr hs ?_ ?_
  · by_cases hxy : x = y
    · exact Or.inl hxy
    exact Or.inr (ite_eq_right hxy)
  intro s h₁ h₂
  have h₃ : s = x := funext (h₁.2.2 hu)
  have h₄ : s = y := funext (h₂.2.2 hv)
  rw [h₃, ite_eq_left (h₃.symm.trans h₄)]

#print axioms readoutSearch
end Decoupling.LOCC
