import Decoupling.LOCC.RepairReadoutQuery

/-! A fixed continuation sees a dephasing at exactly one site.
The same protocol simultaneously handles all diagonal and off-diagonal blocks. -/

open QIT Matrix
namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {n k : ℕ} {P : CMatrix (a × b)}

example (hn : 0 < n) (hp : P.IsHermitian) (hi : P * P = P) (i : Fin n)
    (F : Channel (TensorPower a n × TensorPower b n) (TensorPower a n × TensorPower b n))
    (hF : BellRealizable k F) :
    ∃ G : Channel (TensorPower a n × TensorPower b n) (TensorPower a n × TensorPower b n),
      BellRealizable (repairOracleBudget b 1 + k) G ∧
      ∀ (x y : Fin n → Fin 2) (Z : CMatrix (TensorPower a n × TensorPower b n)),
        repairPattern P x * Z = Z → repairPattern P y * Zᴴ = Zᴴ →
        (x i = y i → G.map Z = F.map Z) ∧ (x i ≠ y i → G.map Z = 0) := by
  obtain ⟨G, hG, h⟩ := repairReadoutVerify hn hp hi i (fun _ ↦ F) (fun _ ↦ hF)
  refine ⟨G, hG, fun x y Z hx hy ↦ ?_⟩
  rw [h x y Z hx hy]
  exact ⟨fun he ↦ ite_eq_left he, fun he ↦ ite_eq_right he⟩

#print axioms repairReadoutVerify

end Decoupling.LOCC
