import Decoupling.LOCC.RepairFilter

open Decoupling.LOCC

/-- The first failure and the all-failure endpoint are both suppressed. -/
example {δ : ℝ} (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B) :
    ∃ p : Polynomial ℝ, p.eval 0 = 1 ∧ p.eval 1 ≤ δ ∧ p.eval (B:ℝ) ≤ δ := by
  obtain ⟨_, _, h⟩ := exists_repairFilter_polynomial hδ
  obtain ⟨p, _, h0, hp⟩ := h B hB
  have hb : 1 ≤ (B:ℝ) := by exact_mod_cast hB
  exact ⟨p, h0, (hp 1 le_rfl hb).2.trans (min_le_left _ _),
    (hp B hb le_rfl).2.trans (min_le_left _ _)⟩

#print axioms Decoupling.LOCC.exists_repairFilter_polynomial
