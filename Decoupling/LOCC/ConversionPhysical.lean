import Decoupling.LOCC.BellComposition
import Decoupling.LOCC.ConversionColumns

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

/-- The node labels do not participate in the channel. Keep every instrument,
branch and physical input, including all initially supplied Bell registers. -/
theorem MultiRoundLOCC.exists_zeroLabel_realization (P : MultiRoundLOCC a b c d) :
    ∃ Q : MultiRoundLOCC a b c d, Q.maxBellCost = 0 ∧ Q.realization = P.realization := by
  induction P with
  | terminal A B => exact ⟨.terminal A B, rfl, rfl⟩
  | alice M _ _ ih =>
    choose Q hc he using ih
    exact ⟨.alice M (fun _ ↦ 0) Q, by
      change (Finset.univ.sup fun i ↦ 0 + (Q i).maxBellCost) = 0
      simp [hc], by
      simp only [realization]
      congr 1
      exact funext he⟩
  | bob M _ _ ih =>
    choose Q hc he using ih
    exact ⟨.bob M (fun _ ↦ 0) Q, by
      change (Finset.univ.sup fun i ↦ 0 + (Q i).maxBellCost) = 0
      simp [hc], by
      simp only [realization]
      congr 1
      exact funext he⟩

theorem protocolEffectiveChannel_realizable
    (P : MultiRoundLOCC (a × BellHalf k) (b × BellHalf k) c d) :
    BellRealizable k (protocolEffectiveChannel k P) := by
  obtain ⟨Q, hc, he⟩ := P.exists_zeroLabel_realization
  exact ⟨Q, hc.le.trans (Nat.zero_le _), fun M ↦ by rw [he]; rfl⟩

end
end Decoupling.LOCC
