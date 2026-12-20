import Decoupling.Representation.IsotypicCount

/-! Regression checks for the joint blocks, their uniqueness and count. -/

open QIT

namespace Decoupling.Representation

/-- The degree need not be bounded by the alphabet size. -/
example : ∃ (m : ℕ) (B : Fin m → CMatrix (Fin 5 → Fin 2)), m ≤ 6 ∧
    (∑ i, B i) = 1 ∧ (Pairwise fun i j ↦ B i * B j = 0) ∧
    ∀ i, IsotypicBlock 2 5 (B i) := by
  simpa using exists_bounded_isotypic_decomposition 2 5 (by decide)

/-- Zero tensor degree has at most one joint block in any positive dimension. -/
example (r : ℕ) (hr : 0 < r) : Nat.card {P // IsotypicBlock r 0 P} ≤ 1 := by
  simpa using (isotypic_blocks_finite_card_le r 0).2.trans (dominantWeight_card_le_pow r 0 hr)

/-- The finiteness assertion itself also holds for an empty alphabet. -/
example (n : ℕ) : Set.Finite {P | IsotypicBlock 0 n P} :=
  (isotypic_blocks_finite_card_le 0 n).1

/-- The range of every resolution is canonical. -/
example {r n m : ℕ} (B : Fin m → CMatrix (Fin n → Fin r)) (hs : ∑ i, B i = 1)
    (hb : ∀ i, IsotypicBlock r n (B i)) :
    Set.range B = {P | IsotypicBlock r n P} := by
  ext P
  exact ⟨by rintro ⟨i, rfl⟩; exact hb i, fun h ↦ IsotypicBlock.mem_resolution h B hs hb⟩

#print axioms exists_isotypic_decomposition
#print axioms IsotypicBlock.exists_perm_link
#print axioms IsotypicBlock.exists_unitary_link
#print axioms IsotypicBlock.link_eq_zero
#print axioms IsotypicBlock.mul_eq_zero_or_self
#print axioms IsotypicBlock.mul_eq_zero_of_ne
#print axioms IsotypicBlock.mem_resolution
#print axioms central_eq_zero_of_diag_zero
#print axioms central_eq_zero_of_dominantSamples_zero
#print axioms isotypic_card_le_dominantWeight
#print axioms exists_bounded_isotypic_decomposition
#print axioms isotypic_blocks_finite_card_le

end Decoupling.Representation
