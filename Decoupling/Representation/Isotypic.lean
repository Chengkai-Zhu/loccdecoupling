/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Decoupling.Representation.PermutationSpan
import Decoupling.Achievability.TailDecomposition

/-!
# Isotypic projections for the two commuting tensor actions

Split the joint action into irreducibles. Each corresponding projection belongs to
both matrix spans by the two commutant identities. Inside a joint block each pair
of nonzero invariant summands for one factor is linked by the other factor.
This formulation does not use a classification of the summands by partitions.
-/

open scoped MatrixOrder ComplexOrder Matrix
open QIT Decoupling.Achievability

namespace Decoupling.Representation

noncomputable section

/-- The joint action of collective unitaries and tensor-factor permutations. -/
def jointWordAction (r n : ℕ) :
    Matrix.unitaryGroup (Fin r) ℂ × Equiv.Perm (Fin n) →*
      Matrix.unitaryGroup (Fin n → Fin r) ℂ where
  toFun g := diagUnitaryGroupHom r n g.1 * permUnitaryGroupHom (Fin r) n g.2
  map_one' := by simp
  map_mul' g k := by
    apply Subtype.ext
    change diagUnitaryMatrix r n (g.1 * k.1) * permMatrix n (g.2 * k.2) =
      (diagUnitaryMatrix r n g.1 * permMatrix n g.2) *
        (diagUnitaryMatrix r n k.1 * permMatrix n k.2)
    rw [diagUnitaryMatrix_mul, permMatrix_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
      (diagUnitaryMatrix r n k.1), diagUnitaryMatrix_commute_permMatrix, Matrix.mul_assoc,
      Matrix.mul_assoc]

@[simp]
theorem jointWordAction_apply (r n : ℕ)
    (g : Matrix.unitaryGroup (Fin r) ℂ × Equiv.Perm (Fin n)) :
    (jointWordAction r n g).1 = diagUnitaryMatrix r n g.1 * permMatrix n g.2 := rfl

/-- A joint irreducible block, with its two span memberships made explicit. -/
structure IsotypicBlock (r n : ℕ) (P : CMatrix (Fin n → Fin r)) : Prop where
  nonneg : 0 ≤ P
  idem : P * P = P
  ne_zero : P ≠ 0
  collective : P ∈ collectiveUnitarySpan r n
  permutation : P ∈ permutationSpan (Fin r) n
  irreducible : OrbitIrreducible (fun g ↦ (jointWordAction r n g).1) P

variable {r n : ℕ} {P Q : CMatrix (Fin n → Fin r)}

theorem IsotypicBlock.unitaryComm (h : IsotypicBlock r n P) : P ∈ unitaryCommutant r n :=
  permutationSpan_le_unitaryCommutant r n h.permutation

theorem IsotypicBlock.permComm (h : IsotypicBlock r n P) :
    P ∈ permutationCommutant (Fin r) n :=
  collectiveUnitarySpan_le_permutationCommutant r n h.collective

private theorem orthogonal_of_resolution {X : Type} [Fintype X] [DecidableEq X]
    {m : ℕ} (B : Fin m → CMatrix X) (hs : ∑ i, B i = 1)
    (hp : ∀ i, 0 ≤ B i) (hi : ∀ i, B i * B i = B i) :
    Pairwise fun i j ↦ B i * B j = 0 := by
  intro i j hij
  have ha (k) := (Matrix.nonneg_iff_posSemidef.mp (hp k)).isHermitian.eq
  have hz : ∑ k ∈ Finset.univ.erase j, B j * B k * B j = 0 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ j), ← Finset.sum_mul, ← Finset.mul_sum,
      hs, Matrix.mul_one, hi, hi, sub_self]
  have hn (k) : 0 ≤ B j * B k * B j := by
    simpa only [ha] using
      ((Matrix.nonneg_iff_posSemidef.mp (hp k)).conjTranspose_mul_mul_same (B j)).nonneg
  have he := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hn k).mp hz i
    (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [Matrix.conjTranspose_mul, ha, ha, ← Matrix.mul_assoc, Matrix.mul_assoc (B j),
    hi, he]

/-- Orthogonal isotypic decomposition in every tensor degree and dimension. -/
theorem exists_isotypic_decomposition (r n : ℕ) :
    ∃ (m : ℕ) (B : Fin m → CMatrix (Fin n → Fin r)), (∑ i, B i) = 1 ∧
      (Pairwise fun i j ↦ B i * B j = 0) ∧ ∀ i, IsotypicBlock r n (B i) := by
  obtain ⟨m, B, hs, hb⟩ := invariant_projection_decomposition (jointWordAction r n)
    1 zero_le_one (one_mul _) (fun _ ↦ Commute.one_left _)
  refine ⟨m, B, hs, orthogonal_of_resolution B hs (fun i ↦ (hb i).1)
    (fun i ↦ (hb i).2.1), fun i ↦ ?_⟩
  obtain ⟨hp, hi, hn, _, hc, ho⟩ := hb i
  refine ⟨hp, hi, hn, permutationCommutant_le_collectiveUnitarySpan r n ?_,
    unitaryCommutant_le_permutationSpan r n ?_, ho⟩
  · apply (mem_permutationCommutant_iff n).mpr
    intro σ
    simpa using (hc (1, σ)).eq.symm
  · apply (mem_unitaryCommutant_iff r n).mpr
    intro U
    simpa using (hc (U, 1)).eq.symm

namespace IsotypicBlock

variable {A B T : CMatrix (Fin n → Fin r)}

/-- Any nonzero column of the second map is cyclic in the block. -/
theorem exists_joint_link (h : IsotypicBlock r n P) (hA : A ≠ 0) (hB : B ≠ 0)
    (ha : A * P = A) (hb : P * B = B) :
    ∃ g, A * (jointWordAction r n g).1 * B ≠ 0 := by
  by_contra! hz
  obtain ⟨x, hx⟩ : ∃ x, B *ᵥ x ≠ 0 := by
    by_contra! h0
    exact hB (Matrix.mulVec_injective (funext fun x ↦ by rw [h0, Matrix.zero_mulVec]))
  apply hA
  apply Matrix.mulVec_injective
  funext y
  rw [Matrix.zero_mulVec, ← ha, ← Matrix.mulVec_mulVec]
  have hy := h.irreducible (B *ᵥ x) hx (by rw [Matrix.mulVec_mulVec, hb])
    (P *ᵥ y) (by rw [Matrix.mulVec_mulVec, h.idem])
  refine Submodule.span_induction (p := fun z _ ↦ A *ᵥ z = 0) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨g, rfl⟩
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hz, Matrix.zero_mulVec]
  · simp
  · intro u v _ _ hu hv
    rw [Matrix.mulVec_add, hu, hv, add_zero]
  · intro c u _ hu
    rw [Matrix.mulVec_smul, hu, smul_zero]

/-- Two nonzero collective-unitary summands in one block are linked by a permutation. -/
theorem exists_perm_link (h : IsotypicBlock r n P) (hA : A ≠ 0) (hB : B ≠ 0)
    (ha : A * P = A) (hb : P * B = B) (hc : A ∈ unitaryCommutant r n) :
    ∃ σ, A * permMatrix n σ * B ≠ 0 := by
  obtain ⟨⟨U, σ⟩, hne⟩ := h.exists_joint_link hA hB ha hb
  refine ⟨σ, fun he ↦ hne ?_⟩
  change A * (diagUnitaryMatrix r n U * permMatrix n σ) * B = 0
  rw [← Matrix.mul_assoc, ← (mem_unitaryCommutant_iff r n).mp hc U,
    Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc A, he, Matrix.mul_zero]

/-- Two nonzero permutation summands in one block are linked by a collective unitary. -/
theorem exists_unitary_link (h : IsotypicBlock r n P) (hA : A ≠ 0) (hB : B ≠ 0)
    (ha : A * P = A) (hb : P * B = B) (hc : B ∈ permutationCommutant (Fin r) n) :
    ∃ U, A * diagUnitaryMatrix r n U * B ≠ 0 := by
  obtain ⟨⟨U, σ⟩, hne⟩ := h.exists_joint_link hA hB ha hb
  refine ⟨U, fun he ↦ hne ?_⟩
  change A * (diagUnitaryMatrix r n U * permMatrix n σ) * B = 0
  rw [← Matrix.mul_assoc, Matrix.mul_assoc, (mem_permutationCommutant_iff n).mp hc σ,
    ← Matrix.mul_assoc, he, Matrix.zero_mul]

private theorem commute_span {G : Type} {f : G → CMatrix (Fin n → Fin r)}
    (hs : P ∈ Submodule.span ℂ (Set.range f)) (hc : ∀ g, f g * T = T * f g) :
    P * T = T * P := by
  refine Submodule.span_induction (p := fun X _ ↦ X * T = T * X) ?_ ?_ ?_ ?_ hs
  · rintro _ ⟨g, rfl⟩
    exact hc g
  · simp
  · intro X Y _ _ hx hy
    rw [Matrix.add_mul, Matrix.mul_add, hx, hy]
  · intro c X _ hx
    rw [Matrix.smul_mul, Matrix.mul_smul, hx]

/-- Each block commutes with every intertwiner for either factor. -/
theorem central (h : IsotypicBlock r n P)
    (ht : T ∈ unitaryCommutant r n ∨ T ∈ permutationCommutant (Fin r) n) :
    P * T = T * P := by
  rcases ht with ht | ht
  · exact commute_span (f := diagUnitaryMatrix r n) h.collective
      ((mem_unitaryCommutant_iff r n).mp ht)
  · exact commute_span (f := permMatrix n) h.permutation
      ((mem_permutationCommutant_iff n).mp ht)

/-- No intertwiner for either factor can link orthogonal blocks. -/
theorem link_eq_zero (h : IsotypicBlock r n P) (hpq : P * Q = 0)
    (ha : A * P = A) (hb : Q * B = B)
    (ht : T ∈ unitaryCommutant r n ∨ T ∈ permutationCommutant (Fin r) n) :
    A * T * B = 0 := by
  rw [← ha, ← hb, Matrix.mul_assoc A P, h.central ht, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_assoc P, hpq, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.mul_zero]

/-- An idempotent commuting with both factors either annihilates the block or
acts on it as the identity. In particular the block is primitive central. -/
theorem mul_eq_zero_or_self (h : IsotypicBlock r n P)
    (hu : Q ∈ unitaryCommutant r n) (hs : Q ∈ permutationCommutant (Fin r) n)
    (hi : Q * Q = Q) : P * Q = 0 ∨ P * Q = P := by
  by_cases hz : P * Q = 0
  · exact Or.inl hz
  right
  by_contra hne
  have hsub : P - P * Q ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hfix : (P - P * Q) * P = P - P * Q := by
    rw [Matrix.sub_mul, h.idem, Matrix.mul_assoc, ← h.central (.inl hu),
      ← Matrix.mul_assoc, h.idem]
  have hm : P - P * Q ∈ unitaryCommutant r n :=
    (unitaryCommutant r n).sub_mem h.unitaryComm
      ((unitaryCommutant r n).mul_mem h.unitaryComm hu)
  obtain ⟨σ, hn⟩ := h.exists_perm_link hsub hz hfix
    (by rw [← Matrix.mul_assoc, h.idem]) hm
  apply hn
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (permMatrix n σ),
    (mem_permutationCommutant_iff n).mp h.permComm, Matrix.mul_assoc,
    (mem_permutationCommutant_iff n).mp hs, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hfix, Matrix.sub_mul, Matrix.mul_assoc P, hi, sub_self, Matrix.zero_mul]

/-- Distinct joint blocks are orthogonal, even across different decompositions. -/
theorem mul_eq_zero_of_ne (h : IsotypicBlock r n P) (k : IsotypicBlock r n Q)
    (hne : P ≠ Q) : P * Q = 0 := by
  rcases h.mul_eq_zero_or_self k.unitaryComm k.permComm k.idem with hz | hp
  · exact hz
  rw [h.central (.inl k.unitaryComm)] at hp ⊢
  rcases k.mul_eq_zero_or_self h.unitaryComm h.permComm h.idem with hz | hq
  · exact hz
  exact (hne (hp.symm.trans hq)).elim

/-- Every resolution by isotypic blocks uses exactly the same projections. -/
theorem mem_resolution (h : IsotypicBlock r n P) {m : ℕ}
    (B : Fin m → CMatrix (Fin n → Fin r)) (hs : ∑ i, B i = 1)
    (hb : ∀ i, IsotypicBlock r n (B i)) : P ∈ Set.range B := by
  by_contra hn
  have hz : ∑ i, P * B i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ h.mul_eq_zero_of_ne (hb i) fun he ↦ hn ⟨i, he.symm⟩
  rw [← Finset.mul_sum, hs, Matrix.mul_one] at hz
  exact h.ne_zero hz

end IsotypicBlock

end

end Decoupling.Representation
