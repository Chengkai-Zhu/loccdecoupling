import Decoupling.LOCC.ReliabilityConvexTruncate

/-! # Product decompositions of bipartite operators -/

open QIT Matrix
open scoped Kronecker
namespace Decoupling.LOCC

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

/-- A product-operator representation of length D, with zero terms allowed. -/
def OperatorTerms (A : CMatrix (a × b)) (D : ℕ) : Prop :=
  ∃ (F : Fin D → CMatrix a) (G : Fin D → CMatrix b), A = ∑ i, F i ⊗ₖ G i

namespace OperatorTerms

variable {A B : CMatrix (a × b)} {C : CMatrix (c × d)} {m n : ℕ}

omit [Fintype a] [Fintype b] in
theorem one : OperatorTerms (1 : CMatrix (a × b)) 1 :=
  ⟨fun _ ↦ 1, fun _ ↦ 1, by simp⟩

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem zero (n : ℕ) : OperatorTerms (0 : CMatrix (a × b)) n :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, by simp⟩

theorem add (hA : OperatorTerms A m) (hB : OperatorTerms B n) :
    OperatorTerms (A + B) (m+n) := by
  obtain ⟨F,G,rfl⟩ := hA
  obtain ⟨I,J,rfl⟩ := hB
  exact ⟨Fin.addCases F I, Fin.addCases G J, by simp [Fin.sum_univ_add]⟩

theorem mono (hA : OperatorTerms A m) (h : m ≤ n) : OperatorTerms A n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using hA.add (zero k)

theorem smul (hA : OperatorTerms A m) (z : ℂ) : OperatorTerms (z • A) m := by
  obtain ⟨F,G,rfl⟩ := hA
  exact ⟨fun i ↦ z • F i, G, by simp only [Finset.smul_sum, smul_kronecker]⟩

theorem sub (hA : OperatorTerms A m) (hB : OperatorTerms B n) :
    OperatorTerms (A - B) (m+n) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hA.add (hB.smul (-1))

end OperatorTerms
end Decoupling.LOCC
