import Decoupling.LOCC.ReliabilityLowerOperator

/-!
# Operator Schmidt-rank bounds for repair

Use the existing product-operator representation, allowing zero terms.
No positivity or normalization is required for the operators or vectors.
-/

open QIT Matrix
open scoped Kronecker

namespace Decoupling.LOCC

/-- An operator is a sum of at most n local products, padded by zeros. -/
abbrev OpRankLE {a b : Type} (T : CMatrix (a × b)) (n : ℕ) := OperatorTerms T n

namespace OpRankLE

variable {a b : Type} {m n : ℕ} {A B : CMatrix (a × b)}

theorem of_sum {ι : Type} [Fintype ι] (F : ι → CMatrix a) (G : ι → CMatrix b)
    (h : A = ∑ i, F i ⊗ₖ G i) (hc : Fintype.card ι ≤ n) : OpRankLE A n := by
  apply OperatorTerms.mono (m := Fintype.card ι) _ hc
  let e := (Fintype.equivFin ι).symm
  exact ⟨F ∘ e, G ∘ e, h.trans (e.sum_comp (fun i ↦ F i ⊗ₖ G i)).symm⟩

theorem product (F : CMatrix a) (G : CMatrix b) : OpRankLE (F ⊗ₖ G) 1 :=
  ⟨fun _ ↦ F, fun _ ↦ G, by simp⟩

theorem one (a b : Type) [DecidableEq a] [DecidableEq b] :
    OpRankLE (1 : CMatrix (a × b)) 1 := OperatorTerms.one

theorem zero (a b : Type) (n : ℕ) : OpRankLE (0 : CMatrix (a × b)) n := OperatorTerms.zero n

theorem mono (ha : OpRankLE A m) (h : m ≤ n) : OpRankLE A n := OperatorTerms.mono ha h

theorem add (ha : OpRankLE A m) (hb : OpRankLE B n) : OpRankLE (A + B) (m+n) :=
  OperatorTerms.add ha hb

theorem smul (ha : OpRankLE A m) (z : ℂ) : OpRankLE (z • A) m := OperatorTerms.smul ha z

theorem real_smul (ha : OpRankLE A m) (z : ℝ) : OpRankLE (z • A) m := by
  have h : z • A = (z : ℂ) • A := by ext; simp [Algebra.smul_def]
  rw [h]
  exact ha.smul _

theorem sub (ha : OpRankLE A m) (hb : OpRankLE B n) : OpRankLE (A - B) (m+n) :=
  OperatorTerms.sub ha hb

theorem adjoint (ha : OpRankLE A m) : OpRankLE Aᴴ m := by
  obtain ⟨F,G,rfl⟩ := ha
  exact ⟨fun i ↦ (F i)ᴴ, fun i ↦ (G i)ᴴ, by
    rw [Matrix.conjTranspose_sum]
    simp only [Matrix.conjTranspose_kronecker]⟩

theorem sum {ι : Type} (s : Finset ι) (T : ι → CMatrix (a × b)) (d : ι → ℕ)
    (h : ∀ i ∈ s, OpRankLE (T i) (d i)) : OpRankLE (∑ i ∈ s, T i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero a b 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem sum_le {ι : Type} (s : Finset ι) (T : ι → CMatrix (a × b))
    (h : ∀ i ∈ s, OpRankLE (T i) n) : OpRankLE (∑ i ∈ s, T i) (s.card * n) := by
  simpa only [Finset.sum_const, smul_eq_mul] using sum s T (fun _ ↦ n) h

/-- Expansion in Alice's matrix units, with operator-valued Bob blocks. -/
theorem card_sq [Fintype a] [DecidableEq a] (T : CMatrix (a × b)) :
    OpRankLE T ((Fintype.card a)^2) := by
  let F (p : a × a) : CMatrix a := Matrix.single p.1 p.2 1
  let G (p : a × a) : CMatrix b := Matrix.of fun u v ↦ T (p.1,u) (p.2,v)
  refine of_sum F G ?_ (by simp [sq])
  ext ⟨x,u⟩ ⟨y,v⟩
  simp [Matrix.sum_apply, Fintype.sum_prod_type, F, G, Matrix.single_apply, ite_mul,
    ite_and]

variable [Fintype a] [Fintype b]

theorem mul (ha : OpRankLE A m) (hb : OpRankLE B n) : OpRankLE (A * B) (m*n) := by
  obtain ⟨F,G,rfl⟩ := ha
  obtain ⟨I,J,rfl⟩ := hb
  refine of_sum (fun p : Fin m × Fin n ↦ F p.1 * I p.2)
    (fun p ↦ G p.1 * J p.2) ?_ (by simp)
  rw [Fintype.sum_prod_type, Matrix.sum_mul]
  simp only [Matrix.mul_sum, Matrix.mul_kronecker_mul]

variable [DecidableEq a] [DecidableEq b]

theorem pow (ha : OpRankLE A m) (k : ℕ) : OpRankLE (A^k) (m^k) := by
  induction k with
  | zero => simpa using one a b
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul ha

/-- Application of an arbitrary bipartite operator increases vector Schmidt
rank by at most the size of a product expansion. -/
theorem schmidtRank_mulVec (ha : OpRankLE A m) (v : a × b → ℂ) :
    schmidtRank (A *ᵥ v) ≤ m * schmidtRank v := by
  obtain ⟨F,G,rfl⟩ := ha
  have hs (s : Finset (Fin m)) :
      schmidtRank ((∑ i ∈ s, F i ⊗ₖ G i) *ᵥ v) ≤ s.card * schmidtRank v := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Matrix.zero_mulVec, Finset.card_empty, zero_mul]
      exact schmidtRank_zero.le
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Matrix.add_mulVec, Finset.card_insert_of_notMem hi,
        Nat.succ_mul, Nat.add_comm]
      apply (RankApprox.rank_add _ _).trans
      refine Nat.add_le_add ?_ ih
      have he : (F i ⊗ₖ G i) *ᵥ v =
          fun x ↦ ∑ j, ∑ k, F i x.1 j * G i x.2 k * v (j,k) := by
        funext x
        simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [he]
      exact schmidtRank_le_bilocal _ _ _
  simpa using hs Finset.univ

end OpRankLE
end Decoupling.LOCC
