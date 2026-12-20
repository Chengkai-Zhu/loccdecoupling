import Decoupling.LOCC.Operational

/-!
# The Bell-resource append on arbitrary matrices

`appendBellResource` is applied to states in `Decoupling.LOCC.Operational`.
The achievability analysis also needs it on matrices that are not positive,
namely the cross matrices between two different flag strings, which decide
whether different flag strings leak into each other. This module proves the
entrywise formula on every matrix: the appended register is a product with
the Bell resource.
-/



open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

theorem star_ite_one (c : Prop) [Decidable c] :
    star (if c then (1 : ℂ) else 0) = if c then (1 : ℂ) else 0 := by
  split_ifs <;> simp

/-- Entrywise form of a relabelling channel. -/
theorem reindex_map_apply {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (e : a ≃ b) (Y : CMatrix a) (i j : b) :
    (Channel.reindex e).map Y i j = Y (e.symm i) (e.symm j) := by
  classical
  have hi : ∀ x : a, (if i = e x then (1 : ℂ) else 0) = (if x = e.symm i then 1 else 0) := by
    intro x
    by_cases h : x = e.symm i
    · subst h
      simp
    · rw [ite_eq_right h, ite_eq_right]
      intro hie
      have hx : x = e.symm i := by rw [← Equiv.symm_apply_apply e x, hie]
      exact h hx
  have hj : ∀ k : a, star (if j = e k then (1 : ℂ) else 0) = (if k = e.symm j then 1 else 0) := by
    intro k
    rw [star_ite_one]
    by_cases h : k = e.symm j
    · subst h
      simp
    · rw [ite_eq_right h, ite_eq_right]
      intro hje
      have hk : k = e.symm j := by rw [← Equiv.symm_apply_apply e k, hje]
      exact h hk
  simp only [Channel.reindex, MatrixMap.ofReferenceIsometry_apply, ReferenceIsometry.ofEquiv,
    Matrix.mul_apply]
  change (∑ k : a, (∑ x : a, (if i = e x then (1 : ℂ) else 0) * Y x k) *
      star (if j = e k then (1 : ℂ) else 0)) = Y (e.symm i) (e.symm j)
  simp only [hi, hj]
  rw [Finset.sum_eq_single (e.symm j)]
  · rw [Finset.sum_eq_single (e.symm i)]
    · simp
    · intro x _ hx
      simp [hx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Cross matrix `|ψ⟩⟨χ|` of two amplitudes. -/
def crossMatrix {α : Type} [Fintype α] [DecidableEq α] (ψ χ : α → ℂ) : CMatrix α :=
  Matrix.of fun p p' => ψ p * star (χ p')

theorem crossMatrix_apply {α : Type} [Fintype α] [DecidableEq α] (ψ χ : α → ℂ) (p p' : α) :
    crossMatrix ψ χ p p' = ψ p * star (χ p') := rfl

theorem rankOneMatrix_eq_crossMatrix {α : Type} [Fintype α] [DecidableEq α] (ψ : α → ℂ) :
    rankOneMatrix ψ = crossMatrix ψ ψ := rfl

theorem crossMatrix_zero_left {α : Type} [Fintype α] [DecidableEq α] (χ : α → ℂ) :
    crossMatrix 0 χ = 0 := by
  ext p p'
  simp [crossMatrix]

/-- The Bell-resource append on an arbitrary matrix: `X ↦ X ⊗ Φ_b`. -/
theorem appendBellResource_apply {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ) (X : CMatrix (Prod a b))
    (p p' : Prod (Prod a (BellHalf budget)) (Prod b (BellHalf budget))) :
    (appendBellResource (a := a) (b := b) budget).map X p p' =
      X (p.1.1, p.2.1) (p'.1.1, p'.2.1) *
        (bellResource budget).matrix (p.1.2, p.2.2) (p'.1.2, p'.2.2) := by
  classical
  unfold appendBellResource fqswAppendStateRight Channel.comp
  simp only [LinearMap.comp_apply]
  rw [reindex_map_apply]
  have hE : ∀ q : Prod (Prod a (BellHalf budget)) (Prod b (BellHalf budget)),
      (resourceInputEquiv a b (BellHalf budget)).symm q =
        ((q.1.1, q.2.1), (q.1.2, q.2.2)) := fun q => rfl
  simp only [hE]
  show (∑ j : PUnit.{1}, ∑ j' : PUnit.{1}, ∑ i : Prod a b, ∑ i' : Prod a b,
      (Channel.reindex (fqswAppendRightUnitEquiv (Prod a b))).map X (i, j) (i', j') *
        (Channel.idChannel (Prod a b)).map (Matrix.single i i' (1 : ℂ))
          (p.1.1, p.2.1) (p'.1.1, p'.2.1) *
        (Channel.prepare (fun _ : PUnit => bellResource budget)).map
          (Matrix.single j j' (1 : ℂ)) (p.1.2, p.2.2) (p'.1.2, p'.2.2)) = _
  have hY : ∀ i i' : Prod a b, ((Channel.reindex (fqswAppendRightUnitEquiv (Prod a b))).map X)
      (i, PUnit.unit.{1}) (i', PUnit.unit.{1}) = X i i' := by
    intro i i'
    rw [reindex_map_apply]
    rfl
  have hid : ∀ i i' x x' : Prod a b,
      (Channel.idChannel (Prod a b)).map (Matrix.single i i' (1 : ℂ)) x x' =
        (if x = i ∧ x' = i' then (1 : ℂ) else 0) := by
    intro i i' x x'
    simp [Channel.idChannel, MatrixMap.ofKraus, Matrix.single_apply, eq_comm]
  have hprep : ∀ j j' : PUnit.{1},
      (Channel.prepare (fun _ : PUnit => bellResource budget)).map
          (Matrix.single j j' (1 : ℂ)) (p.1.2, p.2.2) (p'.1.2, p'.2.2) =
        (bellResource budget).matrix (p.1.2, p.2.2) (p'.1.2, p'.2.2) := by
    intro j j'
    rw [Channel.prepare_map]
    simp
  simp only [Finset.univ_unique, Finset.sum_singleton, hY, hid, hprep]
  rw [Finset.sum_eq_single (p.1.1, p.2.1)]
  · rw [Finset.sum_eq_single (p'.1.1, p'.2.1)]
    · have ht : ((p.1.1, p.2.1) = (p.1.1, p.2.1) ∧ (p'.1.1, p'.2.1) = (p'.1.1, p'.2.1)) :=
        ⟨rfl, rfl⟩
      rw [ite_eq_left ht, mul_one]
    · intro i' _ hi'
      have hfalse : ¬ ((p.1.1, p.2.1) = (p.1.1, p.2.1) ∧ (p'.1.1, p'.2.1) = i') := fun hc => hi' hc.2.symm
      rw [ite_eq_right hfalse]
      ring
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    have hzero : ∀ x : Prod a b,
        (if ((p.1.1, p.2.1) = i ∧ (p'.1.1, p'.2.1) = x) then (1 : ℂ) else 0) = 0 :=
      fun x => ite_eq_right (fun hc => hi hc.1.symm)
    simp only [hzero, mul_zero, zero_mul, Finset.sum_const_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end

end Decoupling.LOCC
