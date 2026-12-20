import Decoupling.LOCC.ConversionTensor

/-! # Exact, local regrouping and trimming of IID blocks -/

open QIT Matrix

namespace Decoupling.LOCC

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

private theorem undo_layout (ρ : State (a × b)) (σ : State (c × d)) (e : a ≃ c) (f : b ≃ d)
    (h : ρ.reindex (e.prodCongr f) = σ) : ConversionStep 0 0 σ ρ := by
  apply ConversionStep.layout e.symm f.symm
  rw [← h]
  apply State.ext
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [State.reindex_matrix]

theorem reliabilitySplit (ρ : State (a × b)) (m n : ℕ) :
    ConversionStep 0 0 (ρ.tensorPowerBipartite (m+n))
      (bipartiteProd (ρ.tensorPowerBipartite m) (ρ.tensorPowerBipartite n)) :=
  undo_layout _ _ _ _ (bipartiteProd_join ρ m n)

theorem reliabilityDiscard (ρ : State (a × b)) (σ : State (c × d)) :
    ConversionStep 0 0 (bipartiteProd ρ σ) ρ := by
  let τ := (State.unit : State PUnit).prod (State.unit : State PUnit)
  have hd : ConversionStep 0 0 σ τ := by
    refine ⟨_, BellRealizable.localChannels (Channel.replacer State.unit)
      (Channel.replacer State.unit), ?_⟩
    rw [replacer_prod_applyState]
    simp [τ]
  apply (hd.idleLeft ρ).after (Equiv.prodPUnit a) (Equiv.prodPUnit b)
  apply State.ext
  ext i j
  change ρ.matrix i j * (1 * 1) = ρ.matrix i j
  simp

theorem reliabilityTrim (ρ : State (a × b)) {m n : ℕ} (h : m ≤ n) :
    ConversionStep 0 0 (ρ.tensorPowerBipartite n) (ρ.tensorPowerBipartite m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using (reliabilitySplit ρ m k).trans (reliabilityDiscard _ _)

theorem reliabilityGroup (ρ : State (a × b)) (k n : ℕ) :
    ConversionStep 0 0 (ρ.tensorPowerBipartite (k*n))
      ((ρ.tensorPowerBipartite k).tensorPowerBipartite n) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero]
    exact ConversionStep.layout (Equiv.refl PUnit) (Equiv.refl PUnit) (by apply State.ext; rfl)
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (k*n) k]
    have h := (reliabilitySplit ρ k (k*n)).trans (ih.idleLeft (ρ.tensorPowerBipartite k))
    rw [Nat.add_zero, add_zero] at h
    exact h

theorem reliabilityUngroup (ρ : State (a × b)) (k n : ℕ) :
    ConversionStep 0 0 ((ρ.tensorPowerBipartite k).tensorPowerBipartite n)
      (ρ.tensorPowerBipartite (k*n)) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero]
    exact ConversionStep.layout (Equiv.refl PUnit) (Equiv.refl PUnit) (by apply State.ext; rfl)
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (k*n) k]
    exact (ih.idleLeft (ρ.tensorPowerBipartite k)).after _ _ (bipartiteProd_join ρ k (k*n))

end Decoupling.LOCC
