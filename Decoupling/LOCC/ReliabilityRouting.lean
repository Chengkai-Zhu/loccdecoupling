import Decoupling.LOCC.ReliabilityBlocks
import Decoupling.LOCC.ReliabilityEntropy
import Decoupling.LOCC.FlaggedDistillation

/-! # Local routing for binary mixtures of arbitrary states -/

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d u v : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype u] [DecidableEq u]
  [Fintype v] [DecidableEq v]

def reliabilityString (ρ σ : State (a × b)) :
    (n : ℕ) → (Fin n → Fin 2) → State (TensorPower a n × TensorPower b n)
  | 0, _ => ρ.tensorPowerBipartite 0
  | n+1, x => bipartiteProd (if x 0 = 1 then σ else ρ)
      (reliabilityString ρ σ n (fun i ↦ x i.succ))

private theorem reassociate (ρ : State (a × b)) (σ : State (c × d)) (τ : State (u × v)) :
    (bipartiteProd (bipartiteProd ρ σ) τ).reindex
      ((Equiv.prodAssoc a c u).prodCongr (Equiv.prodAssoc b d v)) =
        bipartiteProd ρ (bipartiteProd σ τ) := by
  apply State.ext
  ext i j
  exact mul_assoc (ρ.matrix (i.1.1,i.2.1) (j.1.1,j.2.1))
    (σ.matrix (i.1.2.1,i.2.2.1) (j.1.2.1,j.2.2.1))
    (τ.matrix (i.1.2.2,i.2.2.2) (j.1.2.2,j.2.2.2))

theorem reliabilityRoute (ρ σ : State (a × b)) (n : ℕ) (x : Fin n → Fin 2)
    (m k : ℕ) (hm : n - bellFlagCount x ≤ m) (hk : bellFlagCount x ≤ k) :
    ConversionStep 0 0 (bipartiteProd (ρ.tensorPowerBipartite m) (σ.tensorPowerBipartite k))
      (reliabilityString ρ σ n x) := by
  induction n generalizing m k with
  | zero =>
    rw [reliabilityString]
    simpa using (reliabilityDiscard (ρ.tensorPowerBipartite m) (σ.tensorPowerBipartite k)).trans
      (reliabilityTrim ρ (Nat.zero_le m))
  | succ n ih =>
    let y : Fin n → Fin 2 := fun i ↦ x i.succ
    have hc : bellFlagCount x = (if x 0 = 1 then 1 else 0) + bellFlagCount y := by
      simp only [bellFlagCount, Finset.card_filter, Fin.sum_univ_succ, y]
    have hy := bellFlagCount_le n y
    rw [reliabilityString]
    by_cases hx : x 0 = 1
    · rw [ite_eq_left hx] at hc ⊢
      obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
      let M := ρ.tensorPowerBipartite m
      let K := σ.tensorPowerBipartite l
      have h := ih y m l (by omega) (by omega)
      have hs := ConversionStep.before _ _ (bipartiteProd_exch K M) h
      have ha := ConversionStep.before _ _ (reassociate σ K M) (hs.idleLeft σ)
      exact ConversionStep.before _ _ (bipartiteProd_exch M (bipartiteProd σ K)) ha
    · rw [ite_eq_right hx] at hc ⊢
      obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
      have h := ih y l k (by omega) (by omega)
      exact ConversionStep.before _ _
        (reassociate ρ (ρ.tensorPowerBipartite l) (σ.tensorPowerBipartite k)) (h.idleLeft ρ)

private theorem string_entry (ρ σ : State (a × b)) (n : ℕ) (x : Fin n → Fin 2)
    (i j : TensorPower a n × TensorPower b n) :
    (reliabilityString ρ σ n x).matrix i j =
      ∏ t, (if x t = 1 then σ else ρ).matrix
        (tensorPowerEquiv n i.1 t, tensorPowerEquiv n i.2 t)
        (tensorPowerEquiv n j.1 t, tensorPowerEquiv n j.2 t) := by
  induction n with
  | zero => rw [reliabilityString, Finset.univ_eq_empty, Finset.prod_empty]; rfl
  | succ n ih =>
    rw [reliabilityString, Fin.prod_univ_succ]
    exact congrArg ((if x 0 = 1 then σ else ρ).matrix (i.1.1,i.2.1) (j.1.1,j.2.1) * ·)
      (ih (fun t ↦ x t.succ) (i.1.2,i.2.2) (j.1.2,j.2.2))

theorem reliabilityString_average (ρ σ : State (a × b)) (p : unitInterval) (n : ℕ) :
    ((convexMix p p.2.1 p.2.2 ρ σ).tensorPowerBipartite n).matrix =
      ∑ x, (flaggedWeight p x : ℂ) • (reliabilityString ρ σ n x).matrix := by
  ext i j
  let g := fun (t : Fin n) (s : Fin 2) ↦
    ((if s = 1 then (p : ℝ) else 1 - (p : ℝ) : ℝ) : ℂ) *
      (if s = 1 then σ else ρ).matrix (tensorPowerEquiv n i.1 t, tensorPowerEquiv n i.2 t)
        (tensorPowerEquiv n j.1 t, tensorPowerEquiv n j.2 t)
  rw [Decoupling.Converse.tensorPowerBipartite_matrix_apply, Matrix.sum_apply]
  trans ∏ t, ∑ s, g t s
  · apply Finset.prod_congr rfl
    intro t _
    simp [g, Fin.sum_univ_two, convexMix]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.smul_apply, smul_eq_mul, string_entry, flaggedWeight, Complex.ofReal_prod]
  exact Finset.prod_mul_distrib

end
end Decoupling.LOCC
