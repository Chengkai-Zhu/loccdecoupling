import Decoupling.LOCC.ConversionSteps

/-! # Public randomness for the symmetrization of a marginal block

Alice samples a classical outcome without disturbing the input and broadcasts it.
The parties apply the corresponding local channels to their respective registers.
The permutation specialization works even on correlated blocks of length zero.
-/

open QIT Decoupling.Converse
open scoped ComplexOrder MatrixOrder

namespace Decoupling.LOCC
noncomputable section

variable {a b c d ι : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype ι]

private theorem shuffle_id_map (X : CMatrix a) : (Channel.idChannel a).map X = X := by
  ext i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

private def publicCoin (a : Type) [Fintype a] [DecidableEq a] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) : FiniteInstrument a a ι where
  branch i := (p i : ℂ) • (Channel.idChannel a).map
  branchTraceNonincreasingCP i := by
    constructor
    · rw [MatrixMap.IsCompletelyPositive]
      have hchoi : MatrixMap.choi ((p i : ℂ) • (Channel.idChannel a).map) =
          (p i : ℂ) • MatrixMap.choi (Channel.idChannel a).map := by
        ext j k
        simp [MatrixMap.choi]
      rw [hchoi]
      exact (Channel.idChannel a).completelyPositive.smul (by exact_mod_cast hp i)
    · intro X hX
      rw [LinearMap.smul_apply, shuffle_id_map, Matrix.trace_smul, smul_eq_mul,
        Complex.re_ofReal_mul]
      have hi : p i ≤ 1 :=
        (Finset.single_le_sum (f := p) (fun j _ ↦ hp j) (Finset.mem_univ i)).trans_eq hs
      exact mul_le_of_le_one_left hX.trace_nonneg.1 hi
  total := Channel.idChannel a
  sum_branch_eq_total := by
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hs, Complex.ofReal_one, one_smul]

/-- A finite convex combination of pairs of local channels with a single broadcast. -/
theorem exists_conversionLocalMix (ω : State (a × b)) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (A : ι → Channel a c) (B : ι → Channel b d) :
    ∃ τ : State (c × d), ConversionStep 0 0 ω τ ∧
      τ.matrix = ∑ i, (p i : ℂ) • (((A i).prod (B i)).applyState ω).matrix := by
  let M := publicCoin a p hp hs
  let P : MultiRoundLOCC a b c d :=
    .alice M (fun _ ↦ 0) (fun i ↦ .terminal (A i) (B i))
  have hP : P.maxBellCost = 0 := by simp [P, MultiRoundLOCC.maxBellCost]
  refine ⟨P.realization.applyState ω, ⟨_, BellRealizable.of_tree P hP, by simp⟩, ?_⟩
  change (instrumentChannel (M.prodIdRight (R := b))
    (fun i ↦ (A i).prod (B i))).map ω.matrix = _
  simp only [instrumentChannel, LinearMap.sum_apply, LinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hb : (M.prodIdRight (R := b)).branch i ω.matrix = (p i : ℂ) • ω.matrix := by
    rw [FiniteInstrument.prodIdRight_branch]
    ext x y
    rw [MatrixMap.kron_idChannel_apply_slice]
    change ((p i : ℂ) • (Channel.idChannel a).map)
      (fun j k ↦ ω.matrix (j, x.2) (k, y.2)) x.1 y.1 = _
    erw [LinearMap.smul_apply, shuffle_id_map]
    rfl
  rw [hb, map_smul]
  rfl

/-- Uniformly apply the same permutation of the output positions at both laboratories.
No initial Bell pairs are needed and no assumption on the block state is made. -/
theorem exists_conversionShuffle {q : ℕ} (ω : State (TensorPower a q × TensorPower b q)) :
    ∃ τ : State (TensorPower a q × TensorPower b q), ConversionStep 0 0 ω τ ∧
      τ.matrix = ∑ π : Equiv.Perm (Fin q), (uniformPermScalar q : ℂ) •
        (ω.reindex ((permEquiv (a := a) q π).prodCongr (permEquiv (a := b) q π))).matrix := by
  have hp : 0 ≤ uniformPermScalar q := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hs : (∑ _ : Equiv.Perm (Fin q), uniformPermScalar q) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, uniformPermScalar]
    exact mul_inv_cancel₀ (by positivity)
  obtain ⟨τ, ht, he⟩ := exists_conversionLocalMix ω (fun _ ↦ uniformPermScalar q)
    (fun _ ↦ hp) hs (fun π ↦ Channel.reindex (permEquiv (a := a) q π))
      (fun π ↦ Channel.reindex (permEquiv (a := b) q π))
  exact ⟨τ, ht, by simpa only [reindex_prod_eq_prodCongr, Channel.reindex_applyState] using he⟩

end
end Decoupling.LOCC
