import Decoupling.LOCC.ConversionSteps

/-! # Public randomization of adaptive protocols with the same Bell budget -/

open QIT Matrix
open scoped ComplexOrder MatrixOrder

namespace Decoupling.LOCC
noncomputable section

variable {a b c d ι : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype ι]

private theorem coin_id_map (X : CMatrix a) : (Channel.idChannel a).map X = X := by
  ext i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

private def branchCoin (a : Type) [Fintype a] [DecidableEq a] (p : ι → ℝ)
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
      rw [LinearMap.smul_apply, coin_id_map, Matrix.trace_smul, smul_eq_mul,
        Complex.re_ofReal_mul]
      have hi : p i ≤ 1 :=
        (Finset.single_le_sum (f := p) (fun j _ ↦ hp j) (Finset.mem_univ i)).trans_eq hs
      exact mul_le_of_le_one_left hX.trace_nonneg.1 hi
  total := Channel.idChannel a
  sum_branch_eq_total := by
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hs, Complex.ofReal_one, one_smul]

/-- Sampling precedes the adaptive tree. Only the branch selected by Alice uses the
supplied Bell register, so randomization does not change the physical budget. -/
theorem BellRealizable.mix {k : ℕ} (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (F : ι → Channel (a × b) (c × d)) (h : ∀ i, BellRealizable k (F i)) :
    ∃ G : Channel (a × b) (c × d), BellRealizable k G ∧
      ∀ M, G.map M = ∑ i, (p i : ℂ) • (F i).map M := by
  choose P hcost hP using h
  let M := branchCoin (a × BellHalf k) p hp hs
  let T : MultiRoundLOCC (a × BellHalf k) (b × BellHalf k) c d :=
    .alice M (fun _ ↦ 0) P
  have ht : T.maxBellCost ≤ k := by
    change (Finset.univ.sup fun i ↦ 0 + (P i).maxBellCost) ≤ k
    exact Finset.sup_le fun i _ ↦ by simpa using hcost i
  refine ⟨protocolEffectiveChannel k T, ⟨T, ht, fun _ ↦ rfl⟩, ?_⟩
  intro N
  let X := (appendBellResource k).map N
  change (instrumentChannel (M.prodIdRight (R := b × BellHalf k))
    (fun i ↦ (P i).realization)).map X = _
  simp only [instrumentChannel, LinearMap.sum_apply, LinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hb : (M.prodIdRight (R := b × BellHalf k)).branch i X = (p i : ℂ) • X := by
    rw [FiniteInstrument.prodIdRight_branch]
    ext x y
    rw [MatrixMap.kron_idChannel_apply_slice]
    change ((p i : ℂ) • (Channel.idChannel (a × BellHalf k)).map)
      (fun j l ↦ X (j, x.2) (l, y.2)) x.1 y.1 = _
    erw [LinearMap.smul_apply, coin_id_map]
    rfl
  rw [hb, map_smul, ← hP i]

/-- Full trace-norm error of a mixture is at most the average branch error. -/
theorem ConversionStep.mix {k : ℕ} (ω : State (a × b)) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (σ : ι → State (c × d)) (ε : ι → ℝ)
    (τ : State (c × d)) (hτ : τ.matrix = ∑ i, (p i : ℂ) • (σ i).matrix)
    (h : ∀ i, ConversionStep k (ε i) ω (σ i)) : ConversionStep k (∑ i, p i * ε i) ω τ := by
  choose F hF he using h
  obtain ⟨G, hG, hm⟩ := BellRealizable.mix p hp hs F hF
  refine ⟨G, hG, ?_⟩
  change traceNorm (G.map ω.matrix - τ.matrix) ≤ _
  rw [hm, hτ, ← Finset.sum_sub_distrib]
  apply (traceNorm_sum_le_sum_traceNorm _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← smul_sub, traceNorm_real_smul_eq (hp i)]
  exact mul_le_mul_of_nonneg_left (he i) (hp i)

end
end Decoupling.LOCC
