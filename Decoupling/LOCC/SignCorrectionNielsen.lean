import Decoupling.LOCC.PureStateMajorization
import Decoupling.LOCC.FlaggedInput
import Decoupling.LOCC.SignCorrectionStock

/-! # A direct majorization certificate for the weak stock

A pure target of amplitude rank at most d has all its Schmidt mass
in the first d positions. Each prefix dominates the corresponding
prefix of the uniform distribution on d elements. -/

open QIT Matrix
open scoped ComplexOrder
namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

private theorem schmidtProb_zero_past_rank (ψ : PureVector (a × b)) {i : ℕ}
    (hr : ψ.amplitudeMatrix.rank ≤ i) : schmidtProb ψ i = 0 := by
  by_cases hi : i < Fintype.card b
  · by_contra hn
    have hpos := lt_of_le_of_ne (schmidtProb_nonneg ψ i) (Ne.symm hn)
    let H := ψ.state.marginalB.pos.isHermitian
    let e : Fin (Fintype.card b) ≃ b := Fintype.equivOfCardEq (Fintype.card_fin _)
    let f : Fin (i+1) → {j // H.eigenvalues j ≠ 0} := fun t ↦
      ⟨e ⟨t.val, by omega⟩, by
        have ht := hpos.trans_le (schmidtProb_antitone ψ (Nat.le_of_lt_succ t.isLt))
        rw [schmidtProb, dite_eq_left (by omega : t.val < Fintype.card b)] at ht
        change H.eigenvalues₀ (e.symm (e _)) ≠ 0
        rw [Equiv.symm_apply_apply]
        exact ht.ne'⟩
    have hf : Function.Injective f := by
      intro s t h
      exact Fin.ext (congrArg (@Fin.val (Fintype.card b)) (e.injective (congrArg Subtype.val h)))
    have hcard := Fintype.card_le_of_injective f hf
    rw [Fintype.card_fin, ← H.rank_eq_card_non_zero_eigs,
      marginalB_matrix_eq_amplitudeMatrix_mul_conjTranspose] at hcard
    exact (Nat.not_succ_le_self i) (hcard.trans ((Matrix.rank_mul_le_left _ _).trans hr))
  · exact schmidtProb_eq_zero_of_card_le ψ (le_of_not_gt hi)

theorem schmidtPrefix_one_of_rank_le (ψ : PureVector (a × b)) {d : ℕ}
    (hr : ψ.amplitudeMatrix.rank ≤ d) : schmidtPrefix ψ d = 1 := by
  rw [← schmidtPrefix_eq_one_of_card_le ψ (le_max_right d (Fintype.card b))]
  exact Finset.sum_subset (Finset.range_subset_range.mpr (le_max_left _ _))
    (fun i _ hi ↦ schmidtProb_zero_past_rank ψ
      (hr.trans (le_of_not_gt (mt Finset.mem_range.mpr hi))))

private theorem bell_prob_uniform (k : ℕ) {i : ℕ} (hi : i < Fintype.card (BellHalf k)) :
    schmidtProb (bellPureVector k) i = (Fintype.card (BellHalf k) : ℝ)⁻¹ := by
  let X := BellHalf k
  let e : Fin (Fintype.card X) ≃ X := Fintype.equivOfCardEq (Fintype.card_fin _)
  let H := (bellPureVector k).state.marginalB.pos.isHermitian
  have hm : (bellPureVector k).state.marginalB.matrix =
      algebraMap ℝ (CMatrix X) (Fintype.card X : ℝ)⁻¹ := by
    rw [bellPureVector, PureVector.maximallyEntangled_marginalB, State.maximallyMixed_matrix,
      Algebra.algebraMap_eq_smul_one]
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
  have h := H.eigenvalues_mem_spectrum_real (e ⟨i,hi⟩)
  have hs : spectrum ℝ (bellPureVector k).state.marginalB.matrix =
      {(Fintype.card X : ℝ)⁻¹} := by rw [hm, spectrum.scalar_eq]
  rw [hs, Set.mem_singleton_iff] at h
  change H.eigenvalues₀ (e.symm (e ⟨i,hi⟩)) = _ at h
  rw [Equiv.symm_apply_apply] at h
  rw [schmidtProb, dite_eq_left hi]
  exact h

/-- Nielsen's inequalities for a Bell supply and an arbitrary low-rank target. -/
theorem bell_schmidtMajorizedBy_of_rank (k : ℕ) (ψ : PureVector (a × b))
    (hr : ψ.amplitudeMatrix.rank ≤ 2 ^ k) : SchmidtMajorizedBy (bellPureVector k) ψ := by
  let d := Fintype.card (BellHalf k)
  have hd : d = 2 ^ k := by simp [d, tensorPower_card]
  have htarget := schmidtPrefix_one_of_rank_le ψ (hr.trans hd.ge)
  intro j
  rcases le_total d j with hj | hj
  · rw [schmidtPrefix_eq_one_of_card_le _ hj, ← htarget]
    exact schmidtPrefix_mono ψ hj
  by_cases hu : (d : ℝ)⁻¹ ≤ schmidtProb ψ j
  · refine Finset.sum_le_sum fun i hi ↦ ?_
    have hij := Finset.mem_range.mp hi
    rw [bell_prob_uniform k (hij.trans_le hj)]
    exact hu.trans (schmidtProb_antitone ψ hij.le)
  have ht := schmidtPrefix_eq_one_of_card_le (bellPureVector k) (le_refl d)
  unfold schmidtPrefix at ht htarget ⊢
  rw [← Finset.sum_range_add_sum_Ico _ hj] at ht htarget
  have he : ∑ i ∈ Finset.Ico j d, schmidtProb ψ i ≤
      ∑ i ∈ Finset.Ico j d, schmidtProb (bellPureVector k) i := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi
    rw [bell_prob_uniform k h₂]
    exact (schmidtProb_antitone ψ h₁).trans (le_of_not_ge hu)
  linarith

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
/-- The truncated stock is prepared exactly from its allocated Bell pairs by #6. -/
theorem WeakStock.exists_nielsen_stock (gates : List (Gate a b)) {M δ : ℝ}
    (hM : m0 ≤ M) (hδ : 0 < δ) (hlog : Real.logb 2 (1 / δ) ≤ M) :
    let X := Slot (stockList M gates).length
    let k := ⌈10000 * M⌉₊
    ∃ (ψ : PureVector (X × X)) (P : MultiRoundLOCC (BellHalf k) (BellHalf k) X X),
      SchmidtMajorizedBy (bellPureVector k) ψ ∧ P.maxBellCost = 0 ∧
      P.realization.applyState (bellResource k) = ψ.state ∧
      traceNorm (ψ.state.matrix - (ideal (stockList M gates)).state.matrix) ≤ δ / 2 ∧
      k + 2 * teleReserve M ≤ ⌈11000 * M⌉₊ := by
  obtain ⟨ψ,hr,herr,hsize⟩ := exists_truncated_stock gates hM hδ hlog
  have hm := bell_schmidtMajorizedBy_of_rank _ ψ hr
  obtain ⟨P,hP,he⟩ := (nielsen_pureStateMajorization_iff _ _).mpr hm
  exact ⟨ψ,P,hm,hP,by rw [bellResource_eq_bellPureVector, he],
    by rw [← neg_sub, traceNorm_neg]; exact herr,hsize⟩

end
end Decoupling.LOCC
