import Decoupling.LOCC.SignCorrectionTruncation
import Decoupling.LOCC.SignCorrectionSlot
import QIT.States.Geometry.FuchsVdG
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Truncating the actual weak-pair amplitudes

For step 4 of Lemma `sm:lem:simulation`, turn the probability estimate into a
bipartite pure state on the weak slots. Its coefficient matrix has bounded rank
and its full trace norm distance from the ideal product is at most `δ / 2`.
The diagonal amplitudes retain the complex phases of every kept term.
Teleportation pairs are separate, as in the definition of `rootCfg`.
-/

open QIT

namespace Decoupling.LOCC.WeakStock

noncomputable section

/-- Diagonal amplitudes of the weak part of the stock in the two local wire orders. -/
def coeff (l : List ℕ) (s : Slot l.length) : ℂ :=
  ∏ i, weakPairAmp ((1 / 2 : ℝ) ^ l.get i) (s i, s i)

theorem normSq_coeff (l : List ℕ) (s : Slot l.length) :
    Complex.normSq (coeff l s) = prob l s := by
  rw [coeff, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  generalize s i = b
  fin_cases b <;> simp [weakPairAmp, pairProb, Complex.normSq_mul,
    Complex.normSq_ofReal, -Complex.ofReal_cos, -Complex.ofReal_sin, sq]

/-- A bipartite pure vector supported on matching pairs of strings. -/
private def diagPure {ι : Type} [Fintype ι] [DecidableEq ι]
    (v : ι → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1) : PureVector (ι × ι) where
  amp z := if z.1 = z.2 then v z.1 else 0
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace]
    simp [dotProduct, Fintype.sum_prod_type]
    have h := congrArg Complex.ofReal hv
    rw [Complex.ofReal_sum, Complex.ofReal_one] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h
    rw [Complex.normSq_eq_conj_mul_self, mul_comm]

/-- The ideal weak stock, before the cutoff. -/
def ideal (l : List ℕ) : PureVector (Slot l.length × Slot l.length) :=
  diagPure (coeff l) (by simp only [normSq_coeff, sum_prob])

/-- The ideal state is exactly the tensor product of `weakPairAmp` in slot order. -/
theorem ideal_amp (l : List ℕ) (s t : Slot l.length) :
    (ideal l).amp (s, t) = ∏ i, weakPairAmp ((1 / 2 : ℝ) ^ l.get i) (s i, t i) := by
  change (if s = t then coeff l s else 0) = _
  split
  · subst t
    rfl
  · rename_i h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have h0 : (s i, t i) ≠ ((0, 0) : Fin 2 × Fin 2) :=
      fun he ↦ hi ((congrArg Prod.fst he).trans (congrArg Prod.snd he).symm)
    have h1 : (s i, t i) ≠ ((1, 1) : Fin 2 × Fin 2) :=
      fun he ↦ hi ((congrArg Prod.fst he).trans (congrArg Prod.snd he).symm)
    rw [weakPairAmp, ite_eq_right h0, ite_eq_right h1]

/-- Cut the entries and divide the retained complex amplitudes by their common norm. -/
def cutCoeff (l : List ℕ) (B : ℝ) (s : Slot l.length) : ℂ :=
  if (2 : ℝ) ^ (-B) ≤ prob l s then
    coeff l s / (Real.sqrt (1 - discarded (prob l) B) : ℂ) else 0

theorem normSq_cutCoeff (l : List ℕ) (B : ℝ) (hd : discarded (prob l) B < 1)
    (s : Slot l.length) :
    Complex.normSq (cutCoeff l B s) = normalized (prob l) B s := by
  unfold cutCoeff normalized
  split
  · rw [Complex.normSq_div, normSq_coeff, Complex.normSq_ofReal,
      Real.mul_self_sqrt (sub_nonneg.mpr hd.le)]
  · simp

/-- Normalized truncation of the weak-pair product, retaining relative phases. -/
def truncated (l : List ℕ) (B : ℝ) (hd : discarded (prob l) B < 1) :
    PureVector (Slot l.length × Slot l.length) :=
  diagPure (cutCoeff l B) (by
    simp only [normSq_cutCoeff l B hd]
    exact sum_normalized _ _ (sum_prob _) hd)

theorem truncated_rank_le (l : List ℕ) (B : ℝ) (hd : discarded (prob l) B < 1) :
    (truncated l B hd).amplitudeMatrix.rank ≤ 2 ^ ⌈B⌉₊ := by
  classical
  have he : (truncated l B hd).amplitudeMatrix = Matrix.diagonal (cutCoeff l B) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [truncated, diagPure, Matrix.diagonal]
    · simp [truncated, diagPure, Matrix.diagonal, h, Ne.symm h]
  rw [he, Matrix.rank_diagonal, Fintype.card_subtype]
  refine (Finset.card_le_card ?_).trans (card_kept_le (prob l) B (prob_nonneg l) (sum_prob l))
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  by_contra h
  exact (Finset.mem_filter.mp hi).2 (ite_eq_right h)

theorem overlapSq_truncated (l : List ℕ) (B : ℝ) (hd : discarded (prob l) B < 1) :
    (ideal l).overlapSq (truncated l B hd) = 1 - discarded (prob l) B := by
  have he : (ideal l).overlap (truncated l B hd) =
      ((1 - discarded (prob l) B : ℝ) : ℂ) /
        (Real.sqrt (1 - discarded (prob l) B) : ℂ) := by
    have hsum : ∑ i ∈ kept (prob l) B, prob l i = 1 - discarded (prob l) B := by
      linarith [kept_add_discarded (prob l) B, sum_prob l]
    simp [PureVector.overlap, ideal, truncated, diagPure, Fintype.sum_prod_type,
      -Complex.ofReal_sub]
    conv_rhs => lhs; rw [← hsum, Complex.ofReal_sum]
    rw [Finset.sum_div, kept, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold cutCoeff
    split
    · rw [← mul_div_assoc, ← Complex.normSq_eq_conj_mul_self, normSq_coeff]
    · simp
  rw [PureVector.overlapSq_eq_normSq, he, Complex.normSq_div, Complex.normSq_ofReal,
    Complex.normSq_ofReal, Real.mul_self_sqrt (sub_nonneg.mpr hd.le),
    mul_div_cancel_right₀ _ (sub_pos.mpr hd).ne']

/-- The bound applies to the actual reserved list at `hmax gates` without
any dependence on the number of gates, their dimensions, or the cutoff. -/
theorem exists_truncated_stock {a b : Type} (gates : List (Gate a b)) {M δ : ℝ}
    (hM : m0 ≤ M) (hδ : 0 < δ) (hlog : Real.logb 2 (1 / δ) ≤ M) :
    ∃ ψ : PureVector (Slot (stockList M gates).length × Slot (stockList M gates).length),
      ψ.amplitudeMatrix.rank ≤ 2 ^ ⌈10000 * M⌉₊ ∧
      traceNorm ((ideal (stockList M gates)).state.matrix - ψ.state.matrix) ≤ δ / 2 ∧
      ⌈10000 * M⌉₊ + 2 * teleReserve M ≤ ⌈11000 * M⌉₊ := by
  have hd : discarded (prob (stockList M gates)) (10000 * M) < 1 :=
    discarded_groups_lt_one hM (hmax gates)
  refine ⟨truncated _ _ hd, truncated_rank_le _ _ hd, ?_, total_budget_le hM⟩
  have ht := PureVector.normalizedTraceDistance_le_sqrt_one_sub_overlapSq
    (ideal (stockList M gates)) (truncated _ _ hd)
  rw [overlapSq_truncated, sub_sub_cancel] at ht
  unfold State.normalizedTraceDistance QIT.normalizedTraceDistance QIT.traceNormDistance at ht
  have herr : 2 * Real.sqrt (discarded (prob (stockList M gates)) (10000 * M)) ≤ δ / 2 :=
    truncation_error_le hM hδ hlog (hmax gates)
  linarith

end
end Decoupling.LOCC.WeakStock
