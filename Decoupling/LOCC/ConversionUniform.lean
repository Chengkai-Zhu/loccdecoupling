import Decoupling.LOCC.RepairOracleGeneral
import Decoupling.LOCC.CostReciprocal
import Decoupling.LOCC.ConversionSymmetry

/-!
# Uniform repair and exact marginal averaging

The common marginal is the arithmetic mean of the original marginals.
The repair slope can be fixed as a function of the distance before
choosing a nominal input at that distance.
-/

open QIT Matrix Filter Decoupling.Converse
open scoped Topology ENNReal

namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Public shuffling preserves the sum of the marginals. In particular
the average has half trace distance at most half the marginal error. -/
theorem conversionSymmetrize_mean {q : ℕ} (σ : State (a × b)) (hq : 0 < q)
    (ω : State (TensorPower a q × TensorPower b q)) :
    ∃ (τ : State (TensorPower a q × TensorPower b q)) (μ : State (a × b)),
      ConversionStep 0 0 ω τ ∧ (∀ i : Fin q, pairMarginal a b i τ = μ) ∧
      μ.matrix = (q : ℂ)⁻¹ • ∑ i : Fin q, (pairMarginal a b i ω).matrix ∧
      μ.normalizedTraceDistance σ ≤ (1/2 : ℝ) * marginalError σ ω := by
  obtain ⟨τ, ht, he⟩ := exists_conversionShuffle ω
  let p := uniformPermScalar q
  have hs : (∑ _ : Equiv.Perm (Fin q), p) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have hm (i : Fin q) : (pairMarginal a b i τ).matrix =
      ∑ π : Equiv.Perm (Fin q), (p : ℂ) • (pairMarginal a b (π⁻¹ i) ω).matrix := by
    change (pairMarginalChannel a b q i).map τ.matrix = _
    rw [he, map_sum]
    apply Finset.sum_congr rfl
    intro π _
    rw [map_smul, ← pairMarginal_permute ω π i]
    rfl
  let j : Fin q := ⟨0,hq⟩
  let μ := pairMarginal a b j τ
  have hμ (i : Fin q) : pairMarginal a b i τ = μ := by
    apply State.ext
    unfold μ
    rw [hm, hm]
    apply Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap i j))
    intro π
    simp [Equiv.Perm.mul_apply]
  have hsum : (q : ℂ) • μ.matrix = ∑ i : Fin q, (pairMarginal a b i ω).matrix := by
    calc
      _ = ∑ i : Fin q, (pairMarginal a b i τ).matrix := by
        simp [hμ, ← Nat.cast_smul_eq_nsmul ℂ]
      _ = ∑ π : Equiv.Perm (Fin q),
          (p : ℂ) • ∑ i : Fin q, (pairMarginal a b i ω).matrix := by
        simp_rw [hm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro π _
        rw [← Finset.smul_sum, Equiv.sum_comp (π⁻¹) (fun i ↦ (pairMarginal a b i ω).matrix)]
      _ = _ := by rw [← Finset.sum_smul, ← Complex.ofReal_sum, hs, Complex.ofReal_one, one_smul]
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ⟨τ,μ,ht,hμ,by rw [← hsum, inv_smul_smul₀ hq'],?_⟩
  have hd : (q : ℂ) • (μ.matrix - σ.matrix) =
      ∑ i : Fin q, ((pairMarginal a b i ω).matrix - σ.matrix) := by
    rw [smul_sub, hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  have h := traceNorm_sum_le_sum_traceNorm Finset.univ
    (fun i : Fin q ↦ (pairMarginal a b i ω).matrix - σ.matrix)
  rw [← hd, ← Complex.ofReal_natCast, traceNorm_real_smul_eq (Nat.cast_nonneg q)] at h
  have hle : (q : ℝ) * traceNorm (μ.matrix - σ.matrix) ≤ (q : ℝ) * marginalError σ ω := by
    apply h.trans
    calc
      _ ≤ ∑ _ : Fin q, marginalError σ ω :=
        Finset.sum_le_sum fun i _ ↦ le_csSup (Set.finite_range _).bddAbove ⟨i,rfl⟩
      _ = _ := by simp [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left hle (by positivity)) (by norm_num)

/-- Unused pairs let every feasible repair slope be increased. -/
theorem MixedRepair.raise {μ σ : State (a × b)} {κ g : ℝ}
    (h : MixedRepair μ σ κ) (hkg : κ ≤ g) : MixedRepair μ σ g := by
  obtain ⟨B,A,ε,hA,hB,hε,herr⟩ := h
  refine ⟨fun n ↦ B n + ⌈(g-κ) * n⌉₊, A, ε, ?_, ?_, hε, herr⟩
  · intro n
    obtain ⟨P,hP,he⟩ := (hA n).protocol (Nat.le_add_right _ ⌈(g-κ) * n⌉₊)
    rw [← he]
    exact BellRealizable.effective P hP
  · have hc : Tendsto (fun n : ℕ ↦ (⌈(g-κ) * n⌉₊ : ℝ) / n) atTop (𝓝 (g-κ)) :=
      (tendsto_nat_ceil_mul_div_atTop (sub_nonneg.mpr hkg)).comp tendsto_natCast_atTop_atTop
    have hl := hB.add (hc.sub_const (g-κ))
    rw [sub_self, add_zero] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    push_cast
    field_simp
    ring

/-- A common nonnegative slope tending to zero works at each distance.
Each block error sequence in `MixedRepair` is uniform over actual inputs.
The nominal input is fixed before the block length tends to infinity. -/
theorem mixedRepair_modulus (σ : State (a × b)) :
    ∃ κ : ℝ → ℝ, κ 0 = 0 ∧ Tendsto κ (𝓝 0) (𝓝 0) ∧
      ∀ μ : State (a × b), MixedRepair μ σ (κ (μ.normalizedTraceDistance σ)) := by
  let S (δ : ℝ) := {g : ℝ | 0 ≤ g ∧ ∀ μ : State (a × b),
    μ.normalizedTraceDistance σ = δ → MixedRepair μ σ g}
  have hS (δ : ℝ) : (S δ).Nonempty := by
    refine ⟨repairTeleportationCost a b, Nat.cast_nonneg _,fun μ _ ↦ ?_⟩
    have h := mixedRepair_binary μ σ 1
    simpa using h
  have h0 (δ : ℝ) : 0 ≤ sInf (S δ) := le_csInf (hS δ) fun _ hg ↦ hg.1
  have hb (δ : ℝ) : BddBelow (S δ) := ⟨0,fun _ hg ↦ hg.1⟩
  let κ (δ : ℝ) := sInf (S δ) + |δ|
  have hk : κ 0 = 0 := by
    simp only [κ, abs_zero, add_zero]
    exact le_antisymm (csInf_le (hb 0) ⟨le_rfl,fun _ h ↦ mixedRepair_of_distance_zero h⟩) (h0 _)
  refine ⟨κ,hk,?_,?_⟩
  · apply Metric.tendsto_nhds_nhds.mpr
    intro ε hε
    obtain ⟨γ,hγ,hr⟩ := mixedRepairNear_general σ (ε/2) (half_pos hε)
    refine ⟨min (γ/2) (ε/2), by positivity, fun δ hδ ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, lt_min_iff] at hδ
    have hs : ε/2 ∈ S δ := by
      refine ⟨(half_pos hε).le,fun μ hμ ↦ ?_⟩
      change (1/2 : ℝ) * μ.traceNormDistance σ = δ at hμ
      obtain ⟨g,hg,h⟩ := hr μ (by linarith [le_abs_self δ,hδ.1])
      exact h.raise hg.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ κ δ from add_nonneg (h0 _) (abs_nonneg _))]
    exact (add_lt_add_of_le_of_lt (csInf_le (hb δ) hs) hδ.2).trans_eq (add_halves ε)
  · intro μ
    by_cases he : μ.normalizedTraceDistance σ = 0
    · rw [he,hk]
      exact mixedRepair_of_distance_zero he
    have hlt : sInf (S (μ.normalizedTraceDistance σ)) < κ (μ.normalizedTraceDistance σ) :=
      lt_add_of_pos_right _ (abs_pos.mpr he)
    obtain ⟨g,hg,hg'⟩ := exists_lt_of_csInf_lt (hS _) hlt
    exact (hg.2 μ rfl).raise hg'.le

/-- Exact marginal catalyst return has the same reciprocal preparation
cost for both error criteria, including the infinite-rate endpoint. -/
theorem catalyticPreparation_reciprocals (σ : State (a × b)) :
    (conversionRateCatalytic phi2State σ)⁻¹ = entanglementCost σ ∧
    (conversionRateCatalyticMarginal phi2State σ)⁻¹ = marginalPreparationCost σ := by
  rw [conversionRateCatalytic_phi2_eq_inv, conversionRateCatalyticMarginal_phi2_eq_inv,
    marginalPreparationCost_eq_entanglementCost, inv_inv]
  exact ⟨rfl,rfl⟩

end Decoupling.LOCC
