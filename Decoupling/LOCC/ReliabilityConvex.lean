import Decoupling.LOCC.ReliabilityConvexProtocol

/-! # Convexity of the operational entanglement cost

Prepare the two source stocks at slightly enlarged rates. Bernoulli sampling
succeeds with high probability using sublinear extra stock for each source.
First let the requested length tend to infinity and then send the slack to zero.
-/

open scoped BigOperators ComplexOrder MatrixOrder ENNReal Topology
open QIT Filter

namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

private theorem stock_tendsto (p : unitInterval) (hp : 0 < (p : ℝ)) :
    Tendsto (flaggedPreparationBudget p) atTop atTop := by
  refine tendsto_atTop.2 fun m ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt ((m : ℝ) / (p : ℝ))
  filter_upwards [eventually_ge_atTop N] with n hn
  have h : (m : ℝ) ≤ (n : ℝ) * p :=
    (div_le_iff₀ hp).mp (hN.le.trans (by exact_mod_cast hn))
  exact_mod_cast h.trans (le_flaggedPreparationBudget p n)

private theorem stock_rate (p : unitInterval) (hp : 0 < (p : ℝ)) {r δ : ℝ} (hr : 0 ≤ r)
    (hδ : 0 < δ) {k : ℕ → ℕ}
    (hk : ∀ᶠ m in atTop, (k m : ℝ≥0∞) ≤ ENNReal.ofReal r * m) :
    ∀ᶠ n in atTop, (k (flaggedPreparationBudget p n) : ℝ) ≤
      r * ((p : ℝ) + δ) * n := by
  filter_upwards [(stock_tendsto p hp).eventually hk, flaggedPreparationBudget_eventually_le p hδ]
    with n h₁ h₂
  have h₃ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.natCast_ne_top _)) h₁
  rw [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_natCast] at h₃
  rw [mul_assoc]
  exact h₃.trans (mul_le_mul_of_nonneg_left h₂ hr)

private theorem convex_bound (ρ σ : State (a × b)) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hq : 0 < 1 - (p : ℝ)) {r s δ : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hδ : 0 < δ) (hρ : achievablePrepRate ρ (ENNReal.ofReal r))
    (hσ : achievablePrepRate σ (ENNReal.ofReal s)) :
    (entanglementCost (convexMix p p.2.1 p.2.2 ρ σ)).toReal ≤
      r * (1 - (p : ℝ) + δ) + s * ((p : ℝ) + δ) := by
  obtain ⟨b₁, P, he₁, hb₁⟩ := hρ
  obtain ⟨b₂, Q, he₂, hb₂⟩ := hσ
  let q := oneMinusUnitInterval p
  let m := flaggedPreparationBudget q
  let k := flaggedPreparationBudget p
  let B := fun n ↦ b₁ (m n) + b₂ (k n)
  choose T _ hT using fun n ↦ reliabilityMixPrepare ρ σ p n (m n) (k n)
    (P (m n)) (Q (k n))
  have he : Tendsto (fun n ↦ preparationError (B n) (T n)
      ((convexMix p p.2.1 p.2.2 ρ σ).tensorPowerBipartite n)) atTop (𝓝 0) := by
    have hs₁ := he₁.comp (stock_tendsto q hq)
    have hs₂ := he₂.comp (stock_tendsto p hp)
    have ht := ((tendsto_flaggedTailWeight q).const_mul 2).add
      ((tendsto_flaggedTailWeight p).const_mul 2)
    have h := (hs₁.add hs₂).add ht
    simp only [mul_zero, zero_add] at h
    exact squeeze_zero (fun _ ↦ preparationError_nonneg _ _ _) hT h
  have hnonneg : 0 ≤ r * (1 - (p : ℝ) + δ) + s * ((p : ℝ) + δ) :=
    add_nonneg (mul_nonneg hr (add_nonneg hq.le hδ.le)) (mul_nonneg hs (add_nonneg hp.le hδ.le))
  apply ENNReal.toReal_le_of_le_ofReal hnonneg
  apply entanglementCost_le_of_protocols_ofReal (budget := B) (P := T) he hnonneg
  filter_upwards [stock_rate q hq hr hδ hb₁, stock_rate p hp hs hδ hb₂] with n hn hn'
  dsimp only [B]
  rw [add_mul, Nat.cast_add]
  exact add_le_add hn hn'

/-- Operational convexity for the full adaptive-LOCC cost, with arbitrary mixed endpoints. -/
theorem entanglementCost_convex (ρ χ : State (a × b)) : ECConvexityHypothesis ρ χ := by
  intro t ht ht'
  rcases ht.eq_or_lt with rfl | h0
  · simp
  rcases ht'.eq_or_lt with rfl | h1
  · simp
  let r := (entanglementCost ρ).toReal
  let s := (entanglementCost χ).toReal
  let f := fun δ : ℝ ↦ (r + δ) * (1 - t + δ) + (s + δ) * (t + δ)
  have htend : Tendsto f (𝓝[>] 0) (𝓝 ((1 - t) * r + t * s)) := by
    have hc : Continuous f := by unfold f; fun_prop
    simpa only [f, add_zero, mul_comm r, mul_comm s] using
      (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
  apply ge_of_tendsto htend
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  change 0 < δ at hδ
  have hρ := achievablePrepRate_of_lt_entanglementCost ρ
    ((ENNReal.lt_ofReal_iff_toReal_lt (reliabilityECFinite ρ)).mpr (lt_add_of_pos_right r hδ))
  have hχ := achievablePrepRate_of_lt_entanglementCost χ
    ((ENNReal.lt_ofReal_iff_toReal_lt (reliabilityECFinite χ)).mpr (lt_add_of_pos_right s hδ))
  exact convex_bound ρ χ ⟨t, ht, ht'⟩ h0 (sub_pos.mpr h1)
    (add_nonneg ENNReal.toReal_nonneg hδ.le) (add_nonneg ENNReal.toReal_nonneg hδ.le) hδ hρ hχ

end Decoupling.LOCC
