import Decoupling.LOCC.ConversionRates

/-!
# Operational conversion rates in liminf form

The eventual rate predicate need not hold at the limiting value itself.
Taking the supremum recovers the supremum of the liminfs, including when
the rates are unbounded.
-/

open QIT Filter
open scoped ENNReal Topology
namespace Decoupling.LOCC
noncomputable section

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

private theorem below_liminf {m q : ℕ → ℕ} (hm : Tendsto m atTop atTop) {r : ℝ≥0∞}
    (hr : ∀ᶠ n in atTop, r * (m n : ℝ≥0∞) ≤ q n) :
    r ≤ liminf (fun n ↦ (q n : ℝ≥0∞) / m n) atTop := by
  apply le_liminf_of_le (by isBoundedDefault)
  filter_upwards [hm.eventually (eventually_gt_atTop 0),hr] with n hn h
  exact (ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hn.ne'))
    (.inl (ENNReal.natCast_ne_top _))).mpr h

private theorem below_eventually {m q : ℕ → ℕ} (hm : Tendsto m atTop atTop) {r : ℝ≥0∞}
    (hr : r < liminf (fun n ↦ (q n : ℝ≥0∞) / m n) atTop) :
    ∀ᶠ n in atTop, r * (m n : ℝ≥0∞) ≤ q n := by
  filter_upwards [hm.eventually (eventually_gt_atTop 0), eventually_lt_of_lt_liminf hr]
    with n hn h
  exact (ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hn.ne'))
    (.inl (ENNReal.natCast_ne_top _))).mp h.le

private theorem rate_le_of_lt {r s : ℝ≥0∞} (h : ∀ t, t < r → t ≤ s) : r ≤ s := by
  apply le_of_forall_lt
  intro t ht
  obtain ⟨u,hu,hu'⟩ := exists_between ht
  exact hu.trans_le (h u hu')

/-- Supremum of the output/input liminfs for vanishing error `e`. -/
def conversionLiminf (ρ : State (a × b)) (σ : State (c × d))
    (e : ∀ {q : ℕ}, State (c × d) → State (TensorPower c q × TensorPower d q) → ℝ) :
    ℝ≥0∞ :=
  sSup {r | ∃ (m q : ℕ → ℕ)
    (P : ∀ n, MultiRoundLOCC (TensorPower a (m n) × BellHalf 0)
      (TensorPower b (m n) × BellHalf 0) (TensorPower c (q n)) (TensorPower d (q n))),
    Tendsto m atTop atTop ∧
    Tendsto (fun n ↦ e σ ((protocolEffectiveChannel 0 (P n)).applyState
      (ρ.tensorPowerBipartite (m n)))) atTop (𝓝 0) ∧
    r = liminf (fun n ↦ (q n : ℝ≥0∞) / m n) atTop}

/-- The catalytic version requires exact marginal return at every length. -/
def catalyticConversionLiminf (ρ : State (a × b)) (σ : State (c × d))
    (e : ∀ {q : ℕ}, State (c × d) → State (TensorPower c q × TensorPower d q) → ℝ) :
    ℝ≥0∞ :=
  sSup {r | ∃ (m q kA kB : ℕ → ℕ) (κ : ∀ n, State (Fin (kA n) × Fin (kB n)))
    (P : ∀ n, MultiRoundLOCC ((TensorPower a (m n) × BellHalf 0) × Fin (kA n))
      ((TensorPower b (m n) × BellHalf 0) × Fin (kB n))
      (TensorPower c (q n) × Fin (kA n)) (TensorPower d (q n) × Fin (kB n))),
    Tendsto m atTop atTop ∧
    Tendsto (fun n ↦ e σ (catalyticOutputs
      ((P n).realization.applyState (catalyticInput ρ (κ n) (m := m n))))) atTop (𝓝 0) ∧
    (∀ n, catalyticCatalyst
      ((P n).realization.applyState (catalyticInput ρ (κ n) (m := m n))) = κ n) ∧
    r = liminf (fun n ↦ (q n : ℝ≥0∞) / m n) atTop}

/-- The four operational suprema coincide with their paper definitions,
without a distillability assumption or an assumption of attainment. -/
theorem conversionRates_eq_liminf (ρ : State (a × b)) (σ : State (c × d)) :
    conversionRate ρ σ = conversionLiminf ρ σ (fun τ ξ ↦ jointError τ ξ) ∧
    conversionRateMarginal ρ σ = conversionLiminf ρ σ (fun τ ξ ↦ marginalError τ ξ) ∧
    conversionRateCatalytic ρ σ = catalyticConversionLiminf ρ σ (fun τ ξ ↦ jointError τ ξ) ∧
    conversionRateCatalyticMarginal ρ σ =
      catalyticConversionLiminf ρ σ (fun τ ξ ↦ marginalError τ ξ) := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    refine le_antisymm (sSup_le ?_) (sSup_le ?_)
    · first
      | rintro r ⟨m,q,kA,kB,κ,P,hm,he,hκ,hr⟩
        exact (below_liminf hm hr).trans (le_sSup ⟨m,q,kA,kB,κ,P,hm,he,hκ,rfl⟩)
      | rintro r ⟨m,q,P,hm,he,hr⟩
        exact (below_liminf hm hr).trans (le_sSup ⟨m,q,P,hm,he,rfl⟩)
    · first
      | rintro r ⟨m,q,kA,kB,κ,P,hm,he,hκ,rfl⟩
        exact rate_le_of_lt fun t ht ↦
          le_sSup ⟨m,q,kA,kB,κ,P,hm,he,hκ,below_eventually hm ht⟩
      | rintro r ⟨m,q,P,hm,he,rfl⟩
        exact rate_le_of_lt fun t ht ↦
          le_sSup ⟨m,q,P,hm,he,below_eventually hm ht⟩

end
end Decoupling.LOCC
