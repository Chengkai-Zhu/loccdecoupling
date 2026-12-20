import Decoupling.LOCC.Operational
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Real
import Mathlib.Order.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Basic

/-!
# Operational reliability rate

This module defines the operational reliability function `β_ρ(γ)` of the paper
(Eq. `eq:beta` and Eq. `sm:eq:reliability`) from the certified IID operational
error `iidOperationalError n schedule ρ`.

For an error sequence `e : ℕ → ℝ`, `errExponent e` is the lower error exponent
`liminf (-log (e n)) / n`, valued in `ℝ≥0∞`, with the explicit convention
`-log 0 = +∞`: `errTerm 0 n = ⊤`.  Here `log` is the natural logarithm
(nats), whereas the manuscript's logarithms are base two; consequently the
paper's error exponent `γ` (in bits) corresponds to the Lean exponent
`γ * Real.log 2` (`reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2))` is
the paper's `β_ρ(γ)`). A Bell-budget schedule `schedule : ℕ → ℕ`
is admissible at exponent `γ` when the IID operational errors
`e_n(schedule n; ρ)` tend to zero and their error exponent is at least `γ`.
The reliability rate `reliabilityRate ρ γ` is the infimum of
`limsup (schedule n) / n` over all admissible schedules. Its value is `⊤`
when there is no admissible schedule, which is the extended-real reading of
the empty infimum; infinite limiting rates are likewise `⊤`.

We also define the protocol-sequence formulation `protocolReliabilityRate`
directly from adaptive multi-round LOCC protocols and prove it equal to
`reliabilityRate`, using near-optimizers of the operational infimum and a
super-exponentially decaying error tolerance.
-/

open scoped BigOperators ENNReal Topology

open Filter QIT

namespace Decoupling.LOCC

noncomputable section

/-! ## Error exponents with `-log 0 = +∞` -/

/-- The pointwise error-exponent term `-(log e) / n` (natural logarithm, nats),
with the explicit convention `-log 0 = +∞`. For positive `e` this is
`ENNReal.ofReal (-log e / n)`.  The manuscript's base-two exponent `γ`
corresponds to `γ * Real.log 2` here. -/
def errTerm (e : ℝ) (n : ℕ) : ℝ≥0∞ :=
  if e = 0 then ⊤ else ENNReal.ofReal (-(Real.log e) / (n : ℝ))

@[simp] theorem errTerm_zero (n : ℕ) : errTerm 0 n = ⊤ := by
  simp [errTerm]

private lemma errTerm_of_ne_zero {e : ℝ} (he : e ≠ 0) (n : ℕ) :
    errTerm e n = ENNReal.ofReal (-(Real.log e) / (n : ℝ)) := by
  simp [errTerm, he]

/-- Lower error exponent of a real error sequence, with `-log 0 = +∞`. -/
def errExponent (e : ℕ → ℝ) : ℝ≥0∞ :=
  liminf (fun n => errTerm (e n) n) atTop

theorem errExponent_def (e : ℕ → ℝ) :
    errExponent e = liminf (fun n => errTerm (e n) n) atTop := rfl

theorem errExponent_congr {e₁ e₂ : ℕ → ℝ} (h : e₁ =ᶠ[atTop] e₂) :
    errExponent e₁ = errExponent e₂ := by
  unfold errExponent
  refine liminf_congr ?_
  exact h.mono fun n hn => by rw [hn]

/-- An error sequence that is eventually exactly zero has exponent `+∞`. -/
theorem errExponent_eq_top_of_eventually_zero {e : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, e n = 0) : errExponent e = ⊤ := by
  unfold errExponent
  have h' : (fun n => errTerm (e n) n) =ᶠ[atTop] fun _ => (⊤ : ℝ≥0∞) :=
    h.mono fun n hn => by simp [errTerm, hn]
  rw [liminf_congr h']
  simp

theorem errExponent_zero : errExponent (fun _ : ℕ => (0 : ℝ)) = ⊤ :=
  errExponent_eq_top_of_eventually_zero (Eventually.of_forall fun _ => rfl)

private lemma errTerm_le_of_le {e₁ e₂ : ℝ} {n : ℕ} (h₀ : 0 ≤ e₁) (hle : e₁ ≤ e₂) :
    errTerm e₂ n ≤ errTerm e₁ n := by
  unfold errTerm
  by_cases h1 : e₁ = 0
  · rw [ite_eq_left h1]
    exact le_top
  · have hpos1 : 0 < e₁ := lt_of_le_of_ne h₀ (Ne.symm h1)
    have hpos2 : 0 < e₂ := lt_of_lt_of_le hpos1 hle
    rw [ite_eq_right h1, ite_eq_right (ne_of_gt hpos2)]
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hpos1 hle))
        (Nat.cast_nonneg n))

/-- Smaller nonnegative errors have larger error exponents. -/
theorem errExponent_antitone {e₁ e₂ : ℕ → ℝ}
    (h₀ : ∀ᶠ n in atTop, 0 ≤ e₁ n) (hle : ∀ᶠ n in atTop, e₁ n ≤ e₂ n) :
    errExponent e₂ ≤ errExponent e₁ := by
  unfold errExponent
  refine liminf_le_liminf ?_
  filter_upwards [h₀, hle] with n h0 hn
  exact errTerm_le_of_le h0 hn

/-! ## A fixed super-exponentially decaying tolerance -/

/-- The tolerance `errorTolerance n = 2^{-n²}` used to pass from the operational
infimum to actual protocols without changing the error exponent. -/
def errorTolerance (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (n * n)

theorem errorTolerance_pos (n : ℕ) : 0 < errorTolerance n := by
  unfold errorTolerance
  exact pow_pos (by norm_num) _

theorem errorTolerance_tendsto_zero : Tendsto errorTolerance atTop (𝓝 0) := by
  have hpow : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsq : Tendsto (fun n : ℕ => n * n) atTop atTop := by
    apply tendsto_atTop_atTop_of_monotone
    · intro m n hmn
      exact Nat.mul_le_mul hmn hmn
    · intro a
      refine ⟨a + 1, ?_⟩
      have h1 : a + 1 ≤ (a + 1) * (a + 1) := by
        have h := Nat.mul_le_mul_left (a + 1) (Nat.succ_le_succ (Nat.zero_le a))
        rw [Nat.mul_one] at h
        exact h
      exact le_trans (Nat.le_succ a) h1
  exact hpow.comp hsq

private lemma neg_log_errorTolerance_div (n : ℕ) (hn : 1 ≤ n) :
    -(Real.log (errorTolerance n)) / (n : ℝ) = (n : ℝ) * Real.log 2 := by
  unfold errorTolerance
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    have h : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [h, Real.log_inv]
  have hlog : Real.log ((1 / 2 : ℝ) ^ (n * n)) =
      -((n : ℝ) * (n : ℝ) * Real.log 2) := by
    rw [Real.log_pow, hhalf, Nat.cast_mul]
    ring
  rw [hlog]
  field_simp [ne_of_gt hnpos]

private lemma log_add_errorTolerance_ge (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 1 ≤ n) :
    -(Real.log (x + errorTolerance n)) / (n : ℝ) ≥
      min (-(Real.log x) / (n : ℝ)) ((n : ℝ) * Real.log 2) - Real.log 2 / (n : ℝ) := by
  have hδ : 0 < errorTolerance n := errorTolerance_pos n
  have hmax : 0 < max x (errorTolerance n) :=
    lt_of_lt_of_le hx (le_max_left x (errorTolerance n))
  have hle : x + errorTolerance n ≤ 2 * max x (errorTolerance n) := by
    have h1 : x ≤ max x (errorTolerance n) := le_max_left x (errorTolerance n)
    have h2 : errorTolerance n ≤ max x (errorTolerance n) :=
      le_max_right x (errorTolerance n)
    linarith
  have hlog_le : Real.log (x + errorTolerance n) ≤
      Real.log (2 * max x (errorTolerance n)) :=
    Real.log_le_log (add_pos hx hδ) hle
  have hlog_mul : Real.log (2 * max x (errorTolerance n)) =
      Real.log 2 + Real.log (max x (errorTolerance n)) := by
    exact Real.log_mul (by norm_num) (ne_of_gt hmax)
  have hlog_max : Real.log (max x (errorTolerance n)) =
      max (Real.log x) (Real.log (errorTolerance n)) := by
    rcases le_total x (errorTolerance n) with h | h
    · rw [max_eq_right h, max_eq_right (Real.log_le_log hx h)]
    · rw [max_eq_left h, max_eq_left (Real.log_le_log hδ h)]
  have hmin : min (-(Real.log x)) (-(Real.log (errorTolerance n))) =
      -(max (Real.log x) (Real.log (errorTolerance n))) := by
    rw [min_neg_neg]
  have hneg : min (-(Real.log x)) (-(Real.log (errorTolerance n))) - Real.log 2 ≤
      -(Real.log (x + errorTolerance n)) := by
    have h1 : Real.log (x + errorTolerance n) ≤
        Real.log 2 + max (Real.log x) (Real.log (errorTolerance n)) := by
      rw [← hlog_max, ← hlog_mul]
      exact hlog_le
    linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hdiv := div_le_div_of_nonneg_right hneg hnpos.le
  have hmin_div : min (-(Real.log x)) (-(Real.log (errorTolerance n))) / (n : ℝ) =
      min (-(Real.log x) / (n : ℝ)) (-(Real.log (errorTolerance n)) / (n : ℝ)) := by
    exact (min_div_div_right hnpos.le (-(Real.log x)) (-(Real.log (errorTolerance n)))).symm
  have htol : -(Real.log (errorTolerance n)) / (n : ℝ) = (n : ℝ) * Real.log 2 :=
    neg_log_errorTolerance_div n hn
  have hrhs :
      (min (-(Real.log x)) (-(Real.log (errorTolerance n))) - Real.log 2) / (n : ℝ) =
      min (-(Real.log x) / (n : ℝ)) ((n : ℝ) * Real.log 2) - Real.log 2 / (n : ℝ) := by
    rw [sub_div, hmin_div, htol]
  rw [← hrhs]
  exact hdiv

/-- Adding the super-exponentially decaying tolerance `2^{-n²}` to a nonnegative
error sequence does not decrease its lower error exponent. -/
theorem le_errExponent_add_errorTolerance {e : ℕ → ℝ} {γ : ℝ≥0∞}
    (h_nonneg : ∀ᶠ n in atTop, 0 ≤ e n)
    (hγ : γ ≤ errExponent e) :
    γ ≤ errExponent (fun n => e n + errorTolerance n) := by
  unfold errExponent at hγ ⊢
  rw [le_liminf_iff] at hγ ⊢
  intro y hy
  obtain ⟨z, hyz, hzγ⟩ := exists_between hy
  have hz_ev : ∀ᶠ n in atTop, z < errTerm (e n) n := hγ z hzγ
  have hy_top : y ≠ ⊤ := by
    rw [← lt_top_iff_ne_top]
    exact lt_of_lt_of_le hy le_top
  have hz_top : z ≠ ⊤ := by
    rw [← lt_top_iff_ne_top]
    exact lt_of_lt_of_le hzγ le_top
  have hyz_real : y.toReal < z.toReal :=
    (ENNReal.toReal_lt_toReal hy_top hz_top).2 hyz
  have hlin : Tendsto (fun n : ℕ => (n : ℝ) * Real.log 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (Real.log_pos (by norm_num))
  have hdiv : Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (Real.log 2)
  have hlin_ev : ∀ᶠ n : ℕ in atTop, z.toReal < (n : ℝ) * Real.log 2 :=
    hlin.eventually_gt_atTop z.toReal
  have hdiv_ev : ∀ᶠ n : ℕ in atTop, Real.log 2 / (n : ℝ) < z.toReal - y.toReal :=
    hdiv.eventually (Iio_mem_nhds (sub_pos.mpr hyz_real))
  have hy_eq : ENNReal.ofReal y.toReal = y := ENNReal.ofReal_toReal hy_top
  have hz_eq : ENNReal.ofReal z.toReal = z := ENNReal.ofReal_toReal hz_top
  filter_upwards [h_nonneg, hz_ev, hlin_ev, hdiv_ev, eventually_ge_atTop 1]
    with n hn_nonneg hzn hnlin hndiv hn1
  rw [← hy_eq]
  by_cases he0 : e n = 0
  · have hsum : e n + errorTolerance n = errorTolerance n := by rw [he0, zero_add]
    rw [hsum, errTerm_of_ne_zero (e := errorTolerance n)
      (ne_of_gt (errorTolerance_pos n)) n]
    rw [neg_log_errorTolerance_div n hn1]
    have hq : 0 < (n : ℝ) * Real.log 2 := lt_of_le_of_lt ENNReal.toReal_nonneg hnlin
    exact (ENNReal.ofReal_lt_ofReal_iff hq).2 (lt_trans hyz_real hnlin)
  · have hpos : 0 < e n := lt_of_le_of_ne hn_nonneg (Ne.symm he0)
    have hzn' : ENNReal.ofReal z.toReal <
        ENNReal.ofReal (-(Real.log (e n)) / (n : ℝ)) := by
      simpa only [hz_eq, errTerm_of_ne_zero he0 n] using hzn
    have hgt : z.toReal < -(Real.log (e n)) / (n : ℝ) :=
      ((ENNReal.ofReal_lt_ofReal_iff').1 hzn').1
    have hmin : z.toReal < min (-(Real.log (e n)) / (n : ℝ)) ((n : ℝ) * Real.log 2) :=
      lt_min hgt hnlin
    have hreal : y.toReal < -(Real.log (e n + errorTolerance n)) / (n : ℝ) := by
      have hlog := log_add_errorTolerance_ge (e n) hpos n hn1
      have hy_lt : y.toReal < z.toReal - Real.log 2 / (n : ℝ) := by linarith
      have hmin_sub : z.toReal - Real.log 2 / (n : ℝ) <
          min (-(Real.log (e n)) / (n : ℝ)) ((n : ℝ) * Real.log 2) - Real.log 2 / (n : ℝ) := by
        linarith
      linarith
    have hsum_ne : e n + errorTolerance n ≠ 0 :=
      ne_of_gt (add_pos hpos (errorTolerance_pos n))
    rw [errTerm_of_ne_zero (e := e n + errorTolerance n) hsum_ne n]
    have hq : 0 < -(Real.log (e n + errorTolerance n)) / (n : ℝ) :=
      lt_of_le_of_lt ENNReal.toReal_nonneg hreal
    exact (ENNReal.ofReal_lt_ofReal_iff hq).2 hreal

/-! ## IID operational error helper API -/

theorem iidOperationalError_nonneg {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (n budget : ℕ) (ρ : State (Prod a b)) :
    0 ≤ iidOperationalError n budget ρ :=
  operationalError_nonneg budget (ρ.tensorPowerBipartite n)

theorem iidOperationalError_le_protocolError {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (n budget : ℕ) (ρ : State (Prod a b))
    (P : MultiRoundLOCC (Prod (TensorPower a n) (BellHalf budget))
      (Prod (TensorPower b n) (BellHalf budget)) (TensorPower a n) (TensorPower b n)) :
    iidOperationalError n budget ρ ≤ protocolError budget P (ρ.tensorPowerBipartite n) :=
  operationalError_le_protocolError budget P (ρ.tensorPowerBipartite n)

/-- Every operational infimum at a fixed budget admits near-optimizing protocols. -/
theorem exists_protocolError_lt_add {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ) (ρ : State (Prod a b)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b,
      protocolError budget P ρ < operationalError budget ρ + δ := by
  have hlt : operationalError budget ρ < operationalError budget ρ + δ :=
    lt_add_of_pos_right _ hδ
  have hlt' : sInf (protocolErrorSet budget ρ) < sInf (protocolErrorSet budget ρ) + δ := hlt
  rcases exists_lt_of_csInf_lt (protocolErrorSet_nonempty budget ρ) hlt' with
    ⟨x, hx, hxlt⟩
  rcases hx with ⟨P, rfl⟩
  exact ⟨P, hxlt⟩

/-- The IID operational infimum at `(n, budget)` admits near-optimizing protocols. -/
theorem exists_iid_protocolError_lt_add {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (n budget : ℕ) (ρ : State (Prod a b))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : MultiRoundLOCC (Prod (TensorPower a n) (BellHalf budget))
      (Prod (TensorPower b n) (BellHalf budget)) (TensorPower a n) (TensorPower b n),
      protocolError budget P (ρ.tensorPowerBipartite n) <
        iidOperationalError n budget ρ + δ := by
  exact exists_protocolError_lt_add (a := TensorPower a n) (b := TensorPower b n)
    budget (ρ.tensorPowerBipartite n) hδ

/-! ## Admissibility and the reliability rate -/

/-- A Bell-budget schedule `schedule : ℕ → ℕ` is admissible at error exponent `γ`
for `ρ` if the IID operational errors `e_n(schedule n; ρ)` tend to zero and their
lower error exponent is at least `γ`. -/
def ReliabilityAdmissible {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) (γ : ℝ≥0∞)
    (schedule : ℕ → ℕ) : Prop :=
  Tendsto (fun n => iidOperationalError n (schedule n) ρ) atTop (𝓝 0) ∧
    γ ≤ errExponent (fun n => iidOperationalError n (schedule n) ρ)

theorem reliabilityAdmissible_iff {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {γ : ℝ≥0∞}
    {schedule : ℕ → ℕ} :
    ReliabilityAdmissible ρ γ schedule ↔
      Tendsto (fun n => iidOperationalError n (schedule n) ρ) atTop (𝓝 0) ∧
        γ ≤ errExponent (fun n => iidOperationalError n (schedule n) ρ) :=
  Iff.rfl

theorem ReliabilityAdmissible.tendsto_zero {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {γ : ℝ≥0∞}
    {schedule : ℕ → ℕ} (h : ReliabilityAdmissible ρ γ schedule) :
    Tendsto (fun n => iidOperationalError n (schedule n) ρ) atTop (𝓝 0) :=
  h.1

theorem ReliabilityAdmissible.le_errExponent {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {γ : ℝ≥0∞}
    {schedule : ℕ → ℕ} (h : ReliabilityAdmissible ρ γ schedule) :
    γ ≤ errExponent (fun n => iidOperationalError n (schedule n) ρ) :=
  h.2

theorem reliabilityAdmissible_of {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {γ : ℝ≥0∞}
    {schedule : ℕ → ℕ}
    (htend : Tendsto (fun n => iidOperationalError n (schedule n) ρ) atTop (𝓝 0))
    (hexp : γ ≤ errExponent (fun n => iidOperationalError n (schedule n) ρ)) :
    ReliabilityAdmissible ρ γ schedule :=
  ⟨htend, hexp⟩

/-- A schedule whose IID operational errors are eventually exactly zero is
admissible at every exponent. -/
theorem reliabilityAdmissible_of_eventually_zero {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {γ : ℝ≥0∞}
    {schedule : ℕ → ℕ}
    (hzero : ∀ᶠ n in atTop, iidOperationalError n (schedule n) ρ = 0) :
    ReliabilityAdmissible ρ γ schedule := by
  refine ⟨?_, ?_⟩
  · have he : (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop]
        fun n => iidOperationalError n (schedule n) ρ :=
      hzero.mono fun _ hn => hn.symm
    exact (tendsto_congr' he).1 tendsto_const_nhds
  · rw [errExponent_eq_top_of_eventually_zero hzero]
    exact le_top

/-- The normalized Bell-pair rate `schedule n / n` of a budget schedule. The value
at `n = 0` is irrelevant for `limsup` along `atTop`. -/
def budgetRate (schedule : ℕ → ℕ) : ℕ → ℝ≥0∞ :=
  fun n => (schedule n : ℝ≥0∞) / (n : ℝ≥0∞)

/-- The operational reliability function `β_ρ(γ)`: the infimum of limiting
Bell-pair rates `limsup (schedule n) / n` over schedules whose IID operational
error tends to zero with error exponent at least `γ`. If no schedule is
admissible, the infimum is `⊤`. -/
def reliabilityRate {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) (γ : ℝ≥0∞) : ℝ≥0∞ :=
  sInf { r : ℝ≥0∞ | ∃ schedule : ℕ → ℕ,
    ReliabilityAdmissible ρ γ schedule ∧ r = limsup (budgetRate schedule) atTop }

theorem reliabilityRate_def {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) (γ : ℝ≥0∞) :
    reliabilityRate ρ γ =
      sInf { r : ℝ≥0∞ | ∃ schedule : ℕ → ℕ,
        ReliabilityAdmissible ρ γ schedule ∧ r = limsup (budgetRate schedule) atTop } := rfl

/-- To prove `c ≤ reliabilityRate ρ γ` it suffices to bound the limiting rate of
every admissible schedule from below by `c`. -/
theorem le_reliabilityRate {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {γ c : ℝ≥0∞}
    (h : ∀ schedule : ℕ → ℕ, ReliabilityAdmissible ρ γ schedule →
      c ≤ limsup (budgetRate schedule) atTop) :
    c ≤ reliabilityRate ρ γ := by
  apply le_sInf
  rintro r ⟨schedule, hschedule, rfl⟩
  exact h schedule hschedule

/-- Every admissible schedule gives an upper bound on the reliability rate. -/
theorem reliabilityRate_le_of_admissible {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {γ : ℝ≥0∞}
    {schedule : ℕ → ℕ} (h : ReliabilityAdmissible ρ γ schedule) :
    reliabilityRate ρ γ ≤ limsup (budgetRate schedule) atTop :=
  sInf_le ⟨schedule, h, rfl⟩

/-- If there is no admissible schedule, the reliability rate is `+∞`. -/
theorem reliabilityRate_eq_top_of_no_admissible {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {γ : ℝ≥0∞}
    (h : ∀ schedule : ℕ → ℕ, ¬ ReliabilityAdmissible ρ γ schedule) :
    reliabilityRate ρ γ = ⊤ := by
  have hempty : { r : ℝ≥0∞ | ∃ schedule : ℕ → ℕ,
      ReliabilityAdmissible ρ γ schedule ∧ r = limsup (budgetRate schedule) atTop } = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨schedule, hschedule, _⟩
    exact h schedule hschedule
  rw [reliabilityRate_def, hempty]
  simp

/-- The reliability rate is `+∞` exactly when every admissible schedule has
infinite limiting rate. -/
theorem reliabilityRate_eq_top_iff {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {γ : ℝ≥0∞} :
    reliabilityRate ρ γ = ⊤ ↔
      ∀ schedule : ℕ → ℕ, ReliabilityAdmissible ρ γ schedule →
        limsup (budgetRate schedule) atTop = ⊤ := by
  constructor
  · intro htop schedule hschedule
    have hle := reliabilityRate_le_of_admissible (ρ := ρ) (γ := γ) hschedule
    rw [htop] at hle
    exact top_le_iff.mp hle
  · intro h
    apply top_le_iff.mp
    apply le_reliabilityRate
    intro schedule hschedule
    simp [h schedule hschedule]

/-- The operational reliability rate is nonincreasing in the error exponent. -/
theorem reliabilityRate_mono {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {γ₁ γ₂ : ℝ≥0∞}
    (h : γ₁ ≤ γ₂) :
    reliabilityRate ρ γ₁ ≤ reliabilityRate ρ γ₂ := by
  apply le_reliabilityRate
  intro schedule hschedule
  exact reliabilityRate_le_of_admissible (ρ := ρ) (γ := γ₁) (schedule := schedule)
    ⟨hschedule.tendsto_zero, h.trans hschedule.le_errExponent⟩

/-- Eventually equal budget schedules have eventually equal normalized rates. -/
theorem budgetRate_congr_eventuallyEq {schedule schedule' : ℕ → ℕ}
    (h : schedule =ᶠ[atTop] schedule') :
    budgetRate schedule =ᶠ[atTop] budgetRate schedule' :=
  h.mono fun n hn => by simp [budgetRate, hn]

/-- Eventually equal budget schedules have the same limiting rate. -/
theorem limsup_budgetRate_congr_eventuallyEq {schedule schedule' : ℕ → ℕ}
    (h : schedule =ᶠ[atTop] schedule') :
    limsup (budgetRate schedule) atTop = limsup (budgetRate schedule') atTop :=
  limsup_congr (budgetRate_congr_eventuallyEq h)

/-- Admissibility is invariant under changing a budget schedule at finitely many
indices. -/
theorem reliabilityAdmissible_congr_eventuallyEq {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {γ : ℝ≥0∞}
    {schedule schedule' : ℕ → ℕ} (h : schedule =ᶠ[atTop] schedule') :
    ReliabilityAdmissible ρ γ schedule ↔ ReliabilityAdmissible ρ γ schedule' := by
  have he : (fun n => iidOperationalError n (schedule n) ρ) =ᶠ[atTop]
      (fun n => iidOperationalError n (schedule' n) ρ) :=
    h.mono fun n hn => by dsimp only; rw [hn]
  have hexp := errExponent_congr he
  constructor
  · rintro ⟨ht, hγ⟩
    refine ⟨(tendsto_congr' he).1 ht, ?_⟩
    rwa [hexp] at hγ
  · rintro ⟨ht, hγ⟩
    refine ⟨(tendsto_congr' he).2 ht, ?_⟩
    rwa [hexp]

/-- Replacing a budget schedule by an eventually equal one preserves both
admissibility and its limiting rate, hence membership in the candidate set of
the reliability rate. -/
theorem reliabilityRate_mem_congr_eventuallyEq {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {γ : ℝ≥0∞}
    {schedule schedule' : ℕ → ℕ} (h : schedule =ᶠ[atTop] schedule') (r : ℝ≥0∞) :
    (ReliabilityAdmissible ρ γ schedule ∧ r = limsup (budgetRate schedule) atTop) ↔
      (ReliabilityAdmissible ρ γ schedule' ∧ r = limsup (budgetRate schedule') atTop) := by
  have hlim := limsup_budgetRate_congr_eventuallyEq h
  constructor
  · rintro ⟨hadm, hr⟩
    exact ⟨(reliabilityAdmissible_congr_eventuallyEq h).1 hadm, hr.trans hlim⟩
  · rintro ⟨hadm, hr⟩
    exact ⟨(reliabilityAdmissible_congr_eventuallyEq h).2 hadm, hr.trans hlim.symm⟩

/-! ## Equivalence with the protocol-sequence formulation -/

/-- A sequence of adaptive multi-round LOCC protocols indexed by the copy number
`n`, all with Bell-pair schedule `schedule`. -/
abbrev ProtocolSequence {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (schedule : ℕ → ℕ) :=
  ∀ n : ℕ, MultiRoundLOCC
    (Prod (TensorPower a n) (BellHalf (schedule n)))
    (Prod (TensorPower b n) (BellHalf (schedule n)))
    (TensorPower a n) (TensorPower b n)

/-- A protocol sequence is admissible at exponent `γ` for `ρ` if its worst-case
full-trace-norm errors tend to zero with error exponent at least `γ`. -/
def ProtocolAdmissible {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) (γ : ℝ≥0∞)
    (schedule : ℕ → ℕ) (P : ProtocolSequence (a := a) (b := b) schedule) : Prop :=
  Tendsto (fun n => protocolError (schedule n) (P n) (ρ.tensorPowerBipartite n))
    atTop (𝓝 0) ∧
    γ ≤ errExponent (fun n =>
      protocolError (schedule n) (P n) (ρ.tensorPowerBipartite n))

theorem protocolAdmissible_iff {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {γ : ℝ≥0∞}
    {schedule : ℕ → ℕ} {P : ProtocolSequence (a := a) (b := b) schedule} :
    ProtocolAdmissible ρ γ schedule P ↔
      Tendsto (fun n => protocolError (schedule n) (P n) (ρ.tensorPowerBipartite n))
        atTop (𝓝 0) ∧
        γ ≤ errExponent (fun n =>
          protocolError (schedule n) (P n) (ρ.tensorPowerBipartite n)) :=
  Iff.rfl

theorem ProtocolAdmissible.tendsto_zero {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {γ : ℝ≥0∞}
    {schedule : ℕ → ℕ} {P : ProtocolSequence (a := a) (b := b) schedule}
    (h : ProtocolAdmissible ρ γ schedule P) :
    Tendsto (fun n => protocolError (schedule n) (P n) (ρ.tensorPowerBipartite n))
      atTop (𝓝 0) :=
  h.1

theorem ProtocolAdmissible.le_errExponent {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {γ : ℝ≥0∞}
    {schedule : ℕ → ℕ} {P : ProtocolSequence (a := a) (b := b) schedule}
    (h : ProtocolAdmissible ρ γ schedule P) :
    γ ≤ errExponent (fun n =>
      protocolError (schedule n) (P n) (ρ.tensorPowerBipartite n)) :=
  h.2

theorem protocolAdmissible_of {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {γ : ℝ≥0∞}
    {schedule : ℕ → ℕ} {P : ProtocolSequence (a := a) (b := b) schedule}
    (htend : Tendsto (fun n => protocolError (schedule n) (P n)
        (ρ.tensorPowerBipartite n)) atTop (𝓝 0))
    (hexp : γ ≤ errExponent (fun n =>
      protocolError (schedule n) (P n) (ρ.tensorPowerBipartite n))) :
    ProtocolAdmissible ρ γ schedule P :=
  ⟨htend, hexp⟩

/-- Infimum of limiting Bell-pair rates over admissible adaptive multi-round
LOCC protocol sequences. -/
def protocolReliabilityRate {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) (γ : ℝ≥0∞) : ℝ≥0∞ :=
  sInf { r : ℝ≥0∞ | ∃ (schedule : ℕ → ℕ)
      (P : ProtocolSequence (a := a) (b := b) schedule),
      ProtocolAdmissible ρ γ schedule P ∧ r = limsup (budgetRate schedule) atTop }

theorem protocolReliabilityRate_def {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) (γ : ℝ≥0∞) :
    protocolReliabilityRate ρ γ =
      sInf { r : ℝ≥0∞ | ∃ (schedule : ℕ → ℕ)
        (P : ProtocolSequence (a := a) (b := b) schedule),
        ProtocolAdmissible ρ γ schedule P ∧ r = limsup (budgetRate schedule) atTop } := rfl

/-- To prove `c ≤ protocolReliabilityRate ρ γ` it suffices to bound every
admissible protocol sequence from below. -/
theorem le_protocolReliabilityRate {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {γ c : ℝ≥0∞}
    (h : ∀ (schedule : ℕ → ℕ) (P : ProtocolSequence (a := a) (b := b) schedule),
      ProtocolAdmissible ρ γ schedule P →
        c ≤ limsup (budgetRate schedule) atTop) :
    c ≤ protocolReliabilityRate ρ γ := by
  apply le_sInf
  rintro r ⟨schedule, P, hP, rfl⟩
  exact h schedule P hP

/-- Every admissible protocol sequence gives an upper bound on the protocol
reliability rate. -/
theorem protocolReliabilityRate_le_of_protocolAdmissible {a b : Type} [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {γ : ℝ≥0∞}
    {schedule : ℕ → ℕ} {P : ProtocolSequence (a := a) (b := b) schedule}
    (h : ProtocolAdmissible ρ γ schedule P) :
    protocolReliabilityRate ρ γ ≤ limsup (budgetRate schedule) atTop :=
  sInf_le ⟨schedule, P, h, rfl⟩

/-- The operational-optimum reliability rate is at most the protocol-sequence
reliability rate, since the IID optimum is below every protocol error. -/
theorem reliabilityRate_le_protocolReliabilityRate {a b : Type} [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] (ρ : State (Prod a b))
    (γ : ℝ≥0∞) :
    reliabilityRate ρ γ ≤ protocolReliabilityRate ρ γ := by
  apply le_protocolReliabilityRate
  intro schedule P hP
  have hle : ∀ n : ℕ, iidOperationalError n (schedule n) ρ ≤
      protocolError (schedule n) (P n) (ρ.tensorPowerBipartite n) :=
    fun n => iidOperationalError_le_protocolError n (schedule n) ρ (P n)
  have hnonneg : ∀ n : ℕ, 0 ≤ iidOperationalError n (schedule n) ρ :=
    fun n => iidOperationalError_nonneg n (schedule n) ρ
  have htend : Tendsto (fun n => iidOperationalError n (schedule n) ρ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hP.tendsto_zero
      hnonneg hle
  have hanti := errExponent_antitone (Eventually.of_forall hnonneg)
    (Eventually.of_forall hle)
  have hγ : γ ≤ errExponent (fun n => iidOperationalError n (schedule n) ρ) :=
    hP.le_errExponent.trans hanti
  exact reliabilityRate_le_of_admissible (ρ := ρ) (γ := γ) ⟨htend, hγ⟩

/-- Conversely, every admissible budget schedule can be realized by a sequence
of near-optimizing adaptive protocols with the same limiting rate and exponent,
using the super-exponentially decaying tolerance `2^{-n²}`. -/
theorem protocolReliabilityRate_le_reliabilityRate {a b : Type} [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] (ρ : State (Prod a b))
    (γ : ℝ≥0∞) :
    protocolReliabilityRate ρ γ ≤ reliabilityRate ρ γ := by
  apply le_reliabilityRate
  intro schedule hschedule
  have h_exists : ∀ n : ℕ, ∃ P : MultiRoundLOCC
      (Prod (TensorPower a n) (BellHalf (schedule n)))
      (Prod (TensorPower b n) (BellHalf (schedule n)))
      (TensorPower a n) (TensorPower b n),
      protocolError (schedule n) P (ρ.tensorPowerBipartite n) <
        iidOperationalError n (schedule n) ρ + errorTolerance n :=
    fun n => exists_iid_protocolError_lt_add n (schedule n) ρ (errorTolerance_pos n)
  let P : ProtocolSequence (a := a) (b := b) schedule := fun n => Classical.choose (h_exists n)
  have hPbound : ∀ n : ℕ, protocolError (schedule n) (P n) (ρ.tensorPowerBipartite n) <
      iidOperationalError n (schedule n) ρ + errorTolerance n :=
    fun n => Classical.choose_spec (h_exists n)
  have hPb : ProtocolAdmissible ρ γ schedule P := by
    refine ⟨?_, ?_⟩
    · have htend_add : Tendsto (fun n =>
          iidOperationalError n (schedule n) ρ + errorTolerance n) atTop (𝓝 0) := by
        simpa only [add_zero] using
          hschedule.tendsto_zero.add errorTolerance_tendsto_zero
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_add
        (fun n => protocolError_nonneg (schedule n) (P n) (ρ.tensorPowerBipartite n))
        (fun n => le_of_lt (hPbound n))
    · have hanti : errExponent (fun n =>
          iidOperationalError n (schedule n) ρ + errorTolerance n) ≤
          errExponent (fun n =>
            protocolError (schedule n) (P n) (ρ.tensorPowerBipartite n)) := by
        apply errExponent_antitone
        · exact Eventually.of_forall fun n =>
            protocolError_nonneg (schedule n) (P n) (ρ.tensorPowerBipartite n)
        · exact Eventually.of_forall fun n => le_of_lt (hPbound n)
      have htol : γ ≤ errExponent (fun n =>
          iidOperationalError n (schedule n) ρ + errorTolerance n) :=
        le_errExponent_add_errorTolerance
          (Eventually.of_forall fun n => iidOperationalError_nonneg n (schedule n) ρ)
          hschedule.le_errExponent
      exact htol.trans hanti
  exact protocolReliabilityRate_le_of_protocolAdmissible (ρ := ρ) (γ := γ) hPb

/-- The reliability rate defined from the IID operational optima equals the
infimum over admissible adaptive multi-round LOCC protocol sequences. -/
theorem protocolReliabilityRate_eq_reliabilityRate {a b : Type} [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] (ρ : State (Prod a b))
    (γ : ℝ≥0∞) :
    protocolReliabilityRate ρ γ = reliabilityRate ρ γ :=
  le_antisymm (protocolReliabilityRate_le_reliabilityRate ρ γ)
    (reliabilityRate_le_protocolReliabilityRate ρ γ)

end

end Decoupling.LOCC
