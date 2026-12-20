import Decoupling.LOCC.Reliability
import Decoupling.LOCC.Preparation
import Decoupling.LOCC.FlaggedOperational

open scoped BigOperators ENNReal Topology unitInterval

open Filter QIT

namespace Decoupling.LOCC

noncomputable section

/-! Regression suite mirroring every exported theorem of `Reliability`. -/

example (n : ℕ) : errTerm 0 n = ⊤ := by
  exact errTerm_zero n

example (e : ℕ → ℝ) :
    errExponent e = liminf (fun n => errTerm (e n) n) atTop := by
  exact errExponent_def e

example {e₁ e₂ : ℕ → ℝ} (h : e₁ =ᶠ[atTop] e₂) :
    errExponent e₁ = errExponent e₂ := by
  exact errExponent_congr h

example {e : ℕ → ℝ} (h : ∀ᶠ n in atTop, e n = 0) :
    errExponent e = ⊤ := by
  exact errExponent_eq_top_of_eventually_zero h

example : errExponent (fun _ : ℕ => (0 : ℝ)) = ⊤ := by
  exact errExponent_zero

example {e₁ e₂ : ℕ → ℝ} (h₀ : ∀ᶠ n in atTop, 0 ≤ e₁ n)
    (hle : ∀ᶠ n in atTop, e₁ n ≤ e₂ n) :
    errExponent e₂ ≤ errExponent e₁ := by
  exact errExponent_antitone h₀ hle

example (n : ℕ) : 0 < errorTolerance n := by
  exact errorTolerance_pos n

example : Tendsto errorTolerance atTop (𝓝 0) := by
  exact errorTolerance_tendsto_zero

example {e : ℕ → ℝ} {γ : ℝ≥0∞}
    (h_nonneg : ∀ᶠ n in atTop, 0 ≤ e n)
    (hγ : γ ≤ errExponent e) :
    γ ≤ errExponent (fun n => e n + errorTolerance n) := by
  exact le_errExponent_add_errorTolerance h_nonneg hγ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n budget : ℕ) (ρ : State (Prod a b)) :
    0 ≤ iidOperationalError n budget ρ := by
  exact iidOperationalError_nonneg n budget ρ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n budget : ℕ) (ρ : State (Prod a b))
    (P : MultiRoundLOCC (Prod (TensorPower a n) (BellHalf budget))
      (Prod (TensorPower b n) (BellHalf budget)) (TensorPower a n) (TensorPower b n)) :
    iidOperationalError n budget ρ ≤ protocolError budget P (ρ.tensorPowerBipartite n) := by
  exact iidOperationalError_le_protocolError n budget ρ P

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (ρ : State (Prod a b)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b,
      protocolError budget P ρ < operationalError budget ρ + δ := by
  exact exists_protocolError_lt_add budget ρ hδ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n budget : ℕ) (ρ : State (Prod a b)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : MultiRoundLOCC (Prod (TensorPower a n) (BellHalf budget))
      (Prod (TensorPower b n) (BellHalf budget)) (TensorPower a n) (TensorPower b n),
      protocolError budget P (ρ.tensorPowerBipartite n) <
        iidOperationalError n budget ρ + δ := by
  exact exists_iid_protocolError_lt_add n budget ρ hδ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {γ : ℝ≥0∞} {schedule : ℕ → ℕ} :
    ReliabilityAdmissible ρ γ schedule ↔
      Tendsto (fun n => iidOperationalError n (schedule n) ρ) atTop (𝓝 0) ∧
        γ ≤ errExponent (fun n => iidOperationalError n (schedule n) ρ) := by
  exact reliabilityAdmissible_iff

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {γ : ℝ≥0∞} {schedule : ℕ → ℕ}
    (h : ReliabilityAdmissible ρ γ schedule) :
    Tendsto (fun n => iidOperationalError n (schedule n) ρ) atTop (𝓝 0) := by
  exact ReliabilityAdmissible.tendsto_zero h

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {γ : ℝ≥0∞} {schedule : ℕ → ℕ}
    (h : ReliabilityAdmissible ρ γ schedule) :
    γ ≤ errExponent (fun n => iidOperationalError n (schedule n) ρ) := by
  exact ReliabilityAdmissible.le_errExponent h

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {γ : ℝ≥0∞} {schedule : ℕ → ℕ}
    (htend : Tendsto (fun n => iidOperationalError n (schedule n) ρ) atTop (𝓝 0))
    (hexp : γ ≤ errExponent (fun n => iidOperationalError n (schedule n) ρ)) :
    ReliabilityAdmissible ρ γ schedule := by
  exact reliabilityAdmissible_of htend hexp

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {γ : ℝ≥0∞} {schedule : ℕ → ℕ}
    (hzero : ∀ᶠ n in atTop, iidOperationalError n (schedule n) ρ = 0) :
    ReliabilityAdmissible ρ γ schedule := by
  exact reliabilityAdmissible_of_eventually_zero hzero

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (γ : ℝ≥0∞) :
    reliabilityRate ρ γ =
      sInf { r : ℝ≥0∞ | ∃ schedule : ℕ → ℕ,
        ReliabilityAdmissible ρ γ schedule ∧ r = limsup (budgetRate schedule) atTop } := by
  exact reliabilityRate_def ρ γ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {γ c : ℝ≥0∞}
    (h : ∀ schedule : ℕ → ℕ, ReliabilityAdmissible ρ γ schedule →
      c ≤ limsup (budgetRate schedule) atTop) :
    c ≤ reliabilityRate ρ γ := by
  exact le_reliabilityRate h

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {γ : ℝ≥0∞} {schedule : ℕ → ℕ}
    (h : ReliabilityAdmissible ρ γ schedule) :
    reliabilityRate ρ γ ≤ limsup (budgetRate schedule) atTop := by
  exact reliabilityRate_le_of_admissible h

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {γ : ℝ≥0∞}
    (h : ∀ schedule : ℕ → ℕ, ¬ ReliabilityAdmissible ρ γ schedule) :
    reliabilityRate ρ γ = ⊤ := by
  exact reliabilityRate_eq_top_of_no_admissible h

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {γ : ℝ≥0∞} :
    reliabilityRate ρ γ = ⊤ ↔
      ∀ schedule : ℕ → ℕ, ReliabilityAdmissible ρ γ schedule →
        limsup (budgetRate schedule) atTop = ⊤ := by
  exact reliabilityRate_eq_top_iff

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {γ₁ γ₂ : ℝ≥0∞} (h : γ₁ ≤ γ₂) :
    reliabilityRate ρ γ₁ ≤ reliabilityRate ρ γ₂ := by
  exact reliabilityRate_mono h

example {schedule schedule' : ℕ → ℕ} (h : schedule =ᶠ[atTop] schedule') :
    budgetRate schedule =ᶠ[atTop] budgetRate schedule' := by
  exact budgetRate_congr_eventuallyEq h

example {schedule schedule' : ℕ → ℕ} (h : schedule =ᶠ[atTop] schedule') :
    limsup (budgetRate schedule) atTop = limsup (budgetRate schedule') atTop := by
  exact limsup_budgetRate_congr_eventuallyEq h

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {γ : ℝ≥0∞}
    {schedule schedule' : ℕ → ℕ} (h : schedule =ᶠ[atTop] schedule') :
    ReliabilityAdmissible ρ γ schedule ↔ ReliabilityAdmissible ρ γ schedule' := by
  exact reliabilityAdmissible_congr_eventuallyEq h

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {γ : ℝ≥0∞}
    {schedule schedule' : ℕ → ℕ} (h : schedule =ᶠ[atTop] schedule') (r : ℝ≥0∞) :
    (ReliabilityAdmissible ρ γ schedule ∧ r = limsup (budgetRate schedule) atTop) ↔
      (ReliabilityAdmissible ρ γ schedule' ∧ r = limsup (budgetRate schedule') atTop) := by
  exact reliabilityRate_mem_congr_eventuallyEq h r

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {γ : ℝ≥0∞} {schedule : ℕ → ℕ}
    {P : ProtocolSequence (a := a) (b := b) schedule} :
    ProtocolAdmissible ρ γ schedule P ↔
      Tendsto (fun n => protocolError (schedule n) (P n) (ρ.tensorPowerBipartite n))
        atTop (𝓝 0) ∧
        γ ≤ errExponent (fun n =>
          protocolError (schedule n) (P n) (ρ.tensorPowerBipartite n)) := by
  exact protocolAdmissible_iff

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {γ : ℝ≥0∞} {schedule : ℕ → ℕ}
    {P : ProtocolSequence (a := a) (b := b) schedule}
    (h : ProtocolAdmissible ρ γ schedule P) :
    Tendsto (fun n => protocolError (schedule n) (P n) (ρ.tensorPowerBipartite n))
      atTop (𝓝 0) := by
  exact ProtocolAdmissible.tendsto_zero h

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {γ : ℝ≥0∞} {schedule : ℕ → ℕ}
    {P : ProtocolSequence (a := a) (b := b) schedule}
    (h : ProtocolAdmissible ρ γ schedule P) :
    γ ≤ errExponent (fun n =>
      protocolError (schedule n) (P n) (ρ.tensorPowerBipartite n)) := by
  exact ProtocolAdmissible.le_errExponent h

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {γ : ℝ≥0∞} {schedule : ℕ → ℕ}
    {P : ProtocolSequence (a := a) (b := b) schedule}
    (htend : Tendsto (fun n => protocolError (schedule n) (P n)
        (ρ.tensorPowerBipartite n)) atTop (𝓝 0))
    (hexp : γ ≤ errExponent (fun n =>
      protocolError (schedule n) (P n) (ρ.tensorPowerBipartite n))) :
    ProtocolAdmissible ρ γ schedule P := by
  exact protocolAdmissible_of htend hexp

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (γ : ℝ≥0∞) :
    protocolReliabilityRate ρ γ =
      sInf { r : ℝ≥0∞ | ∃ (schedule : ℕ → ℕ)
        (P : ProtocolSequence (a := a) (b := b) schedule),
        ProtocolAdmissible ρ γ schedule P ∧ r = limsup (budgetRate schedule) atTop } := by
  exact protocolReliabilityRate_def ρ γ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {γ c : ℝ≥0∞}
    (h : ∀ (schedule : ℕ → ℕ) (P : ProtocolSequence (a := a) (b := b) schedule),
      ProtocolAdmissible ρ γ schedule P →
        c ≤ limsup (budgetRate schedule) atTop) :
    c ≤ protocolReliabilityRate ρ γ := by
  exact le_protocolReliabilityRate h

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {γ : ℝ≥0∞} {schedule : ℕ → ℕ}
    {P : ProtocolSequence (a := a) (b := b) schedule}
    (h : ProtocolAdmissible ρ γ schedule P) :
    protocolReliabilityRate ρ γ ≤ limsup (budgetRate schedule) atTop := by
  exact protocolReliabilityRate_le_of_protocolAdmissible h

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (γ : ℝ≥0∞) :
    reliabilityRate ρ γ ≤ protocolReliabilityRate ρ γ := by
  exact reliabilityRate_le_protocolReliabilityRate ρ γ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (γ : ℝ≥0∞) :
    protocolReliabilityRate ρ γ ≤ reliabilityRate ρ γ := by
  exact protocolReliabilityRate_le_reliabilityRate ρ γ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (γ : ℝ≥0∞) :
    protocolReliabilityRate ρ γ = reliabilityRate ρ γ := by
  exact protocolReliabilityRate_eq_reliabilityRate ρ γ

/-! Concrete sanity checks. -/

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (s : State a) (t : State b) (γ : ℝ≥0∞) :
    reliabilityRate (s.prod t) γ = 0 := by
  have hadm : ReliabilityAdmissible (s.prod t) γ (fun _ => 0) :=
    reliabilityAdmissible_of_eventually_zero (Eventually.of_forall fun n =>
      iidOperationalError_product_zero n s t)
  have hle : reliabilityRate (s.prod t) γ ≤ limsup (budgetRate (fun _ => 0)) atTop :=
    reliabilityRate_le_of_admissible hadm
  have hzero : limsup (budgetRate (fun _ : ℕ => 0)) atTop = 0 := by
    have hev : budgetRate (fun _ : ℕ => 0) =ᶠ[atTop] fun _ => (0 : ℝ≥0∞) :=
      Eventually.of_forall fun n => by
        unfold budgetRate
        simp
    rw [limsup_congr hev]
    exact limsup_const 0
  rw [hzero] at hle
  exact le_antisymm hle zero_le

example (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (γ : ℝ≥0∞) :
    reliabilityRate (flaggedQutritState p) γ ≤ 1 := by
  have hadm : ReliabilityAdmissible (flaggedQutritState p) γ (fun n => n) :=
    reliabilityAdmissible_of_eventually_zero (Eventually.of_forall fun n =>
      (iidOperationalError_flagged_eq_zero_iff p hp0 hp1 n n).2 le_rfl)
  have hle : reliabilityRate (flaggedQutritState p) γ ≤
      limsup (budgetRate (fun n : ℕ => n)) atTop :=
    reliabilityRate_le_of_admissible hadm
  have hlim : limsup (budgetRate (fun n : ℕ => n)) atTop ≤ 1 := by
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    exact Eventually.of_forall fun n => by
      simp only [budgetRate]
      exact ENNReal.div_self_le_one
  exact hle.trans hlim

end

end Decoupling.LOCC
