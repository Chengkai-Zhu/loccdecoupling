import Decoupling.LOCC.DistillableEntanglement
import Decoupling.LOCC.FlaggedEntanglementCost
import Decoupling.LOCC.FlaggedInput
import Decoupling.LOCC.FlagInstrument
import Decoupling.LOCC.IndKraus
import Decoupling.LOCC.FlagRoute
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exact entanglement cost of the flagged qutrit state

This module formalizes the converse half of the flagged entanglement-cost
statement `E_D(ω_p) = E_C(ω_p) = p` (Supplement S9, lines 1445–1447 and
1655).  Together with the upper bound `E_C(ω_p) ≤ p` of
`Decoupling.LOCC.FlaggedEntanglementCost` and the explicit hypothesis
`DistillableLeEntanglementCost` (the manuscript's unproved `E_D ≤ E_C`), it
yields the exact value `E_C(ω_p) = E_D(ω_p) = p` for every `p ∈ [0, 1]`,
including the endpoints.

**The protocol.**  `flaggedDistillProtocol n q` is a genuine adaptive
multi-round LOCC tree (`MultiRoundLOCC`) with deterministic physical Bell cap
zero (`BellHalf 0`): Alice measures the local flag of every qutrit copy and
broadcasts the outcome `x`; Bob does the same and broadcasts `y`.  Both
parties compare the classical outcomes.  When `x = y` and the common flag
string has at least `q` ones, they keep the first `q` Bell-support positions
and route the embedded Bell pairs to `q` physical output qubits
(`bellResource q`); otherwise they prepare a fixed product state.  On a
flagged pure string `|φ_z⟩` the local flag measurement acts as the identity
(the flag effects are `|2⟩⟨2|` and its complement, hence identity on
`span{|0⟩,|1⟩}`), so on the event `|z| ≥ q` the output is exactly
`Φ₂^⊗q`.

**The error.**  For `q ≤ n`, the trace-norm error of the protocol on `ω_p^⊗n`
is at most `2 · Pr(|Z| < q)`, where `|Z|` is the binomial flag count.  By the
complement map and the certified Chebyshev bound of
`FlaggedEntanglementCost`, this tends to zero along `q = ⌊n r⌋` for every
`r < p`.  Hence `E_D(ω_p) ≥ p`; combining with `E_D ≤ E_C` and
`E_C(ω_p) ≤ p` gives `E_D(ω_p) = E_C(ω_p) = p`.
-/

open scoped BigOperators ComplexOrder MatrixOrder ENNReal Topology unitInterval

open scoped Classical

open Filter QIT

namespace Decoupling.LOCC

noncomputable section

/-! ## The complemented unit-interval parameter -/

/-- The complement `1 - p` of a parameter in the unit interval. -/
def oneMinusUnitInterval (p : unitInterval) : unitInterval :=
  ⟨1 - (p : ℝ), sub_nonneg.mpr p.2.2, sub_le_self 1 p.2.1⟩

@[simp] theorem oneMinusUnitInterval_coe (p : unitInterval) :
    ((oneMinusUnitInterval p : unitInterval) : ℝ) = 1 - (p : ℝ) := rfl

/-! ## Full local flag measurement -/

/-- The flag Kraus operator is real. -/
private theorem flagKraus_star' {n b : ℕ} (c : ℝ) (x : Fin n → Fin 2)
    (s a : Prod (QutritString n) (BellHalf b)) :
    star (flagKraus c x s a) = flagKraus c x s a := by
  unfold flagKraus
  by_cases h : stringFlags a.1 = x ∧ s = a <;> simp [h]

/-- Unit-weight flag Kraus entry: the flag-sector projector. -/
private theorem flagKraus_one_apply' {n b : ℕ} (x : Fin n → Fin 2)
    (s a : Prod (QutritString n) (BellHalf b)) :
    flagKraus (b := b) (1 : ℝ) x s a =
      if stringFlags a.1 = x ∧ s = a then (1 : ℂ) else 0 := by
  unfold flagKraus
  simp

/-- Entrywise action of one flag branch: `c` times the projection onto the
flag sector `x`. -/
private theorem flagBranch_apply' {n b : ℕ} (c : ℝ) (hc : 0 ≤ c) (x : Fin n → Fin 2)
    (X : CMatrix (Prod (QutritString n) (BellHalf b)))
    (s s' : Prod (QutritString n) (BellHalf b)) :
    flagBranch c x X s s' =
      ((c : ℝ) : ℂ) * ((if stringFlags s.1 = x then (1 : ℂ) else 0) *
        (if stringFlags s'.1 = x then (1 : ℂ) else 0) * X s s') := by
  classical
  let L := Prod (QutritString n) (BellHalf b)
  have hrow : ∀ (u v : L),
      (∑ a' : L, X u a' * star (flagKraus c x v a')) =
        ((Real.sqrt c : ℝ) : ℂ) * (if stringFlags v.1 = x then X u v else 0) := by
    intro u v
    have h := flagKraus_apply (b := b) (c := c) (x := x)
      (fun p : L × L => X u p.1) v v
    calc
      (∑ a' : L, X u a' * star (flagKraus c x v a')) =
          ∑ a' : L, flagKraus c x v a' * X u a' := by
            apply Finset.sum_congr rfl
            intro a' _
            rw [flagKraus_star']
            ring
      _ = ((Real.sqrt c : ℝ) : ℂ) * (if stringFlags v.1 = x then X u v else 0) := by
            simpa using h
  have hbranch : flagBranch c x X s s' =
      ∑ a : L, flagKraus c x s a *
        (∑ a' : L, X a a' * star (flagKraus c x s' a')) := by
    unfold flagBranch MatrixMap.ofKraus
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Fintype.univ_punit, Finset.sum_singleton]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a' _
    ring
  rw [hbranch]
  simp_rw [hrow]
  have hstep : (∑ a : L, flagKraus c x s a *
      (((Real.sqrt c : ℝ) : ℂ) * (if stringFlags s'.1 = x then X a s' else 0))) =
      ((Real.sqrt c : ℝ) : ℂ) * (∑ a : L, flagKraus c x s a *
        (if stringFlags s'.1 = x then X a s' else 0)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hstep]
  have h2 := flagKraus_apply (b := b) (c := c) (x := x)
    (fun p : L × L => if stringFlags s'.1 = x then X p.1 p.2 else 0) s s'
  rw [h2]
  have hsqrt : ((Real.sqrt c : ℝ) : ℂ) * ((Real.sqrt c : ℝ) : ℂ) = ((c : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  by_cases hs : stringFlags s.1 = x <;> by_cases hs' : stringFlags s'.1 = x
  · simp only [hs, hs', ite_true]
    rw [← mul_assoc, hsqrt]
    ring
  · simp [hs, hs']
  · simp [hs, hs']
  · simp [hs, hs']

/-- `K† K` of the unit-weight flag Kraus operator is the flag-sector projector. -/
private theorem flagKraus_conjTranspose_mul_self_one {n b : ℕ} (x : Fin n → Fin 2) :
    (Matrix.conjTranspose (flagKraus (b := b) (1 : ℝ) x) * flagKraus (1 : ℝ) x) =
      Matrix.diagonal fun a => if stringFlags a.1 = x then (1 : ℂ) else 0 := by
  classical
  ext a a'
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp_rw [Matrix.conjTranspose_apply, flagKraus_star', flagKraus_one_apply']
  by_cases h : a = a'
  · subst h
    rw [Finset.sum_eq_single a]
    · by_cases hx : stringFlags a.1 = x <;> simp [hx]
    · intro b _ hb
      simp [hb]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro b _
      by_cases hb : b = a
      · subst hb
        simp [h]
      · simp [hb]

private theorem flagBranch_one_traceNonincreasing (n : ℕ) (x : Fin n → Fin 2) :
    MatrixMap.TraceNonincreasingCP (flagBranch (b := 0) (1 : ℝ) x) := by
  refine ⟨MatrixMap.ofKraus_isCompletelyPositive _, ?_⟩
  intro X hX
  let K : Unit → Matrix (Prod (QutritString n) (BellHalf 0))
      (Prod (QutritString n) (BellHalf 0)) ℂ :=
    fun _ => flagKraus (b := 0) (1 : ℝ) x
  have hKadj : MatrixMap.krausAdjoint K (1 : CMatrix (Prod (QutritString n) (BellHalf 0))) =
      Matrix.diagonal fun a =>
        if stringFlags a.1 = x then (1 : ℂ) else 0 := by
    change MatrixMap.krausAdjoint (fun _ : Unit => flagKraus (b := 0) (1 : ℝ) x) 1 = _
    simp only [MatrixMap.krausAdjoint, Fintype.univ_punit, Finset.sum_singleton,
      Matrix.mul_one]
    exact flagKraus_conjTranspose_mul_self_one x
  have hle : MatrixMap.krausAdjoint K (1 : CMatrix (Prod (QutritString n) (BellHalf 0))) ≤ 1 := by
    rw [Matrix.le_iff]
    rw [show (1 : CMatrix (Prod (QutritString n) (BellHalf 0))) -
        MatrixMap.krausAdjoint K (1 : CMatrix (Prod (QutritString n) (BellHalf 0))) =
        Matrix.diagonal (fun a =>
          (1 : ℂ) - (if stringFlags a.1 = x then (1 : ℂ) else 0)) by
      rw [hKadj]
      ext a a'
      simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases h : a = a' <;> by_cases hx : stringFlags a.1 = x <;> simp [h]]
    rw [Matrix.posSemidef_diagonal_iff]
    intro a
    by_cases hx : stringFlags a.1 = x <;> simp [hx]
  have hdual := MatrixMap.ofKraus_trace_duality K X
    (1 : CMatrix (Prod (QutritString n) (BellHalf 0)))
  rw [Matrix.mul_one] at hdual
  change (MatrixMap.ofKraus K X).trace.re ≤ X.trace.re
  rw [hdual]
  have h2 : 0 ≤ ((X *
      (1 - MatrixMap.krausAdjoint K (1 : CMatrix (Prod (QutritString n) (BellHalf 0))))).trace).re :=
    cMatrix_trace_mul_posSemidef_re_nonneg hX ((Matrix.le_iff).1 hle)
  have h1 : ((X *
      (1 - MatrixMap.krausAdjoint K (1 : CMatrix (Prod (QutritString n) (BellHalf 0))))).trace).re =
      X.trace.re - ((X * MatrixMap.krausAdjoint K
        (1 : CMatrix (Prod (QutritString n) (BellHalf 0)))).trace).re := by
    simp [Matrix.mul_sub, Matrix.trace_sub]
  rw [h1] at h2
  linarith

/-- The full local flag measurement on `n` qutrit copies (no external Bell
pairs): Alice or Bob measures every local flag and broadcasts the string. -/
def flagMeasureInstrument (n : ℕ) :
    FiniteInstrument (Prod (QutritString n) (BellHalf 0))
      (Prod (QutritString n) (BellHalf 0)) (Fin n → Fin 2) where
  branch x := flagBranch (b := 0) (1 : ℝ) x
  branchTraceNonincreasingCP x := flagBranch_one_traceNonincreasing n x
  total := flagPinching n 0
  sum_branch_eq_total := by
    apply LinearMap.ext
    intro X
    ext s s'
    simp only [LinearMap.sum_apply, Matrix.sum_apply]
    rw [flagPinching_apply]
    have hterm : ∀ x : Fin n → Fin 2,
        flagBranch (b := 0) (1 : ℝ) x X s s' =
          (if stringFlags s.1 = x then (1 : ℂ) else 0) *
            (if stringFlags s'.1 = x then (1 : ℂ) else 0) * X s s' := by
      intro x
      rw [flagBranch_apply' (1 : ℝ) zero_le_one x X s s']
      simp
    simp_rw [hterm]
    have hsum : (∑ x : Fin n → Fin 2,
        (if stringFlags s.1 = x then (1 : ℂ) else 0) *
          (if stringFlags s'.1 = x then (1 : ℂ) else 0) * X s s') =
        (if stringFlags s.1 = stringFlags s'.1 then (1 : ℂ) else 0) * X s s' := by
      rw [← Finset.sum_mul]
      congr 1
      by_cases h : stringFlags s.1 = stringFlags s'.1
      · rw [ite_eq_left h]
        have hfg : ∀ i : Fin n → Fin 2,
            (if stringFlags s.1 = i then (1 : ℂ) else 0) *
              (if stringFlags s'.1 = i then (1 : ℂ) else 0) =
              if stringFlags s'.1 = i then (1 : ℂ) else 0 := by
          intro i
          rw [h]
          by_cases hi : stringFlags s'.1 = i <;> simp [hi]
        simp_rw [hfg]
        rw [Finset.sum_eq_single (stringFlags s'.1)]
        · simp
        · intro b _ hb
          have hne : ¬ (stringFlags s'.1 = b) := fun hc => hb hc.symm
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · rw [ite_eq_right h]
        refine Finset.sum_eq_zero (fun x _ => ?_)
        by_cases h1 : stringFlags s.1 = x
        · have h2 : stringFlags s'.1 ≠ x := fun h2 => h (h1.trans h2.symm)
          simp [h1, h2]
        · simp [h1]
    rw [hsum, mul_comm]

/-! ## Routing the kept Bell pairs -/

/-- The choice of `q` Bell-support positions among the ones of a flag string
`x`, together with an indexing by `Fin q`. -/
structure DistillSelection (n q : ℕ) (x : Fin n → Fin 2) where
  /-- The selected positions. -/
  S : Finset (Fin n)
  /-- Every selected position is in the Bell-support sector of `x`. -/
  hS : ∀ i ∈ S, x i = 1
  /-- Exactly `q` positions are selected. -/
  hcard : S.card = q
  /-- An indexing of the selected positions by `Fin q`. -/
  e : Fin q ≃ {i // i ∈ S}

/-- When `q ≤ |x|`, a selection exists. -/
theorem exists_distillSelection (n q : ℕ) (x : Fin n → Fin 2)
    (hq : q ≤ bellFlagCount x) : Nonempty (DistillSelection n q x) := by
  classical
  have hx : (Finset.univ.filter fun i : Fin n => x i = 1).card = bellFlagCount x := rfl
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (n := q)
    (s := (Finset.univ : Finset (Fin n)).filter fun i => x i = 1)
    (by rw [hx]; exact hq)
  have hcard2 : Fintype.card (Fin q) = Fintype.card {i // i ∈ S} := by
    rw [Fintype.card_fin, Fintype.card_coe, hScard]
  refine ⟨⟨S, ?_, hScard, Fintype.equivOfCardEq hcard2⟩⟩
  intro i hi
  exact (Finset.mem_filter.mp (hSsub hi)).2

/-- A chosen selection for a flag string with at least `q` ones. -/
noncomputable def distillSelection (n q : ℕ) (x : Fin n → Fin 2)
    (hq : q ≤ bellFlagCount x) : DistillSelection n q x :=
  Classical.choice (exists_distillSelection n q x hq)

/-- The flag label of a qutrit string in function coordinates. -/
private theorem stringFlags_eq_labelFlags (n : ℕ) (s : QutritString n) :
    stringFlags s = labelFlags (tensorPowerEquiv n s) := rfl

/-- The local output bit string of the distillation leaf in label
coordinates. -/
def distillLabelOut (n q : ℕ) (x : Fin n → Fin 2) (sel : DistillSelection n q x)
    (u : Fin n → Fin 3) : Fin q → Fin 2 :=
  fun j => if labelFlags u = x ∧ u (sel.e j).val = 1 then 1 else 0

/-- The discarded register of the distillation leaf in label coordinates. -/
def distillLabelDump (n q : ℕ) (x : Fin n → Fin 2) (sel : DistillSelection n q x)
    (u : Fin n → Fin 3) : Bool × (Fin n → Fin 3) :=
  if labelFlags u = x then
    (true, fun i => if i ∈ sel.S then 0 else u i)
  else
    (false, u)

/-- Alice's (and Bob's) local output map of the distillation leaf. -/
def distillOut (n q : ℕ) (x : Fin n → Fin 2) (sel : DistillSelection n q x)
    (a : Prod (QutritString n) (BellHalf 0)) : BellHalf q :=
  (tensorPowerEquiv q).symm
    (distillLabelOut n q x sel (tensorPowerEquiv n a.1))

/-- The discarded register of the distillation leaf. -/
def distillDump (n q : ℕ) (x : Fin n → Fin 2) (sel : DistillSelection n q x)
    (a : Prod (QutritString n) (BellHalf 0)) : Bool × (Fin n → Fin 3) :=
  distillLabelDump n q x sel (tensorPowerEquiv n a.1)

private theorem qutritFlag_eq_one_of_mem_sel (n q : ℕ) (x : Fin n → Fin 2)
    (sel : DistillSelection n q x) (a : Prod (QutritString n) (BellHalf 0))
    (hx : labelFlags (tensorPowerEquiv n a.1) = x) {i : Fin n} (hi : i ∈ sel.S) :
    qutritFlag (tensorPowerEquiv n a.1 i) = 1 := by
  have h := congrFun hx i
  simp only [labelFlags] at h
  rw [h, sel.hS i hi]

private theorem eq_zero_or_one_of_qutritFlag' {u : Fin 3} (h : qutritFlag u = 1) :
    u = 0 ∨ u = 1 := by
  fin_cases u <;> simp [qutritFlag] at h ⊢

private theorem distillOut_dump_injective (n q : ℕ) (x : Fin n → Fin 2)
    (sel : DistillSelection n q x) :
    Function.Injective (fun a : Prod (QutritString n) (BellHalf 0) =>
      (distillOut n q x sel a, distillDump n q x sel a)) := by
  classical
  rintro ⟨s, u⟩ ⟨s', u'⟩ h
  have hout := congrArg (tensorPowerEquiv q) (congrArg Prod.fst h)
  have hdump := congrArg Prod.snd h
  have hv : u = u' := by
    have : Subsingleton (BellHalf 0) :=
      ⟨fun a b => by cases a; cases b; rfl⟩
    exact Subsingleton.elim u u'
  subst hv
  apply Prod.ext
  · apply (tensorPowerEquiv n).injective
    have hout' : distillLabelOut n q x sel (tensorPowerEquiv n s) =
        distillLabelOut n q x sel (tensorPowerEquiv n s') := by
      simpa [distillOut, distillLabelOut] using hout
    have hdump' : distillLabelDump n q x sel (tensorPowerEquiv n s) =
        distillLabelDump n q x sel (tensorPowerEquiv n s') := by
      simpa [distillDump, distillLabelDump] using hdump
    funext i
    by_cases hx : labelFlags (tensorPowerEquiv n s) = x
    · have hx' : labelFlags (tensorPowerEquiv n s') = x := by
        have hb : (distillLabelDump n q x sel (tensorPowerEquiv n s)).1 =
            (distillLabelDump n q x sel (tensorPowerEquiv n s')).1 :=
          congrArg Prod.fst hdump'
        rw [show (distillLabelDump n q x sel (tensorPowerEquiv n s)).1 = true by
          simp [distillLabelDump, hx]] at hb
        by_contra hne
        rw [show (distillLabelDump n q x sel (tensorPowerEquiv n s')).1 = false by
          simp [distillLabelDump, hne]] at hb
        exact Bool.noConfusion hb
      by_cases hi : i ∈ sel.S
      · obtain ⟨j, hj⟩ := sel.e.surjective ⟨i, hi⟩
        have hjval : (sel.e j).val = i := congrArg Subtype.val hj
        have hbit := congrFun hout' j
        have hbit' : (if tensorPowerEquiv n s (sel.e j).val = 1 then (1 : Fin 2) else 0) =
            (if tensorPowerEquiv n s' (sel.e j).val = 1 then (1 : Fin 2) else 0) := by
          simpa [distillLabelOut, hx, hx'] using hbit
        rw [hjval] at hbit'
        have h1 := eq_zero_or_one_of_qutritFlag' (qutritFlag_eq_one_of_mem_sel n q x sel (s, u) hx hi)
        have h2 := eq_zero_or_one_of_qutritFlag' (qutritFlag_eq_one_of_mem_sel n q x sel (s', u) hx' hi)
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact h1.trans h2.symm
        · exfalso; rw [h1, h2] at hbit'; simp at hbit'
        · exfalso; rw [h1, h2] at hbit'; simp at hbit'
        · exact h1.trans h2.symm
      · have hfn : (fun j => (distillLabelDump n q x sel (tensorPowerEquiv n s)).2 j) =
            (fun j => (distillLabelDump n q x sel (tensorPowerEquiv n s')).2 j) := by
          have h := congrArg Prod.snd hdump'
          simpa [distillLabelDump, hx, hx'] using h
        have hd' := congrFun hfn i
        simpa [distillLabelDump, hx, hx', hi] using hd'
    · have hx' : labelFlags (tensorPowerEquiv n s') ≠ x := by
        intro hx'
        have hb : (distillLabelDump n q x sel (tensorPowerEquiv n s)).1 =
            (distillLabelDump n q x sel (tensorPowerEquiv n s')).1 :=
          congrArg Prod.fst hdump'
        rw [show (distillLabelDump n q x sel (tensorPowerEquiv n s)).1 = false by
          simp [distillLabelDump, hx]] at hb
        rw [show (distillLabelDump n q x sel (tensorPowerEquiv n s')).1 = true by
          simp [distillLabelDump, hx']] at hb
        exact Bool.noConfusion hb
      have hfn : (fun j => (distillLabelDump n q x sel (tensorPowerEquiv n s)).2 j) =
          (fun j => (distillLabelDump n q x sel (tensorPowerEquiv n s')).2 j) := by
        have h := congrArg Prod.snd hdump'
        simpa [distillLabelDump, hx, hx'] using h
      have hpoint := congrFun hfn i
      simpa [distillLabelDump, hx, hx'] using hpoint
  · rfl

/-- The local leaf channel of the distillation protocol: project onto the
flag sector `x` (coherently on the kept slots) and route the selected
Bell-support positions to `q` physical qubits. -/
def distillLeaf (n q : ℕ) (x : Fin n → Fin 2) (sel : DistillSelection n q x) :
    Channel (Prod (QutritString n) (BellHalf 0)) (BellHalf q) :=
  indKrausChannel (distillOut n q x sel) (distillDump n q x sel)
    (distillOut_dump_injective n q x sel)

/-- A fixed product state used on the failure branches. -/
def zeroBellState (q : ℕ) : State (BellHalf q) :=
  (computationalBasisVector ((tensorPowerEquiv q).symm fun _ => (0 : Fin 2))).state

/-- The failure leaf channel: discard the local register and prepare a fixed
product state. -/
def failureLeaf (n q : ℕ) :
    Channel (Prod (QutritString n) (BellHalf 0)) (BellHalf q) :=
  Channel.replacer (zeroBellState q)

/-- The leaf channel conditioned on the communicated flag strings `x`, `y`:
the routing leaf when the flags agree and at least `q` positions are in the
Bell sector, and the fixed failure leaf otherwise. -/
def distillLeafFor (n q : ℕ) (x y : Fin n → Fin 2) :
    Channel (Prod (QutritString n) (BellHalf 0)) (BellHalf q) :=
  if h : x = y ∧ q ≤ bellFlagCount x then
    distillLeaf n q x (distillSelection n q x h.2)
  else
    failureLeaf n q

/-- The flagged distillation protocol: Alice reads her local flags, Bob reads
his, the outcomes are compared classically, and the parties apply the routing
or failure leaf.  It has deterministic physical Bell cap `0`. -/
def flaggedDistillProtocol (n q : ℕ) :
    MultiRoundLOCC (Prod (QutritString n) (BellHalf 0))
      (Prod (QutritString n) (BellHalf 0)) (BellHalf q) (BellHalf q) :=
  .alice (flagMeasureInstrument n) (fun _ => 0)
    (fun x => .bob (flagMeasureInstrument n) (fun _ => 0)
      (fun y => .terminal (distillLeafFor n q x y) (distillLeafFor n q x y)))

/-- The distillation protocol consumes no external Bell pairs in any branch. -/
theorem flaggedDistillProtocol_withinBellBudget (n q : ℕ) :
    (flaggedDistillProtocol n q).WithinBellBudget 0 := by
  rw [MultiRoundLOCC.WithinBellBudget]
  simp [flaggedDistillProtocol, MultiRoundLOCC.maxBellCost]

/-! ## Realization and flag-branch action -/

private theorem idChannel_map_comp_left' {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (Φ : MatrixMap a b) :
    (Channel.idChannel b).map.comp Φ = Φ := by
  ext X i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

private theorem comp_idChannel_map_right' {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (Φ : MatrixMap a b) :
    Φ.comp (Channel.idChannel a).map = Φ := by
  ext X i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

/-- Unfolded realization of the distillation protocol: Alice's branch `x`,
Bob's branch `y`, then the paired leaf channels. -/
theorem flaggedDistillProtocol_realization_apply (n q : ℕ)
    (X : CMatrix (Prod (Prod (QutritString n) (BellHalf 0))
      (Prod (QutritString n) (BellHalf 0)))) :
    (flaggedDistillProtocol n q).realization.map X =
      ∑ x : Fin n → Fin 2, ∑ y : Fin n → Fin 2,
        MatrixMap.kron (distillLeafFor n q x y).map (distillLeafFor n q x y).map
          (MatrixMap.kron ((flagMeasureInstrument n).branch x)
            ((flagMeasureInstrument n).branch y) X) := by
  unfold flaggedDistillProtocol
  simp only [MultiRoundLOCC.realization, instrumentChannel, Channel.prod,
    FiniteInstrument.prodIdRight_branch, prodIdLeft_branch, LinearMap.comp_apply,
    LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [MatrixMap.kron_comp_apply_general (Channel.idChannel _).map
    ((flagMeasureInstrument n).branch y) ((flagMeasureInstrument n).branch x)
    (Channel.idChannel _).map X]
  rw [idChannel_map_comp_left', comp_idChannel_map_right']

/-- Entrywise formula for the Kronecker product of two matrix maps. -/
private theorem kron_apply' {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : MatrixMap a b) (Ψ : MatrixMap c d) (X : CMatrix (Prod a c))
    (u : b) (v : d) (u' : b) (v' : d) :
    MatrixMap.kron Φ Ψ X (u, v) (u', v') =
      ∑ j : c, ∑ j' : c, ∑ i : a, ∑ i' : a,
        X (i, j) (i', j') * Φ (Matrix.single i i' (1 : ℂ)) u u' *
          Ψ (Matrix.single j j' (1 : ℂ)) v v' := rfl

/-- Entrywise action of the two commuting flag measurements on Alice and Bob. -/
private theorem kron_flagMeasure_branches_apply (n : ℕ) (x y : Fin n → Fin 2)
    (X : CMatrix (Prod (Prod (QutritString n) (BellHalf 0))
      (Prod (QutritString n) (BellHalf 0))))
    (s t s' t' : Prod (QutritString n) (BellHalf 0)) :
    MatrixMap.kron ((flagMeasureInstrument n).branch x)
        ((flagMeasureInstrument n).branch y) X (s, t) (s', t') =
      (if stringFlags s.1 = x ∧ stringFlags s'.1 = x ∧
          stringFlags t.1 = y ∧ stringFlags t'.1 = y then (1 : ℂ) else 0) *
        X (s, t) (s', t') := by
  classical
  rw [kron_apply']
  simp only [flagMeasureInstrument, flagBranch_apply' (1 : ℝ) zero_le_one,
    Complex.ofReal_one, one_mul, Matrix.single_apply]
  simp only [ite_and]
  simp only [mul_ite, ite_mul, mul_one, mul_zero,
    one_mul, zero_mul]
  by_cases h1 : stringFlags s.1 = x <;> by_cases h2 : stringFlags s'.1 = x <;>
    by_cases h3 : stringFlags t.1 = y <;> by_cases h4 : stringFlags t'.1 = y <;>
    simp [h1, h2, h3, h4]

/-- The amplitude of the flagged string with zero supplied Bell pairs. -/
theorem flaggedBellAmp_zero_eq (n : ℕ) (x : Fin n → Fin 2)
    (a b : Prod (QutritString n) (BellHalf 0)) :
    flaggedBellAmp n x 0 (a, b) =
      ((flagCoefficient x : ℝ) : ℂ) *
        (if stringFlags a.1 = x ∧ a = b then (1 : ℂ) else 0) := by
  rw [flaggedBellAmp_eq]
  have hcard : Fintype.card (BellHalf 0) = 1 := by
    rw [tensorPower_card]
    simp
  simp [hcard]

private theorem flaggedBellAmp_zero_ne_zero {n : ℕ} {x : Fin n → Fin 2}
    {a b : Prod (QutritString n) (BellHalf 0)}
    (h : flaggedBellAmp n x 0 (a, b) ≠ 0) :
    stringFlags a.1 = x ∧ a = b := by
  rw [flaggedBellAmp_zero_eq] at h
  have hc : ((flagCoefficient x : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (flagCoefficient_pos x).ne'
  by_contra hn
  rw [ite_eq_right hn, mul_zero] at h
  exact h rfl

/-- The two flag measurements act as the identity on the flagged pure input
and select only the matching flag string. -/
theorem kron_flagMeasure_branches_flagged (n : ℕ) (x y z : Fin n → Fin 2) :
    MatrixMap.kron ((flagMeasureInstrument n).branch x)
        ((flagMeasureInstrument n).branch y)
        (rankOneMatrix (flaggedBellAmp n z 0)) =
      if x = z ∧ y = z then rankOneMatrix (flaggedBellAmp n z 0) else 0 := by
  classical
  ext ⟨s, t⟩ ⟨s', t'⟩
  rw [show rankOneMatrix (flaggedBellAmp n z 0) =
      crossMatrix (flaggedBellAmp n z 0) (flaggedBellAmp n z 0) from rfl]
  rw [kron_flagMeasure_branches_apply]
  by_cases hzero : crossMatrix (flaggedBellAmp n z 0) (flaggedBellAmp n z 0)
      (s, t) (s', t') = 0
  · rw [hzero]
    by_cases hxy : x = z ∧ y = z
    · simp [hxy, hzero]
    · simp [hxy]
  · have h1 : flaggedBellAmp n z 0 (s, t) ≠ 0 := by
      intro h
      apply hzero
      simp [crossMatrix, Matrix.of_apply, h]
    have h2 : flaggedBellAmp n z 0 (s', t') ≠ 0 := by
      intro h
      apply hzero
      simp [crossMatrix, Matrix.of_apply, h]
    obtain ⟨hs, hst⟩ := flaggedBellAmp_zero_ne_zero h1
    obtain ⟨hs', hst'⟩ := flaggedBellAmp_zero_ne_zero h2
    have ht : stringFlags t.1 = z := by rw [← hst]; exact hs
    have ht' : stringFlags t'.1 = z := by rw [← hst']; exact hs'
    by_cases hxy : x = z ∧ y = z
    · obtain ⟨hx, hy⟩ := hxy
      simp [crossMatrix, Matrix.of_apply, hs, hs', ht, ht', hx, hy]
    · have hind : ¬ (stringFlags s.1 = x ∧ stringFlags s'.1 = x ∧
          stringFlags t.1 = y ∧ stringFlags t'.1 = y) := by
        rintro ⟨h1', h2', h3', h4'⟩
        apply hxy
        constructor
        · rw [← h1', hs]
        · rw [← h3', ht]
      simp [crossMatrix, Matrix.of_apply, hxy, hind]

/-! ## Fiber counts for the distillation leaf -/

/-- A valid discarded register of the distillation leaf: the second component is
zero on the selected positions and carries the prescribed flags elsewhere. -/
def ValidDistillDump (n q : ℕ) (x : Fin n → Fin 2) (sel : DistillSelection n q x)
    (d : Bool × (Fin n → Fin 3)) : Prop :=
  d.1 = true ∧ (∀ i ∈ sel.S, d.2 i = 0) ∧ (∀ i ∉ sel.S, qutritFlag (d.2 i) = x i)

private def bellHalfZeroUnit : BellHalf 0 :=
  (tensorPowerEquiv 0).symm (fun i => i.elim0)

/-- The unique inverse label reconstructed from the output bits and the
complement values. -/
def distillInvLabel (n q : ℕ) (x : Fin n → Fin 2) (sel : DistillSelection n q x)
    (sa : BellHalf q) (w : Fin n → Fin 3) : Fin n → Fin 3 :=
  fun i => if hi : i ∈ sel.S then
      (if tensorPowerEquiv q sa (sel.e.symm ⟨i, hi⟩) = 1 then 1 else 0)
    else w i

/-- The input register reconstructed from an output and a discarded register. -/
def distillInv (n q : ℕ) (x : Fin n → Fin 2) (sel : DistillSelection n q x)
    (sa : BellHalf q) (w : Fin n → Fin 3) : Prod (QutritString n) (BellHalf 0) :=
  ((tensorPowerEquiv n).symm (distillInvLabel n q x sel sa w), bellHalfZeroUnit)

private theorem tensorPowerEquiv_distillInv_fst (n q : ℕ) (x : Fin n → Fin 2)
    (sel : DistillSelection n q x) (sa : BellHalf q) (w : Fin n → Fin 3) :
    tensorPowerEquiv n (distillInv n q x sel sa w).1 = distillInvLabel n q x sel sa w := by
  simp [distillInv]

private theorem labelFlags_distillInvLabel (n q : ℕ) (x : Fin n → Fin 2)
    (sel : DistillSelection n q x) (sa : BellHalf q) (w : Fin n → Fin 3)
    (hw : ∀ i ∉ sel.S, qutritFlag (w i) = x i) :
    labelFlags (distillInvLabel n q x sel sa w) = x := by
  funext i
  unfold labelFlags distillInvLabel
  by_cases hi : i ∈ sel.S
  · rw [dite_eq_left hi]
    have hx1 : x i = 1 := sel.hS i hi
    rw [hx1]
    split_ifs <;> simp [qutritFlag]
  · rw [dite_eq_right hi]
    exact hw i hi

private theorem fin2_positive_ite (b : Fin 2) :
    (if (if b = 1 then (1 : Fin 2) else 0) = 1 then (1 : Fin 3) else 0) =
      if b = 1 then (1 : Fin 3) else 0 := by
  fin_cases b <;> rfl

private theorem fin3_eq_of_bit_eq {v : Fin 3} {b : Fin 2}
    (hv : qutritFlag v = 1)
    (hbit : (if v = 1 then (1 : Fin 2) else 0) = b) :
    v = if b = 1 then (1 : Fin 3) else 0 := by
  have hv' := eq_zero_or_one_of_qutritFlag' hv
  rcases hv' with h | h
  · subst h
    fin_cases b <;> simp at hbit ⊢
  · subst h
    fin_cases b <;> simp at hbit ⊢

private theorem distillOut_distillInv (n q : ℕ) (x : Fin n → Fin 2)
    (sel : DistillSelection n q x) (sa : BellHalf q) (w : Fin n → Fin 3)
    (hw : ∀ i ∉ sel.S, qutritFlag (w i) = x i) :
    distillOut n q x sel (distillInv n q x sel sa w) = sa := by
  classical
  simp only [distillOut]
  rw [Equiv.symm_apply_eq]
  funext j
  simp only [tensorPowerEquiv_distillInv_fst]
  unfold distillLabelOut
  rw [labelFlags_distillInvLabel n q x sel sa w hw]
  simp only [eq_self, true_and]
  have hval : (distillInvLabel n q x sel sa w) (sel.e j).val =
      (if tensorPowerEquiv q sa j = 1 then (1 : Fin 3) else 0) := by
    unfold distillInvLabel
    have hmem : (sel.e j).val ∈ sel.S := (sel.e j).property
    rw [dite_eq_left hmem]
    have hsymm : sel.e.symm ⟨(sel.e j).val, hmem⟩ = j := by
      have hsub : (⟨(sel.e j).val, hmem⟩ : {i // i ∈ sel.S}) = sel.e j := Subtype.ext rfl
      rw [hsub, Equiv.symm_apply_apply]
    rw [hsymm]
  rw [hval]
  generalize hb : tensorPowerEquiv q sa j = b
  fin_cases b <;> simp

private theorem validDistillDump_dump (n q : ℕ) (x : Fin n → Fin 2)
    (sel : DistillSelection n q x) (a : Prod (QutritString n) (BellHalf 0))
    (hfl : stringFlags a.1 = x) :
    ValidDistillDump n q x sel (distillDump n q x sel a) := by
  classical
  have hlab : labelFlags (tensorPowerEquiv n a.1) = x := hfl
  refine ⟨?_, ?_, ?_⟩
  · simp [distillDump, distillLabelDump, hlab]
  · intro i hi
    simp [distillDump, distillLabelDump, hlab, hi]
  · intro i hi
    simp only [distillDump, distillLabelDump, hlab, ite_true]
    simp only [hi, ↓reduceIte]
    have h := congrFun hfl i
    exact h

private theorem distillDump_distillInv (n q : ℕ) (x : Fin n → Fin 2)
    (sel : DistillSelection n q x) (sa : BellHalf q) (d : Bool × (Fin n → Fin 3))
    (hvalid : ValidDistillDump n q x sel d) :
    distillDump n q x sel (distillInv n q x sel sa d.2) = d := by
  classical
  apply Prod.ext
  · simp only [distillDump, distillLabelDump, tensorPowerEquiv_distillInv_fst]
    rw [labelFlags_distillInvLabel n q x sel sa d.2 hvalid.2.2]
    simp only [ite_true]
    exact hvalid.1.symm
  · funext i
    simp only [distillDump, distillLabelDump, tensorPowerEquiv_distillInv_fst]
    rw [labelFlags_distillInvLabel n q x sel sa d.2 hvalid.2.2]
    simp only [ite_true]
    by_cases hi : i ∈ sel.S
    · simp only [hi, ↓reduceIte]
      exact (hvalid.2.1 i hi).symm
    · simp only [hi, ↓reduceIte]
      unfold distillInvLabel
      rw [dite_eq_right hi]

private theorem eq_distillInv_of_flags_out_dump (n q : ℕ) (x : Fin n → Fin 2)
    (sel : DistillSelection n q x) (sa : BellHalf q) (d : Bool × (Fin n → Fin 3))
    (a : Prod (QutritString n) (BellHalf 0))
    (hfl : stringFlags a.1 = x)
    (hout : distillOut n q x sel a = sa)
    (hd : distillDump n q x sel a = d) :
    a = distillInv n q x sel sa d.2 := by
  classical
  apply Prod.ext
  · apply (tensorPowerEquiv n).injective
    have hfl' : labelFlags (tensorPowerEquiv n a.1) = x := hfl
    have hout' : distillLabelOut n q x sel (tensorPowerEquiv n a.1) =
        tensorPowerEquiv q sa := by
      have h := congrArg (tensorPowerEquiv q) hout
      simpa [distillOut] using h
    funext i
    have hrw : tensorPowerEquiv n (distillInv n q x sel sa d.2).1 i =
        distillInvLabel n q x sel sa d.2 i := by
      rw [tensorPowerEquiv_distillInv_fst]
    rw [hrw]
    by_cases hi : i ∈ sel.S
    · let j : Fin q := sel.e.symm ⟨i, hi⟩
      have hjval : (sel.e j).val = i := by
        dsimp [j]
        rw [Equiv.apply_symm_apply]
      have hbit := congrFun hout' j
      simp only [distillLabelOut, hfl', true_and] at hbit
      rw [hjval] at hbit
      have hflag1 : qutritFlag (tensorPowerEquiv n a.1 i) = 1 := by
        have h := congrFun hfl i
        rw [sel.hS i hi] at h
        exact h
      have hv := fin3_eq_of_bit_eq hflag1 hbit
      unfold distillInvLabel
      rw [dite_eq_left hi]
      dsimp [j] at hv
      exact hv
    · have hdn : tensorPowerEquiv n a.1 i = d.2 i := by
        have h := congrFun (congrArg Prod.snd hd) i
        have hlab : labelFlags (tensorPowerEquiv n a.1) = x := hfl
        simp only [distillDump, distillLabelDump, hlab, ite_true] at h
        have h' : (if i ∈ sel.S then (0 : Fin 3) else tensorPowerEquiv n a.1 i) = d.2 i := h
        simpa [hi] using h'
      unfold distillInvLabel
      rw [dite_eq_right hi]
      exact hdn
  · have hsub : Subsingleton (BellHalf 0) :=
      ⟨fun a b => by cases a; cases b; rfl⟩
    exact Subsingleton.elim _ _

/-- For fixed output `sa` and discarded register `d`, the fibre of inputs in
sector `x` with output `sa` and dump `d` has size one exactly when `d` is
valid, and is empty otherwise. -/
theorem sum_distill_fiber (n q : ℕ) (x : Fin n → Fin 2)
    (sel : DistillSelection n q x) (sa : BellHalf q)
    (d : Bool × (Fin n → Fin 3)) :
    (∑ a : Prod (QutritString n) (BellHalf 0),
      if (stringFlags a.1 = x ∧ distillOut n q x sel a = sa) ∧
          d = distillDump n q x sel a then (1 : ℂ) else 0) =
      if ValidDistillDump n q x sel d then (1 : ℂ) else 0 := by
  classical
  by_cases hvalid : ValidDistillDump n q x sel d
  · rw [ite_eq_left hvalid]
    let a₀ : Prod (QutritString n) (BellHalf 0) := distillInv n q x sel sa d.2
    have hfl₀ : stringFlags a₀.1 = x := by
      have h := labelFlags_distillInvLabel n q x sel sa d.2 hvalid.2.2
      simpa [a₀, distillInv, stringFlags_eq_labelFlags] using h
    have hout₀ : distillOut n q x sel a₀ = sa :=
      distillOut_distillInv n q x sel sa d.2 hvalid.2.2
    have hd₀ : distillDump n q x sel a₀ = d :=
      distillDump_distillInv n q x sel sa d hvalid
    rw [Finset.sum_eq_single a₀]
    · rw [ite_eq_left ⟨⟨hfl₀, hout₀⟩, hd₀.symm⟩]
    · intro a _ ha
      rw [ite_eq_right]
      rintro ⟨⟨hfl, hout⟩, hd⟩
      exact ha (eq_distillInv_of_flags_out_dump n q x sel sa d a hfl hout hd.symm)
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right hvalid]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [ite_eq_right]
    rintro ⟨⟨hfl, hout⟩, hd⟩
    apply hvalid
    rw [hd]
    exact validDistillDump_dump n q x sel a hfl

/-! ### Counting the valid dumps -/

private theorem ite_inst' {P : Prop} (h h' : Decidable P) (u v : ℂ) :
    @ite ℂ P h u v = @ite ℂ P h' u v :=
  ite_congr rfl (fun _ => rfl) (fun _ => rfl)

private theorem ite_one_eq_of_iff' {A B : Prop} [Decidable A] [Decidable B] (h : A ↔ B) :
    (if A then (1 : ℂ) else 0) = (if B then (1 : ℂ) else 0) := by
  by_cases hA : A
  · have hB : B := h.mp hA
    rw [ite_eq_left hA, ite_eq_left hB]
  · have hB : ¬ B := fun hB => hA (h.mpr hB)
    rw [ite_eq_right hA, ite_eq_right hB]

private theorem sum_fun_indicator' {n : ℕ} (c : Fin n → Fin 3 → Prop)
    [instA : ∀ u : Fin n → Fin 3, Decidable (∀ i, c i (u i))]
    [instB : ∀ (i : Fin n) (a : Fin 3), Decidable (c i a)] :
    (∑ u : Fin n → Fin 3, if ∀ i, c i (u i) then (1 : ℂ) else 0) =
      ∏ i : Fin n, ∑ a : Fin 3, if c i a then (1 : ℂ) else 0 := by
  have step1 : (∑ u : Fin n → Fin 3, if ∀ i, c i (u i) then (1 : ℂ) else 0) =
      ∑ u : Fin n → Fin 3, ∏ i : Fin n, @ite ℂ (c i (u i)) (Classical.propDecidable _) 1 0 := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases h : ∀ i, c i (u i)
    · rw [ite_eq_left h, Finset.prod_eq_one]
      intro i _
      exact ite_eq_left (h i)
    · have hn : ¬ ∀ i, c i (u i) := h
      push Not at h
      obtain ⟨i, hi⟩ := h
      rw [ite_eq_right hn]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm
  rw [step1, Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun u _ => Finset.prod_congr rfl (fun i _ => ?_))
  exact ite_inst' _ _ _ _

private theorem validDistillDump_true_iff (n q : ℕ) (x : Fin n → Fin 2)
    (sel : DistillSelection n q x) (w : Fin n → Fin 3) :
    ValidDistillDump n q x sel (true, w) ↔
      ∀ i : Fin n,
        (if _hi : i ∈ sel.S then w i = 0 else qutritFlag (w i) = x i) := by
  constructor
  · intro h i
    by_cases hi : i ∈ sel.S
    · rw [dite_eq_left hi]
      exact h.2.1 i hi
    · rw [dite_eq_right hi]
      exact h.2.2 i hi
  · intro h
    refine ⟨rfl, fun i hi => ?_, fun i hi => ?_⟩
    · have := h i
      rw [dite_eq_left hi] at this
      exact this
    · have := h i
      rw [dite_eq_right hi] at this
      exact this

private theorem validDistillDump_false (n q : ℕ) (x : Fin n → Fin 2)
    (sel : DistillSelection n q x) (w : Fin n → Fin 3) :
    ¬ ValidDistillDump n q x sel (false, w) := by
  intro h
  exact Bool.noConfusion h.1

/-- The number of valid discarded registers is `2^{|x| - q}`. -/
theorem sum_valid_dumps (n q : ℕ) (x : Fin n → Fin 2)
    (sel : DistillSelection n q x) :
    (∑ d : Bool × (Fin n → Fin 3),
      if ValidDistillDump n q x sel d then (1 : ℂ) else 0) =
      (2 : ℂ) ^ (bellFlagCount x - q) := by
  classical
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have hfalse : (∑ w : Fin n → Fin 3,
      if ValidDistillDump n q x sel (false, w) then (1 : ℂ) else 0) = 0 := by
    refine Finset.sum_eq_zero (fun w _ => ?_)
    rw [ite_eq_right (validDistillDump_false n q x sel w)]
  have htrue : (∑ w : Fin n → Fin 3,
      if ValidDistillDump n q x sel (true, w) then (1 : ℂ) else 0) =
      ∏ i : Fin n, ∑ c : Fin 3,
        if (if hi : i ∈ sel.S then c = 0 else qutritFlag c = x i) then (1 : ℂ) else 0 := by
    have hcongr : (∑ w : Fin n → Fin 3,
        if ValidDistillDump n q x sel (true, w) then (1 : ℂ) else 0) =
        ∑ w : Fin n → Fin 3,
          if ∀ i : Fin n,
            (if hi : i ∈ sel.S then w i = 0 else qutritFlag (w i) = x i)
          then (1 : ℂ) else 0 := by
      refine Finset.sum_congr rfl (fun w _ => ?_)
      exact ite_one_eq_of_iff' (validDistillDump_true_iff n q x sel w)
    rw [hcongr]
    exact sum_fun_indicator' (fun (i : Fin n) (c : Fin 3) =>
      if hi : i ∈ sel.S then c = 0 else qutritFlag c = x i)
  rw [htrue, hfalse, add_zero]
  have hcoord : ∀ i : Fin n,
      (∑ c : Fin 3,
        if (if hi : i ∈ sel.S then c = 0 else qutritFlag c = x i) then (1 : ℂ) else 0) =
        if i ∈ sel.S then (1 : ℂ) else if x i = 1 then 2 else 1 := by
    intro i
    by_cases hi : i ∈ sel.S
    · simp only [hi, dite_true, ↓reduceIte]
      rw [Finset.sum_eq_single (0 : Fin 3)]
      · simp
      · intro b _ hb
        simp [hb]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · simp only [hi, dite_false]
      rcases (by omega : x i = 0 ∨ x i = 1) with hx | hx
      · rw [hx]
        simp [qutritFlag]
      · rw [hx]
        simp [qutritFlag, Fin.sum_univ_three]
        norm_num
  simp_rw [hcoord]
  have hprod : (∏ i : Fin n,
      (if i ∈ sel.S then (1 : ℂ) else if x i = 1 then (2 : ℂ) else 1)) =
      ∏ i : Fin n, (if i ∉ sel.S ∧ x i = 1 then (2 : ℂ) else 1) := by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    by_cases hi : i ∈ sel.S <;> by_cases hx : x i = 1 <;> simp [hi, hx]
  rw [hprod]
  have hset : (∏ i : Fin n, (if i ∉ sel.S ∧ x i = 1 then (2 : ℂ) else 1)) =
      ∏ i : Fin n,
        (if i ∈ (Finset.univ.filter fun i : Fin n => i ∉ sel.S ∧ x i = 1) then
          (2 : ℂ) else 1) := by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hset, Finset.prod_ite_mem, Finset.prod_const]
  congr 1
  have hfilter : (Finset.univ.filter fun i : Fin n => i ∉ sel.S ∧ x i = 1) =
      (Finset.univ.filter fun i : Fin n => x i = 1) \ sel.S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    tauto
  have hsub : sel.S ⊆ (Finset.univ.filter fun i : Fin n => x i = 1) := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, sel.hS i hi⟩
  have hcard : (Finset.univ.filter fun i : Fin n => i ∉ sel.S ∧ x i = 1).card =
      bellFlagCount x - q := by
    rw [hfilter, Finset.card_sdiff_of_subset hsub]
    have hxcard : (Finset.univ.filter fun i : Fin n => x i = 1).card = bellFlagCount x := rfl
    rw [hxcard, sel.hcard]
  simpa using hcard

/-! ## The success-branch output is exactly `Φ₂^⊗q` -/

/-- Product of two zero-budget flagged Bell amplitudes. -/
private theorem flaggedBellAmp_zero_prod (n : ℕ) (x : Fin n → Fin 2)
    (p q : Prod (Prod (QutritString n) (BellHalf 0))
      (Prod (QutritString n) (BellHalf 0))) :
    flaggedBellAmp n x 0 p * star (flaggedBellAmp n x 0 q) =
      (((flagCoefficient x : ℝ) : ℂ) * ((flagCoefficient x : ℝ) : ℂ)) *
        (if stringFlags p.1.1 = x ∧ p.1 = p.2 ∧
              stringFlags q.1.1 = x ∧ q.1 = q.2 then (1 : ℂ) else 0) := by
  rw [flaggedBellAmp_zero_eq, flaggedBellAmp_zero_eq]
  have hcstar : star (((flagCoefficient x : ℝ) : ℂ)) = ((flagCoefficient x : ℝ) : ℂ) := by simp
  rw [star_mul, hcstar]
  by_cases hP : stringFlags p.1.1 = x ∧ p.1 = p.2
  · by_cases hQ : stringFlags q.1.1 = x ∧ q.1 = q.2
    · have hbig : stringFlags p.1.1 = x ∧ p.1 = p.2 ∧
          stringFlags q.1.1 = x ∧ q.1 = q.2 := ⟨hP.1, hP.2, hQ.1, hQ.2⟩
      rw [ite_eq_left hP, ite_eq_left hQ, ite_eq_left hbig]
      simp only [star_one, mul_one, one_mul]
    · have hbig : ¬ (stringFlags p.1.1 = x ∧ p.1 = p.2 ∧
          stringFlags q.1.1 = x ∧ q.1 = q.2) := fun h => hQ ⟨h.2.2.1, h.2.2.2⟩
      rw [ite_eq_left hP, ite_eq_right hQ, ite_eq_right hbig]
      simp only [star_zero, mul_zero, zero_mul]
  · have hbig : ¬ (stringFlags p.1.1 = x ∧ p.1 = p.2 ∧
        stringFlags q.1.1 = x ∧ q.1 = q.2) := fun h => hP ⟨h.1, h.2.1⟩
    rw [ite_eq_right hP, ite_eq_right hbig]
    simp only [mul_zero, zero_mul]

private theorem ind_mul_ind2' {A B : Prop} (hAB : Decidable (A ∧ B)) (hA : Decidable A)
    (hB : Decidable B) :
    @ite ℂ (A ∧ B) hAB 1 0 = @ite ℂ A hA 1 0 * @ite ℂ B hB 1 0 := by
  by_cases h1 : A <;> by_cases h2 : B <;> simp [h1, h2]

/-- Double sum of indicators coupled by equal values of `D` factors through the
fibres of `D`. -/
private theorem sum_fiber_pair' {ι κ : Type} [Fintype ι] [Fintype κ] (D : ι → κ)
    (f g : ι → Prop) [instC : ∀ ia ia' : ι, Decidable (f ia ∧ g ia' ∧ D ia = D ia')]
    [instF : ∀ (d : κ) (ia : ι), Decidable (f ia ∧ d = D ia)]
    [instG : ∀ (d : κ) (ia' : ι), Decidable (g ia' ∧ d = D ia')] :
    (∑ ia : ι, ∑ ia' : ι, if f ia ∧ g ia' ∧ D ia = D ia' then (1 : ℂ) else 0) =
      ∑ d : κ, (∑ ia : ι, if f ia ∧ d = D ia then (1 : ℂ) else 0) *
        (∑ ia' : ι, if g ia' ∧ d = D ia' then (1 : ℂ) else 0) := by
  classical
  have step1 : (∑ ia : ι, ∑ ia' : ι, if f ia ∧ g ia' ∧ D ia = D ia' then (1 : ℂ) else 0) =
      ∑ ia : ι, ∑ ia' : ι, ∑ d : κ,
        if (f ia ∧ d = D ia) ∧ (g ia' ∧ d = D ia') then (1 : ℂ) else 0 := by
    refine Finset.sum_congr rfl (fun ia _ => Finset.sum_congr rfl (fun ia' _ => ?_))
    rw [Finset.sum_eq_single (D ia)]
    · by_cases hf : f ia <;> by_cases hg : g ia' <;> by_cases hd : D ia = D ia' <;>
        simp only [hf, hg, hd, and_true, and_false, ite_true, ite_false]
    · intro d _ hd
      exact ite_eq_right (fun h => hd h.1.2)
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [step1]
  refine Eq.trans (Finset.sum_congr rfl (fun ia _ => Finset.sum_comm)) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Fintype.sum_mul_sum]
  refine Finset.sum_congr rfl (fun ia _ => Finset.sum_congr rfl (fun ia' _ => ?_))
  exact ind_mul_ind2' _ _ _

/-- Scalar bookkeeping for the success branch: `2^{|x|}` times the squared
coefficient `flagCoefficient x` gives one Bell pair. -/
private theorem distill_scale_eq (n q : ℕ) (x : Fin n → Fin 2)
    (hq : q ≤ bellFlagCount x) :
    (((flagCoefficient x : ℝ) : ℂ) * ((flagCoefficient x : ℝ) : ℂ)) *
      (2 : ℂ) ^ (bellFlagCount x - q) =
      (((Real.sqrt (Fintype.card (BellHalf q) : ℝ) : ℝ) : ℂ)⁻¹) *
        star (((Real.sqrt (Fintype.card (BellHalf q) : ℝ) : ℝ) : ℂ)⁻¹) := by
  have hcard_nat : Fintype.card (BellHalf q) = 2 ^ q := by
    rw [tensorPower_card]
    simp
  have hcard : (Fintype.card (BellHalf q) : ℝ) = (2 : ℝ) ^ q := by
    rw [hcard_nat]
    norm_num
  have hreal : ((flagCoefficient x) ^ 2) * (2 : ℝ) ^ (bellFlagCount x - q) =
      ((2 : ℝ) ^ q)⁻¹ := by
    have hmul : ((flagCoefficient x) ^ 2 * (2 : ℝ) ^ (bellFlagCount x - q)) *
        (2 : ℝ) ^ q = 1 := by
      calc
        (flagCoefficient x) ^ 2 * (2 : ℝ) ^ (bellFlagCount x - q) * (2 : ℝ) ^ q =
            (flagCoefficient x) ^ 2 * ((2 : ℝ) ^ (bellFlagCount x - q) * (2 : ℝ) ^ q) := by
              ring
        _ = (flagCoefficient x) ^ 2 * (2 : ℝ) ^ (bellFlagCount x) := by
              rw [← pow_add, Nat.sub_add_cancel hq]
        _ = 1 := flagCoefficient_sq x
    exact eq_inv_of_mul_eq_one_left hmul
  have hrhs : (Real.sqrt ((2 : ℝ) ^ q))⁻¹ * (Real.sqrt ((2 : ℝ) ^ q))⁻¹ =
      ((2 : ℝ) ^ q)⁻¹ := by
    have hpos : 0 < (2 : ℝ) ^ q := by positivity
    have hsqrt : Real.sqrt ((2 : ℝ) ^ q) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hsqrt]
    rw [sq, Real.mul_self_sqrt hpos.le]
  have hcC : (((flagCoefficient x : ℝ) : ℂ) * ((flagCoefficient x : ℝ) : ℂ)) =
      (((flagCoefficient x) ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, sq]
  have h2C : (2 : ℂ) ^ (bellFlagCount x - q) =
      (((2 : ℝ) ^ (bellFlagCount x - q) : ℝ) : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow]
  have hstar : star (((Real.sqrt (Fintype.card (BellHalf q) : ℝ) : ℝ) : ℂ)⁻¹) =
      (((Real.sqrt (Fintype.card (BellHalf q) : ℝ) : ℝ) : ℂ)⁻¹) := by simp
  rw [hcC, h2C, ← Complex.ofReal_mul, hreal, hstar, hcard]
  exact_mod_cast hrhs.symm

/-- Matrix entries of the physical Bell resource: diagonal `1/2^q` on the
maximally correlated subspace. -/
theorem bellResource_matrix_apply (q : ℕ) (sa ta sa' ta' : BellHalf q) :
    (bellResource q).matrix (sa, ta) (sa', ta') =
      (if sa = ta then
          (((Real.sqrt (Fintype.card (BellHalf q) : ℝ) : ℝ) : ℂ)⁻¹) else 0) *
        star (if sa' = ta' then
          (((Real.sqrt (Fintype.card (BellHalf q) : ℝ) : ℝ) : ℂ)⁻¹) else 0) := by
  rw [bellResource_eq_bellPureVector]
  have h1 : (bellPureVector q).amp (sa, ta) =
      if sa = ta then
        (((Real.sqrt (Fintype.card (BellHalf q) : ℝ) : ℝ) : ℂ)⁻¹) else 0 := by
    change (if (Equiv.refl (BellHalf q)) sa = ta then
      (((Real.sqrt (Fintype.card (BellHalf q) : ℝ) : ℝ) : ℂ)⁻¹) else 0) = _
    rfl
  have h2 : (bellPureVector q).amp (sa', ta') =
      if sa' = ta' then
        (((Real.sqrt (Fintype.card (BellHalf q) : ℝ) : ℝ) : ℂ)⁻¹) else 0 := by
    change (if (Equiv.refl (BellHalf q)) sa' = ta' then
      (((Real.sqrt (Fintype.card (BellHalf q) : ℝ) : ℝ) : ℂ)⁻¹) else 0) = _
    rfl
  rw [PureVector.state_matrix_apply, h1, h2]

/-- On a flagged pure input with at least `q` Bell-support positions, the
distillation leaf outputs exactly `q` Bell pairs. -/
theorem distillLeaf_kron_flagged_eq_bellResource (n q : ℕ) (x : Fin n → Fin 2)
    (hq : q ≤ bellFlagCount x) :
    MatrixMap.kron (distillLeaf n q x (distillSelection n q x hq)).map
        (distillLeaf n q x (distillSelection n q x hq)).map
        (rankOneMatrix (flaggedBellAmp n x 0)) =
      (bellResource q).matrix := by
  classical
  let sel := distillSelection n q x hq
  let O := distillOut n q x sel
  let D := distillDump n q x sel
  let L := Prod (QutritString n) (BellHalf 0)
  let cc : ℂ := ((flagCoefficient x : ℝ) : ℂ) * ((flagCoefficient x : ℝ) : ℂ)
  change MatrixMap.kron (MatrixMap.ofKraus (indKraus O D))
      (MatrixMap.ofKraus (indKraus O D))
      (rankOneMatrix (flaggedBellAmp n x 0)) = (bellResource q).matrix
  ext ⟨sa, ta⟩ ⟨sa', ta'⟩
  rw [show rankOneMatrix (flaggedBellAmp n x 0) =
      Matrix.of (fun p p' => flaggedBellAmp n x 0 p * star (flaggedBellAmp n x 0 p')) from rfl]
  rw [kron_indKraus_cross O D O D (flaggedBellAmp n x 0) (flaggedBellAmp n x 0)]
  rw [bellResource_matrix_apply]
  -- Rewrite each summand using the zero-budget flagged Bell amplitude.
  have hterm : ∀ (ia ia' ib ib' : L),
      (if O ia = sa ∧ O ib = ta ∧ O ia' = sa' ∧ O ib' = ta' ∧ D ia = D ia' ∧ D ib = D ib'
        then flaggedBellAmp n x 0 (ia, ib) * star (flaggedBellAmp n x 0 (ia', ib')) else 0) =
      cc * (if O ia = sa ∧ O ib = ta ∧ O ia' = sa' ∧ O ib' = ta' ∧ D ia = D ia' ∧
          D ib = D ib' ∧ stringFlags ia.1 = x ∧ ia = ib ∧
          stringFlags ia'.1 = x ∧ ia' = ib' then (1 : ℂ) else 0) := by
    intro ia ia' ib ib'
    rw [flaggedBellAmp_zero_prod n x (ia, ib) (ia', ib')]
    dsimp only [cc]
    by_cases hC : O ia = sa ∧ O ib = ta ∧ O ia' = sa' ∧ O ib' = ta' ∧
        D ia = D ia' ∧ D ib = D ib'
    · rw [ite_eq_left hC]
      have hiff : (stringFlags ia.1 = x ∧ ia = ib ∧
          stringFlags ia'.1 = x ∧ ia' = ib') ↔
          (O ia = sa ∧ O ib = ta ∧ O ia' = sa' ∧ O ib' = ta' ∧ D ia = D ia' ∧
            D ib = D ib' ∧ stringFlags ia.1 = x ∧ ia = ib ∧
            stringFlags ia'.1 = x ∧ ia' = ib') := by
        rcases hC with ⟨h1, h2, h3, h4, h5, h6⟩
        constructor
        · rintro ⟨h7, h8, h9, h10⟩
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
        · intro h
          rcases h with ⟨_, _, _, _, _, _, h7, h8, h9, h10⟩
          exact ⟨h7, h8, h9, h10⟩
      exact congrArg (fun z => (((flagCoefficient x : ℝ) : ℂ) * ((flagCoefficient x : ℝ) : ℂ)) * z)
        (ite_one_eq_of_iff' hiff)
    · have hbig : ¬ (O ia = sa ∧ O ib = ta ∧ O ia' = sa' ∧ O ib' = ta' ∧
          D ia = D ia' ∧ D ib = D ib' ∧ stringFlags ia.1 = x ∧ ia = ib ∧
          stringFlags ia'.1 = x ∧ ia' = ib') := by
        rintro ⟨h1, h2, h3, h4, h5, h6, _⟩
        exact hC ⟨h1, h2, h3, h4, h5, h6⟩
      rw [ite_eq_right hC, ite_eq_right hbig]
      ring
  simp_rw [hterm]
  -- Factor `cc` out of the four sums.
  have hpull : (∑ ia : L, ∑ ia' : L, ∑ ib : L, ∑ ib' : L,
        cc * (if O ia = sa ∧ O ib = ta ∧ O ia' = sa' ∧ O ib' = ta' ∧ D ia = D ia' ∧
          D ib = D ib' ∧ stringFlags ia.1 = x ∧ ia = ib ∧
          stringFlags ia'.1 = x ∧ ia' = ib' then (1 : ℂ) else 0)) =
      cc * (∑ ia : L, ∑ ia' : L, ∑ ib : L, ∑ ib' : L,
        if O ia = sa ∧ O ib = ta ∧ O ia' = sa' ∧ O ib' = ta' ∧ D ia = D ia' ∧
          D ib = D ib' ∧ stringFlags ia.1 = x ∧ ia = ib ∧
          stringFlags ia'.1 = x ∧ ia' = ib' then (1 : ℂ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ia _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ia' _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ib _ => ?_)
    rw [Finset.mul_sum]
  rw [hpull]
  -- Collapse the `ib` and `ib'` sums using the amplitude support `ia = ib`, `ia' = ib'`.
  have hcol_ib : ∀ (ia ia' ib' : L),
      (∑ ib : L, if O ia = sa ∧ O ib = ta ∧ O ia' = sa' ∧ O ib' = ta' ∧
          D ia = D ia' ∧ D ib = D ib' ∧ stringFlags ia.1 = x ∧ ia = ib ∧
          stringFlags ia'.1 = x ∧ ia' = ib' then (1 : ℂ) else 0) =
      (if O ia = sa ∧ O ia = ta ∧ O ia' = sa' ∧ O ib' = ta' ∧
          D ia = D ia' ∧ D ia = D ib' ∧ stringFlags ia.1 = x ∧
          stringFlags ia'.1 = x ∧ ia' = ib'
        then (1 : ℂ) else 0) := by
    intro ia ia' ib'
    have hsum : (∑ ib : L, if O ia = sa ∧ O ib = ta ∧ O ia' = sa' ∧ O ib' = ta' ∧
          D ia = D ia' ∧ D ib = D ib' ∧ stringFlags ia.1 = x ∧ ia = ib ∧
          stringFlags ia'.1 = x ∧ ia' = ib' then (1 : ℂ) else 0) =
        (if O ia = sa ∧ O ia = ta ∧ O ia' = sa' ∧ O ib' = ta' ∧
          D ia = D ia' ∧ D ia = D ib' ∧ stringFlags ia.1 = x ∧ ia = ia ∧
          stringFlags ia'.1 = x ∧ ia' = ib' then (1 : ℂ) else 0) := by
      refine Finset.sum_eq_single_of_mem (s := Finset.univ)
        (f := fun ib : L => if O ia = sa ∧ O ib = ta ∧ O ia' = sa' ∧ O ib' = ta' ∧
          D ia = D ia' ∧ D ib = D ib' ∧ stringFlags ia.1 = x ∧ ia = ib ∧
          stringFlags ia'.1 = x ∧ ia' = ib' then (1 : ℂ) else 0)
        ia (Finset.mem_univ _) ?_
      intro b _ hb
      have hne : ¬ (ia = b) := fun h => hb h.symm
      rw [ite_eq_right]
      rintro ⟨_, _, _, _, _, _, _, h, _⟩
      exact hne h
    rw [hsum]
    refine ite_one_eq_of_iff' ?_
    constructor
    · intro h
      rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, _, h8, h9⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    · intro h
      rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, rfl, h8, h9⟩
  have hcol_ib' : ∀ (ia ia' : L),
      (∑ ib' : L, if O ia = sa ∧ O ia = ta ∧ O ia' = sa' ∧ O ib' = ta' ∧
          D ia = D ia' ∧ D ia = D ib' ∧ stringFlags ia.1 = x ∧
          stringFlags ia'.1 = x ∧ ia' = ib'
        then (1 : ℂ) else 0) =
      (if O ia = sa ∧ O ia = ta ∧ O ia' = sa' ∧ O ia' = ta' ∧
          D ia = D ia' ∧ stringFlags ia.1 = x ∧ stringFlags ia'.1 = x
        then (1 : ℂ) else 0) := by
    intro ia ia'
    have hsum : (∑ ib' : L, if O ia = sa ∧ O ia = ta ∧ O ia' = sa' ∧ O ib' = ta' ∧
          D ia = D ia' ∧ D ia = D ib' ∧ stringFlags ia.1 = x ∧
          stringFlags ia'.1 = x ∧ ia' = ib'
        then (1 : ℂ) else 0) =
        (if O ia = sa ∧ O ia = ta ∧ O ia' = sa' ∧ O ia' = ta' ∧
          D ia = D ia' ∧ D ia = D ia' ∧ stringFlags ia.1 = x ∧
          stringFlags ia'.1 = x ∧ ia' = ia'
        then (1 : ℂ) else 0) := by
      refine Finset.sum_eq_single_of_mem (s := Finset.univ)
        (f := fun ib' : L => if O ia = sa ∧ O ia = ta ∧ O ia' = sa' ∧ O ib' = ta' ∧
          D ia = D ia' ∧ D ia = D ib' ∧ stringFlags ia.1 = x ∧
          stringFlags ia'.1 = x ∧ ia' = ib'
          then (1 : ℂ) else 0)
        ia' (Finset.mem_univ _) ?_
      intro b _ hb
      have hne : ¬ (ia' = b) := fun h => hb h.symm
      rw [ite_eq_right]
      rintro ⟨_, _, _, _, _, _, _, _, h⟩
      exact hne h
    rw [hsum]
    refine ite_one_eq_of_iff' ?_
    constructor
    · intro h
      rcases h with ⟨h1, h2, h3, h4, h5, _, h6, h7, _⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
    · intro h
      rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨h1, h2, h3, h4, h5, h5, h6, h7, rfl⟩
  have hstep1 : (∑ ia : L, ∑ ia' : L, ∑ ib : L, ∑ ib' : L,
        if O ia = sa ∧ O ib = ta ∧ O ia' = sa' ∧ O ib' = ta' ∧ D ia = D ia' ∧
          D ib = D ib' ∧ stringFlags ia.1 = x ∧ ia = ib ∧
          stringFlags ia'.1 = x ∧ ia' = ib' then (1 : ℂ) else 0) =
      ∑ ia : L, ∑ ia' : L, ∑ ib' : L,
        (if O ia = sa ∧ O ia = ta ∧ O ia' = sa' ∧ O ib' = ta' ∧
          D ia = D ia' ∧ D ia = D ib' ∧ stringFlags ia.1 = x ∧
          stringFlags ia'.1 = x ∧ ia' = ib'
        then (1 : ℂ) else 0) := by
    refine Finset.sum_congr rfl (fun ia _ => Finset.sum_congr rfl (fun ia' _ => ?_))
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ib' _ => hcol_ib ia ia' ib')
  rw [hstep1]
  have hstep2 : (∑ ia : L, ∑ ia' : L, ∑ ib' : L,
        if O ia = sa ∧ O ia = ta ∧ O ia' = sa' ∧ O ib' = ta' ∧
          D ia = D ia' ∧ D ia = D ib' ∧ stringFlags ia.1 = x ∧
          stringFlags ia'.1 = x ∧ ia' = ib'
        then (1 : ℂ) else 0) =
      ∑ ia : L, ∑ ia' : L,
        if O ia = sa ∧ O ia = ta ∧ O ia' = sa' ∧ O ia' = ta' ∧ D ia = D ia' ∧
          stringFlags ia.1 = x ∧ stringFlags ia'.1 = x then (1 : ℂ) else 0 := by
    refine Finset.sum_congr rfl (fun ia _ => Finset.sum_congr rfl (fun ia' _ =>
      hcol_ib' ia ia'))
  rw [hstep2]
  -- Split on the output coordinates; if `sa ≠ ta` or `sa' ≠ ta'` the matrix
  -- entry vanishes on both sides.
  by_cases hsa : sa = ta
  · by_cases hsa' : sa' = ta'
    · let f : L → Prop := fun ia => stringFlags ia.1 = x ∧ O ia = sa
      let g : L → Prop := fun ia' => stringFlags ia'.1 = x ∧ O ia' = sa'
      have hcongr : (∑ ia : L, ∑ ia' : L,
          if (O ia = sa ∧ O ia = ta ∧ O ia' = sa' ∧ O ia' = ta' ∧ D ia = D ia' ∧
            stringFlags ia.1 = x ∧ stringFlags ia'.1 = x) then (1 : ℂ) else 0) =
          ∑ ia : L, ∑ ia' : L, if f ia ∧ g ia' ∧ D ia = D ia' then (1 : ℂ) else 0 := by
        refine Finset.sum_congr rfl (fun ia _ => Finset.sum_congr rfl (fun ia' _ => ?_))
        refine ite_one_eq_of_iff' ?_
        dsimp only [f, g]
        constructor
        · intro h
          exact ⟨⟨h.2.2.2.2.2.1, h.1⟩, ⟨⟨h.2.2.2.2.2.2, h.2.2.1⟩, h.2.2.2.2.1⟩⟩
        · rintro ⟨⟨hfl, hout⟩, ⟨⟨hfl', hout'⟩, hD⟩⟩
          exact ⟨hout, hout.trans hsa, hout', hout'.trans hsa', hD, hfl, hfl'⟩
      rw [hcongr, sum_fiber_pair' D f g]
      have hfiber : (∑ d : Bool × (Fin n → Fin 3),
          (∑ ia : L, if f ia ∧ d = D ia then (1 : ℂ) else 0) *
            (∑ ia' : L, if g ia' ∧ d = D ia' then (1 : ℂ) else 0)) =
          (2 : ℂ) ^ (bellFlagCount x - q) := by
        calc
          (∑ d : Bool × (Fin n → Fin 3),
              (∑ ia : L, if f ia ∧ d = D ia then (1 : ℂ) else 0) *
                (∑ ia' : L, if g ia' ∧ d = D ia' then (1 : ℂ) else 0)) =
              ∑ d : Bool × (Fin n → Fin 3),
                if ValidDistillDump n q x sel d then (1 : ℂ) else 0 := by
            refine Finset.sum_congr rfl (fun d _ => ?_)
            dsimp only [f, g]
            rw [sum_distill_fiber n q x sel sa d, sum_distill_fiber n q x sel sa' d]
            by_cases hv : ValidDistillDump n q x sel d <;> simp [hv]
          _ = (2 : ℂ) ^ (bellFlagCount x - q) := sum_valid_dumps n q x sel
      rw [hfiber]
      rw [ite_eq_left hsa, ite_eq_left hsa']
      exact distill_scale_eq n q x hq
    · have hsum0 : (∑ ia : L, ∑ ia' : L,
          if (O ia = sa ∧ O ia = ta ∧ O ia' = sa' ∧ O ia' = ta' ∧ D ia = D ia' ∧
            stringFlags ia.1 = x ∧ stringFlags ia'.1 = x) then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun ia _ => ?_)
        refine Finset.sum_eq_zero (fun ia' _ => ?_)
        rw [ite_eq_right]
        intro h
        exact hsa' (h.2.2.1.symm.trans h.2.2.2.1)
      rw [hsum0, ite_eq_right hsa']
      simp
  · have hsum0 : (∑ ia : L, ∑ ia' : L,
        if (O ia = sa ∧ O ia = ta ∧ O ia' = sa' ∧ O ia' = ta' ∧ D ia = D ia' ∧
          stringFlags ia.1 = x ∧ stringFlags ia'.1 = x) then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun ia _ => ?_)
      refine Finset.sum_eq_zero (fun ia' _ => ?_)
      rw [ite_eq_right]
      intro h
      exact hsa (h.1.symm.trans h.2.1)
    rw [hsum0, ite_eq_right hsa]
    simp

/-! ## The output of the protocol is the flagged mixture of branch states -/

/-- The classical output state of the distillation protocol on one flagged
pure string `z`. -/
def distillBranchState (n q : ℕ) (z : Fin n → Fin 2) :
    State (Prod (BellHalf q) (BellHalf q)) :=
  ((distillLeafFor n q z z).prod (distillLeafFor n q z z)).applyState
    (flaggedBellPureVector n z 0).state

theorem distillBranchState_matrix (n q : ℕ) (z : Fin n → Fin 2) :
    (distillBranchState n q z).matrix =
      MatrixMap.kron (distillLeafFor n q z z).map (distillLeafFor n q z z).map
        (rankOneMatrix (flaggedBellAmp n z 0)) := rfl

theorem distillLeafFor_self_of (n q : ℕ) (z : Fin n → Fin 2)
    (hq : q ≤ bellFlagCount z) :
    distillLeafFor n q z z = distillLeaf n q z (distillSelection n q z hq) := by
  unfold distillLeafFor
  rw [dite_eq_left ⟨rfl, hq⟩]

/-- On a successful flag string, the branch output is exactly `Φ₂^⊗q`. -/
theorem distillBranchState_eq_target_of_le (n q : ℕ) (z : Fin n → Fin 2)
    (hq : q ≤ bellFlagCount z) :
    (distillBranchState n q z).matrix = (bellResource q).matrix := by
  rw [distillBranchState_matrix]
  have hleaf := distillLeafFor_self_of n q z hq
  simp only [hleaf]
  exact distillLeaf_kron_flagged_eq_bellResource n q z hq

private theorem traceNorm_state_matrix_eq_one {a : Type} [Fintype a] [DecidableEq a]
    (rho : State a) : traceNorm rho.matrix = 1 := by
  rw [traceNorm_posSemidef_eq_trace_re rho.matrix rho.pos, rho.trace_eq_one]
  simp

/-- Every branch output is a state, so its error from `Φ₂^⊗q` is at most two. -/
theorem traceNorm_distillBranchState_sub_target_le_two (n q : ℕ) (z : Fin n → Fin 2) :
    traceNorm ((distillBranchState n q z).matrix - (bellResource q).matrix) ≤ 2 := by
  have h1 : traceNorm ((distillBranchState n q z).matrix - (bellResource q).matrix) ≤
      traceNorm (distillBranchState n q z).matrix + traceNorm (-(bellResource q).matrix) := by
    simpa only [sub_eq_add_neg] using traceNorm_add_le (distillBranchState n q z).matrix
      (-(bellResource q).matrix)
  calc
    traceNorm ((distillBranchState n q z).matrix - (bellResource q).matrix)
        ≤ traceNorm (distillBranchState n q z).matrix + traceNorm (-(bellResource q).matrix) := h1
    _ = traceNorm (distillBranchState n q z).matrix + traceNorm (bellResource q).matrix := by
          rw [traceNorm_neg]
    _ = 1 + 1 := by rw [traceNorm_state_matrix_eq_one, traceNorm_state_matrix_eq_one]
    _ = 2 := by norm_num

/-- The realization of the protocol on a flagged pure string `z` is the
corresponding branch state. -/
theorem flaggedDistillProtocol_realization_flagged (n q : ℕ) (z : Fin n → Fin 2) :
    (flaggedDistillProtocol n q).realization.map (rankOneMatrix (flaggedBellAmp n z 0)) =
      (distillBranchState n q z).matrix := by
  classical
  rw [flaggedDistillProtocol_realization_apply]
  have h1 : ∀ x y : Fin n → Fin 2,
      MatrixMap.kron (distillLeafFor n q x y).map (distillLeafFor n q x y).map
        (MatrixMap.kron ((flagMeasureInstrument n).branch x)
          ((flagMeasureInstrument n).branch y) (rankOneMatrix (flaggedBellAmp n z 0))) =
      if x = z ∧ y = z then
        MatrixMap.kron (distillLeafFor n q z z).map (distillLeafFor n q z z).map
          (rankOneMatrix (flaggedBellAmp n z 0)) else 0 := by
    intro x y
    rw [kron_flagMeasure_branches_flagged n x y z]
    by_cases h : x = z ∧ y = z
    · rw [ite_eq_left h]
      obtain ⟨rfl, rfl⟩ := h
      rw [ite_eq_left ⟨rfl, rfl⟩]
    · rw [ite_eq_right h, map_zero, ite_eq_right h]
  simp_rw [h1]
  rw [Finset.sum_eq_single z]
  · rw [Finset.sum_eq_single z]
    · simp [distillBranchState_matrix]
    · intro b _ hb
      have hne : ¬ (b = z) := hb
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    refine Finset.sum_eq_zero (fun y _ => ?_)
    have hne : ¬ (b = z) := hb
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Output matrix of the flagged distillation protocol on `ω_p^⊗n`. -/
theorem flaggedDistillProtocol_applyState_matrix (n q : ℕ) (p : unitInterval) :
    ((distillChannel 0 q (flaggedDistillProtocol n q)).applyState
        ((flaggedQutritState p).tensorPowerBipartite n)).matrix =
      ∑ z : Fin n → Fin 2,
        ((flaggedWeight p z : ℝ) : ℂ) • (distillBranchState n q z).matrix := by
  classical
  let P := flaggedDistillProtocol n q
  let A : Channel (Prod (QutritString n) (QutritString n))
      (Prod (Prod (QutritString n) (BellHalf 0)) (Prod (QutritString n) (BellHalf 0))) :=
    appendBellResource 0
  have hω : ((flaggedQutritState p).tensorPowerBipartite n).matrix =
      ∑ z : Fin n → Fin 2, ((flaggedWeight p z : ℝ) : ℂ) •
        (flaggedPureVector n z).state.matrix := by
    rw [flaggedTensorPowerBipartite_eq_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [← flaggedWeight_eq_pow p z, real_smul_cMatrix]
  have hA : ∀ z : Fin n → Fin 2,
      A.map (flaggedPureVector n z).state.matrix = rankOneMatrix (flaggedBellAmp n z 0) := by
    intro z
    change ((appendBellResource (a := QutritString n) (b := QutritString n) 0).applyState
      (flaggedPureVector n z).state).matrix = rankOneMatrix (flaggedBellAmp n z 0)
    rw [appendBellResource_flagged]
    rfl
  have hreal : ∀ z : Fin n → Fin 2,
      P.realization.map (rankOneMatrix (flaggedBellAmp n z 0)) =
        (distillBranchState n q z).matrix :=
    fun z => flaggedDistillProtocol_realization_flagged n q z
  have hstep : ((distillChannel 0 q P).applyState
        ((flaggedQutritState p).tensorPowerBipartite n)).matrix =
      P.realization.map (A.map ((flaggedQutritState p).tensorPowerBipartite n).matrix) := by
    rfl
  rw [hstep, hω]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro z _
  rw [hA z, hreal z]

/-! ## The lower tail and the error bound -/

/-- Complement of a finite flag string (swaps the two flag values). -/
def complementFlags (n : ℕ) (x : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun i => if x i = 1 then 0 else 1

/-- The complement map is an involution, hence an equivalence. -/
def complementFlagsEquiv (n : ℕ) : (Fin n → Fin 2) ≃ (Fin n → Fin 2) where
  toFun := complementFlags n
  invFun := complementFlags n
  left_inv x := by
    funext i
    unfold complementFlags
    rcases (by omega : x i = 0 ∨ x i = 1) with h | h <;> simp [h]
  right_inv x := by
    funext i
    unfold complementFlags
    rcases (by omega : x i = 0 ∨ x i = 1) with h | h <;> simp [h]

/-- The flag count is at most `n`. -/
theorem bellFlagCount_le (n : ℕ) (x : Fin n → Fin 2) : bellFlagCount x ≤ n := by
  simpa [bellFlagCount] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => x i = 1)

/-- The number of ones in the complement string is `n - |x|`. -/
theorem bellFlagCount_complementFlags (n : ℕ) (x : Fin n → Fin 2) :
    bellFlagCount (complementFlags n x) = n - bellFlagCount x := by
  classical
  unfold bellFlagCount
  have hf : (Finset.univ.filter fun i : Fin n => complementFlags n x i = 1) =
      Finset.univ.filter fun i : Fin n => x i ≠ 1 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold complementFlags
    by_cases h : x i = 1 <;> simp [h]
  rw [hf]
  have hcomp : (Finset.univ.filter fun i : Fin n => x i ≠ 1) =
      Finset.univ \ (Finset.univ.filter fun i : Fin n => x i = 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  rw [hcomp, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
  simp

/-- The `1-p` weight of the complement string equals the `p` weight of the
original string. -/
theorem flaggedWeight_complementFlags (p : unitInterval) (n : ℕ) (x : Fin n → Fin 2) :
    flaggedWeight (oneMinusUnitInterval p) (complementFlags n x) = flaggedWeight p x := by
  rw [flaggedWeight_eq_pow, flaggedWeight_eq_pow, bellFlagCount_complementFlags]
  have hp : ((oneMinusUnitInterval p : unitInterval) : ℝ) = 1 - (p : ℝ) := rfl
  rw [hp]
  have hone : (1 - (1 - (p : ℝ))) = (p : ℝ) := by ring
  rw [hone]
  have hnsub : n - (n - bellFlagCount x) = bellFlagCount x := by
    have := bellFlagCount_le n x
    omega
  rw [hnsub]
  ring

/-- The lower tail of the binomial flag count is the upper tail of the
complemented flag count. -/
theorem sum_flaggedWeight_lt_count (p : unitInterval) (n q : ℕ) (hq : q ≤ n) :
    (∑ z : Fin n → Fin 2, if bellFlagCount z < q then flaggedWeight p z else 0) =
      flaggedTailWeight (oneMinusUnitInterval p) n (n - q) := by
  classical
  unfold flaggedTailWeight
  have hiff : ∀ z : Fin n → Fin 2,
      (n - q < bellFlagCount (complementFlags n z)) ↔ bellFlagCount z < q := by
    intro z
    rw [bellFlagCount_complementFlags]
    have hle := bellFlagCount_le n z
    omega
  calc
    (∑ z : Fin n → Fin 2, if bellFlagCount z < q then flaggedWeight p z else 0)
        = ∑ z : Fin n → Fin 2,
            if n - q < bellFlagCount (complementFlags n z) then
              flaggedWeight (oneMinusUnitInterval p) (complementFlags n z) else 0 := by
          apply Finset.sum_congr rfl
          intro z _
          by_cases h : bellFlagCount z < q
          · have h' : n - q < bellFlagCount (complementFlags n z) := (hiff z).mpr h
            rw [ite_eq_left h, ite_eq_left h', flaggedWeight_complementFlags]
          · have h' : ¬ (n - q < bellFlagCount (complementFlags n z)) :=
              fun h' => h ((hiff z).mp h')
            rw [ite_eq_right h, ite_eq_right h']
    _ = ∑ w : Fin n → Fin 2,
          if n - q < bellFlagCount w then
            flaggedWeight (oneMinusUnitInterval p) w else 0 :=
        (Equiv.sum_comp (complementFlagsEquiv n)
          (fun w : Fin n → Fin 2 => if n - q < bellFlagCount w then
            flaggedWeight (oneMinusUnitInterval p) w else 0))

/-- The distillation error of the protocol on `ω_p^⊗n` is at most twice the
lower tail probability `Pr(|Z| < q)`, written as the complemented upper tail. -/
theorem distillError_flaggedDistillProtocol_le (p : unitInterval) (n q : ℕ) (hq : q ≤ n) :
    distillError 0 q (flaggedDistillProtocol n q) ((flaggedQutritState p).tensorPowerBipartite n) ≤
      2 * flaggedTailWeight (oneMinusUnitInterval p) n (n - q) := by
  classical
  let P := flaggedDistillProtocol n q
  let B : (Fin n → Fin 2) → CMatrix (Prod (BellHalf q) (BellHalf q)) :=
    fun z => (distillBranchState n q z).matrix
  let T : CMatrix (Prod (BellHalf q) (BellHalf q)) := (bellResource q).matrix
  have htarget_sum : T = ∑ z : Fin n → Fin 2, ((flaggedWeight p z : ℝ) : ℂ) • T := by
    have hsumw : (∑ z : Fin n → Fin 2, ((flaggedWeight p z : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, sum_flaggedWeight p n]
      norm_num
    symm
    rw [← Finset.sum_smul, hsumw, one_smul]
  have hdiff : ((distillChannel 0 q P).applyState
        ((flaggedQutritState p).tensorPowerBipartite n)).matrix - T =
      ∑ z : Fin n → Fin 2, ((flaggedWeight p z : ℝ) : ℂ) • (B z - T) := by
    have hout := flaggedDistillProtocol_applyState_matrix n q p
    change ((distillChannel 0 q (flaggedDistillProtocol n q)).applyState
        ((flaggedQutritState p).tensorPowerBipartite n)).matrix - T = _
    rw [hout]
    nth_rewrite 1 [htarget_sum]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    rw [smul_sub]
  unfold distillError
  change traceNorm (((distillChannel 0 q P).applyState
      ((flaggedQutritState p).tensorPowerBipartite n)).matrix - T) ≤ _
  rw [hdiff]
  calc
    traceNorm (∑ z : Fin n → Fin 2, ((flaggedWeight p z : ℝ) : ℂ) • (B z - T))
        ≤ ∑ z : Fin n → Fin 2,
            traceNorm (((flaggedWeight p z : ℝ) : ℂ) • (B z - T)) :=
          traceNorm_sum_le_sum_traceNorm Finset.univ _
    _ = ∑ z : Fin n → Fin 2, flaggedWeight p z * traceNorm (B z - T) := by
          apply Finset.sum_congr rfl
          intro z _
          exact traceNorm_real_smul_eq (flaggedWeight_nonneg p z) _
    _ ≤ ∑ z : Fin n → Fin 2,
          if bellFlagCount z < q then flaggedWeight p z * 2 else 0 := by
          apply Finset.sum_le_sum
          intro z _
          by_cases hz : q ≤ bellFlagCount z
          · have hzero : B z - T = 0 := by
              dsimp only [B, T]
              rw [distillBranchState_eq_target_of_le n q z hz, sub_self]
            have hnot : ¬ (bellFlagCount z < q) := by omega
            rw [ite_eq_right hnot, hzero, traceNorm_zero]
            simp
          · have hlt : bellFlagCount z < q := by omega
            rw [ite_eq_left hlt]
            exact mul_le_mul_of_nonneg_left
              (traceNorm_distillBranchState_sub_target_le_two n q z)
              (flaggedWeight_nonneg p z)
    _ = 2 * ∑ z : Fin n → Fin 2,
          if bellFlagCount z < q then flaggedWeight p z else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro z _
          by_cases h : bellFlagCount z < q
          · simp only [h, ite_true]
            ring
          · simp [h]
    _ = 2 * flaggedTailWeight (oneMinusUnitInterval p) n (n - q) := by
          rw [sum_flaggedWeight_lt_count p n q hq]

/-! ## Chebyshev tail bound along the floor budget and achievability -/

/-- Along the budget `⌊n b⌋` with `b < p`, the complemented tail probability
is `O(1/n)`. -/
theorem flaggedTailWeight_floor_bound (p : unitInterval) {b : ℝ} (hb0 : 0 ≤ b)
    (hbp : b < (p : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      flaggedTailWeight (oneMinusUnitInterval p) n
          (n - Nat.floor ((n : ℝ) * b)) ≤
        (((p : ℝ) - b)⁻¹ * ((p : ℝ) - b)⁻¹) * (1 / (n : ℝ)) := by
  classical
  let δ : ℝ := (p : ℝ) - b
  have hδ : 0 < δ := sub_pos.mpr hbp
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  let q : ℕ := Nat.floor ((n : ℝ) * b)
  have hq_real : (q : ℝ) ≤ (n : ℝ) * b :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hb0)
  have hb1 : b ≤ 1 := le_trans hbp.le p.2.2
  have hq_le_n : q ≤ n := by
    have h : (q : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast h
  have hcheb_hyp : (n : ℝ) * ((oneMinusUnitInterval p : unitInterval) : ℝ) ≤
      ((n - q : ℕ) : ℝ) := by
    rw [oneMinusUnitInterval_coe, Nat.cast_sub hq_le_n]
    nlinarith
  have hcheb := flaggedTailWeight_le_chebyshev (oneMinusUnitInterval p) n (n - q) hcheb_hyp
  have hnum : (n : ℝ) * ((oneMinusUnitInterval p : unitInterval) : ℝ) *
      (1 - ((oneMinusUnitInterval p : unitInterval) : ℝ)) ≤ (n : ℝ) := by
    rw [oneMinusUnitInterval_coe]
    have hprod : (1 - (p : ℝ)) * (1 - (1 - (p : ℝ))) ≤ 1 := by
      have : (1 - (p : ℝ)) * (1 - (1 - (p : ℝ))) = (p : ℝ) - (p : ℝ) ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg ((p : ℝ) - 1 / 2), p.2.1, p.2.2]
    calc
      (n : ℝ) * (1 - (p : ℝ)) * (1 - (1 - (p : ℝ)))
          = (n : ℝ) * ((1 - (p : ℝ)) * (1 - (1 - (p : ℝ)))) := by ring
      _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg n)
      _ = (n : ℝ) := by ring
  have hden_eq : ((n - q : ℕ) : ℝ) + 1 -
      (n : ℝ) * ((oneMinusUnitInterval p : unitInterval) : ℝ) =
      (n : ℝ) * (p : ℝ) - (q : ℝ) + 1 := by
    rw [Nat.cast_sub hq_le_n, oneMinusUnitInterval_coe]
    ring
  have hden_pos : 0 < ((n - q : ℕ) : ℝ) + 1 -
      (n : ℝ) * ((oneMinusUnitInterval p : unitInterval) : ℝ) := by
    rw [hden_eq]; nlinarith
  have hden_ge : (n : ℝ) * δ ≤ ((n - q : ℕ) : ℝ) + 1 -
      (n : ℝ) * ((oneMinusUnitInterval p : unitInterval) : ℝ) := by
    rw [hden_eq]; dsimp [δ]; nlinarith
  have hden_sq : ((n : ℝ) * δ) ^ 2 ≤ (((n - q : ℕ) : ℝ) + 1 -
      (n : ℝ) * ((oneMinusUnitInterval p : unitInterval) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg n) hδ.le) hden_ge 2
  have hprod_pos : 0 < (n : ℝ) * δ := mul_pos hnreal hδ
  have hden_sq_pos : 0 < (((n - q : ℕ) : ℝ) + 1 -
      (n : ℝ) * ((oneMinusUnitInterval p : unitInterval) : ℝ)) ^ 2 :=
    sq_pos_of_pos hden_pos
  calc
    flaggedTailWeight (oneMinusUnitInterval p) n (n - q)
        ≤ ((n : ℝ) * ((oneMinusUnitInterval p : unitInterval) : ℝ) *
            (1 - ((oneMinusUnitInterval p : unitInterval) : ℝ))) /
            ((((n - q : ℕ) : ℝ) + 1 -
              (n : ℝ) * ((oneMinusUnitInterval p : unitInterval) : ℝ)) ^ 2) := hcheb
    _ ≤ (n : ℝ) / ((((n - q : ℕ) : ℝ) + 1 -
          (n : ℝ) * ((oneMinusUnitInterval p : unitInterval) : ℝ)) ^ 2) :=
        div_le_div_of_nonneg_right hnum hden_sq_pos.le
    _ ≤ (n : ℝ) / ((n : ℝ) * δ) ^ 2 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg n) (sq_pos_of_pos hprod_pos) hden_sq
    _ = δ⁻¹ * δ⁻¹ * (1 / (n : ℝ)) := by
        have hδne : δ ≠ 0 := hδ.ne'
        have hnne : (n : ℝ) ≠ 0 := hnreal.ne'
        field_simp [hδne, hnne]

/-- Every real rate `a < p` (with `a ≥ 0`) is achievable for the flagged
state: the protocol keeps `⌊n (a+p)/2⌋` Bell pairs, whose lower tail vanishes
by Chebyshev. -/
theorem achievableDistillRate_ofReal_flagged (p : unitInterval) {a : ℝ}
    (ha0 : 0 ≤ a) (hap : a < (p : ℝ)) :
    achievableDistillRate (flaggedQutritState p) (ENNReal.ofReal a) := by
  classical
  let b : ℝ := (a + (p : ℝ)) / 2
  have hab : a < b := by dsimp [b]; linarith
  have hbp : b < (p : ℝ) := by dsimp [b]; linarith
  have hb0 : 0 ≤ b := le_trans ha0 (le_of_lt hab)
  let qf : ℕ → ℕ := fun n => Nat.floor ((n : ℝ) * b)
  refine ⟨qf, fun n => flaggedDistillProtocol n (qf n), ?_, ?_⟩
  · -- The errors tend to zero.
    have htail : Tendsto (fun n : ℕ =>
        flaggedTailWeight (oneMinusUnitInterval p) n (n - qf n)) atTop (𝓝 0) := by
      have hbound := flaggedTailWeight_floor_bound p hb0 hbp
      have hlim : Tendsto (fun n : ℕ =>
          (((p : ℝ) - b)⁻¹ * ((p : ℝ) - b)⁻¹) * (1 / (n : ℝ))) atTop (𝓝 0) := by
        have h1 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
          (((p : ℝ) - b)⁻¹ * ((p : ℝ) - b)⁻¹)
        simpa using h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun _ : ℕ => (0 : ℝ))
        (h := fun n : ℕ => (((p : ℝ) - b)⁻¹ * ((p : ℝ) - b)⁻¹) * (1 / (n : ℝ)))
        tendsto_const_nhds hlim
        (by filter_upwards with n; exact flaggedTailWeight_nonneg _ n _)
        (by filter_upwards [hbound] with n hn; exact hn)
    have hq_le_n : ∀ n : ℕ, qf n ≤ n := by
      intro n
      have hb1 : b ≤ 1 := le_trans hbp.le p.2.2
      have hle := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hb0)
      have h : (qf n : ℝ) ≤ (n : ℝ) := by
        dsimp [qf]
        nlinarith
      exact_mod_cast h
    have htwo : Tendsto (fun n : ℕ =>
        2 * flaggedTailWeight (oneMinusUnitInterval p) n (n - qf n)) atTop (𝓝 0) := by
      have := htail.const_mul 2
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ : ℕ => (0 : ℝ))
      (h := fun n : ℕ =>
        2 * flaggedTailWeight (oneMinusUnitInterval p) n (n - qf n))
      tendsto_const_nhds htwo
      (by filter_upwards with n; exact distillError_nonneg _ _ _ _)
      (by
        filter_upwards with n
        exact distillError_flaggedDistillProtocol_le p n (qf n) (hq_le_n n))
  · -- Eventually `a * n ≤ qf n`.
    have hgeom : Tendsto (fun n : ℕ => (n : ℝ) * (b - a)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (sub_pos.mpr hab)
    have hge : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (n : ℝ) * (b - a) :=
      hgeom.eventually (eventually_ge_atTop 1)
    filter_upwards [hge] with n hn
    have hfloor : (n : ℝ) * b - 1 < (qf n : ℝ) := by
      have h := Nat.lt_floor_add_one ((n : ℝ) * b)
      dsimp [qf]
      linarith
    have hreal : a * (n : ℝ) ≤ (qf n : ℝ) := by nlinarith
    have hleft : ENNReal.ofReal a * (n : ℝ≥0∞) = ENNReal.ofReal (a * (n : ℝ)) := by
      rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul ha0]
    rw [hleft, ← ENNReal.ofReal_natCast (qf n)]
    exact ENNReal.ofReal_le_ofReal hreal

/-! ## Exact entanglement cost of the flagged state -/

/-- The operational distillable entanglement of `ω_p` is at least `p`. -/
theorem distillableEntanglement_flaggedQutritState_ge (p : unitInterval) :
    ENNReal.ofReal (p : ℝ) ≤ distillableEntanglement (flaggedQutritState p) := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  by_cases hpε : (p : ℝ) ≤ (ε : ℝ)
  · calc
      ENNReal.ofReal (p : ℝ) ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hpε
      _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      _ ≤ distillableEntanglement (flaggedQutritState p) + (ε : ℝ≥0∞) :=
          le_add_left (le_refl (ε : ℝ≥0∞))
  · push Not at hpε
    have hεreal : 0 < (ε : ℝ) := by exact_mod_cast hε
    have hnonneg : 0 ≤ (p : ℝ) - (ε : ℝ) := le_of_lt (sub_pos.mpr hpε)
    have hlt : (p : ℝ) - (ε : ℝ) < (p : ℝ) := by linarith
    have hach := achievableDistillRate_ofReal_flagged p hnonneg hlt
    have hle : ENNReal.ofReal ((p : ℝ) - (ε : ℝ)) ≤
        distillableEntanglement (flaggedQutritState p) := le_distillableEntanglement hach
    have hsum : ENNReal.ofReal (p : ℝ) =
        ENNReal.ofReal ((p : ℝ) - (ε : ℝ)) + ENNReal.ofReal (ε : ℝ) := by
      rw [← ENNReal.ofReal_add hnonneg (by positivity : (0 : ℝ) ≤ (ε : ℝ))]
      congr 1
      ring
    rw [hsum]
    have hεeq : ENNReal.ofReal (ε : ℝ) = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    rw [hεeq]
    simpa [add_comm] using add_le_add_right hle (ε : ℝ≥0∞)

/-- Under the pointwise inequality `E_D(ω_p) ≤ E_C(ω_p)`, both equal `p`. -/
theorem distillation_flaggedQutritState_eq_of_le_cost (p : unitInterval)
    (h : distillableEntanglement (flaggedQutritState p) ≤
      entanglementCost (flaggedQutritState p)) :
    distillableEntanglement (flaggedQutritState p) = ENNReal.ofReal (p : ℝ) ∧
      entanglementCost (flaggedQutritState p) = ENNReal.ofReal (p : ℝ) := by
  have hlb := distillableEntanglement_flaggedQutritState_ge p
  have hub := entanglementCost_flaggedQutritState_le p
  constructor
  · exact le_antisymm (h.trans hub) hlb
  · exact le_antisymm hub (hlb.trans h)

/-- `E_D(ω_p) = p` under the named hypothesis `E_D ≤ E_C`. -/
theorem distillableEntanglement_flaggedQutritState_eq
    (h : DistillableLeEntanglementCost) (p : unitInterval) :
    distillableEntanglement (flaggedQutritState p) = ENNReal.ofReal (p : ℝ) :=
  (distillation_flaggedQutritState_eq_of_le_cost p
    (distillableEntanglement_le_entanglementCost_of h (flaggedQutritState p))).1

/-- `E_C(ω_p) = p` for every `p ∈ [0, 1]`, including the endpoints
(Supplement S9, lines 1445–1447 and 1655). -/
theorem entanglementCost_flaggedQutritState_eq
    (h : DistillableLeEntanglementCost) (p : unitInterval) :
    entanglementCost (flaggedQutritState p) = ENNReal.ofReal (p : ℝ) :=
  (distillation_flaggedQutritState_eq_of_le_cost p
    (distillableEntanglement_le_entanglementCost_of h (flaggedQutritState p))).2

/-- Endpoint `p = 1` under the hypothesis: the embedded Bell state has
entanglement cost exactly one. -/
theorem entanglementCost_flaggedQutritState_one_eq (h : DistillableLeEntanglementCost) :
    entanglementCost (flaggedQutritState 1) = 1 := by
  have h1 := entanglementCost_flaggedQutritState_eq h 1
  simpa using h1

end

end Decoupling.LOCC
