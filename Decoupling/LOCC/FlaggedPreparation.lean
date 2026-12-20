import Decoupling.LOCC.EntanglementCost
import Decoupling.LOCC.FlagAchievability
import Decoupling.LOCC.FlagLeaves
import Decoupling.LOCC.AppendMatrix
import Decoupling.LOCC.SchmidtClass

/-!
# Shared-random-flag preparation of the flagged qutrit state

The paper's entanglement-cost upper bound prepares `n` copies of
`ω_p = p |Φ⟩⟨Φ| + (1 - p) |22⟩⟨22|` by sampling a fresh flag string `y` with
the IID law `flaggedWeight p`, using one physical Bell pair for each `1`-flag
and preparing `|22⟩` locally otherwise.  This module builds that protocol as an
adaptive multi-round LOCC tree with a deterministic physical qubit Bell-pair
cap.

Alice's first instrument samples the outcome flag string `y` independently of
her input register (it discards her input qutrit half and keeps her supplied
Bell half).  Both parties then route the resource Bell halves into the slots
with `y i = 1`, preparing `|22⟩` on the other slots.  When the budget is at
least `|y|`, this produces the pure flagged state `|φ_y⟩`; otherwise the
corresponding flag sector is treated as a fallback with the trivial trace-norm
error bound `2`.  Averaging over `y` gives an error of at most
`2 · Pr(|Y| > budget)` against `ω_p^⊗n`.

The module also proves the exact output-independence of the protocol from its
input state, as a worst-case reference-free preparation error requires.
-/

open scoped BigOperators ComplexOrder MatrixOrder ENNReal Topology

open scoped Classical

open Filter QIT

namespace Decoupling.LOCC

noncomputable section

/-! ## Basic flagged helpers -/

/-- The all-zero flag string. -/
def zeroFlags (n : ℕ) : Fin n → Fin 2 := fun _ => 0

theorem zeroFlags_bellFlagCount (n : ℕ) : bellFlagCount (zeroFlags n) = 0 := by
  classical
  unfold bellFlagCount
  apply Finset.card_eq_zero.mpr
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  simp [zeroFlags] at h

theorem routing_zero_Tin (n b : ℕ) (y : Fin n → Fin 2) :
    (flagRouting n b (zeroFlags n) y).Tin = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  have h := (flagRouting n b (zeroFlags n) y).hTin t ht
  simp [zeroFlags] at h

theorem routing_zero_S_eq_activePositions (n b : ℕ) (y : Fin n → Fin 2)
    (hy : bellFlagCount y ≤ b) :
    (flagRouting n b (zeroFlags n) y).S = activePositions y := by
  let R := flagRouting n b (zeroFlags n) y
  have hsub : R.S ⊆ activePositions y := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, R.hS i hi⟩
  have hcardR : R.S.card = bellFlagCount y := by
    rw [R.hcard, zeroFlags_bellFlagCount, Nat.zero_add, Nat.min_eq_right hy]
  have hcardA : (activePositions y).card = bellFlagCount y := rfl
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcardR, hcardA])

/-- In one-register label coordinates, the sector amplitude with Bell pairs on
all active positions is exactly the flagged pure-string amplitude. -/
theorem sectorPureAmp_activePositions (n : ℕ) (y z : Fin n → Fin 2)
    (p : QutritString n × QutritString n) :
    sectorPureAmp y z (activePositions y) (labelEquiv n p) = flaggedPureAmp n y p := by
  classical
  unfold sectorPureAmp flaggedPureAmp
  apply Finset.prod_congr rfl
  intro i _
  have h1 : (labelEquiv n p).1 i = tensorPowerEquiv n p.1 i := by rfl
  have h2 : (labelEquiv n p).2 i = tensorPowerEquiv n p.2 i := by rfl
  rw [h1, h2]
  by_cases hy : y i = 1
  · have hmem : i ∈ activePositions y := by simp [activePositions, hy]
    have h10 : ¬ ((1 : Fin 2) = 0) := by decide
    rw [hy]
    simp [hmem, h10]
  · have hy0 : y i = 0 := by omega
    rw [hy0]
    simp

/-- The all-level-`2` qutrit string (`|22...2⟩`) in tensor-power coordinates. -/
def allTwoString (n : ℕ) : QutritString n :=
  (tensorPowerEquiv n).symm fun _ => (2 : Fin 3)

/-- The amplitude vector of the computational basis state `|22...2⟩`. -/
def allTwoAmp (n : ℕ) (s : QutritString n) : ℂ :=
  if s = allTwoString n then 1 else 0

theorem star_allTwoAmp (n : ℕ) (s : QutritString n) :
    star (allTwoAmp n s) = allTwoAmp n s := by
  unfold allTwoAmp
  by_cases h : s = allTwoString n <;> simp [h]

/-- The pure state `|22...2⟩` on one party's qutrit string. -/
def allTwoPureVector (n : ℕ) : PureVector (QutritString n) where
  amp := allTwoAmp n
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace, dotProduct]
    rw [Finset.sum_eq_single (allTwoString n)]
    · simp [allTwoAmp]
    · intro s _ hs
      simp [allTwoAmp, hs]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- The density state `|22...2⟩⟨22...2|` on one party's qutrit string. -/
def qutritBasisState (n : ℕ) : State (QutritString n) :=
  (allTwoPureVector n).state

@[simp] theorem qutritBasisState_matrix_apply (n : ℕ) (s s' : QutritString n) :
    (qutritBasisState n).matrix s s' = allTwoAmp n s * star (allTwoAmp n s') := by
  simp [qutritBasisState, allTwoPureVector]

@[simp] theorem qutritBasisState_trace (n : ℕ) :
    (qutritBasisState n).matrix.trace = 1 :=
  (qutritBasisState n).trace_eq_one

theorem stringFlags_eq_zeroFlags_iff (n : ℕ) (s : QutritString n) :
    stringFlags s = zeroFlags n ↔ s = allTwoString n := by
  constructor
  · intro h
    apply (tensorPowerEquiv n).injective
    funext t
    have hR : tensorPowerEquiv n (allTwoString n) t = (2 : Fin 3) := by
      simp [allTwoString]
    rw [hR]
    have ht : qutritFlag (tensorPowerEquiv n s t) = (0 : Fin 2) := congrFun h t
    by_contra hne
    have hq : qutritFlag (tensorPowerEquiv n s t) = 1 := by
      unfold qutritFlag
      rw [ite_eq_right hne]
    rw [hq] at ht
    exact absurd ht (by decide)
  · intro h
    subst h
    funext t
    show qutritFlag (tensorPowerEquiv n (allTwoString n) t) = 0
    simp [allTwoString, qutritFlag]

theorem flaggedPureAmp_zeroFlags_eq (n : ℕ) (sA sB : QutritString n) :
    flaggedPureAmp n (zeroFlags n) (sA, sB) = allTwoAmp n sA * allTwoAmp n sB := by
  classical
  rw [flaggedPureAmp_eq]
  have hcoef : ((flagCoefficient (zeroFlags n) : ℝ) : ℂ) = 1 := by
    rw [flagCoefficient_eq, zeroFlags_bellFlagCount, pow_zero, Complex.ofReal_one]
  rw [hcoef]
  simp only [allTwoAmp, stringFlags_eq_zeroFlags_iff]
  by_cases hA : sA = allTwoString n <;> by_cases hB : sB = allTwoString n
  · subst hA; subst hB; simp
  · subst hA
    have hne : allTwoString n ≠ sB := fun h => hB h.symm
    simp [hB, hne]
  · subst hB
    have hne : sA ≠ allTwoString n := hA
    simp [hne]
  · have hne : sA ≠ allTwoString n := hA
    simp [hne]

/-! ## Routing leaves with an empty input Bell set -/

/-- The routed output of a resource bit string, in tensor-power coordinates. -/
def routeOut (n b : ℕ) (y z : Fin n → Fin 2) (e : BellHalf b) : QutritString n :=
  leafOutA (flagRouting n b (zeroFlags n) y).e y z (allTwoString n, e)

/-- The discarded resource labels left by a routing. -/
def routeDumpRes (n b : ℕ) (y : Fin n → Fin 2) (e : BellHalf b) : Fin b → Fin 2 :=
  (leafDump (flagRouting n b (zeroFlags n) y).Tin
    (flagRouting n b (zeroFlags n) y).Tres (allTwoString n, e)).2

private theorem routeLevel_eq_of_tin_empty {n b : ℕ} {S Tin : Finset (Fin n)}
    {Tres : Finset (Fin b)}
    (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres}))
    (hTin : Tin = ∅) (u u' : Fin n → Fin 3) (v : Fin b → Fin 2) (i : Fin n) :
    routeLevel e (u, v) i = routeLevel e (u', v) i := by
  unfold routeLevel
  by_cases hi : i ∈ S
  · rw [dite_eq_left hi, dite_eq_left hi]
    cases hq : e ⟨i, hi⟩ with
    | inl t =>
        exfalso
        obtain ⟨tval, htmem⟩ := t
        rw [hTin] at htmem
        exact Finset.notMem_empty tval htmem
    | inr r => rfl
  · rw [dite_eq_right hi, dite_eq_right hi]

private theorem routeFA_eq_of_tin_empty {n b : ℕ} {S Tin : Finset (Fin n)}
    {Tres : Finset (Fin b)}
    (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres}))
    (hTin : Tin = ∅) (y z : Fin n → Fin 2)
    (u u' : Fin n → Fin 3) (v : Fin b → Fin 2) :
    routeFA e y z (u, v) = routeFA e y z (u', v) := by
  funext i
  unfold routeFA
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    exact routeLevel_eq_of_tin_empty e hTin u u' v i
  · simp only [hi, ↓reduceIte]

private theorem leafOutA_zero_eq_of_qutrit {n b : ℕ} {S Tin : Finset (Fin n)}
    {Tres : Finset (Fin b)}
    (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres}))
    (hTin : Tin = ∅) (y z : Fin n → Fin 2)
    (q q' : QutritString n) (eR : BellHalf b) :
    leafOutA e y z (q, eR) = leafOutA e y z (q', eR) := by
  change (tensorPowerEquiv n).symm
      (routeFA e y z (tensorPowerEquiv n q, tensorPowerEquiv b eR)) =
    (tensorPowerEquiv n).symm
      (routeFA e y z (tensorPowerEquiv n q', tensorPowerEquiv b eR))
  exact congrArg (tensorPowerEquiv n).symm
    (routeFA_eq_of_tin_empty e hTin y z (tensorPowerEquiv n q) (tensorPowerEquiv n q')
      (tensorPowerEquiv b eR))

private theorem leafOutB_eq_leafOutA {n b : ℕ} {S Tin : Finset (Fin n)}
    {Tres : Finset (Fin b)}
    (e : {i // i ∈ S} ≃ ({t // t ∈ Tin} ⊕ {r // r ∈ Tres}))
    (y z : Fin n → Fin 2) (a : Prod (QutritString n) (BellHalf b)) :
    leafOutB e y z a = leafOutA e y z a := rfl

theorem leafOutA_zero_eq_routeOut (n b : ℕ) (y z : Fin n → Fin 2)
    (a : Prod (QutritString n) (BellHalf b)) :
    leafOutA (flagRouting n b (zeroFlags n) y).e y z a =
      routeOut n b y z a.2 := by
  unfold routeOut
  exact leafOutA_zero_eq_of_qutrit
    (e := (flagRouting n b (zeroFlags n) y).e)
    (hTin := routing_zero_Tin n b y) y z a.1 (allTwoString n) a.2

theorem leafOutB_zero_eq_routeOut (n b : ℕ) (y z : Fin n → Fin 2)
    (a : Prod (QutritString n) (BellHalf b)) :
    leafOutB (flagRouting n b (zeroFlags n) y).e y z a =
      routeOut n b y z a.2 := by
  rw [leafOutB_eq_leafOutA]
  exact leafOutA_zero_eq_routeOut n b y z a

private theorem leafDump_zero_fst {n b : ℕ} {Tin : Finset (Fin n)} {Tres : Finset (Fin b)}
    (hTin : Tin = ∅) (a : Prod (QutritString n) (BellHalf b)) :
    (leafDump Tin Tres a).1 = tensorPowerEquiv n a.1 := by
  unfold leafDump routeD leafCoords
  funext t
  simp [hTin]

private theorem leafDump_zero_snd {n b : ℕ} {Tin : Finset (Fin n)} {Tres : Finset (Fin b)}
    (a : Prod (QutritString n) (BellHalf b)) :
    (leafDump Tin Tres a).2 =
      (leafDump Tin Tres (allTwoString n, a.2)).2 := by
  unfold leafDump routeD leafCoords
  rfl

private theorem leafDump_zero_pair (n b : ℕ) (y : Fin n → Fin 2)
    (a : Prod (QutritString n) (BellHalf b)) :
    leafDump (flagRouting n b (zeroFlags n) y).Tin
        (flagRouting n b (zeroFlags n) y).Tres a =
      (tensorPowerEquiv n a.1, routeDumpRes n b y a.2) := by
  apply Prod.ext
  · exact leafDump_zero_fst (routing_zero_Tin n b y) a
  · exact leafDump_zero_snd (Tin := (flagRouting n b (zeroFlags n) y).Tin)
      (Tres := (flagRouting n b (zeroFlags n) y).Tres) a

/-- The resource condition that a pair of routed outputs and discarded
registers produces the requested output strings. -/
def leafResourceCondition (n b : ℕ) (y z : Fin n → Fin 2)
    (sa ta sa' ta' : QutritString n)
    (ea ea' eb eb' : BellHalf b) : Prop :=
  routeOut n b y z ea = sa ∧ routeOut n b y z eb = ta ∧
    routeOut n b y z ea' = sa' ∧ routeOut n b y z eb' = ta' ∧
    routeDumpRes n b y ea = routeDumpRes n b y ea' ∧
    routeDumpRes n b y eb = routeDumpRes n b y eb'

private theorem leaf_condition_iff (n b : ℕ) (y z : Fin n → Fin 2)
    (sa ta sa' ta' : QutritString n)
    (ia ia' ib ib' : Prod (QutritString n) (BellHalf b)) :
    (leafOutA (flagRouting n b (zeroFlags n) y).e y z ia = sa ∧
      leafOutB (flagRouting n b (zeroFlags n) y).e y z ib = ta ∧
      leafOutA (flagRouting n b (zeroFlags n) y).e y z ia' = sa' ∧
      leafOutB (flagRouting n b (zeroFlags n) y).e y z ib' = ta' ∧
      leafDump (flagRouting n b (zeroFlags n) y).Tin
          (flagRouting n b (zeroFlags n) y).Tres ia =
        leafDump (flagRouting n b (zeroFlags n) y).Tin
          (flagRouting n b (zeroFlags n) y).Tres ia' ∧
      leafDump (flagRouting n b (zeroFlags n) y).Tin
          (flagRouting n b (zeroFlags n) y).Tres ib =
        leafDump (flagRouting n b (zeroFlags n) y).Tin
          (flagRouting n b (zeroFlags n) y).Tres ib') ↔
    (leafResourceCondition n b y z sa ta sa' ta' ia.2 ia'.2 ib.2 ib'.2 ∧
      ia.1 = ia'.1 ∧ ib.1 = ib'.1) := by
  classical
  simp only [leafResourceCondition, leafOutA_zero_eq_routeOut, leafOutB_zero_eq_routeOut,
    leafDump_zero_pair n b y, Prod.mk.injEq, (tensorPowerEquiv n).apply_eq_iff_eq]
  tauto

/-- The product matrix obtained from two local qutrit matrices `P, Q` and a
shared resource matrix `R` on `BellHalf b × BellHalf b`. -/
def flaggedProductMatrix (n b : ℕ) (P Q : CMatrix (QutritString n))
    (R : CMatrix (Prod (BellHalf b) (BellHalf b))) :
    CMatrix (Prod (Prod (QutritString n) (BellHalf b))
      (Prod (QutritString n) (BellHalf b))) :=
  fun x x' => P x.1.1 x'.1.1 * Q x.2.1 x'.2.1 *
    R (x.1.2, x.2.2) (x'.1.2, x'.2.2)

private lemma leaf_term_factor (n b : ℕ) (y z : Fin n → Fin 2)
    (P Q : CMatrix (QutritString n)) (R : CMatrix (Prod (BellHalf b) (BellHalf b)))
    (sa ta sa' ta' : QutritString n)
    (ia ia' ib ib' : Prod (QutritString n) (BellHalf b)) :
    (if (leafOutA (flagRouting n b (zeroFlags n) y).e y z ia = sa ∧
        leafOutB (flagRouting n b (zeroFlags n) y).e y z ib = ta ∧
        leafOutA (flagRouting n b (zeroFlags n) y).e y z ia' = sa' ∧
        leafOutB (flagRouting n b (zeroFlags n) y).e y z ib' = ta' ∧
        leafDump (flagRouting n b (zeroFlags n) y).Tin
            (flagRouting n b (zeroFlags n) y).Tres ia =
          leafDump (flagRouting n b (zeroFlags n) y).Tin
            (flagRouting n b (zeroFlags n) y).Tres ia' ∧
        leafDump (flagRouting n b (zeroFlags n) y).Tin
            (flagRouting n b (zeroFlags n) y).Tres ib =
          leafDump (flagRouting n b (zeroFlags n) y).Tin
            (flagRouting n b (zeroFlags n) y).Tres ib')
      then flaggedProductMatrix n b P Q R (ia, ib) (ia', ib') else 0) =
    (if ia.1 = ia'.1 then P ia.1 ia'.1 else 0) *
      (if ib.1 = ib'.1 then Q ib.1 ib'.1 else 0) *
      (if leafResourceCondition n b y z sa ta sa' ta' ia.2 ia'.2 ib.2 ib'.2
        then R (ia.2, ib.2) (ia'.2, ib'.2) else 0) := by
  classical
  have hiff := leaf_condition_iff n b y z sa ta sa' ta' ia ia' ib ib'
  unfold flaggedProductMatrix
  by_cases hL : (leafOutA (flagRouting n b (zeroFlags n) y).e y z ia = sa ∧
      leafOutB (flagRouting n b (zeroFlags n) y).e y z ib = ta ∧
      leafOutA (flagRouting n b (zeroFlags n) y).e y z ia' = sa' ∧
      leafOutB (flagRouting n b (zeroFlags n) y).e y z ib' = ta' ∧
      leafDump (flagRouting n b (zeroFlags n) y).Tin
          (flagRouting n b (zeroFlags n) y).Tres ia =
        leafDump (flagRouting n b (zeroFlags n) y).Tin
          (flagRouting n b (zeroFlags n) y).Tres ia' ∧
      leafDump (flagRouting n b (zeroFlags n) y).Tin
          (flagRouting n b (zeroFlags n) y).Tres ib =
        leafDump (flagRouting n b (zeroFlags n) y).Tin
          (flagRouting n b (zeroFlags n) y).Tres ib')
  · have hR := hiff.mp hL
    rcases hR with ⟨hC, hqa, hqb⟩
    simp [hL, hC, hqa, hqb]
  · have hR : ¬ (leafResourceCondition n b y z sa ta sa' ta' ia.2 ia'.2 ib.2 ib'.2 ∧
        ia.1 = ia'.1 ∧ ib.1 = ib'.1) := fun h => hL (hiff.mpr h)
    by_cases hC : leafResourceCondition n b y z sa ta sa' ta' ia.2 ia'.2 ib.2 ib'.2
    · by_cases hqa : ia.1 = ia'.1
      · have hqb : ¬ ib.1 = ib'.1 := fun hqb => hR ⟨hC, hqa, hqb⟩
        simp [hL, hC, hqa, hqb]
      · simp [hL, hC, hqa]
    · simp [hL, hC]

/-- A factorization of an eightfold diagonal sum into the product of the two
traces and the remaining fourfold sum. -/
private lemma sum_factor_diag_trace {A E M : Type} [Fintype A] [DecidableEq A]
    [Fintype E] [DecidableEq E] [CommSemiring M]
    (P Q : Matrix A A M) (H : E → E → E → E → M) :
    (∑ qa : A, ∑ ea : E, ∑ qa' : A, ∑ ea' : E,
      ∑ qb : A, ∑ eb : E, ∑ qb' : A, ∑ eb' : E,
        (if qa = qa' then P qa qa' else 0) *
        (if qb = qb' then Q qb qb' else 0) *
        H ea ea' eb eb')
    = P.trace * Q.trace *
      (∑ ea : E, ∑ ea' : E, ∑ eb : E, ∑ eb' : E, H ea ea' eb eb') := by
  have hstep1 : ∀ (qa : A) (ea : E) (qa' : A) (ea' : E) (qb : A) (eb : E),
      (∑ qb' : A, ∑ eb' : E,
        (if qa = qa' then P qa qa' else 0) *
        (if qb = qb' then Q qb qb' else 0) * H ea ea' eb eb') =
      (if qa = qa' then P qa qa' else 0) * Q qb qb *
        (∑ eb' : E, H ea ea' eb eb') := by
    intro qa ea qa' ea' qb eb
    let A0 : M := if qa = qa' then P qa qa' else 0
    have hinner : ∀ qb' : A,
        (∑ eb' : E, A0 * (if qb = qb' then Q qb qb' else 0) * H ea ea' eb eb') =
        A0 * (if qb = qb' then Q qb qb' else 0) *
          (∑ eb' : E, H ea ea' eb eb') := by
      intro qb'
      rw [← Finset.mul_sum]
    calc
      (∑ qb' : A, ∑ eb' : E, A0 *
          (if qb = qb' then Q qb qb' else 0) * H ea ea' eb eb')
          = ∑ qb' : A, A0 * (if qb = qb' then Q qb qb' else 0) *
              (∑ eb' : E, H ea ea' eb eb') := by
              apply Finset.sum_congr rfl
              intro qb' _
              exact hinner qb'
      _ = ∑ qb' : A, A0 * ((if qb = qb' then Q qb qb' else 0) *
              (∑ eb' : E, H ea ea' eb eb')) := by
              apply Finset.sum_congr rfl
              intro qb' _
              rw [mul_assoc]
      _ = A0 * ∑ qb' : A, (if qb = qb' then Q qb qb' else 0) *
              (∑ eb' : E, H ea ea' eb eb') := by
              rw [← Finset.mul_sum]
      _ = A0 * ((∑ qb' : A, if qb = qb' then Q qb qb' else 0) *
              (∑ eb' : E, H ea ea' eb eb')) := by
              rw [← Finset.sum_mul]
      _ = A0 * (Q qb qb * (∑ eb' : E, H ea ea' eb eb')) := by
              rw [Fintype.sum_ite_eq]
      _ = A0 * Q qb qb * (∑ eb' : E, H ea ea' eb eb') := by
              rw [mul_assoc]
  have hstep2 : ∀ (qa : A) (ea : E) (qa' : A) (ea' : E),
      (∑ qb : A, ∑ eb : E,
        (if qa = qa' then P qa qa' else 0) * Q qb qb *
          (∑ eb' : E, H ea ea' eb eb')) =
      (if qa = qa' then P qa qa' else 0) * Q.trace *
        (∑ eb : E, ∑ eb' : E, H ea ea' eb eb') := by
    intro qa ea qa' ea'
    let A0 : M := if qa = qa' then P qa qa' else 0
    calc
      (∑ qb : A, ∑ eb : E, A0 * Q qb qb * (∑ eb' : E, H ea ea' eb eb'))
          = ∑ qb : A, A0 * Q qb qb *
              (∑ eb : E, ∑ eb' : E, H ea ea' eb eb') := by
              apply Finset.sum_congr rfl
              intro qb _
              rw [← Finset.mul_sum]
      _ = (∑ qb : A, A0 * Q qb qb) *
              (∑ eb : E, ∑ eb' : E, H ea ea' eb eb') := by
              rw [← Finset.sum_mul]
      _ = (A0 * ∑ qb : A, Q qb qb) *
              (∑ eb : E, ∑ eb' : E, H ea ea' eb eb') := by
              rw [← Finset.mul_sum]
      _ = A0 * Q.trace *
              (∑ eb : E, ∑ eb' : E, H ea ea' eb eb') := by
              have htraceQ : (∑ qb : A, Q qb qb) = Q.trace := by
                simp [Matrix.trace, Matrix.diag]
              rw [htraceQ]
  have hstep3 : ∀ (qa : A) (ea : E),
      (∑ qa' : A, ∑ ea' : E,
        (if qa = qa' then P qa qa' else 0) * Q.trace *
          (∑ eb : E, ∑ eb' : E, H ea ea' eb eb')) =
      P qa qa * Q.trace *
        (∑ ea' : E, ∑ eb : E, ∑ eb' : E, H ea ea' eb eb') := by
    intro qa ea
    calc
      (∑ qa' : A, ∑ ea' : E, (if qa = qa' then P qa qa' else 0) * Q.trace *
          (∑ eb : E, ∑ eb' : E, H ea ea' eb eb'))
          = ∑ qa' : A, (if qa = qa' then P qa qa' else 0) * Q.trace *
              (∑ ea' : E, ∑ eb : E, ∑ eb' : E, H ea ea' eb eb') := by
              apply Finset.sum_congr rfl
              intro qa' _
              rw [← Finset.mul_sum]
      _ = (∑ qa' : A, (if qa = qa' then P qa qa' else 0) * Q.trace) *
              (∑ ea' : E, ∑ eb : E, ∑ eb' : E, H ea ea' eb eb') := by
              rw [← Finset.sum_mul]
      _ = ((∑ qa' : A, if qa = qa' then P qa qa' else 0) * Q.trace) *
              (∑ ea' : E, ∑ eb : E, ∑ eb' : E, H ea ea' eb eb') := by
              congr 1
              rw [← Finset.sum_mul]
      _ = (P qa qa * Q.trace) *
              (∑ ea' : E, ∑ eb : E, ∑ eb' : E, H ea ea' eb eb') := by
              rw [Fintype.sum_ite_eq]
      _ = P qa qa * Q.trace *
              (∑ ea' : E, ∑ eb : E, ∑ eb' : E, H ea ea' eb eb') := by
              ring
  have H1 : (∑ qa : A, ∑ ea : E, ∑ qa' : A, ∑ ea' : E,
      ∑ qb : A, ∑ eb : E, ∑ qb' : A, ∑ eb' : E,
        (if qa = qa' then P qa qa' else 0) *
        (if qb = qb' then Q qb qb' else 0) *
        H ea ea' eb eb') =
      ∑ qa : A, ∑ ea : E, ∑ qa' : A, ∑ ea' : E,
        ∑ qb : A, ∑ eb : E,
          (if qa = qa' then P qa qa' else 0) * Q qb qb *
            (∑ eb' : E, H ea ea' eb eb') := by
    apply Finset.sum_congr rfl; intro qa _
    apply Finset.sum_congr rfl; intro ea _
    apply Finset.sum_congr rfl; intro qa' _
    apply Finset.sum_congr rfl; intro ea' _
    apply Finset.sum_congr rfl; intro qb _
    apply Finset.sum_congr rfl; intro eb _
    exact hstep1 qa ea qa' ea' qb eb
  have H2 : (∑ qa : A, ∑ ea : E, ∑ qa' : A, ∑ ea' : E,
        ∑ qb : A, ∑ eb : E,
          (if qa = qa' then P qa qa' else 0) * Q qb qb *
            (∑ eb' : E, H ea ea' eb eb')) =
      ∑ qa : A, ∑ ea : E, ∑ qa' : A, ∑ ea' : E,
        (if qa = qa' then P qa qa' else 0) * Q.trace *
          (∑ eb : E, ∑ eb' : E, H ea ea' eb eb') := by
    apply Finset.sum_congr rfl; intro qa _
    apply Finset.sum_congr rfl; intro ea _
    apply Finset.sum_congr rfl; intro qa' _
    apply Finset.sum_congr rfl; intro ea' _
    exact hstep2 qa ea qa' ea'
  have H3 : (∑ qa : A, ∑ ea : E, ∑ qa' : A, ∑ ea' : E,
        (if qa = qa' then P qa qa' else 0) * Q.trace *
          (∑ eb : E, ∑ eb' : E, H ea ea' eb eb')) =
      ∑ qa : A, ∑ ea : E,
        P qa qa * Q.trace *
          (∑ ea' : E, ∑ eb : E, ∑ eb' : E, H ea ea' eb eb') := by
    apply Finset.sum_congr rfl; intro qa _
    apply Finset.sum_congr rfl; intro ea _
    exact hstep3 qa ea
  have H4 : (∑ qa : A, ∑ ea : E,
        P qa qa * Q.trace *
          (∑ ea' : E, ∑ eb : E, ∑ eb' : E, H ea ea' eb eb')) =
      P.trace * Q.trace *
        (∑ ea : E, ∑ ea' : E, ∑ eb : E, ∑ eb' : E, H ea ea' eb eb') := by
    calc
      (∑ qa : A, ∑ ea : E, P qa qa * Q.trace *
          (∑ ea' : E, ∑ eb : E, ∑ eb' : E, H ea ea' eb eb'))
          = ∑ qa : A, P qa qa * Q.trace *
              (∑ ea : E, ∑ ea' : E, ∑ eb : E, ∑ eb' : E, H ea ea' eb eb') := by
              apply Finset.sum_congr rfl
              intro qa _
              rw [← Finset.mul_sum]
      _ = (∑ qa : A, P qa qa * Q.trace) *
              (∑ ea : E, ∑ ea' : E, ∑ eb : E, ∑ eb' : E, H ea ea' eb eb') := by
              rw [← Finset.sum_mul]
      _ = ((∑ qa : A, P qa qa) * Q.trace) *
              (∑ ea : E, ∑ ea' : E, ∑ eb : E, ∑ eb' : E, H ea ea' eb eb') := by
              congr 1
              rw [← Finset.sum_mul]
      _ = P.trace * Q.trace *
              (∑ ea : E, ∑ ea' : E, ∑ eb : E, ∑ eb' : E, H ea ea' eb eb') := by
              have htraceP : (∑ qa : A, P qa qa) = P.trace := by
                simp [Matrix.trace, Matrix.diag]
              rw [htraceP]
  exact H1.trans (H2.trans (H3.trans H4))

/-- The residual matrix obtained by routing only the resource Bell halves. -/
private def flaggedLeafResidual (n b : ℕ) (y z : Fin n → Fin 2)
    (R : CMatrix (Prod (BellHalf b) (BellHalf b))) :
    CMatrix (Prod (QutritString n) (QutritString n)) := by
  classical
  exact fun row col =>
    ∑ ea : BellHalf b, ∑ ea' : BellHalf b, ∑ eb : BellHalf b, ∑ eb' : BellHalf b,
      if leafResourceCondition n b y z row.1 row.2 col.1 col.2 ea ea' eb eb'
        then R (ea, eb) (ea', eb') else 0

private theorem kron_leaf_zero_product_entry (n b : ℕ) (y z : Fin n → Fin 2)
    (P Q : CMatrix (QutritString n)) (R : CMatrix (Prod (BellHalf b) (BellHalf b)))
    (sa ta sa' ta' : QutritString n) :
    (MatrixMap.kron (flagLeafA n b (zeroFlags n) y z).map
      (flagLeafB n b (zeroFlags n) y z).map
      (flaggedProductMatrix n b P Q R)) (sa, ta) (sa', ta') =
    P.trace * Q.trace *
      (flaggedLeafResidual n b y z R) (sa, ta) (sa', ta') := by
  classical
  rw [flagLeafA_map, flagLeafB_map, kron_indKraus_apply]
  simp only [leaf_term_factor]
  simp only [Fintype.sum_prod_type]
  let H : BellHalf b → BellHalf b → BellHalf b → BellHalf b → ℂ :=
    fun ea ea' eb eb' =>
      if leafResourceCondition n b y z sa ta sa' ta' ea ea' eb eb'
        then R (ea, eb) (ea', eb') else 0
  calc
    (∑ qa : QutritString n, ∑ ea : BellHalf b, ∑ qa' : QutritString n,
        ∑ ea' : BellHalf b, ∑ qb : QutritString n, ∑ eb : BellHalf b,
        ∑ qb' : QutritString n, ∑ eb' : BellHalf b,
          (if qa = qa' then P qa qa' else 0) *
          (if qb = qb' then Q qb qb' else 0) * H ea ea' eb eb')
      = P.trace * Q.trace *
          (∑ ea : BellHalf b, ∑ ea' : BellHalf b, ∑ eb : BellHalf b,
            ∑ eb' : BellHalf b, H ea ea' eb eb') :=
        sum_factor_diag_trace P Q H
    _ = P.trace * Q.trace *
          (flaggedLeafResidual n b y z R) (sa, ta) (sa', ta') := by
        unfold flaggedLeafResidual
        rfl

private theorem kron_leaf_zero_product_independent (n b : ℕ) (y z : Fin n → Fin 2)
    (P Q P' Q' : CMatrix (QutritString n)) (R : CMatrix (Prod (BellHalf b) (BellHalf b)))
    (hP : P.trace = 1) (hQ : Q.trace = 1) (hP' : P'.trace = 1) (hQ' : Q'.trace = 1) :
    MatrixMap.kron (flagLeafA n b (zeroFlags n) y z).map
      (flagLeafB n b (zeroFlags n) y z).map (flaggedProductMatrix n b P Q R) =
    MatrixMap.kron (flagLeafA n b (zeroFlags n) y z).map
      (flagLeafB n b (zeroFlags n) y z).map (flaggedProductMatrix n b P' Q' R) := by
  ext row col
  rcases row with ⟨sa, ta⟩
  rcases col with ⟨sa', ta'⟩
  rw [kron_leaf_zero_product_entry n b y z P Q R sa ta sa' ta',
    kron_leaf_zero_product_entry n b y z P' Q' R sa ta sa' ta',
    hP, hQ, hP', hQ']

/-- The two leaves send the normalised flagged input to the pure output of the
routing when the input flags are all zero. -/
theorem kron_leaf_zero_flagged (n b : ℕ) (y z : Fin n → Fin 2) :
    MatrixMap.kron (flagLeafA n b (zeroFlags n) y z).map
      (flagLeafB n b (zeroFlags n) y z).map
      (rankOneMatrix (flaggedBellAmp n (zeroFlags n) b)) =
    rankOneMatrix (fun p : QutritString n × QutritString n =>
      sectorPureAmp y z (flagRouting n b (zeroFlags n) y).S (labelEquiv n p)) := by
  rw [flagLeafA_map, flagLeafB_map]
  exact kron_leaf_flagged (flagRouting n b (zeroFlags n) y).e (zeroFlags n) y z
    (flagRouting n b (zeroFlags n) y).hTin (flagRouting n b (zeroFlags n) y).card_add
    (flaggedBellAmp_norm_sq (zeroFlags n) b)
    (fun X sa ta sa' ta' => kron_indKraus_apply _ _ _ _ X sa ta sa' ta')
    (kron_route_flagged_of_hK _ (zeroFlags n) y z (flagRouting n b (zeroFlags n) y).hTin
      (flagRouting n b (zeroFlags n) y).card_add (flagRouting n b (zeroFlags n) y).hS
      (fun ψ χ p p' => kron_indKraus_cross _ _ _ _ ψ χ p.1 p.2 p'.1 p'.2))

/-- The pure output matrix of the protocol for outcome flag string `y`. -/
def flaggedPreparationBranchOutput (n b : ℕ) (y : Fin n → Fin 2) :
    CMatrix (Prod (QutritString n) (QutritString n)) :=
  MatrixMap.kron (flagLeafA n b (zeroFlags n) y (zeroFlags n)).map
    (flagLeafB n b (zeroFlags n) y (zeroFlags n)).map
    (rankOneMatrix (flaggedBellAmp n (zeroFlags n) b))

theorem flaggedPreparationBranchOutput_eq_sector (n b : ℕ) (y : Fin n → Fin 2) :
    flaggedPreparationBranchOutput n b y =
      rankOneMatrix (fun p : QutritString n × QutritString n =>
        sectorPureAmp y (zeroFlags n) (flagRouting n b (zeroFlags n) y).S
          (labelEquiv n p)) := by
  unfold flaggedPreparationBranchOutput
  exact kron_leaf_zero_flagged n b y (zeroFlags n)

/-- When the outcome flag count fits in the budget, the branch output is
exactly the pure flagged target state `|φ_y⟩⟨φ_y|`. -/
theorem flaggedPreparationBranchOutput_eq_target_of_card_le (n b : ℕ) (y : Fin n → Fin 2)
    (hy : bellFlagCount y ≤ b) :
    flaggedPreparationBranchOutput n b y = (flaggedPureVector n y).state.matrix := by
  rw [flaggedPreparationBranchOutput_eq_sector]
  have hS := routing_zero_S_eq_activePositions n b y hy
  rw [hS]
  have hfun : (fun p : QutritString n × QutritString n =>
      sectorPureAmp y (zeroFlags n) (activePositions y) (labelEquiv n p)) =
      flaggedPureAmp n y := by
    funext p
    exact sectorPureAmp_activePositions n y (zeroFlags n) p
  rw [hfun, PureVector.state_matrix]
  rfl

theorem flaggedPreparationBranchOutput_posSemidef (n b : ℕ) (y : Fin n → Fin 2) :
    (flaggedPreparationBranchOutput n b y).PosSemidef := by
  rw [flaggedPreparationBranchOutput_eq_sector]
  exact rankOneMatrix_pos _

theorem flaggedPreparationBranchOutput_trace (n b : ℕ) (y : Fin n → Fin 2) :
    (flaggedPreparationBranchOutput n b y).trace = 1 := by
  have hinput : (rankOneMatrix (flaggedBellAmp n (zeroFlags n) b)).trace = 1 := by
    rw [← flaggedBellPureVector_amp n (zeroFlags n) b, ← PureVector.state_matrix]
    exact (flaggedBellPureVector n (zeroFlags n) b).state.trace_eq_one
  have hprod := ((flagLeafA n b (zeroFlags n) y (zeroFlags n)).prod
    (flagLeafB n b (zeroFlags n) y (zeroFlags n))).tracePreserving
    (rankOneMatrix (flaggedBellAmp n (zeroFlags n) b))
  have htrace : (MatrixMap.kron (flagLeafA n b (zeroFlags n) y (zeroFlags n)).map
      (flagLeafB n b (zeroFlags n) y (zeroFlags n)).map
      (rankOneMatrix (flaggedBellAmp n (zeroFlags n) b))).trace = 1 := by
    change ((((flagLeafA n b (zeroFlags n) y (zeroFlags n)).prod
      (flagLeafB n b (zeroFlags n) y (zeroFlags n))).map
        (rankOneMatrix (flaggedBellAmp n (zeroFlags n) b))).trace) = 1
    exact hprod.trans hinput
  simpa [flaggedPreparationBranchOutput] using htrace

theorem traceNorm_flaggedPreparationBranchOutput (n b : ℕ) (y : Fin n → Fin 2) :
    traceNorm (flaggedPreparationBranchOutput n b y) = 1 := by
  rw [traceNorm_posSemidef_eq_trace_re _ (flaggedPreparationBranchOutput_posSemidef n b y),
    flaggedPreparationBranchOutput_trace n b y]
  simp

private theorem traceNorm_state_matrix {a : Type} [Fintype a] [DecidableEq a]
    (σ : State a) : traceNorm σ.matrix = 1 := by
  rw [traceNorm_posSemidef_eq_trace_re σ.matrix σ.pos, σ.trace_eq_one]
  simp

theorem traceNorm_flaggedPreparationBranchOutput_sub_target_le_two
    (n b : ℕ) (y : Fin n → Fin 2) :
    traceNorm (flaggedPreparationBranchOutput n b y -
      (flaggedPureVector n y).state.matrix) ≤ 2 := by
  have h1 : traceNorm (flaggedPreparationBranchOutput n b y -
        (flaggedPureVector n y).state.matrix) ≤
      traceNorm (flaggedPreparationBranchOutput n b y) +
        traceNorm (-(flaggedPureVector n y).state.matrix) := by
    simpa only [sub_eq_add_neg] using
      traceNorm_add_le (flaggedPreparationBranchOutput n b y)
        (-(flaggedPureVector n y).state.matrix)
  calc
    traceNorm (flaggedPreparationBranchOutput n b y -
        (flaggedPureVector n y).state.matrix)
        ≤ traceNorm (flaggedPreparationBranchOutput n b y) +
            traceNorm (-(flaggedPureVector n y).state.matrix) := h1
    _ = traceNorm (flaggedPreparationBranchOutput n b y) +
          traceNorm ((flaggedPureVector n y).state.matrix) := by rw [traceNorm_neg]
    _ = 1 + 1 := by
      rw [traceNorm_flaggedPreparationBranchOutput n b y,
        traceNorm_state_matrix (flaggedPureVector n y).state]
    _ = 2 := by norm_num

/-- The tail weight `Pr(|Y| > b)` of the IID Bernoulli-`p` flag-string law. -/
def flaggedTailWeight (p : unitInterval) (n b : ℕ) : ℝ :=
  ∑ y : Fin n → Fin 2, if b < bellFlagCount y then flaggedWeight p y else 0

/-- The output matrix `∑_y Pr(Y=y) · output_y` of the preparation protocol. -/
def flaggedPreparedMatrix (n b : ℕ) (p : unitInterval) :
    CMatrix (Prod (QutritString n) (QutritString n)) :=
  ∑ y : Fin n → Fin 2, ((flaggedWeight p y : ℝ) : ℂ) •
    flaggedPreparationBranchOutput n b y

/-! ## The sampling instrument and protocol -/

private theorem scaledChannel_traceNonincreasingCP {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (N : Channel a b) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    MatrixMap.TraceNonincreasingCP (((c : ℝ) : ℂ) • N.map) where
  completelyPositive := by
    change (MatrixMap.choi (((c : ℝ) : ℂ) • N.map)).PosSemidef
    have hchoi : MatrixMap.choi (((c : ℝ) : ℂ) • N.map) =
        ((c : ℝ) : ℂ) • MatrixMap.choi N.map := by
      ext i j
      simp only [MatrixMap.choi, LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hchoi]
    have hcp : (MatrixMap.choi N.map).PosSemidef := N.completelyPositive
    exact hcp.smul (by exact_mod_cast hc0)
  traceNonincreasing := by
    intro X hX
    have hXre : 0 ≤ X.trace.re := by
      simpa using (Complex.le_def.mp hX.trace_nonneg).1
    have hN : ((N.map X).trace).re = X.trace.re := by
      rw [N.tracePreserving X]
    change ((((c : ℝ) : ℂ) • N.map) X).trace.re ≤ X.trace.re
    rw [LinearMap.smul_apply, Matrix.trace_smul]
    have hre : ((((c : ℝ) : ℂ) • (N.map X).trace).re) = c * ((N.map X).trace).re := by
      rw [smul_eq_mul]
      simp [Complex.mul_re]
    rw [hre, hN]
    calc
      c * X.trace.re ≤ 1 * X.trace.re := mul_le_mul_of_nonneg_right hc1 hXre
      _ = X.trace.re := one_mul _

theorem flaggedWeight_le_one (p : unitInterval) {n : ℕ} (y : Fin n → Fin 2) :
    flaggedWeight p y ≤ 1 := by
  have hsum := sum_flaggedWeight p n
  have hsingle := Finset.single_le_sum
    (f := fun x : Fin n → Fin 2 => flaggedWeight p x)
    (fun x _ => flaggedWeight_nonneg p x) (Finset.mem_univ y)
  rw [hsum] at hsingle
  exact hsingle

/-- The deterministic channel that discards Alice's input qutrit and keeps her
supplied Bell half. -/
def flaggedSampleChannel (n b : ℕ) :
    Channel (Prod (QutritString n) (BellHalf b)) (Prod (QutritString n) (BellHalf b)) :=
  (Channel.replacer (qutritBasisState n)).prod (Channel.idChannel (BellHalf b))

/-- One branch of the sampling instrument. -/
def flaggedSampleBranch {n b : ℕ} (p : unitInterval) (y : Fin n → Fin 2) :
    MatrixMap (Prod (QutritString n) (BellHalf b)) (Prod (QutritString n) (BellHalf b)) :=
  ((flaggedWeight p y : ℝ) : ℂ) • (flaggedSampleChannel n b).map

private theorem flaggedSampleBranch_traceNonincreasingCP (n b : ℕ) (p : unitInterval)
    (y : Fin n → Fin 2) :
    MatrixMap.TraceNonincreasingCP (flaggedSampleBranch (n := n) (b := b) p y) := by
  unfold flaggedSampleBranch
  exact scaledChannel_traceNonincreasingCP (flaggedSampleChannel n b)
    (flaggedWeight_nonneg p y) (flaggedWeight_le_one p y)

/-- Alice's first instrument: sample a fresh flag string `y` with the IID law
`flaggedWeight p`, independently of the input. -/
def flaggedSampleInstrument (n b : ℕ) (p : unitInterval) :
    FiniteInstrument (Prod (QutritString n) (BellHalf b))
      (Prod (QutritString n) (BellHalf b)) (Fin n → Fin 2) where
  branch := flaggedSampleBranch (n := n) (b := b) p
  branchTraceNonincreasingCP y := flaggedSampleBranch_traceNonincreasingCP n b p y
  total := flaggedSampleChannel n b
  sum_branch_eq_total := by
    apply LinearMap.ext
    intro X
    simp only [flaggedSampleBranch, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [← Finset.sum_smul]
    have hsumw : (∑ y : Fin n → Fin 2, ((flaggedWeight p y : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, sum_flaggedWeight p n]
      simp
    rw [hsumw, one_smul]

/-- The shared-random-flag preparation protocol with deterministic physical
Bell-pair cap `b`. -/
def flaggedPreparationProtocol (n b : ℕ) (p : unitInterval) :
    MultiRoundLOCC (Prod (QutritString n) (BellHalf b)) (Prod (QutritString n) (BellHalf b))
      (QutritString n) (QutritString n) :=
  .alice (flaggedSampleInstrument n b p) (fun _ => 0)
    (fun y => .terminal (flagLeafA n b (zeroFlags n) y (zeroFlags n))
      (flagLeafB n b (zeroFlags n) y (zeroFlags n)))

theorem flaggedPreparationProtocol_realization_apply (n b : ℕ) (p : unitInterval)
    (X : CMatrix (Prod (Prod (QutritString n) (BellHalf b))
      (Prod (QutritString n) (BellHalf b)))) :
    (flaggedPreparationProtocol n b p).realization.map X =
      ∑ y : Fin n → Fin 2,
        MatrixMap.kron (flagLeafA n b (zeroFlags n) y (zeroFlags n)).map
          (flagLeafB n b (zeroFlags n) y (zeroFlags n)).map
          (MatrixMap.kron (flaggedSampleBranch (n := n) (b := b) p y)
            (Channel.idChannel (Prod (QutritString n) (BellHalf b))).map X) := by
  unfold flaggedPreparationProtocol
  simp only [MultiRoundLOCC.realization, instrumentChannel, Channel.prod,
    FiniteInstrument.prodIdRight, LinearMap.comp_apply, LinearMap.sum_apply]
  rfl

/-! ## Output calculation -/

private theorem idChannel_single_apply {α : Type} [Fintype α] [DecidableEq α]
    (j j' : α) :
    (Channel.idChannel α).map (Matrix.single j j' (1 : ℂ)) =
      Matrix.single j j' (1 : ℂ) := by
  ext u u'
  simp [Channel.idChannel, MatrixMap.ofKraus, Matrix.single_apply]

private theorem replacer_matrix_single {a c : Type} [Fintype a] [DecidableEq a]
    [Fintype c] [DecidableEq c] (σ : State c) (i i' : a) :
    (Channel.replacer σ).map (Matrix.single i i' (1 : ℂ)) =
      if i = i' then σ.matrix else 0 := by
  rw [Channel.replacer_map, trace_single_one]
  split_ifs <;> simp

private theorem replacer_prod_id_map_single {q e : Type} [Fintype q] [DecidableEq q]
    [Fintype e] [DecidableEq e] (τ : State q)
    (i i' u u' : Prod q e) :
    ((Channel.replacer τ).prod (Channel.idChannel e)).map
        (Matrix.single i i' (1 : ℂ)) u u' =
      if i.1 = i'.1 ∧ i.2 = u.2 ∧ i'.2 = u'.2 then τ.matrix u.1 u'.1 else 0 := by
  classical
  rcases i with ⟨i1, i2⟩
  rcases i' with ⟨i1', i2'⟩
  rcases u with ⟨u1, u2⟩
  rcases u' with ⟨u1', u2'⟩
  change MatrixMap.kron (Channel.replacer τ).map (Channel.idChannel e).map
      (Matrix.single (i1, i2) (i1', i2') (1 : ℂ)) (u1, u2) (u1', u2') = _
  rw [single_prod_eq_kronecker_single, MatrixMap.kron_apply_kronecker]
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, replacer_matrix_single,
    idChannel_single_apply, Matrix.ite_apply, Matrix.zero_apply, Matrix.single_apply]
  by_cases h1 : i1 = i1' <;> by_cases h2 : i2 = u2 <;> by_cases h3 : i2' = u2' <;>
    simp [h1, h2, h3]

private theorem flaggedSampleChannel_map_single (n b : ℕ)
    (i i' u u' : Prod (QutritString n) (BellHalf b)) :
    (flaggedSampleChannel n b).map (Matrix.single i i' (1 : ℂ)) u u' =
      if i.1 = i'.1 ∧ i.2 = u.2 ∧ i'.2 = u'.2 then
        (qutritBasisState n).matrix u.1 u'.1 else 0 := by
  unfold flaggedSampleChannel
  exact replacer_prod_id_map_single (qutritBasisState n) i i' u u'

private theorem flaggedSampleBranch_map_single (n b : ℕ) (p : unitInterval)
    (y : Fin n → Fin 2) (i i' u u' : Prod (QutritString n) (BellHalf b)) :
    (flaggedSampleBranch (n := n) (b := b) p y)
        (Matrix.single i i' (1 : ℂ)) u u' =
      ((flaggedWeight p y : ℝ) : ℂ) *
        (if i.1 = i'.1 ∧ i.2 = u.2 ∧ i'.2 = u'.2 then
          (qutritBasisState n).matrix u.1 u'.1 else 0) := by
  unfold flaggedSampleBranch
  simp only [LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [flaggedSampleChannel_map_single]

private theorem kron_apply_matrix {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : MatrixMap a b) (Ψ : MatrixMap c d) (X : CMatrix (Prod a c))
    (u u' : Prod b d) :
    MatrixMap.kron Φ Ψ X u u' =
      ∑ j : c, ∑ j' : c, ∑ i : a, ∑ i' : a,
        X (i, j) (i', j') * Φ (Matrix.single i i' (1 : ℂ)) u.1 u'.1 *
          Ψ (Matrix.single j j' (1 : ℂ)) u.2 u'.2 := rfl

private theorem replacer_prod_id_apply {q e : Type} [Fintype q] [DecidableEq q]
    [Fintype e] [DecidableEq e] (τ : State q) (S : CMatrix (Prod q e))
    (s s' : q) (r r' : e) :
    ((Channel.replacer τ).prod (Channel.idChannel e)).map S (s, r) (s', r') =
      τ.matrix s s' * ∑ x : q, S (x, r) (x, r') := by
  classical
  change MatrixMap.kron (Channel.replacer τ).map (Channel.idChannel e).map S (s, r) (s', r') = _
  rw [kron_apply_matrix]
  have hPhi : ∀ i i' : q,
      (Channel.replacer τ).map (Matrix.single i i' (1 : ℂ)) s s' =
        if i = i' then τ.matrix s s' else 0 := by
    intro i i'
    rw [replacer_matrix_single]
    split_ifs <;> simp
  have hPsi : ∀ j j' : e,
      (Channel.idChannel e).map (Matrix.single j j' (1 : ℂ)) r r' =
        if j = r ∧ j' = r' then 1 else 0 := by
    intro j j'
    rw [idChannel_single_apply]
    simp [Matrix.single_apply]
  simp_rw [hPhi, hPsi]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single r']
    · simp only [true_and, ite_true, mul_one]
      have hinner : ∀ i : q,
          (∑ i' : q, S (i, r) (i', r') * (if i = i' then τ.matrix s s' else 0)) =
            S (i, r) (i, r') * τ.matrix s s' := by
        intro i
        rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hi'
          have hne : ¬ (i = i') := fun h => hi' h.symm
          simp [hne]
        · intro h
          exact absurd (Finset.mem_univ _) h
      calc
        (∑ i : q, ∑ i' : q, S (i, r) (i', r') *
            (if i = i' then τ.matrix s s' else 0))
            = ∑ i : q, S (i, r) (i, r') * τ.matrix s s' := by
                apply Finset.sum_congr rfl
                intro i _
                exact hinner i
        _ = (∑ i : q, S (i, r) (i, r')) * τ.matrix s s' := by
                rw [Finset.sum_mul]
        _ = τ.matrix s s' * ∑ x : q, S (x, r) (x, r') := by ring
    · intro j' _ hj'
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro i' _
      simp [hj']
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro j' _
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro i' _
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem flaggedSampleBranch_apply_matrix (n b : ℕ) (p : unitInterval)
    (y : Fin n → Fin 2) (S : CMatrix (Prod (QutritString n) (BellHalf b)))
    (u u' : Prod (QutritString n) (BellHalf b)) :
    (flaggedSampleBranch (n := n) (b := b) p y) S u u' =
      ((flaggedWeight p y : ℝ) : ℂ) *
        ((qutritBasisState n).matrix u.1 u'.1 *
          ∑ x : QutritString n, S (x, u.2) (x, u'.2)) := by
  unfold flaggedSampleBranch flaggedSampleChannel
  simp only [LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [replacer_prod_id_apply (qutritBasisState n) S u.1 u'.1 u.2 u'.2]

private theorem appendBellResource_matrix_apply (n b : ℕ)
    (σ : State (Prod (QutritString n) (QutritString n)))
    (r r' : Prod (Prod (QutritString n) (BellHalf b))
      (Prod (QutritString n) (BellHalf b))) :
    ((appendBellResource (a := QutritString n) (b := QutritString n) b).applyState σ).matrix r r' =
      σ.matrix (r.1.1, r.2.1) (r'.1.1, r'.2.1) *
        (bellResource b).matrix (r.1.2, r.2.2) (r'.1.2, r'.2.2) := by
  change (appendBellResource (a := QutritString n) (b := QutritString n) b).map σ.matrix r r' = _
  exact appendBellResource_apply b σ.matrix r r'

private lemma sum_prod_sandwich {Q E : Type} [Fintype Q] [DecidableEq Q] [Fintype E]
    [DecidableEq E] (P : Q → Q → ℂ) (R : E → E → ℂ) (τ w : ℂ) (eA eA' : E) :
    (∑ i : Prod Q E, ∑ i' : Prod Q E,
      P i.1 i'.1 * R i.2 i'.2 *
        (w * (if i.1 = i'.1 ∧ i.2 = eA ∧ i'.2 = eA' then τ else 0)))
    = w * τ * (∑ q : Q, P q q) * R eA eA' := by
  classical
  have hri' : ∀ (qi : Q) (ri : E) (qi' : Q),
      (∑ ri' : E, P qi qi' * R ri ri' *
        (w * (if qi = qi' ∧ ri = eA ∧ ri' = eA' then τ else 0))) =
      P qi qi' * R ri eA' *
        (w * (if qi = qi' ∧ ri = eA then τ else 0)) := by
    intro qi ri qi'
    rw [Finset.sum_eq_single eA']
    · simp
    · intro r _ hr
      have hcond : ¬ (qi = qi' ∧ ri = eA ∧ r = eA') := fun h => hr h.2.2
      rw [ite_eq_right hcond, mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hri : ∀ qi : Q,
      (∑ ri : E, ∑ qi' : Q, P qi qi' * R ri eA' *
        (w * (if qi = qi' ∧ ri = eA then τ else 0))) =
      ∑ qi' : Q, P qi qi' * R eA eA' *
        (w * (if qi = qi' then τ else 0)) := by
    intro qi
    rw [Finset.sum_eq_single eA]
    · simp
    · intro r _ hr
      apply Finset.sum_eq_zero
      intro qi' _
      have hcond : ¬ (qi = qi' ∧ r = eA) := fun h => hr h.2
      rw [ite_eq_right hcond, mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hqi : ∀ qi : Q,
      (∑ qi' : Q, P qi qi' * R eA eA' *
        (w * (if qi = qi' then τ else 0))) =
      P qi qi * R eA eA' * (w * τ) := by
    intro qi
    rw [Finset.sum_eq_single qi]
    · simp
    · intro q' _ hq'
      have hne : ¬ (qi = q') := fun h => hq' h.symm
      rw [ite_eq_right hne, mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  calc
    (∑ i : Prod Q E, ∑ i' : Prod Q E,
      P i.1 i'.1 * R i.2 i'.2 *
        (w * (if i.1 = i'.1 ∧ i.2 = eA ∧ i'.2 = eA' then τ else 0)))
        = ∑ qi : Q, ∑ ri : E, ∑ qi' : Q, ∑ ri' : E,
            P qi qi' * R ri ri' *
              (w * (if qi = qi' ∧ ri = eA ∧ ri' = eA' then τ else 0)) := by
            simp only [Fintype.sum_prod_type]
    _ = ∑ qi : Q, ∑ ri : E, ∑ qi' : Q,
            P qi qi' * R ri eA' *
              (w * (if qi = qi' ∧ ri = eA then τ else 0)) := by
            apply Finset.sum_congr rfl; intro qi _
            apply Finset.sum_congr rfl; intro ri _
            apply Finset.sum_congr rfl; intro qi' _
            exact hri' qi ri qi'
    _ = ∑ qi : Q, ∑ qi' : Q,
            P qi qi' * R eA eA' *
              (w * (if qi = qi' then τ else 0)) := by
            apply Finset.sum_congr rfl; intro qi _
            exact hri qi
    _ = ∑ qi : Q, P qi qi * R eA eA' * (w * τ) := by
            apply Finset.sum_congr rfl; intro qi _
            exact hqi qi
    _ = w * τ * (∑ q : Q, P q q) * R eA eA' := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
            ring

private theorem kron_branch_id_apply_of_appendBell (n b : ℕ) (p : unitInterval)
    (σ : State (Prod (QutritString n) (QutritString n))) (y : Fin n → Fin 2)
    (x x' : Prod (Prod (QutritString n) (BellHalf b))
      (Prod (QutritString n) (BellHalf b))) :
    (MatrixMap.kron (flaggedSampleBranch (n := n) (b := b) p y)
        (Channel.idChannel (Prod (QutritString n) (BellHalf b))).map
      ((appendBellResource (a := QutritString n) (b := QutritString n) b).applyState σ).matrix) x x' =
    ((flaggedWeight p y : ℝ) : ℂ) *
      ((qutritBasisState n).matrix x.1.1 x'.1.1 *
        σ.marginalB.matrix x.2.1 x'.2.1 *
        (bellResource b).matrix (x.1.2, x.2.2) (x'.1.2, x'.2.2)) := by
  classical
  rcases x with ⟨⟨sA, eA⟩, ⟨sB, eB⟩⟩
  rcases x' with ⟨⟨sA', eA'⟩, ⟨sB', eB'⟩⟩
  dsimp only
  rw [MatrixMap.kron_idChannel_apply_slice
    (Φ := flaggedSampleBranch (n := n) (b := b) p y)
    (X := ((appendBellResource (a := QutritString n) (b := QutritString n) b).applyState σ).matrix)
    (br := ((sA, eA), (sB, eB))) (br' := ((sA', eA'), (sB', eB')))]
  rw [flaggedSampleBranch_apply_matrix n b p y
    (fun i i' => ((appendBellResource (a := QutritString n) (b := QutritString n) b).applyState σ).matrix
      (i, (sB, eB)) (i', (sB', eB')))
    (sA, eA) (sA', eA')]
  dsimp only
  have hsum_slice : (∑ x : QutritString n,
      ((appendBellResource (a := QutritString n) (b := QutritString n) b).applyState σ).matrix
        ((x, eA), (sB, eB)) ((x, eA'), (sB', eB'))) =
      σ.marginalB.matrix sB sB' * (bellResource b).matrix (eA, eB) (eA', eB') := by
    have hterm : ∀ x : QutritString n,
        ((appendBellResource (a := QutritString n) (b := QutritString n) b).applyState σ).matrix
          ((x, eA), (sB, eB)) ((x, eA'), (sB', eB')) =
        σ.matrix (x, sB) (x, sB') * (bellResource b).matrix (eA, eB) (eA', eB') := by
      intro x
      exact appendBellResource_matrix_apply n b σ ((x, eA), (sB, eB)) ((x, eA'), (sB', eB'))
    calc
      (∑ x : QutritString n,
          ((appendBellResource (a := QutritString n) (b := QutritString n) b).applyState σ).matrix
            ((x, eA), (sB, eB)) ((x, eA'), (sB', eB')))
          = ∑ x : QutritString n, σ.matrix (x, sB) (x, sB') *
              (bellResource b).matrix (eA, eB) (eA', eB') := by
              apply Finset.sum_congr rfl
              intro x _
              exact hterm x
      _ = (∑ x : QutritString n, σ.matrix (x, sB) (x, sB')) *
              (bellResource b).matrix (eA, eB) (eA', eB') := by
              rw [Finset.sum_mul]
      _ = σ.marginalB.matrix sB sB' * (bellResource b).matrix (eA, eB) (eA', eB') := by
              rfl
  rw [hsum_slice]
  ring

private theorem flaggedProductMatrix_pure_eq (n b : ℕ) :
    flaggedProductMatrix n b (qutritBasisState n).matrix (qutritBasisState n).matrix
      (bellResource b).matrix =
    rankOneMatrix (flaggedBellAmp n (zeroFlags n) b) := by
  ext x x'
  rcases x with ⟨⟨sA, eA⟩, ⟨sB, eB⟩⟩
  rcases x' with ⟨⟨sA', eA'⟩, ⟨sB', eB'⟩⟩
  rw [bellResource_eq_bellPureVector]
  simp only [flaggedProductMatrix, rankOneMatrix_apply, flaggedBellAmp,
    qutritBasisState_matrix_apply, PureVector.state_matrix]
  rw [flaggedPureAmp_zeroFlags_eq n sA sB, flaggedPureAmp_zeroFlags_eq n sA' sB']
  simp only [star_mul, star_allTwoAmp]
  ring

private theorem flaggedSampleBranch_appendBellResource (n b : ℕ) (p : unitInterval)
    (σ : State (Prod (QutritString n) (QutritString n))) (y : Fin n → Fin 2) :
    MatrixMap.kron (flaggedSampleBranch (n := n) (b := b) p y)
      (Channel.idChannel (Prod (QutritString n) (BellHalf b))).map
      ((appendBellResource (a := QutritString n) (b := QutritString n) b).applyState σ).matrix =
    ((flaggedWeight p y : ℝ) : ℂ) •
      flaggedProductMatrix n b (qutritBasisState n).matrix σ.marginalB.matrix
        (bellResource b).matrix := by
  ext x x'
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [kron_branch_id_apply_of_appendBell n b p σ y x x']
  unfold flaggedProductMatrix
  ring

/-- The effective channel of the preparation protocol has the same output
matrix on every input state. -/
theorem effectiveChannel_flaggedPreparationProtocol_applyState_matrix
    (n b : ℕ) (p : unitInterval)
    (σ : State (Prod (QutritString n) (QutritString n))) :
    ((effectiveChannel b (flaggedPreparationProtocol n b p)).applyState σ).matrix =
      flaggedPreparedMatrix n b p := by
  unfold effectiveChannel
  rw [Channel.applyState_comp]
  change (flaggedPreparationProtocol n b p).realization.map
      ((appendBellResource (a := QutritString n) (b := QutritString n) b).applyState σ).matrix =
    flaggedPreparedMatrix n b p
  rw [flaggedPreparationProtocol_realization_apply]
  unfold flaggedPreparedMatrix
  apply Finset.sum_congr rfl
  intro y _
  rw [flaggedSampleBranch_appendBellResource n b p σ y]
  rw [map_smul]
  have hτ : (qutritBasisState n).matrix.trace = 1 := qutritBasisState_trace n
  have hσ : σ.marginalB.matrix.trace = 1 := σ.marginalB.trace_eq_one
  rw [kron_leaf_zero_product_independent n b y (zeroFlags n)
    (qutritBasisState n).matrix σ.marginalB.matrix
    (qutritBasisState n).matrix (qutritBasisState n).matrix
    (bellResource b).matrix hτ hσ hτ hτ]
  rw [flaggedProductMatrix_pure_eq n b]
  rfl

/-- The worst-case preparation error of the protocol equals the trace-norm
distance between its fixed output matrix and the IID flagged target. -/
theorem preparationError_flaggedPreparationProtocol_eq_traceNorm
    (n b : ℕ) (p : unitInterval) :
    preparationError b (flaggedPreparationProtocol n b p)
      ((flaggedQutritState p).tensorPowerBipartite n) =
    traceNorm (flaggedPreparedMatrix n b p -
      ((flaggedQutritState p).tensorPowerBipartite n).matrix) := by
  apply preparationError_eq_of_forall_eq b (flaggedPreparationProtocol n b p)
    ((flaggedQutritState p).tensorPowerBipartite n)
    ((flaggedPureVector n (zeroFlags n)).state)
  intro σ
  unfold preparationErrorAt
  rw [effectiveChannel_flaggedPreparationProtocol_applyState_matrix n b p σ]

theorem flaggedTailWeight_nonneg (p : unitInterval) (n b : ℕ) :
    0 ≤ flaggedTailWeight p n b := by
  unfold flaggedTailWeight
  apply Finset.sum_nonneg
  intro y _
  by_cases h : b < bellFlagCount y <;> simp [h, flaggedWeight_nonneg p y]

/-- The preparation error of the protocol is at most twice the probability
that the sampled flag count exceeds the budget. -/
theorem preparationError_flaggedPreparationProtocol_le_two_tail
    (n b : ℕ) (p : unitInterval) :
    preparationError b (flaggedPreparationProtocol n b p)
      ((flaggedQutritState p).tensorPowerBipartite n) ≤
      2 * flaggedTailWeight p n b := by
  rw [preparationError_flaggedPreparationProtocol_eq_traceNorm]
  have htarget := flaggedTensorPowerBipartite_eq_sum p n
  have hdiff : flaggedPreparedMatrix n b p -
      ((flaggedQutritState p).tensorPowerBipartite n).matrix =
      ∑ y : Fin n → Fin 2,
        if b < bellFlagCount y then
          ((flaggedWeight p y : ℝ) : ℂ) •
            (flaggedPreparationBranchOutput n b y - (flaggedPureVector n y).state.matrix)
        else 0 := by
    unfold flaggedPreparedMatrix
    have htarget' : (∑ x : Fin n → Fin 2,
        ((p : ℝ) ^ bellFlagCount x * (1 - (p : ℝ)) ^ (n - bellFlagCount x)) •
          (flaggedPureVector n x).state.matrix) =
      ∑ x : Fin n → Fin 2,
        ((flaggedWeight p x : ℝ) : ℂ) • (flaggedPureVector n x).state.matrix := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← flaggedWeight_eq_pow p x, real_smul_cMatrix]
    rw [htarget, htarget', ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : b < bellFlagCount y
    · simp [hy]
      rw [smul_sub]
    · have hle : bellFlagCount y ≤ b := by omega
      have heq := flaggedPreparationBranchOutput_eq_target_of_card_le n b y hle
      simp [hy, heq]
  rw [hdiff]
  calc
    traceNorm (∑ y : Fin n → Fin 2,
        if b < bellFlagCount y then
          ((flaggedWeight p y : ℝ) : ℂ) •
            (flaggedPreparationBranchOutput n b y - (flaggedPureVector n y).state.matrix)
        else 0)
        ≤ ∑ y : Fin n → Fin 2, traceNorm (if b < bellFlagCount y then
            ((flaggedWeight p y : ℝ) : ℂ) •
              (flaggedPreparationBranchOutput n b y - (flaggedPureVector n y).state.matrix)
          else 0) :=
        traceNorm_sum_le_sum_traceNorm Finset.univ _
    _ = ∑ y : Fin n → Fin 2, if b < bellFlagCount y then
          (flaggedWeight p y) *
            traceNorm (flaggedPreparationBranchOutput n b y -
              (flaggedPureVector n y).state.matrix) else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : b < bellFlagCount y
        · simp [hy]
          exact traceNorm_real_smul_eq (flaggedWeight_nonneg p y) _
        · simp [hy]
    _ ≤ ∑ y : Fin n → Fin 2, if b < bellFlagCount y then
          (flaggedWeight p y) * 2 else 0 := by
        apply Finset.sum_le_sum
        intro y _
        by_cases hy : b < bellFlagCount y
        · simp [hy]
          exact mul_le_mul_of_nonneg_left
            (traceNorm_flaggedPreparationBranchOutput_sub_target_le_two n b y)
            (flaggedWeight_nonneg p y)
        · simp [hy]
    _ = 2 * flaggedTailWeight p n b := by
        unfold flaggedTailWeight
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : b < bellFlagCount y
        · simp [hy]
          ring
        · simp [hy]

theorem flaggedTailWeight_eq_zero_of_budget_ge_n (p : unitInterval) (n b : ℕ)
    (hb : n ≤ b) : flaggedTailWeight p n b = 0 := by
  unfold flaggedTailWeight
  apply Finset.sum_eq_zero
  intro y _
  have hle : bellFlagCount y ≤ n := by
    simpa [bellFlagCount] using
      Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => y i = 1)
  have hnot : ¬ b < bellFlagCount y := by omega
  simp [hnot]

/-- With budget at least `n`, the protocol is exact for every `p`. -/
theorem preparationError_flaggedPreparationProtocol_eq_zero_of_budget_ge_n
    (p : unitInterval) (n b : ℕ) (hb : n ≤ b) :
    preparationError b (flaggedPreparationProtocol n b p)
      ((flaggedQutritState p).tensorPowerBipartite n) = 0 := by
  apply le_antisymm
  · calc
      preparationError b (flaggedPreparationProtocol n b p)
          ((flaggedQutritState p).tensorPowerBipartite n)
          ≤ 2 * flaggedTailWeight p n b :=
            preparationError_flaggedPreparationProtocol_le_two_tail n b p
      _ = 2 * 0 := by rw [flaggedTailWeight_eq_zero_of_budget_ge_n p n b hb]
      _ = 0 := by norm_num
  · exact preparationError_nonneg b _ _

end

end Decoupling.LOCC
