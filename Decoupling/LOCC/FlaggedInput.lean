import Decoupling.LOCC.Teleportation
import Decoupling.LOCC.FlaggedPure
import Decoupling.LOCC.SchmidtRankDiagonal

/-!
# Schmidt rank of a flagged string with the supplied Bell pairs

A flagged string `|φ_x⟩` together with `budget` Bell pairs is a pure state on
`(A^n × E_A) × (B^n × E_B)`.  Its amplitude is a scalar multiple of the diagonal
indicator of the sector of strings with flags `x`, paired with the Bell halves.
Hence its Schmidt rank is at most `2^|x| * 2^budget = 2^(|x| + budget)`.  Since
every multi-round LOCC realization preserves Schmidt classes, the output of any
protocol with that budget lies in the Schmidt class `2^(|x| + budget)`.
-/

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

/-- The supplied Bell pairs, as the canonical maximally entangled pure vector. -/
abbrev bellPureVector (budget : ℕ) : PureVector (Prod (BellHalf budget) (BellHalf budget)) :=
  PureVector.maximallyEntangled (Equiv.refl (BellHalf budget))

theorem bellResource_eq_bellPureVector (budget : ℕ) :
    bellResource budget = (bellPureVector budget).state := by
  rw [bellResource_eq_teleportationEntanglementResource,
    teleportationEntanglementResource_state_eq_maximallyEntangled]
  rfl

/-- A scalar multiple of a diagonal indicator has Schmidt rank at most the size
of the subset. -/
theorem schmidtRank_scaled_indicator_le {T : Type} [Fintype T] [DecidableEq T]
    (c : ℂ) (P : T → Prop) [DecidablePred P] :
    schmidtRank (fun z : T × T => c * (if P z.1 ∧ z.1 = z.2 then 1 else 0)) ≤
      Fintype.card {z : T // P z} := by
  classical
  have h : (fun z : T × T => c * (if P z.1 ∧ z.1 = z.2 then 1 else 0)) =
      fun z => ∑ i : T, ∑ j : T,
        (c * if z.1 = i then (1 : ℂ) else 0) * (if z.2 = j then (1 : ℂ) else 0) *
          (if P i ∧ i = j then (1 : ℂ) else 0) := by
    funext z
    have hinner : ∀ i : T, (∑ j : T,
        (c * if z.1 = i then (1 : ℂ) else 0) * (if z.2 = j then (1 : ℂ) else 0) *
          (if P i ∧ i = j then (1 : ℂ) else 0)) =
        (c * if z.1 = i then (1 : ℂ) else 0) * (if P i ∧ i = z.2 then (1 : ℂ) else 0) := by
      intro i
      rw [Finset.sum_eq_single z.2]
      · simp
      · intro j _ hj
        have hne : z.2 ≠ j := fun heq => hj heq.symm
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    simp only [hinner]
    rw [Finset.sum_eq_single z.2]
    · by_cases hz : z.1 = z.2
      · rw [hz]
        simp
      · simp [hz]
    · intro i _ hi
      simp [hi]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  have hb := schmidtRank_le_bilocal
    (fun (a i : T) => c * if a = i then (1 : ℂ) else 0)
    (fun (b j : T) => if b = j then (1 : ℂ) else 0)
    (fun (z : T × T) => if P z.1 ∧ z.1 = z.2 then (1 : ℂ) else 0)
  have hb' : schmidtRank (fun z : T × T =>
      ∑ i : T, ∑ j : T,
        (c * if z.1 = i then (1 : ℂ) else 0) * (if z.2 = j then (1 : ℂ) else 0) *
          (if P i ∧ i = j then (1 : ℂ) else 0)) ≤
      schmidtRank (fun z : T × T => if P z.1 ∧ z.1 = z.2 then 1 else 0) := hb
  rw [h]
  exact hb'.trans_eq (schmidtRank_indicator P)

/-- The amplitude of the flagged string `x` together with `budget` Bell pairs. -/
def flaggedBellAmp (n : ℕ) (x : Fin n → Fin 2) (budget : ℕ) :
    (QutritString n × BellHalf budget) × (QutritString n × BellHalf budget) → ℂ :=
  fun z => flaggedPureAmp n x (z.1.1, z.2.1) * (bellPureVector budget).amp (z.1.2, z.2.2)

/-- A flag sector paired with the Bell halves. -/
def flagSectorProdEquiv (n : ℕ) (x : Fin n → Fin 2) (budget : ℕ) :
    {z : QutritString n × BellHalf budget // stringFlags z.1 = x} ≃
      ({s : QutritString n // stringFlags s = x} × BellHalf budget) where
  toFun z := (⟨z.1.1, z.2⟩, z.1.2)
  invFun p := ⟨(p.1.1, p.2), p.1.2⟩
  left_inv _p := rfl
  right_inv _z := rfl

theorem card_flagSectorProd (n : ℕ) (x : Fin n → Fin 2) (budget : ℕ) :
    Fintype.card {z : QutritString n × BellHalf budget // stringFlags z.1 = x} =
      2 ^ (bellFlagCount x + budget) := by
  classical
  rw [Fintype.card_congr (flagSectorProdEquiv n x budget), Fintype.card_prod,
    card_stringFlags, tensorPower_card, pow_add]
  simp

theorem flaggedBellAmp_eq (n : ℕ) (x : Fin n → Fin 2) (budget : ℕ)
    (z : (QutritString n × BellHalf budget) × (QutritString n × BellHalf budget)) :
    flaggedBellAmp n x budget z =
      ((flagCoefficient x : ℝ) : ℂ) * ((Real.sqrt (Fintype.card (BellHalf budget) : ℝ) : ℝ) : ℂ)⁻¹ *
        (if stringFlags z.1.1 = x ∧ z.1 = z.2 then 1 else 0) := by
  classical
  simp only [flaggedBellAmp, flaggedPureAmp_eq, PureVector.maximallyEntangled_amp,
    Equiv.refl_apply, Prod.ext_iff]
  by_cases hB : stringFlags z.1.1 = x <;> by_cases hA : z.1.1 = z.2.1 <;>
    by_cases hC : z.1.2 = z.2.2 <;> simp [hB, hA, hC]
/-- The flagged string with the Bell pairs has Schmidt rank at most
`2 ^ (|x| + budget)`. -/
theorem flaggedBellAmp_rank (n : ℕ) (x : Fin n → Fin 2) (budget : ℕ) :
    schmidtRank (flaggedBellAmp n x budget) ≤ 2 ^ (bellFlagCount x + budget) := by
  classical
  rw [show flaggedBellAmp n x budget =
    fun z => (((flagCoefficient x : ℝ) : ℂ) *
      ((Real.sqrt (Fintype.card (BellHalf budget) : ℝ) : ℝ) : ℂ)⁻¹) *
        (if stringFlags z.1.1 = x ∧ z.1 = z.2 then 1 else 0) from
          funext (flaggedBellAmp_eq n x budget)]
  exact (schmidtRank_scaled_indicator_le
    (((flagCoefficient x : ℝ) : ℂ) *
      ((Real.sqrt (Fintype.card (BellHalf budget) : ℝ) : ℝ) : ℂ)⁻¹)
    (fun z : QutritString n × BellHalf budget => stringFlags z.1 = x)).trans_eq
      (card_flagSectorProd n x budget)

/-- The flagged string with the Bell pairs, as a pure vector. -/
def flaggedBellPureVector (n : ℕ) (x : Fin n → Fin 2) (budget : ℕ) :
    PureVector ((QutritString n × BellHalf budget) × (QutritString n × BellHalf budget)) :=
  ((flaggedPureVector n x).prod (bellPureVector budget)).reindex
    (resourceInputEquiv (QutritString n) (QutritString n) (BellHalf budget))

theorem flaggedBellPureVector_amp (n : ℕ) (x : Fin n → Fin 2) (budget : ℕ) :
    (flaggedBellPureVector n x budget).amp = flaggedBellAmp n x budget := rfl

/-- Appending the physical Bell resource to a flagged string gives the pure
state with amplitude `flaggedBellAmp`. -/
theorem appendBellResource_flagged (n : ℕ) (x : Fin n → Fin 2) (budget : ℕ) :
    (appendBellResource (a := QutritString n) (b := QutritString n) budget).applyState
      (flaggedPureVector n x).state = (flaggedBellPureVector n x budget).state := by
  rw [appendBellResource_applyState, bellResource_eq_bellPureVector]
  unfold flaggedBellPureVector
  rw [PureVector.reindex_state, ← PureVector.prod_state]

/-- The effective channel acts on the flagged string through its tensor product
with the supplied Bell pairs. -/
theorem effectiveChannel_flagged_applyState {n : ℕ} (budget : ℕ)
    (P : MultiRoundLOCC (Prod (QutritString n) (BellHalf budget))
      (Prod (QutritString n) (BellHalf budget)) (QutritString n) (QutritString n))
    (x : Fin n → Fin 2) :
    (effectiveChannel budget P).applyState (flaggedPureVector n x).state =
      P.realization.applyState (flaggedBellPureVector n x budget).state := by
  unfold effectiveChannel
  rw [Channel.applyState_comp, appendBellResource_flagged]

/-- Every multi-round LOCC protocol with `budget` Bell pairs maps the flagged
string `x` into the Schmidt class `2 ^ (|x| + budget)`. -/
theorem effectiveChannel_flagged_schmidtClass {n : ℕ} (budget : ℕ)
    (P : MultiRoundLOCC (Prod (QutritString n) (BellHalf budget))
      (Prod (QutritString n) (BellHalf budget)) (QutritString n) (QutritString n))
    (x : Fin n → Fin 2) :
    SchmidtClass (2 ^ (bellFlagCount x + budget))
      ((effectiveChannel budget P).applyState (flaggedPureVector n x).state).matrix := by
  classical
  rw [effectiveChannel_flagged_applyState]
  show SchmidtClass _ (P.realization.map (flaggedBellPureVector n x budget).state.matrix)
  rw [show (flaggedBellPureVector n x budget).state.matrix =
    rankOneMatrix (flaggedBellAmp n x budget) from rfl]
  have h2 : SchmidtClass (2 ^ (bellFlagCount x + budget))
      (rankOneMatrix (flaggedBellAmp n x budget)) := by
    have h := SchmidtClass.smul_rankOne _ 1 (flaggedBellAmp n x budget) (by norm_num)
      (flaggedBellAmp_rank n x budget)
    simpa using h
  exact P.schmidtClass_realization _ h2

end

end Decoupling.LOCC
