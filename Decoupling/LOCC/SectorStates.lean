import Decoupling.LOCC.SlotModel
import Decoupling.LOCC.SchmidtClass
import Decoupling.LOCC.FlaggedPurification
import Decoupling.LOCC.FlaggedCount

/-!
# Flagged sector states on function labels

The achievability construction produces, in each flag sector `y`, the state
`Φ^⊗S ⊗ (I/2)^⊗m ⊗ |22⟩^⊗(n-k)`: Bell pairs on `S`, diagonal product states on
the remaining active positions, and `|22⟩` elsewhere. This module defines these
sector states on function labels and proves the trace-norm estimate used by the
achievability direction: the output sector state exceeds
`gain j b |y| · |φ_y⟩⟨φ_y|` by a positive operator of trace `1 - gain j b |y|`,
so a mixture with the optimal conditional law is within
`2 (1 - ∑ k, gain j b k * q k)` of the flagged target.
-/

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

/-- Amplitude of the qutrit Bell pair on levels zero and one. -/
def bellAmpQ (s : Fin 3) : ℂ := if s = 2 then 0 else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

/-- The qutrit Bell pair on levels zero and one. -/
def bellPairQ : CMatrix (Fin 3) := rankOneMatrix bellAmpQ

/-- Amplitude of the product state `|22⟩`. -/
def amp22Q (s : Fin 3) : ℂ := if s = 2 then 1 else 0

/-- The product state `|22⟩`. -/
def pair22Q : CMatrix (Fin 3) := rankOneMatrix amp22Q

/-- Amplitude of the qutrit Bell pair with a relative minus sign. -/
def bellMinusAmpQ (s : Fin 3) : ℂ :=
  if s = 0 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  else if s = 1 then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  else 0

/-- The qutrit Bell pair with a relative minus sign. -/
def bellMinusPairQ : CMatrix (Fin 3) := rankOneMatrix bellMinusAmpQ

/-- The diagonal product state `(|00⟩⟨00| + |11⟩⟨11|) / 2`. -/
def diagPairQ : CMatrix (Fin 3) :=
  (1 / 2 : ℂ) • (rankOneMatrix (fun s : Fin 3 => if s = 0 then 1 else 0) +
    rankOneMatrix (fun s : Fin 3 => if s = 1 then 1 else 0))

private theorem inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
      (((Real.sqrt 2 : ℝ) * Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    push_cast
    ring
  rw [h, Real.mul_self_sqrt (by norm_num)]
  norm_num

private theorem star_bellAmpQ (s : Fin 3) : star (bellAmpQ s) = bellAmpQ s := by
  unfold bellAmpQ
  split_ifs <;> simp

private theorem star_amp22Q (s : Fin 3) : star (amp22Q s) = amp22Q s := by
  unfold amp22Q
  split_ifs <;> simp

private theorem star_bellMinusAmpQ (s : Fin 3) : star (bellMinusAmpQ s) = bellMinusAmpQ s := by
  unfold bellMinusAmpQ
  split_ifs <;> simp

theorem bellPairQ_trace : bellPairQ.trace = 1 := by
  rw [bellPairQ, rankOneMatrix_trace]
  simp only [dotProduct, Fin.sum_univ_three, star_bellAmpQ]
  simp only [bellAmpQ]
  norm_num [Fin.ext_iff]
  rw [inv_sqrt_two_mul_self]
  norm_num

theorem pair22Q_trace : pair22Q.trace = 1 := by
  rw [pair22Q, rankOneMatrix_trace]
  simp only [dotProduct, Fin.sum_univ_three, star_amp22Q]
  simp only [amp22Q]
  norm_num [Fin.ext_iff]

theorem bellMinusPairQ_trace : bellMinusPairQ.trace = 1 := by
  rw [bellMinusPairQ, rankOneMatrix_trace]
  simp only [dotProduct, Fin.sum_univ_three, star_bellMinusAmpQ]
  simp only [bellMinusAmpQ]
  norm_num [Fin.ext_iff]
  rw [inv_sqrt_two_mul_self]
  norm_num

/-- The diagonal product state is the average of the two Bell pairs. -/
theorem diagPairQ_eq :
    diagPairQ = (1 / 2 : ℂ) • bellPairQ + (1 / 2 : ℂ) • bellMinusPairQ := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := by
    rw [sq, inv_sqrt_two_mul_self]
  ext s t
  simp only [diagPairQ, bellPairQ, bellMinusPairQ, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, rankOneMatrix_apply, bellAmpQ, bellMinusAmpQ, Complex.star_def]
  fin_cases s <;> fin_cases t <;> simp [Fin.ext_iff] <;> ring_nf <;> exact (symm hsq)

theorem diagPairQ_trace : diagPairQ.trace = 1 := by
  rw [diagPairQ_eq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    bellPairQ_trace, bellMinusPairQ_trace]
  norm_num

/-- Slot-wise products commute with slot-wise scalar multiplication. -/
theorem slotProd_smul {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (c : Fin n → ℝ) (A : Fin n → CMatrix α) :
    slotProd (fun i => (c i : ℂ) • A i) = ((∏ i, c i : ℝ) : ℂ) • slotProd A := by
  ext s t
  simp only [slotProd_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Complex.ofReal_prod]

/-- A slot-wise product of sums is the sum over all choices of summand. -/
theorem slotProd_sum {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    {ι : Type} [Fintype ι] (A : Fin n → ι → CMatrix α) :
    slotProd (fun i => ∑ r, A i r) = ∑ r : Fin n → ι, slotProd (fun i => A i (r i)) := by
  ext s t
  simp only [slotProd_apply, Matrix.sum_apply]
  exact Fintype.prod_sum (fun (i : Fin n) (r : ι) => A i r (s i) (t i))

/-- A slot-wise product of nonnegative combinations of rank-one matrices is
positive semidefinite. -/
theorem slotProd_posSemidef_of_rankOne {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    {ι : Type} [Fintype ι] (A : Fin n → CMatrix α) (c : Fin n → ι → ℝ)
    (v : Fin n → ι → α → ℂ)
    (hc : ∀ i r, 0 ≤ c i r)
    (hA : ∀ i, A i = ∑ r : ι, (c i r : ℂ) • rankOneMatrix (v i r)) :
    (slotProd A).PosSemidef := by
  have hsum : slotProd A = ∑ r : Fin n → ι,
      ((∏ i, c i (r i) : ℝ) : ℂ) •
        rankOneMatrix (fun s : Fin n → α => ∏ i, v i (r i) (s i)) := by
    have hA' : A = fun i => ∑ r : ι, (c i r : ℂ) • rankOneMatrix (v i r) := funext hA
    rw [hA', slotProd_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [slotProd_smul, slotProd_rankOne]
  rw [hsum]
  apply Matrix.posSemidef_sum
  intro r _
  have hsmul : ((∏ i, c i (r i) : ℝ) : ℂ) •
        rankOneMatrix (fun s : Fin n → α => ∏ i, v i (r i) (s i)) =
      (∏ i, c i (r i)) • rankOneMatrix (fun s : Fin n → α => ∏ i, v i (r i) (s i)) :=
    real_smul_cMatrix _ _
  rw [hsmul]
  exact (rankOneMatrix_pos _).smul (Finset.prod_nonneg fun i _ => hc i (r i))

/-- The target state of a flag sector. -/
def sectorTarget {n : ℕ} (y : Fin n → Fin 2) : CMatrix (Fin n → Fin 3) :=
  slotProd (fun i => if y i = 1 then bellPairQ else pair22Q)

/-- The output state of a flag sector with Bell pairs on `S`. -/
def sectorOutput {n : ℕ} (y : Fin n → Fin 2) (S : Finset (Fin n)) :
    CMatrix (Fin n → Fin 3) :=
  slotProd (fun i => if y i = 0 then pair22Q else if i ∈ S then bellPairQ else diagPairQ)

/-- The active positions of a flag string. -/
def activePositions {n : ℕ} (y : Fin n → Fin 2) : Finset (Fin n) :=
  Finset.univ.filter fun i => y i = 1

private theorem rankOneMatrix_ite {α : Type} [Fintype α] [DecidableEq α]
    (P : Prop) [Decidable P] (v w : α → ℂ) :
    (if P then rankOneMatrix v else rankOneMatrix w) = rankOneMatrix (if P then v else w) := by
  split_ifs <;> rfl

theorem sectorTarget_posSemidef {n : ℕ} (y : Fin n → Fin 2) :
    (sectorTarget y).PosSemidef := by
  unfold sectorTarget
  simp_rw [bellPairQ, pair22Q, rankOneMatrix_ite]
  rw [slotProd_rankOne]
  exact rankOneMatrix_pos _

theorem sectorTarget_trace {n : ℕ} (y : Fin n → Fin 2) :
    (sectorTarget y).trace = 1 := by
  unfold sectorTarget
  rw [trace_slotProd]
  simp_rw [apply_ite Matrix.trace, bellPairQ_trace, pair22Q_trace, ite_self]
  simp

theorem sectorOutput_posSemidef {n : ℕ} (y : Fin n → Fin 2) (S : Finset (Fin n)) :
    (sectorOutput y S).PosSemidef := by
  unfold sectorOutput
  apply slotProd_posSemidef_of_rankOne _
    (fun i => if y i = 0 then ![1, 0] else if i ∈ S then ![1, 0] else ![(1 / 2 : ℝ), 1 / 2])
    (fun i => ![if y i = 0 then amp22Q else bellAmpQ,
      if y i = 0 then amp22Q else if i ∈ S then bellAmpQ else bellMinusAmpQ])
  · intro i r
    fin_cases r <;> by_cases hy : y i = 0 <;> by_cases hS : i ∈ S <;> simp [hy, hS]
  · intro i
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hy : y i = 0
    · simp only [hy, ↓reduceIte]
      simp [pair22Q]
    · by_cases hS : i ∈ S
      · simp only [hy, hS, ↓reduceIte]
        simp [bellPairQ]
      · simp only [hy, hS, ↓reduceIte]
        rw [diagPairQ_eq]
        simp [bellPairQ, bellMinusPairQ, Complex.ofReal_ofNat]

theorem sectorOutput_trace {n : ℕ} (y : Fin n → Fin 2) (S : Finset (Fin n)) :
    (sectorOutput y S).trace = 1 := by
  unfold sectorOutput
  rw [trace_slotProd]
  simp_rw [apply_ite Matrix.trace, bellPairQ_trace, pair22Q_trace, diagPairQ_trace, ite_self]
  simp

/-- The qutrit level of a bit. -/
def bitQ (c : Fin 2) : Fin 3 := if c = 0 then 0 else 1

@[simp] theorem bitQ_zero : bitQ 0 = 0 := rfl

@[simp] theorem bitQ_one : bitQ 1 = 1 := rfl

private theorem sum_bitQ_rankOne (u v : Fin 3) :
    (∑ c : Fin 2, rankOneMatrix (fun s : Fin 3 => if s = bitQ c then 1 else 0) u v) =
      (2 : ℂ) * diagPairQ u v := by
  simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    rankOneMatrix_apply, diagPairQ]
  fin_cases u <;> fin_cases v <;> simp [bitQ, Fin.ext_iff]

private theorem sum_slotProd_randomBits_aux {n : ℕ} (y : Fin n → Fin 2) (S : Finset (Fin n))
    (s t : Fin n → Fin 3) :
    (∑ z : Fin n → Fin 2, ∏ i, (if y i = 0 then pair22Q else if i ∈ S then bellPairQ
        else rankOneMatrix (fun u : Fin 3 => if u = bitQ (z i) then 1 else 0)) (s i) (t i)) =
      ∏ i, (2 : ℂ) * (if y i = 0 then pair22Q else if i ∈ S then bellPairQ else diagPairQ)
        (s i) (t i) := by
  have hslot : ∀ i, (∑ c : Fin 2, (if y i = 0 then pair22Q else if i ∈ S then bellPairQ
        else rankOneMatrix (fun u : Fin 3 => if u = bitQ c then 1 else 0)) (s i) (t i)) =
      (2 : ℂ) * (if y i = 0 then pair22Q else if i ∈ S then bellPairQ else diagPairQ)
        (s i) (t i) := by
    intro i
    by_cases hy : y i = 0
    · simp [hy]
    · by_cases hS : i ∈ S
      · simp [hy, hS]
      · simp only [hy, hS, ↓reduceIte]
        exact sum_bitQ_rankOne (s i) (t i)
  have h := (Fintype.prod_sum (fun (i : Fin n) (c : Fin 2) =>
    (if y i = 0 then pair22Q else if i ∈ S then bellPairQ
      else rankOneMatrix (fun u : Fin 3 => if u = bitQ c then 1 else 0)) (s i) (t i))).symm
  rw [h]
  simp_rw [hslot]

/-- Averaging the output sector state over uniformly random product bits gives
the diagonal product state. -/
theorem sum_slotProd_randomBits {n : ℕ} (y : Fin n → Fin 2) (S : Finset (Fin n)) :
    (∑ z : Fin n → Fin 2,
      ((2 : ℝ)⁻¹ ^ n : ℂ) • slotProd (fun i =>
        if y i = 0 then pair22Q
        else if i ∈ S then bellPairQ
        else rankOneMatrix (fun s : Fin 3 => if s = bitQ (z i) then 1 else 0))) =
      sectorOutput y S := by
  ext s t
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, slotProd_apply, sectorOutput]
  rw [← Finset.mul_sum, sum_slotProd_randomBits_aux y S s t]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]

/-- The `T`-summand in the expansion of an output sector state. -/
def sectorTerm {n : ℕ} (y : Fin n → Fin 2) (S T : Finset (Fin n)) :
    CMatrix (Fin n → Fin 3) :=
  slotProd (fun i => if i ∈ T then (1 / 2 : ℂ) • bellMinusPairQ
    else if i ∈ activePositions y \ S then (1 / 2 : ℂ) • bellPairQ
    else if y i = 1 then bellPairQ else pair22Q)

private theorem prod_ite_mem_eq {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (f g : ι → ℂ) :
    (∏ i : ι, (if i ∈ T then f i else g i)) = (∏ i ∈ T, f i) * (∏ i ∈ Finset.univ \ T, g i) := by
  rw [Finset.prod_ite]
  have h1 : (Finset.univ.filter fun i : ι => i ∈ T) = T := by
    ext i
    simp
  have h2 : (Finset.univ.filter fun i : ι => i ∉ T) = Finset.univ \ T := by
    ext i
    simp
  rw [h1, h2]

/-- Expanding an output sector state over the subsets of its product
positions. -/
theorem sectorOutput_eq_sum_sectorTerm {n : ℕ} (y : Fin n → Fin 2) (S : Finset (Fin n)) :
    sectorOutput y S = ∑ T ∈ (activePositions y \ S).powerset, sectorTerm y S T := by
  let P := activePositions y \ S
  let f : Fin n → CMatrix (Fin 3) := fun i =>
    if i ∈ P then (1 / 2 : ℂ) • bellPairQ else if y i = 1 then bellPairQ else pair22Q
  let g : Fin n → CMatrix (Fin 3) := fun i => if i ∈ P then (1 / 2 : ℂ) • bellMinusPairQ else 0
  have hsplit : ∀ i, (if y i = 0 then pair22Q else if i ∈ S then bellPairQ else diagPairQ) =
      f i + g i := by
    intro i
    by_cases hy0 : y i = 0
    · have hy1 : y i ≠ 1 := by
        rw [hy0]
        decide
      have hP : i ∉ P := by
        simp [P, activePositions, hy1]
      simp [f, g, hy0, hP]
    · have hy1 : y i = 1 := by
        obtain h | h := Fin.exists_fin_two.mp ⟨y i, rfl⟩
        · exact absurd h hy0
        · exact h
      by_cases hS' : i ∈ S
      · have hP : i ∉ P := by
          simp [P, hS']
        simp [f, g, hy1, hS', hP]
      · have hP : i ∈ P := by
          simp [P, activePositions, hy1, hS']
        simp [f, g, hy1, hS', hP, diagPairQ_eq]
  have hterm : ∀ (s t : Fin n → Fin 3) (T : Finset (Fin n)),
      (∏ i ∈ T, g i (s i) (t i)) * (∏ i ∈ Finset.univ \ T, f i (s i) (t i)) =
        slotProd (fun i => if i ∈ T then g i else f i) s t := by
    intro s t T
    simp only [slotProd_apply]
    have happ : ∀ i, (if i ∈ T then g i else f i) (s i) (t i) =
        if i ∈ T then g i (s i) (t i) else f i (s i) (t i) := fun i => by
      split_ifs <;> rfl
    simp_rw [happ]
    exact (prod_ite_mem_eq T (fun i => g i (s i) (t i)) (fun i => f i (s i) (t i))).symm
  have hzero : ∀ (s t : Fin n → Fin 3) (T : Finset (Fin n)), T ∈
      (Finset.univ : Finset (Fin n)).powerset → T ∉ P.powerset →
      slotProd (fun i => if i ∈ T then g i else f i) s t = 0 := by
    intro s t T _ hnot
    have hnotsub : ¬ T ⊆ P := by
      simpa [Finset.mem_powerset] using hnot
    obtain ⟨i, hi, hP⟩ := Finset.not_subset.mp hnotsub
    simp only [slotProd_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hP, hi])
  ext s t
  simp only [sectorOutput, slotProd_apply, Matrix.sum_apply]
  simp_rw [hsplit]
  simp only [Matrix.add_apply]
  have hcomm : (∏ i, (f i (s i) (t i) + g i (s i) (t i))) =
      ∏ i, (g i (s i) (t i) + f i (s i) (t i)) :=
    Finset.prod_congr rfl fun i _ => add_comm _ _
  rw [hcomm, Finset.prod_add]
  simp_rw [hterm s t]
  rw [← Finset.sum_subset (Finset.powerset_mono.mpr (Finset.subset_univ P)) (hzero s t)]
  apply Finset.sum_congr rfl
  intro T hT
  have hT' : T ⊆ P := Finset.mem_powerset.mp hT
  simp only [sectorTerm, slotProd_apply]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ T
  · simp [g, f, hi, hT' hi]
  · simp only [g, f, hi, ↓reduceIte]
    rfl

/-- For a subset of the product positions, the corresponding summand is a
nonnegative multiple of a rank-one state. -/
theorem sectorTerm_eq_smul {n : ℕ} (y : Fin n → Fin 2) (S T : Finset (Fin n))
    (hT : T ⊆ activePositions y \ S) :
    sectorTerm y S T = (((2 : ℝ)⁻¹ ^ (activePositions y \ S).card : ℝ) : ℂ) •
      slotProd (fun i => if i ∈ T then bellMinusPairQ else if y i = 1 then bellPairQ else pair22Q) := by
  let P := activePositions y \ S
  let c : Fin n → ℝ := fun i => if i ∈ P then (2 : ℝ)⁻¹ else 1
  let τ : Fin n → CMatrix (Fin 3) := fun i =>
    if i ∈ T then bellMinusPairQ else if y i = 1 then bellPairQ else pair22Q
  have hfac : (fun i => if i ∈ T then (1 / 2 : ℂ) • bellMinusPairQ
      else if i ∈ P then (1 / 2 : ℂ) • bellPairQ else if y i = 1 then bellPairQ else pair22Q) =
      fun i => (c i : ℂ) • τ i := by
    funext i
    by_cases hi : i ∈ T
    · have hP : i ∈ P := hT hi
      simp [c, τ, hi, hP]
    · by_cases hP : i ∈ P
      · have hy1 : y i = 1 := by
          simp only [P, activePositions, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
            true_and] at hP
          exact hP.1
        simp [c, τ, hi, hP, hy1]
      · simp [c, τ, hi, hP]
  have hc : (∏ i, c i) = (2 : ℝ)⁻¹ ^ P.card := by
    simp only [c]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  change slotProd (fun i => if i ∈ T then (1 / 2 : ℂ) • bellMinusPairQ
      else if i ∈ P then (1 / 2 : ℂ) • bellPairQ else if y i = 1 then bellPairQ else pair22Q) =
    (((2 : ℝ)⁻¹ ^ P.card : ℝ) : ℂ) • slotProd τ
  rw [hfac, slotProd_smul, hc]

theorem sectorTerm_posSemidef {n : ℕ} (y : Fin n → Fin 2) (S T : Finset (Fin n))
    (hT : T ⊆ activePositions y \ S) : (sectorTerm y S T).PosSemidef := by
  rw [sectorTerm_eq_smul y S T hT, ← real_smul_cMatrix]
  have hpos : (slotProd (fun i => if i ∈ T then bellMinusPairQ
      else if y i = 1 then bellPairQ else pair22Q)).PosSemidef := by
    simp_rw [bellMinusPairQ, bellPairQ, pair22Q, rankOneMatrix_ite]
    rw [slotProd_rankOne]
    exact rankOneMatrix_pos _
  exact hpos.smul (by positivity)

theorem sectorTerm_trace {n : ℕ} (y : Fin n → Fin 2) (S T : Finset (Fin n))
    (hT : T ⊆ activePositions y \ S) :
    (sectorTerm y S T).trace = (((2 : ℝ)⁻¹ ^ (activePositions y \ S).card : ℝ) : ℂ) := by
  rw [sectorTerm_eq_smul y S T hT, Matrix.trace_smul, trace_slotProd]
  simp_rw [apply_ite Matrix.trace, bellMinusPairQ_trace, bellPairQ_trace, pair22Q_trace,
    ite_self]
  simp

/-- The number of product positions of a sector is the negative logarithm of
its gain. -/
theorem half_pow_card_sdiff_eq_gain {n : ℕ} (j b : ℕ) (y : Fin n → Fin 2) (S : Finset (Fin n))
    (hS : S ⊆ activePositions y) (hcard : S.card = min (j + b) (bellFlagCount y)) :
    (2 : ℝ)⁻¹ ^ (activePositions y \ S).card = Decoupling.Flagged.gain j b (bellFlagCount y) := by
  have hcardP : (activePositions y \ S).card = bellFlagCount y - min (j + b) (bellFlagCount y) := by
    rw [Finset.card_sdiff_of_subset hS, hcard]
    rfl
  rw [hcardP]
  by_cases h : bellFlagCount y ≤ j + b
  · rw [min_eq_right h, Nat.sub_self, pow_zero]
    exact (Decoupling.Flagged.gain_eq_one_of_le h).symm
  · rw [min_eq_left (le_of_not_ge h)]
    unfold Decoupling.Flagged.gain
    have hz : ((j : ℤ) + (b : ℤ) - (bellFlagCount y : ℤ)) =
        -((bellFlagCount y - (j + b) : ℕ) : ℤ) := by omega
    rw [hz, min_eq_right (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))]
    rw [zpow_neg, zpow_natCast, ← inv_pow]

/-- The output sector state exceeds the gain times the target sector state by a
positive operator whose trace is one minus the gain. -/
theorem sectorOutput_sub_gain_sectorTarget {n : ℕ} (j b : ℕ) (y : Fin n → Fin 2)
    (S : Finset (Fin n)) (hS : S ⊆ activePositions y)
    (hcard : S.card = min (j + b) (bellFlagCount y)) :
    (sectorOutput y S -
        Decoupling.Flagged.gain j b (bellFlagCount y) • sectorTarget y).PosSemidef ∧
      (sectorOutput y S -
        Decoupling.Flagged.gain j b (bellFlagCount y) • sectorTarget y).trace.re =
        1 - Decoupling.Flagged.gain j b (bellFlagCount y) := by
  let P := activePositions y \ S
  have hgain := half_pow_card_sdiff_eq_gain j b y S hS hcard
  have h0 : sectorTerm y S ∅ = (((2 : ℝ)⁻¹ ^ P.card : ℝ) : ℂ) • sectorTarget y :=
    sectorTerm_eq_smul y S ∅ (Finset.empty_subset _)
  have hsmul : Decoupling.Flagged.gain j b (bellFlagCount y) • sectorTarget y =
      (((2 : ℝ)⁻¹ ^ P.card : ℝ) : ℂ) • sectorTarget y := by
    rw [hgain, real_smul_cMatrix]
  have hexp : sectorOutput y S - Decoupling.Flagged.gain j b (bellFlagCount y) • sectorTarget y =
      ∑ T ∈ P.powerset.erase ∅, sectorTerm y S T := by
    rw [sectorOutput_eq_sum_sectorTerm y S, hsmul,
      ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset P), h0]
    abel
  have hsub : ∀ T ∈ P.powerset.erase ∅, T ⊆ P :=
    fun T hT => Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)
  constructor
  · rw [hexp]
    exact Matrix.posSemidef_sum _ fun T hT => sectorTerm_posSemidef y S T (hsub T hT)
  · rw [hexp, Matrix.trace_sum, Complex.re_sum]
    have htr : ∀ T ∈ P.powerset.erase ∅, ((sectorTerm y S T).trace).re =
        (2 : ℝ)⁻¹ ^ P.card := by
      intro T hT
      rw [sectorTerm_trace y S T (hsub T hT), Complex.ofReal_re]
    have hcard' : (P.powerset.erase ∅).card = 2 ^ P.card - 1 := by
      rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset P), Finset.card_powerset]
    rw [Finset.sum_congr rfl fun T hT => htr T hT, Finset.sum_const, hcard', nsmul_eq_mul]
    have hcalc : (((2 ^ P.card - 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ P.card) =
        1 - (2 : ℝ)⁻¹ ^ P.card := by
      rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat]
      have h2 : (2 : ℝ) ^ P.card * (2 : ℝ)⁻¹ ^ P.card = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
      linear_combination h2
    exact hcalc.trans (by rw [hgain])

/-- Summing a function of the Bell count over all flag strings groups by
count. -/
theorem sum_eq_sum_count {n : ℕ} {M : Type} [AddCommMonoid M] (g : Fin (n + 1) → M) :
    (∑ y : Fin n → Fin 2, g (bellFlagCountFin y)) = ∑ k : Fin (n + 1), (n.choose (k : ℕ)) • g k := by
  rw [(Finset.sum_fiberwise Finset.univ bellFlagCountFin
    (fun y : Fin n → Fin 2 => g (bellFlagCountFin y))).symm]
  apply Finset.sum_congr rfl
  intro k _
  have hcongr : (∑ y ∈ Finset.univ with bellFlagCountFin y = k, g (bellFlagCountFin y)) =
      ∑ y ∈ Finset.univ with bellFlagCountFin y = k, g k :=
    Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2]
  rw [hcongr, Finset.sum_const]
  congr 1
  have hfilter : (Finset.univ.filter fun y : Fin n → Fin 2 => bellFlagCountFin y = k) =
      (Finset.univ.filter fun y : Fin n → Fin 2 => bellFlagCount y = (k : ℕ)) := by
    ext y
    simp [Fin.ext_iff, bellFlagCountFin]
  rw [hfilter, card_bitString_count]

/-- Sector error bound: a mixture of output sector states with the conditional
law `q` is within `2 (1 - ∑ k, gain j b k * q k)` of the flagged target. -/
theorem traceNorm_sum_sectorOutput_sub_target_le (p : unitInterval) {n : ℕ} (j b : ℕ)
    (q : Fin (n + 1) → ℝ) (hq : q ∈ Decoupling.Flagged.ProbabilitySimplex n)
    (hcap : ∀ k : Fin (n + 1), Decoupling.Flagged.gain j b k * q k ≤
      Decoupling.Flagged.binomialWeight n (p : ℝ) k)
    (S : (Fin n → Fin 2) → Finset (Fin n))
    (hS : ∀ y, S y ⊆ Finset.univ.filter (fun i => y i = 1))
    (hcard : ∀ y, (S y).card = min (j + b) (bellFlagCount y)) :
    traceNorm
      ((∑ y : Fin n → Fin 2,
        (q (bellFlagCountFin y) / (n.choose (bellFlagCount y) : ℝ)) • sectorOutput y (S y)) -
        ∑ y : Fin n → Fin 2, flaggedWeight p y • sectorTarget y) ≤
      2 * (1 - ∑ k : Fin (n + 1), Decoupling.Flagged.gain j b k * q k) := by
  let a : (Fin n → Fin 2) → ℝ := fun y => q (bellFlagCountFin y) / (n.choose (bellFlagCount y) : ℝ)
  let f : (Fin n → Fin 2) → ℝ := fun y => Decoupling.Flagged.gain j b (bellFlagCount y)
  let D : (Fin n → Fin 2) → CMatrix (Fin n → Fin 3) := fun y =>
    sectorOutput y (S y) - (f y : ℂ) • sectorTarget y
  have hD : ∀ y, (D y).PosSemidef ∧ (D y).trace.re = 1 - f y := fun y =>
    sectorOutput_sub_gain_sectorTarget j b y (S y) (hS y) (hcard y)
  have ha : ∀ y, 0 ≤ a y := fun y => div_nonneg (hq.1 _) (Nat.cast_nonneg _)
  have hchoose : ∀ k : Fin (n + 1), (n.choose (k : ℕ) : ℝ) ≠ 0 := fun k =>
    ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ k.isLt)))
  have hdecomp : (∑ y, a y • sectorOutput y (S y)) - ∑ y, flaggedWeight p y • sectorTarget y =
      (- ∑ y, ((flaggedWeight p y - a y * f y : ℝ) : ℂ) • sectorTarget y) +
        ∑ y, (a y : ℂ) • D y := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, sub_eq_add_neg]
    apply Finset.sum_congr rfl
    intro y _
    simp only [D]
    module
  rw [hdecomp]
  have htri := traceNorm_add_le
    (- ∑ y, ((flaggedWeight p y - a y * f y : ℝ) : ℂ) • sectorTarget y)
    (∑ y, (a y : ℂ) • D y)
  have hneg : traceNorm (- ∑ y, ((flaggedWeight p y - a y * f y : ℝ) : ℂ) • sectorTarget y) =
      traceNorm (∑ y, ((flaggedWeight p y - a y * f y : ℝ) : ℂ) • sectorTarget y) :=
    traceNorm_neg _
  have hc_nonneg : ∀ y, 0 ≤ flaggedWeight p y - a y * f y := by
    intro y
    have hcap_y := hcap (bellFlagCountFin y)
    have hay : a y * f y = Decoupling.Flagged.gain j b (bellFlagCountFin y) *
        q (bellFlagCountFin y) / (n.choose (bellFlagCount y) : ℝ) := by
      simp only [a, f]
      have hk : (bellFlagCountFin y : ℕ) = bellFlagCount y := rfl
      rw [hk]
      ring
    have hw : flaggedWeight p y = Decoupling.Flagged.binomialWeight n (p : ℝ) (bellFlagCountFin y) /
        (n.choose (bellFlagCount y) : ℝ) := by
      rw [flaggedWeight_eq_pow]
      simp only [Decoupling.Flagged.binomialWeight]
      have hk : (bellFlagCountFin y : ℕ) = bellFlagCount y := rfl
      have hne : (n.choose (bellFlagCount y) : ℝ) ≠ 0 := hchoose (bellFlagCountFin y)
      rw [hk, mul_assoc, mul_div_cancel_left₀ _ hne]
    rw [hay, hw]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right hcap_y (Nat.cast_nonneg _))
  have hApos : (∑ y, ((flaggedWeight p y - a y * f y : ℝ) : ℂ) • sectorTarget y).PosSemidef := by
    apply Matrix.posSemidef_sum
    intro y _
    rw [← real_smul_cMatrix]
    exact (sectorTarget_posSemidef y).smul (hc_nonneg y)
  have hBpos : (∑ y, (a y : ℂ) • D y).PosSemidef := by
    apply Matrix.posSemidef_sum
    intro y _
    rw [← real_smul_cMatrix]
    exact (hD y).1.smul (ha y)
  have hA : traceNorm (∑ y, ((flaggedWeight p y - a y * f y : ℝ) : ℂ) • sectorTarget y) =
      ∑ y, (flaggedWeight p y - a y * f y) := by
    rw [traceNorm_posSemidef_eq_trace_re _ hApos, Matrix.trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [Matrix.trace_smul, sectorTarget_trace, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re, mul_one]
  have hB : traceNorm (∑ y, (a y : ℂ) • D y) = ∑ y, a y * (1 - f y) := by
    rw [traceNorm_posSemidef_eq_trace_re _ hBpos, Matrix.trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, (hD y).2]
  have hsum_a : (∑ y, a y) = 1 := by
    have h1 : (∑ y, a y) = ∑ y, q (bellFlagCountFin y) / (n.choose (bellFlagCountFin y : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro y _
      simp only [a]
      rfl
    rw [h1, sum_eq_sum_count (fun k => q k / (n.choose (k : ℕ) : ℝ))]
    have h1 : (∑ k : Fin (n + 1), (n.choose (k : ℕ)) • (q k / (n.choose (k : ℕ) : ℝ))) =
        ∑ k : Fin (n + 1), q k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [nsmul_eq_mul, mul_div_cancel₀ _ (hchoose k)]
    rw [h1, hq.2]
  have hsum_af : (∑ y, a y * f y) =
      ∑ k : Fin (n + 1), Decoupling.Flagged.gain j b k * q k := by
    have h1 : (∑ y, a y * f y) = ∑ y,
        (Decoupling.Flagged.gain j b (bellFlagCountFin y) * q (bellFlagCountFin y)) /
          (n.choose (bellFlagCountFin y : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro y _
      simp only [a, f]
      have hk : (bellFlagCountFin y : ℕ) = bellFlagCount y := rfl
      rw [hk]
      ring
    rw [h1, sum_eq_sum_count
      (fun k => Decoupling.Flagged.gain j b k * q k / (n.choose (k : ℕ) : ℝ))]
    apply Finset.sum_congr rfl
    intro k _
    rw [nsmul_eq_mul, mul_div_cancel₀ _ (hchoose k)]
  have hsum_w : (∑ y, flaggedWeight p y) = 1 := sum_flaggedWeight p n
  rw [hneg, hA, hB] at htri
  have hcalc : (∑ y, (flaggedWeight p y - a y * f y)) + ∑ y, a y * (1 - f y) =
      2 * (1 - ∑ k : Fin (n + 1), Decoupling.Flagged.gain j b k * q k) := by
    have hA' : (∑ y, (flaggedWeight p y - a y * f y)) =
        (∑ y, flaggedWeight p y) - (∑ y, a y * f y) := Finset.sum_sub_distrib _ _
    have hB' : (∑ y, a y * (1 - f y)) = (∑ y, a y) - (∑ y, a y * f y) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [hA', hB', hsum_w, hsum_a, hsum_af]
    ring
  linarith

end

end Decoupling.LOCC
