import Decoupling.LOCC.SectorStates
import Decoupling.LOCC.FlaggedConverse

/-!
# T4: the two-register (bipartite) sector states

The one-register sector states of `Decoupling.LOCC.SectorStates` are lifted to
the pair of registers through the diagonal isometry `V|u⟩ = |u u⟩`
(`diagIso`); every one-register block is supported on equal levels, so the
bipartite objects are exactly these lifts.
-/

/-!
# The two-register sector states of the flagged model

`SectorStates` works on one register. The flagged model lives on the pair of
registers, and its blocks are the lifts of the one-register blocks along the
diagonal isometry `V|u⟩ = |u u⟩`. This module lifts the sector states to both
registers and proves the trace-norm estimate for the achievability direction:
for a probability law `q` on the output counts with
`gain j b k * q k ≤ binomialWeight n p k`, the mixture of output sector states
with law `q` is within `2 (1 - ∑ k, gain j b k * q k)` of the flagged target.
It also identifies the flagged target in function-label coordinates.
-/

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

/-- The weight `2^(-n)` of each random bit string. -/
def zWeight (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n : ℤ))

/-- Amplitude of the pure state produced for outcome `(y, z)`: Bell pairs on
`S`, `|z_i z_i⟩` on the other slots with flag `1`, `|22⟩` elsewhere. -/
def sectorPureAmp {n : ℕ} (y z : Fin n → Fin 2) (S : Finset (Fin n))
    (s : (Fin n → Fin 3) × (Fin n → Fin 3)) : ℂ :=
  ∏ i, if y i = 0 then flagAmp 0 (s.1 i) (s.2 i)
    else if i ∈ S then flagAmp 1 (s.1 i) (s.2 i)
    else (if s.1 i = bitQ (z i) then 1 else 0) * (if s.2 i = bitQ (z i) then 1 else 0)

/-- The diagonal isometry `V|u⟩ = |u u⟩` from one register to the pair. -/
def diagIso (n : ℕ) : Matrix ((Fin n → Fin 3) × (Fin n → Fin 3)) (Fin n → Fin 3) ℂ :=
  Matrix.of fun q u => if q.1 = u ∧ q.2 = u then 1 else 0

/-- Lift of a one-register operator to the pair of registers: `V O V†`. -/
def lift2 (n : ℕ) (O : CMatrix (Fin n → Fin 3)) :
    CMatrix ((Fin n → Fin 3) × (Fin n → Fin 3)) :=
  diagIso n * O * (diagIso n).conjTranspose

/-- T4a -/
theorem diagIso_conjTranspose_mul (n : ℕ) : (diagIso n).conjTranspose * diagIso n = 1 := by
  ext u u'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, diagIso, Matrix.of_apply, apply_ite,
    star_zero, star_one, Matrix.one_apply]
  by_cases h : u = u'
  · subst h
    rw [Finset.sum_eq_single (u, u)]
    · simp
    · intro q _ hq
      have hne : ¬ (q.1 = u ∧ q.2 = u) := fun hc => hq (Prod.ext hc.1 hc.2)
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro q _
    by_cases hq1 : q.1 = u
    · have hq2 : q.1 ≠ u' := fun hc => h (hq1.symm.trans hc)
      simp [hq2]
    · simp [hq1]

/-- T4b -/
theorem lift2_apply {n : ℕ} (O : CMatrix (Fin n → Fin 3)) (s t s' t' : Fin n → Fin 3) :
    lift2 n O (s, t) (s', t') = if s = t ∧ s' = t' then O s s' else 0 := by
  have h1 : ∀ u : Fin n → Fin 3, (diagIso n * O) (s, t) u = if s = t then O s u else 0 := by
    intro u
    simp only [Matrix.mul_apply, diagIso, Matrix.of_apply]
    rw [Finset.sum_eq_single s]
    · by_cases h : s = t
      · simp [h]
      · have hts : t ≠ s := fun hc => h hc.symm
        simp [h, hts]
    · intro v _ hv
      have hsv : s ≠ v := fun hc => hv hc.symm
      simp [hsv]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  show (∑ u, (diagIso n * O) (s, t) u * star (diagIso n (s', t') u)) = _
  rw [Finset.sum_eq_single s']
  · rw [h1]
    simp only [diagIso, Matrix.of_apply]
    by_cases h : s = t
    · by_cases h' : s' = t'
      · simp [h, h']
      · have h't : t' ≠ s' := fun hc => h' hc.symm
        simp [h, h', h't]
    · simp [h]
  · intro u _ hu
    rw [h1]
    have hs'u : s' ≠ u := fun hc => hu hc.symm
    simp [diagIso, hs'u]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- T4c -/
theorem lift2_posSemidef {n : ℕ} {O : CMatrix (Fin n → Fin 3)} (hO : O.PosSemidef) :
    (lift2 n O).PosSemidef :=
  hO.mul_mul_conjTranspose_same (diagIso n)

/-- T4d -/
theorem lift2_trace {n : ℕ} (O : CMatrix (Fin n → Fin 3)) : (lift2 n O).trace = O.trace := by
  rw [lift2, Matrix.trace_mul_comm (diagIso n * O) (diagIso n).conjTranspose,
    ← Matrix.mul_assoc, diagIso_conjTranspose_mul, one_mul]

/-- T4e: linearity of the lift. -/
theorem lift2_sum {n : ℕ} {ι : Type} [Fintype ι] (f : ι → CMatrix (Fin n → Fin 3)) :
    lift2 n (∑ i, f i) = ∑ i, lift2 n (f i) := by
  simp only [lift2, Matrix.mul_sum, Matrix.sum_mul]

theorem lift2_smul {n : ℕ} (r : ℂ) (O : CMatrix (Fin n → Fin 3)) :
    lift2 n (r • O) = r • lift2 n O := by
  simp only [lift2, Matrix.mul_smul, Matrix.smul_mul]

/-- Target state of the flag sector `y` on both registers. -/
def sectorTarget2 (n : ℕ) (y : Fin n → Fin 2) :
    CMatrix ((Fin n → Fin 3) × (Fin n → Fin 3)) :=
  lift2 n (sectorTarget y)

/-- Output state of the flag sector `y` on both registers. -/
def sectorOutput2 (n : ℕ) (y : Fin n → Fin 2) (S : Finset (Fin n)) :
    CMatrix ((Fin n → Fin 3) × (Fin n → Fin 3)) :=
  lift2 n (sectorOutput y S)

/-- Moving a condition into the amplitude of a rank-one matrix. -/
private theorem rankOneMatrix_ite' {α : Type} [Fintype α] [DecidableEq α]
    (P : Prop) [Decidable P] (v w : α → ℂ) :
    (if P then rankOneMatrix v else rankOneMatrix w) = rankOneMatrix (if P then v else w) := by
  split_ifs <;> rfl

/-- On the diagonal, the flag-`0` amplitude is the `|22⟩` amplitude. -/
private theorem flagAmp_zero_self (a : Fin 3) : flagAmp 0 a a = amp22Q a := by
  fin_cases a <;> simp [flagAmp, amp22Q, Fin.ext_iff]

/-- On the diagonal, the flag-`1` amplitude is the Bell amplitude. -/
private theorem flagAmp_one_self (a : Fin 3) : flagAmp 1 a a = bellAmpQ a := by
  fin_cases a <;> simp [flagAmp, bellAmpQ, Fin.ext_iff]

/-- The amplitude of the pure state of the outcome `(y, z)` is supported on
equal strings, where it is the one-register amplitude. -/
private theorem sectorPureAmp_apply {n : ℕ} (y z : Fin n → Fin 2) (S : Finset (Fin n))
    (s t : Fin n → Fin 3) :
    sectorPureAmp y z S (s, t) =
      (if s = t then ∏ i, if y i = 0 then amp22Q (s i)
        else if i ∈ S then bellAmpQ (s i) else (if s i = bitQ (z i) then 1 else 0) else 0) := by
  by_cases h : s = t
  · subst h
    rw [ite_eq_left rfl]
    unfold sectorPureAmp
    apply Finset.prod_congr rfl
    intro i _
    by_cases hy : y i = 0
    · simp only [hy, ↓reduceIte]
      exact flagAmp_zero_self (s i)
    · by_cases hS : i ∈ S
      · simp only [hy, hS, ↓reduceIte]
        exact flagAmp_one_self (s i)
      · simp only [hy, hS, ↓reduceIte]
        by_cases hz : s i = bitQ (z i)
        · simp [hz]
        · simp [hz]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    unfold sectorPureAmp
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases hy : y i = 0
    · simp only [hy, ↓reduceIte]
      simp [flagAmp, hi]
    · by_cases hS : i ∈ S
      · simp only [hy, hS, ↓reduceIte]
        simp [flagAmp, hi]
      · simp only [hy, hS, ↓reduceIte]
        by_cases hz : s i = bitQ (z i)
        · have ht : t i ≠ bitQ (z i) := fun hc => hi (hz.trans hc.symm)
          simp [hz, ht]
        · simp [hz]

/-- The lift of the one-register pure state of the random bits `z` is the pure
state of the outcome `(y, z)`. -/
private theorem lift2_slotProd_rankOne {n : ℕ} (y z : Fin n → Fin 2) (S : Finset (Fin n)) :
    lift2 n (slotProd (fun i => if y i = 0 then pair22Q else if i ∈ S then bellPairQ
      else rankOneMatrix (fun s : Fin 3 => if s = bitQ (z i) then 1 else 0))) =
      rankOneMatrix (sectorPureAmp y z S) := by
  simp_rw [pair22Q, bellPairQ, rankOneMatrix_ite']
  rw [slotProd_rankOne]
  ext ⟨s, t⟩ ⟨s', t'⟩
  simp only [rankOneMatrix_apply, lift2_apply]
  rw [sectorPureAmp_apply, sectorPureAmp_apply]
  have happ : ∀ (i : Fin n) (u : Fin n → Fin 3),
      (if y i = 0 then amp22Q else if i ∈ S then bellAmpQ
        else fun s : Fin 3 => if s = bitQ (z i) then 1 else 0) (u i) =
        if y i = 0 then amp22Q (u i) else if i ∈ S then bellAmpQ (u i)
          else if u i = bitQ (z i) then 1 else 0 := by
    intro i u
    by_cases hy : y i = 0 <;> by_cases hS : i ∈ S <;> simp [hy, hS]
  simp only [happ]
  by_cases h : s = t <;> by_cases h' : s' = t' <;> simp [h, h']

/-- T4f: the output is the average over the random bit strings of the pure states. -/
theorem sectorOutput2_eq_sum {n : ℕ} (y : Fin n → Fin 2) (S : Finset (Fin n)) :
    (∑ z : Fin n → Fin 2, ((zWeight n : ℝ) : ℂ) • rankOneMatrix (sectorPureAmp y z S)) =
      sectorOutput2 n y S := by
  have hz : ((zWeight n : ℝ) : ℂ) = ((2 : ℝ)⁻¹ ^ n : ℂ) := by
    simp only [zWeight, zpow_neg, zpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow, inv_pow]
  rw [sectorOutput2, ← sum_slotProd_randomBits y S, hz, lift2_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [lift2_smul, lift2_slotProd_rankOne]

/-- T4g -/
theorem sectorTarget2_posSemidef (n : ℕ) (y : Fin n → Fin 2) :
    (sectorTarget2 n y).PosSemidef :=
  lift2_posSemidef (sectorTarget_posSemidef y)

/-- T4h -/
theorem sectorTarget2_trace (n : ℕ) (y : Fin n → Fin 2) : (sectorTarget2 n y).trace = 1 := by
  rw [sectorTarget2, lift2_trace, sectorTarget_trace]

/-- Subtractivity of the lift. -/
private theorem lift2_sub {n : ℕ} (A B : CMatrix (Fin n → Fin 3)) :
    lift2 n (A - B) = lift2 n A - lift2 n B := by
  simp only [lift2, Matrix.mul_sub, Matrix.sub_mul]

/-- T4i -/
theorem sectorOutput2_sub_gain (j b : ℕ) {n : ℕ} (y : Fin n → Fin 2) (S : Finset (Fin n))
    (hS : ∀ i ∈ S, y i = 1) (hcard : S.card = min (j + b) (bellFlagCount y)) :
    (sectorOutput2 n y S - ((Decoupling.Flagged.gain j b (bellFlagCount y) : ℝ) : ℂ) •
        sectorTarget2 n y).PosSemidef ∧
      (sectorOutput2 n y S - ((Decoupling.Flagged.gain j b (bellFlagCount y) : ℝ) : ℂ) •
        sectorTarget2 n y).trace.re = 1 - Decoupling.Flagged.gain j b (bellFlagCount y) := by
  have hsub : S ⊆ activePositions y :=
    fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hS i hi⟩
  obtain ⟨h1, h2⟩ := sectorOutput_sub_gain_sectorTarget j b y S hsub hcard
  have hlift : sectorOutput2 n y S - ((Decoupling.Flagged.gain j b (bellFlagCount y) : ℝ) : ℂ) •
      sectorTarget2 n y = lift2 n (sectorOutput y S -
        Decoupling.Flagged.gain j b (bellFlagCount y) • sectorTarget y) := by
    rw [sectorOutput2, sectorTarget2, lift2_sub, real_smul_cMatrix, lift2_smul]
  rw [hlift]
  exact ⟨lift2_posSemidef h1, by rw [lift2_trace]; exact h2⟩

/-- T4m: mixture bound on both registers. -/
theorem traceNorm_sum_sectorOutput2_sub_target2_le (p : unitInterval) (n j b : ℕ)
    (q : Fin (n + 1) → ℝ) (hq : q ∈ Decoupling.Flagged.ProbabilitySimplex n)
    (hcap : ∀ k : Fin (n + 1), Decoupling.Flagged.gain j b k * q k ≤
      Decoupling.Flagged.binomialWeight n (p : ℝ) k)
    (S : (Fin n → Fin 2) → Finset (Fin n))
    (hS : ∀ y : Fin n → Fin 2, ∀ i ∈ S y, y i = 1)
    (hcard : ∀ y : Fin n → Fin 2, (S y).card = min (j + b) (bellFlagCount y)) :
    traceNorm
      ((∑ y : Fin n → Fin 2,
        ((q (bellFlagCountFin y) / (n.choose (bellFlagCount y) : ℝ) : ℝ) : ℂ) •
          sectorOutput2 n y (S y)) -
        ∑ y : Fin n → Fin 2, ((flaggedWeight p y : ℝ) : ℂ) • sectorTarget2 n y) ≤
      2 * (1 - ∑ k : Fin (n + 1), Decoupling.Flagged.gain j b k * q k) := by
  let a : (Fin n → Fin 2) → ℝ := fun y => q (bellFlagCountFin y) / (n.choose (bellFlagCount y) : ℝ)
  let f : (Fin n → Fin 2) → ℝ := fun y => Decoupling.Flagged.gain j b (bellFlagCount y)
  let D : (Fin n → Fin 2) → CMatrix ((Fin n → Fin 3) × (Fin n → Fin 3)) := fun y =>
    sectorOutput2 n y (S y) - (f y : ℂ) • sectorTarget2 n y
  have hD : ∀ y, (D y).PosSemidef ∧ (D y).trace.re = 1 - f y := fun y =>
    sectorOutput2_sub_gain j b y (S y) (hS y) (hcard y)
  have ha : ∀ y, 0 ≤ a y := fun y => div_nonneg (hq.1 _) (Nat.cast_nonneg _)
  have hchoose : ∀ k : Fin (n + 1), (n.choose (k : ℕ) : ℝ) ≠ 0 := fun k =>
    ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ k.isLt)))
  have hdecomp : (∑ y, ((a y : ℝ) : ℂ) • sectorOutput2 n y (S y)) -
        ∑ y, ((flaggedWeight p y : ℝ) : ℂ) • sectorTarget2 n y =
      (- ∑ y, ((flaggedWeight p y - a y * f y : ℝ) : ℂ) • sectorTarget2 n y) +
        ∑ y, (a y : ℂ) • D y := by
    have hterm : ∀ y : Fin n → Fin 2,
        ((a y : ℝ) : ℂ) • sectorOutput2 n y (S y) -
          ((flaggedWeight p y : ℝ) : ℂ) • sectorTarget2 n y =
        -(((flaggedWeight p y - a y * f y : ℝ) : ℂ) • sectorTarget2 n y) +
          (a y : ℂ) • D y := by
      intro y
      simp only [D]
      rw [Complex.ofReal_sub, Complex.ofReal_mul]
      module
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => hterm y
  rw [hdecomp]
  have htri := traceNorm_add_le
    (- ∑ y, ((flaggedWeight p y - a y * f y : ℝ) : ℂ) • sectorTarget2 n y)
    (∑ y, (a y : ℂ) • D y)
  have hneg : traceNorm (- ∑ y, ((flaggedWeight p y - a y * f y : ℝ) : ℂ) • sectorTarget2 n y) =
      traceNorm (∑ y, ((flaggedWeight p y - a y * f y : ℝ) : ℂ) • sectorTarget2 n y) :=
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
  have hApos : (∑ y, ((flaggedWeight p y - a y * f y : ℝ) : ℂ) • sectorTarget2 n y).PosSemidef := by
    apply Matrix.posSemidef_sum
    intro y _
    rw [← real_smul_cMatrix]
    exact (sectorTarget2_posSemidef n y).smul (hc_nonneg y)
  have hBpos : (∑ y, (a y : ℂ) • D y).PosSemidef := by
    apply Matrix.posSemidef_sum
    intro y _
    rw [← real_smul_cMatrix]
    exact (hD y).1.smul (ha y)
  have hA : traceNorm (∑ y, ((flaggedWeight p y - a y * f y : ℝ) : ℂ) • sectorTarget2 n y) =
      ∑ y, (flaggedWeight p y - a y * f y) := by
    rw [traceNorm_posSemidef_eq_trace_re _ hApos, Matrix.trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [Matrix.trace_smul, sectorTarget2_trace, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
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

/-- Function-label coordinates of the `n` qutrit pairs. -/
def labelEquiv (n : ℕ) : (QutritString n × QutritString n) ≃ (Fin n → Fin 3) × (Fin n → Fin 3) :=
  (tensorPowerEquiv n).prodCongr (tensorPowerEquiv n)

/-- On the diagonal, the flagged amplitude is the amplitude of the target
sector state. -/
private theorem flagAmp_self_mul_star (b : Fin 2) (a a' : Fin 3) :
    flagAmp b a a * star (flagAmp b a' a') = (if b = 1 then bellPairQ else pair22Q) a a' := by
  rcases (by omega : b = 0 ∨ b = 1) with hb | hb
  · subst hb
    have h01 : ¬ ((0 : Fin 2) = 1) := by decide
    simp only [flagAmp_zero_self, ite_eq_right h01, pair22Q, rankOneMatrix_apply]
  · subst hb
    simp only [flagAmp_one_self, ↓reduceIte, bellPairQ, rankOneMatrix_apply]

/-- The cross matrix of a flagged pure vector, read in function-label
coordinates, is the lifted target sector state. -/
private theorem flaggedPureAmp_sectorTarget {n : ℕ} (y : Fin n → Fin 2)
    (s s' : QutritString n × QutritString n) :
    flaggedPureAmp n y s * star (flaggedPureAmp n y s') =
      (if tensorPowerEquiv n s.1 = tensorPowerEquiv n s.2 ∧
         tensorPowerEquiv n s'.1 = tensorPowerEquiv n s'.2 then
        sectorTarget y (tensorPowerEquiv n s.1) (tensorPowerEquiv n s'.1) else 0) := by
  rw [flaggedPureAmp, flaggedPureAmp, star_prod, ← Finset.prod_mul_distrib]
  by_cases h : tensorPowerEquiv n s.1 = tensorPowerEquiv n s.2 ∧
      tensorPowerEquiv n s'.1 = tensorPowerEquiv n s'.2
  · rw [ite_eq_left h]
    obtain ⟨h1, h2⟩ := h
    rw [h1, h2]
    unfold sectorTarget
    simp only [slotProd_apply]
    exact Finset.prod_congr rfl fun i _ => flagAmp_self_mul_star (y i) _ _
  · rw [ite_eq_right h]
    rcases not_and_or.mp h with h | h
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [flagAmp, hi]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [flagAmp, hi]

/-- T4n: the flagged target in function-label coordinates. -/
theorem flaggedTarget_submatrix (p : unitInterval) (n : ℕ) :
    ((flaggedQutritState p).tensorPowerBipartite n).matrix =
      (∑ y : Fin n → Fin 2, ((flaggedWeight p y : ℝ) : ℂ) • sectorTarget2 n y).submatrix
        (labelEquiv n) (labelEquiv n) := by
  rw [flaggedTensorPowerBipartite_eq_sum]
  have hconv : ∀ x : Fin n → Fin 2,
      ((p : ℝ) ^ bellFlagCount x * (1 - (p : ℝ)) ^ (n - bellFlagCount x)) •
          (flaggedPureVector n x).state.matrix =
        ((flaggedWeight p x : ℝ) : ℂ) • rankOneMatrix (flaggedPureAmp n x) := by
    intro x
    simp only [flaggedWeight_eq_pow, PureVector.state_matrix, flaggedPureVector, real_smul_cMatrix]
  have hlab : ∀ s : QutritString n × QutritString n,
      labelEquiv n s = (tensorPowerEquiv n s.1, tensorPowerEquiv n s.2) := fun _ => rfl
  ext s s'
  simp only [hconv, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply,
    hlab, sectorTarget2, lift2_apply, rankOneMatrix_apply]
  apply Finset.sum_congr rfl
  intro y _
  rw [flaggedPureAmp_sectorTarget y s s']

/-- T4o -/
theorem traceNorm_submatrix_labelEquiv (n : ℕ)
    (A : CMatrix ((Fin n → Fin 3) × (Fin n → Fin 3))) :
    traceNorm (A.submatrix (labelEquiv n) (labelEquiv n)) = traceNorm A :=
  traceNorm_submatrix_equiv (labelEquiv n) A

/-- T4p: `|c_x|^2 = 2^-(|x| + b)` for the normalisation of the flagged input. -/
theorem flaggedBellAmp_norm_sq {n : ℕ} (x : Fin n → Fin 2) (b : ℕ) :
    (((flagCoefficient x : ℝ) : ℂ) *
        ((Real.sqrt (Fintype.card (BellHalf b) : ℝ) : ℝ) : ℂ)⁻¹) *
      star (((flagCoefficient x : ℝ) : ℂ) *
        ((Real.sqrt (Fintype.card (BellHalf b) : ℝ) : ℝ) : ℂ)⁻¹) =
      (2 : ℂ) ^ (-((bellFlagCount x + b : ℕ) : ℤ)) := by
  have hcard : ((Fintype.card (BellHalf b) : ℝ)) = (2 : ℝ) ^ b := by
    show ((Fintype.card (TensorPower (Fin 2) b) : ℝ)) = (2 : ℝ) ^ b
    rw [tensorPower_card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hc : flagCoefficient x ^ 2 = ((2 : ℝ) ^ (bellFlagCount x : ℕ))⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [mul_comm]
    exact flagCoefficient_sq x
  have hsq : Real.sqrt ((2 : ℝ) ^ b) ^ 2 = (2 : ℝ) ^ b :=
    Real.sq_sqrt (pow_nonneg (by norm_num) b)
  have hpow : ((flagCoefficient x * (Real.sqrt ((2 : ℝ) ^ b))⁻¹) ^ 2 : ℝ) =
      (2 : ℝ) ^ (-((bellFlagCount x + b : ℕ) : ℤ)) := by
    rw [mul_pow, inv_pow, hsq, hc, mul_comm, ← mul_inv_rev, ← pow_add, zpow_neg, zpow_natCast]
  have hreal : (((flagCoefficient x : ℝ) : ℂ) * ((Real.sqrt ((2 : ℝ) ^ b) : ℝ) : ℂ)⁻¹) *
      star (((flagCoefficient x : ℝ) : ℂ) * ((Real.sqrt ((2 : ℝ) ^ b) : ℝ) : ℂ)⁻¹) =
      (((flagCoefficient x * (Real.sqrt ((2 : ℝ) ^ b))⁻¹) ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← pow_two]
  rw [hcard, hreal, hpow, Complex.ofReal_zpow, Complex.ofReal_ofNat]

end

end Decoupling.LOCC
