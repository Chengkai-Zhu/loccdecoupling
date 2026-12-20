import Decoupling.LOCC.FlaggedRays
import Decoupling.LOCC.FlaggedPurification
import Decoupling.LOCC.FlaggedCount
import Decoupling.LOCC.FlaggedInput
import Decoupling.LOCC.Operational

/-!
# Reflection converse for flagged rays

This module proves the converse half of the flagged LOCC theorem. The weight of
the flagged target on `|φ_y⟩` is exactly `flaggedWeight p y`. Every operator in
a Schmidt class has real nonnegative ray weights. For an arbitrary orthonormal
ray family, the unitary reflection test gives a real bound on the full trace
norm. Choosing the rays with a positive target-minus-output deficit turns this
into a sum of positive parts, equivalently twice one minus a sum of minima.

The sector masses of the output are grouped by Bell count, completed to a
probability vector at count zero, and fed to the conditional variational
optimum. This gives a per-output-state trace-norm lower bound at each input
count, an average lower bound for every channel with Schmidt-class outputs,
and finally the operational inequality

`flaggedError n p b ≤ iidOperationalError n b (flaggedQutritState p)`

for arbitrary adaptive multi-round LOCC protocols with a deterministic
Bell-pair cap.
-/

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

variable {n : ℕ}

/-- Real weight of an operator on a ray. -/
def rayWeightRe {S : Type} [Fintype S] [DecidableEq S]
    (u : PureVector S) (X : CMatrix S) : ℝ := (rayWeight u X).re

/-- Ray weights are additive under subtraction. -/
theorem rayWeight_sub {S : Type} [Fintype S] [DecidableEq S]
    (u : PureVector S) (X Y : CMatrix S) :
    rayWeight u (X - Y) = rayWeight u X - rayWeight u Y := by
  unfold rayWeight
  simp only [Matrix.sub_apply, mul_sub, sub_mul]
  calc
    (∑ s, ∑ s', (star (u.amp s) * X s s' * u.amp s' - star (u.amp s) * Y s s' * u.amp s')) =
        ∑ s, ((∑ s', star (u.amp s) * X s s' * u.amp s') -
          ∑ s', star (u.amp s) * Y s s' * u.amp s') :=
      Finset.sum_congr rfl fun s _ => Finset.sum_sub_distrib _ _
    _ = _ := Finset.sum_sub_distrib _ _

/-- The target state's weight on a flagged ray is its independent-string
weight. -/
theorem rayWeight_flaggedTarget (p : unitInterval) (y : Fin n → Fin 2) :
    rayWeight (flaggedPureVector n y)
      ((flaggedQutritState p).tensorPowerBipartite n).matrix =
      ((flaggedWeight p y : ℝ) : ℂ) := by
  classical
  rw [flaggedTensorPowerBipartite_eq_sum]
  have hsmul : (∑ x : Fin n → Fin 2,
      ((p : ℝ) ^ bellFlagCount x * (1 - (p : ℝ)) ^ (n - bellFlagCount x)) •
        (flaggedPureVector n x).state.matrix) =
      ∑ x : Fin n → Fin 2,
        ((((p : ℝ) ^ bellFlagCount x * (1 - (p : ℝ)) ^ (n - bellFlagCount x) : ℝ) : ℂ)) •
          (flaggedPureVector n x).state.matrix :=
    Finset.sum_congr rfl fun x _ => real_smul_cMatrix _ _
  rw [hsmul, rayWeight_sum_smul]
  have hterm : ∀ x : Fin n → Fin 2,
      rayWeight (flaggedPureVector n y) (flaggedPureVector n x).state.matrix =
        if y = x then (1 : ℂ) else 0 := by
    intro x
    rw [rayWeight_state, flaggedPureVector_overlap]
    split_ifs <;> simp
  simp only [← flaggedWeight_eq_pow, hterm]
  simp

/-- Real target weight on a flagged ray. -/
theorem rayWeightRe_flaggedTarget (p : unitInterval) (y : Fin n → Fin 2) :
    rayWeightRe (flaggedPureVector n y)
      ((flaggedQutritState p).tensorPowerBipartite n).matrix = flaggedWeight p y := by
  unfold rayWeightRe
  rw [rayWeight_flaggedTarget]
  exact Complex.ofReal_re _

/-- A Schmidt-class operator has real nonnegative ray weights. -/
theorem rayWeight_schmidtClass_nonneg_real {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {D : ℕ} (u : PureVector (a × b))
    {X : CMatrix (a × b)} (hX : SchmidtClass D X) :
    0 ≤ (rayWeight u X).re ∧ (rayWeight u X).im = 0 := by
  obtain ⟨m, c, v, hc, hv, rfl⟩ := hX
  have hsmul : (∑ i, c i • rankOneMatrix (v i)) =
      ∑ i, ((c i : ℝ) : ℂ) • rankOneMatrix (v i) :=
    Finset.sum_congr rfl fun i _ => real_smul_cMatrix (c i) (rankOneMatrix (v i))
  rw [hsmul, rayWeight_sum_smul]
  simp only [rayWeight_rankOne]
  constructor
  · rw [Complex.re_sum]
    apply Finset.sum_nonneg
    intro i _
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (hc i) (Complex.normSq_nonneg _)
  · rw [Complex.im_sum]
    apply Finset.sum_eq_zero
    intro i _
    simp

/-- Real-valued reflection bound for two states and an orthonormal ray family. -/
theorem two_mul_abs_sum_rayWeightRe_sub_le_traceNorm
    {ι : Type} [Fintype ι] [DecidableEq ι] {S : Type} [Fintype S] [DecidableEq S]
    (u : ι → PureVector S)
    (hu : ∀ i j, (u i).overlap (u j) = if i = j then 1 else 0) (t : Finset ι)
    (X Y : State S)
    (hX : ∀ i, (rayWeight (u i) X.matrix).im = 0)
    (hY : ∀ i, (rayWeight (u i) Y.matrix).im = 0) :
    2 * |∑ i ∈ t, (rayWeightRe (u i) X.matrix - rayWeightRe (u i) Y.matrix)| ≤
      traceNorm (X.matrix - Y.matrix) := by
  have h := traceNorm_ge_abs_trace_sub u hu t (X.matrix - Y.matrix)
  have htrace : (X.matrix - Y.matrix).trace = 0 := by
    rw [Matrix.trace_sub, X.trace_eq_one, Y.trace_eq_one]
    exact sub_self 1
  rw [htrace] at h
  simp only [rayWeight_sub] at h
  have hcoeX : ∀ i, rayWeight (u i) X.matrix = ((rayWeightRe (u i) X.matrix : ℝ) : ℂ) := by
    intro i
    apply Complex.ext
    · rfl
    · exact (hX i).trans (Complex.ofReal_im _).symm
  have hcoeY : ∀ i, rayWeight (u i) Y.matrix = ((rayWeightRe (u i) Y.matrix : ℝ) : ℂ) := by
    intro i
    apply Complex.ext
    · rfl
    · exact (hY i).trans (Complex.ofReal_im _).symm
  simp only [hcoeX, hcoeY, ← Complex.ofReal_sub, ← Complex.ofReal_sum] at h
  rw [show (0 : ℂ) - 2 * ↑(∑ i ∈ t, (rayWeightRe (u i) X.matrix - rayWeightRe (u i) Y.matrix)) =
      ↑(-2 * ∑ i ∈ t, (rayWeightRe (u i) X.matrix - rayWeightRe (u i) Y.matrix)) by simp] at h
  simp only [Complex.abs, Complex.norm_real, Real.norm_eq_abs] at h
  rw [abs_mul] at h
  norm_num at h ⊢
  exact h

/-- Selecting the rays with positive target-minus-output deficit gives a sum of
positive parts below the full trace norm. -/
theorem two_mul_sum_max_sub_rayWeightRe_le_traceNorm
    {ι : Type} [Fintype ι] [DecidableEq ι] {S : Type} [Fintype S] [DecidableEq S]
    (u : ι → PureVector S)
    (hu : ∀ i j, (u i).overlap (u j) = if i = j then 1 else 0)
    (X Y : State S)
    (hX : ∀ i, (rayWeight (u i) X.matrix).im = 0)
    (hY : ∀ i, (rayWeight (u i) Y.matrix).im = 0)
    (w : ι → ℝ) (hwY : ∀ i, rayWeightRe (u i) Y.matrix = w i) :
    2 * ∑ i, max (w i - rayWeightRe (u i) X.matrix) 0 ≤ traceNorm (X.matrix - Y.matrix) := by
  classical
  let t := Finset.univ.filter fun i => 0 < w i - rayWeightRe (u i) X.matrix
  have h := two_mul_abs_sum_rayWeightRe_sub_le_traceNorm u hu t X Y hX hY
  have hpos : (∑ i, max (w i - rayWeightRe (u i) X.matrix) 0) =
      ∑ i ∈ t, (w i - rayWeightRe (u i) X.matrix) := by
    simp only [t, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 < w i - rayWeightRe (u i) X.matrix
    · simp [hi, max_eq_left hi.le]
    · have hi' : w i - rayWeightRe (u i) X.matrix ≤ 0 := le_of_not_gt hi
      simp [hi, max_eq_right hi']
  have hsum : (∑ i ∈ t, (rayWeightRe (u i) X.matrix - rayWeightRe (u i) Y.matrix)) =
      -∑ i, max (w i - rayWeightRe (u i) X.matrix) 0 := by
    rw [hpos]
    calc
      (∑ i ∈ t, (rayWeightRe (u i) X.matrix - rayWeightRe (u i) Y.matrix)) =
          ∑ i ∈ t, (rayWeightRe (u i) X.matrix - w i) :=
        Finset.sum_congr rfl fun i _ => by rw [hwY i]
      _ = ∑ i ∈ t, -(w i - rayWeightRe (u i) X.matrix) :=
        Finset.sum_congr rfl fun i _ => by ring
      _ = -∑ i ∈ t, (w i - rayWeightRe (u i) X.matrix) := Finset.sum_neg_distrib _
  rw [hsum, abs_neg, abs_of_nonneg (Finset.sum_nonneg fun i _ => le_max_right _ _)] at h
  exact h

/-- Pointwise identity between a deficit from a minimum and a positive part. -/
theorem sub_min_eq_max_sub_zero (a b : ℝ) : a - min a b = max (a - b) 0 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]

/-- One minus a sum of minima is a sum of positive deficits when the target
weights sum to one. -/
theorem one_sub_sum_min_eq_sum_max_sub_zero {ι : Type} [Fintype ι]
    (w t : ι → ℝ) (hw : ∑ i, w i = 1) :
    1 - ∑ i, min (w i) (t i) = ∑ i, max (w i - t i) 0 := by
  rw [← hw, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => sub_min_eq_max_sub_zero (w i) (t i)

/-- Reflection converse written with a sum of minima. -/
theorem two_mul_one_sub_sum_min_rayWeight_le_traceNorm
    {ι : Type} [Fintype ι] [DecidableEq ι] {S : Type} [Fintype S] [DecidableEq S]
    (u : ι → PureVector S)
    (hu : ∀ i j, (u i).overlap (u j) = if i = j then 1 else 0)
    (X Y : State S)
    (hX : ∀ i, (rayWeight (u i) X.matrix).im = 0)
    (hY : ∀ i, (rayWeight (u i) Y.matrix).im = 0)
    (w : ι → ℝ) (hw : ∑ i, w i = 1) (hwY : ∀ i, rayWeightRe (u i) Y.matrix = w i) :
    2 * (1 - ∑ i, min (w i) (rayWeightRe (u i) X.matrix)) ≤ traceNorm (X.matrix - Y.matrix) := by
  rw [one_sub_sum_min_eq_sum_max_sub_zero w _ hw]
  exact two_mul_sum_max_sub_rayWeightRe_le_traceNorm u hu X Y hX hY w hwY

/-- Sector masses of a positive state are nonnegative. -/
theorem sectorWeight_state_nonneg (ν : State (QutritString n × QutritString n))
    (y : Fin n → Fin 2) : 0 ≤ sectorWeight y ν.matrix := by
  unfold sectorWeight
  apply Finset.sum_nonneg
  intro s _
  by_cases h : inFlagSector y s
  · rw [ite_eq_left h]
    exact posSemidef_diagonal_re_nonneg ν.pos s
  · rw [ite_eq_right h]

/-- Summing all sectors leaves precisely the diagonal entries on which the two
registers carry the same flag string. -/
theorem sum_sectorWeight (X : CMatrix (QutritString n × QutritString n)) :
    (∑ y : Fin n → Fin 2, sectorWeight y X) =
      ∑ s, if stringFlags s.1 = stringFlags s.2 then (X s s).re else 0 := by
  unfold sectorWeight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : stringFlags s.1 = stringFlags s.2
  · rw [Finset.sum_eq_single (stringFlags s.1)]
    · simp [inFlagSector, h]
    · intro y _ hy
      have hnot : ¬ inFlagSector y s := fun hc => hy hc.1.symm
      rw [ite_eq_right hnot]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro y _
    have hnot : ¬ inFlagSector y s := fun hc => h (hc.1.trans hc.2.symm)
    rw [ite_eq_right hnot]

/-- The sector masses of a state have total mass at most one. -/
theorem sum_sectorWeight_state_le_one (ν : State (QutritString n × QutritString n)) :
    (∑ y : Fin n → Fin 2, sectorWeight y ν.matrix) ≤ 1 := by
  rw [sum_sectorWeight]
  have htr : (∑ s, (ν.matrix s s).re) = 1 := by
    have h := ν.trace_re_eq_one
    rw [Matrix.trace, Complex.re_sum] at h
    exact h
  rw [← htr]
  apply Finset.sum_le_sum
  intro s _
  by_cases h : stringFlags s.1 = stringFlags s.2
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    exact posSemidef_diagonal_re_nonneg ν.pos s

/-- The flagged reflection converse at the individual-ray level. -/
theorem two_mul_one_sub_sum_min_flaggedRayWeight_le (p : unitInterval) {D : ℕ}
    (ν : State (QutritString n × QutritString n)) (hν : SchmidtClass D ν.matrix) :
    2 * (1 - ∑ y : Fin n → Fin 2,
      min (flaggedWeight p y) (rayWeightRe (flaggedPureVector n y) ν.matrix)) ≤
        traceNorm (ν.matrix - ((flaggedQutritState p).tensorPowerBipartite n).matrix) := by
  apply two_mul_one_sub_sum_min_rayWeight_le_traceNorm
    (fun y : Fin n → Fin 2 => flaggedPureVector n y) (flaggedPureVector_overlap n) ν
    ((flaggedQutritState p).tensorPowerBipartite n)
  · intro y
    exact (rayWeight_schmidtClass_nonneg_real (flaggedPureVector n y) hν).2
  · intro y
    rw [rayWeight_flaggedTarget]
    exact Complex.ofReal_im _
  · exact sum_flaggedWeight p n
  · exact rayWeightRe_flaggedTarget p

/-- Output count mass: the sector masses of a state, grouped by Bell count. -/
def sectorCountMass {n : ℕ} (ν : State (QutritString n × QutritString n))
    (k : Fin (n + 1)) : ℝ :=
  ∑ y ∈ Finset.univ with bellFlagCountFin y = k, sectorWeight y ν.matrix

/-- Output count masses are nonnegative. -/
theorem sectorCountMass_nonneg {n : ℕ} (ν : State (QutritString n × QutritString n))
    (k : Fin (n + 1)) : 0 ≤ sectorCountMass ν k :=
  Finset.sum_nonneg fun y _ => sectorWeight_state_nonneg ν y

/-- Output count masses have total mass at most one. -/
theorem sum_sectorCountMass_le_one {n : ℕ} (ν : State (QutritString n × QutritString n)) :
    (∑ k : Fin (n + 1), sectorCountMass ν k) ≤ 1 := by
  have hfib : (∑ k : Fin (n + 1), sectorCountMass ν k) =
      ∑ y : Fin n → Fin 2, sectorWeight y ν.matrix :=
    Finset.sum_fiberwise Finset.univ bellFlagCountFin
      (fun y : Fin n → Fin 2 => sectorWeight y ν.matrix)
  rw [hfib]
  exact sum_sectorWeight_state_le_one ν

/-- Flagged weights on a count fiber sum to the binomial weight. -/
theorem sum_flaggedWeight_fiber (p : unitInterval) (n : ℕ) (k : Fin (n + 1)) :
    (∑ y ∈ Finset.univ with bellFlagCountFin y = k, flaggedWeight p y) =
      Decoupling.Flagged.binomialWeight n (p : ℝ) k := by
  have hconst :
      (∑ y ∈ Finset.univ with bellFlagCountFin y = k, flaggedWeight p y) =
        ∑ y ∈ Finset.univ with bellFlagCountFin y = k,
          ((p : ℝ) ^ (k : ℕ) * (1 - (p : ℝ)) ^ (n - (k : ℕ))) := by
    apply Finset.sum_congr rfl
    intro y hy
    have hcount : bellFlagCount y = (k : ℕ) := congrArg Fin.val (Finset.mem_filter.1 hy).2
    rw [flaggedWeight_eq_pow, hcount]
  have hcard :
      (Finset.univ.filter fun y : Fin n → Fin 2 => bellFlagCountFin y = k).card =
        n.choose (k : ℕ) := by
    have hfilter :
        (Finset.univ.filter fun y : Fin n → Fin 2 => bellFlagCountFin y = k) =
          (Finset.univ.filter fun y : Fin n → Fin 2 => bellFlagCount y = (k : ℕ)) := by
      ext y
      simp [Fin.ext_iff, bellFlagCountFin]
    rw [hfilter, card_bitString_count]
  rw [hconst, Finset.sum_const, hcard]
  simp [Decoupling.Flagged.binomialWeight]
  ring

/-- Complete a sub-probability vector on the output counts by placing the
missing mass at count zero. -/
def completeCountMass {n : ℕ} (q : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun k => if k = 0 then q k + (1 - ∑ l, q l) else q k

/-- The completion dominates the original vector. -/
theorem completeCountMass_ge {n : ℕ} {q : Fin (n + 1) → ℝ} (hq1 : (∑ k, q k) ≤ 1)
    (k : Fin (n + 1)) : q k ≤ completeCountMass q k := by
  unfold completeCountMass
  by_cases hk : k = 0
  · rw [ite_eq_left hk]
    linarith [sub_nonneg.mpr hq1]
  · rw [ite_eq_right hk]

/-- The completion of a nonnegative sub-probability vector is a probability
vector. -/
theorem completeCountMass_mem_probabilitySimplex {n : ℕ} {q : Fin (n + 1) → ℝ}
    (hq0 : ∀ k, 0 ≤ q k) (hq1 : (∑ k, q k) ≤ 1) :
    completeCountMass q ∈ Decoupling.Flagged.ProbabilitySimplex n := by
  constructor
  · intro k
    unfold completeCountMass
    by_cases hk : k = 0
    · rw [ite_eq_left hk]
      exact add_nonneg (hq0 k) (sub_nonneg.mpr hq1)
    · rw [ite_eq_right hk]
      exact hq0 k
  · have hsum : (∑ k : Fin (n + 1), completeCountMass q k) =
        (∑ k, q k) + (1 - ∑ k, q k) := by
      calc
        (∑ k : Fin (n + 1), completeCountMass q k) =
            ∑ k : Fin (n + 1), (q k + if k = 0 then 1 - ∑ l, q l else 0) := by
          apply Finset.sum_congr rfl
          intro k _
          unfold completeCountMass
          split_ifs <;> ring
        _ = (∑ k, q k) + ∑ k : Fin (n + 1), (if k = 0 then 1 - ∑ l, q l else 0) :=
          Finset.sum_add_distrib
        _ = (∑ k, q k) + (1 - ∑ k, q k) := by simp
    rw [hsum]
    ring

/-- The conditional score is monotone in the output law. -/
theorem conditionalScore_mono {n : ℕ} (p : ℝ) (b : ℕ) (j : Fin (n + 1))
    {q q' : Fin (n + 1) → ℝ} (h : ∀ k, q k ≤ q' k) :
    Decoupling.Flagged.conditionalScore n p b j q ≤
      Decoupling.Flagged.conditionalScore n p b j q' := by
  unfold Decoupling.Flagged.conditionalScore
  apply Finset.sum_le_sum
  intro k _
  exact min_le_min_left _ (mul_le_mul_of_nonneg_left (h k)
    (Decoupling.Flagged.gain_pos j b k).le)

/-- For a Schmidt-class output at input count `j`, the ray minima are at most
the optimal conditional score. -/
theorem sum_min_flaggedRayWeight_le_conditionalOptimum (p : unitInterval)
    {n : ℕ} (j : Fin (n + 1)) (b : ℕ)
    (ν : State (QutritString n × QutritString n))
    (hν : SchmidtClass (2 ^ ((j : ℕ) + b)) ν.matrix) :
    (∑ y : Fin n → Fin 2,
      min (flaggedWeight p y) (rayWeightRe (flaggedPureVector n y) ν.matrix)) ≤
      Decoupling.Flagged.conditionalOptimum n (p : ℝ) b j := by
  let q := sectorCountMass ν
  have hA :
      (∑ y : Fin n → Fin 2,
        min (flaggedWeight p y) (rayWeightRe (flaggedPureVector n y) ν.matrix)) ≤
      ∑ y : Fin n → Fin 2, min (flaggedWeight p y)
        (Decoupling.Flagged.gain (j : ℕ) b (bellFlagCount y) * sectorWeight y ν.matrix) := by
    apply Finset.sum_le_sum
    intro y _
    exact min_le_min_left _ (rayWeight_le_gain_of_schmidtClass (j : ℕ) b y hν)
  have hB :
      (∑ y : Fin n → Fin 2, min (flaggedWeight p y)
        (Decoupling.Flagged.gain (j : ℕ) b (bellFlagCount y) * sectorWeight y ν.matrix)) ≤
      Decoupling.Flagged.conditionalScore n (p : ℝ) b j q := by
    unfold Decoupling.Flagged.conditionalScore
    have hfib :
        (∑ y : Fin n → Fin 2, min (flaggedWeight p y)
          (Decoupling.Flagged.gain (j : ℕ) b (bellFlagCount y) * sectorWeight y ν.matrix)) =
        ∑ k : Fin (n + 1), ∑ y ∈ Finset.univ with bellFlagCountFin y = k,
          min (flaggedWeight p y)
            (Decoupling.Flagged.gain (j : ℕ) b (k : ℕ) * sectorWeight y ν.matrix) := by
      calc
        (∑ y : Fin n → Fin 2, min (flaggedWeight p y)
            (Decoupling.Flagged.gain (j : ℕ) b (bellFlagCount y) * sectorWeight y ν.matrix)) =
          ∑ k : Fin (n + 1), ∑ y ∈ Finset.univ with bellFlagCountFin y = k,
              min (flaggedWeight p y)
                (Decoupling.Flagged.gain (j : ℕ) b (bellFlagCount y) *
                  sectorWeight y ν.matrix) :=
          (Finset.sum_fiberwise Finset.univ bellFlagCountFin
            (fun y : Fin n → Fin 2 => min (flaggedWeight p y)
              (Decoupling.Flagged.gain (j : ℕ) b (bellFlagCount y) * sectorWeight y ν.matrix))).symm
        _ = ∑ k : Fin (n + 1), ∑ y ∈ Finset.univ with bellFlagCountFin y = k,
              min (flaggedWeight p y)
                (Decoupling.Flagged.gain (j : ℕ) b (k : ℕ) * sectorWeight y ν.matrix) := by
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro y hy
          have hcount : bellFlagCount y = (k : ℕ) := congrArg Fin.val (Finset.mem_filter.1 hy).2
          rw [hcount]
    rw [hfib]
    apply Finset.sum_le_sum
    intro k _
    have hle1 :
        (∑ y ∈ Finset.univ with bellFlagCountFin y = k,
          min (flaggedWeight p y)
            (Decoupling.Flagged.gain (j : ℕ) b (k : ℕ) * sectorWeight y ν.matrix)) ≤
        ∑ y ∈ Finset.univ with bellFlagCountFin y = k, flaggedWeight p y :=
      Finset.sum_le_sum fun y _ => min_le_left _ _
    have hle2 :
        (∑ y ∈ Finset.univ with bellFlagCountFin y = k,
          min (flaggedWeight p y)
            (Decoupling.Flagged.gain (j : ℕ) b (k : ℕ) * sectorWeight y ν.matrix)) ≤
        ∑ y ∈ Finset.univ with bellFlagCountFin y = k,
          Decoupling.Flagged.gain (j : ℕ) b (k : ℕ) * sectorWeight y ν.matrix :=
      Finset.sum_le_sum fun y _ => min_le_right _ _
    have hs :
        (∑ y ∈ Finset.univ with bellFlagCountFin y = k,
          Decoupling.Flagged.gain (j : ℕ) b (k : ℕ) * sectorWeight y ν.matrix) =
        Decoupling.Flagged.gain (j : ℕ) b (k : ℕ) * q k := by
      rw [← Finset.mul_sum]
      rfl
    rw [sum_flaggedWeight_fiber p n k] at hle1
    rw [hs] at hle2
    exact le_min hle1 hle2
  have hq : completeCountMass q ∈ Decoupling.Flagged.ProbabilitySimplex n :=
    completeCountMass_mem_probabilitySimplex (sectorCountMass_nonneg ν)
      (sum_sectorCountMass_le_one ν)
  exact hA.trans (hB.trans ((conditionalScore_mono (p : ℝ) b j
    (fun k => completeCountMass_ge (sum_sectorCountMass_le_one ν) k)).trans
    (Decoupling.Flagged.le_conditionalOptimum n (p : ℝ) b j hq)))

/-- Per-output-state converse at fixed input count. -/
theorem two_mul_one_sub_conditionalOptimum_le_traceNorm (p : unitInterval)
    {n : ℕ} (j : Fin (n + 1)) (b : ℕ)
    (ν : State (QutritString n × QutritString n))
    (hν : SchmidtClass (2 ^ ((j : ℕ) + b)) ν.matrix) :
    2 * (1 - Decoupling.Flagged.conditionalOptimum n (p : ℝ) b j) ≤
      traceNorm (ν.matrix - ((flaggedQutritState p).tensorPowerBipartite n).matrix) := by
  have h := two_mul_one_sub_sum_min_flaggedRayWeight_le p ν hν
  have h' := sum_min_flaggedRayWeight_le_conditionalOptimum p j b ν hν
  linarith

/-- Any channel whose flagged outputs lie in the Schmidt class `2^(|x|+b)` has
average conditional error at least the flagged variational error. -/
theorem flaggedError_le_flaggedConditionalError (p : unitInterval) (n b : ℕ)
    (R : Channel (QutritString n × QutritString n) (QutritString n × QutritString n))
    (hR : ∀ x : Fin n → Fin 2, SchmidtClass (2 ^ (bellFlagCount x + b))
      ((R.applyState (flaggedPureVector n x).state).matrix)) :
    Decoupling.Flagged.flaggedError n (p : ℝ) b ≤ flaggedConditionalError p n R := by
  have hrhs : flaggedConditionalError p n R =
      ∑ j : Fin (n + 1), ∑ x ∈ Finset.univ with bellFlagCountFin x = j,
        flaggedWeight p x *
          traceNorm ((R.applyState (flaggedPureVector n x).state).matrix -
            ((flaggedQutritState p).tensorPowerBipartite n).matrix) :=
    (Finset.sum_fiberwise Finset.univ bellFlagCountFin
      (fun x : Fin n → Fin 2 => flaggedWeight p x *
        traceNorm ((R.applyState (flaggedPureVector n x).state).matrix -
          ((flaggedQutritState p).tensorPowerBipartite n).matrix))).symm
  rw [hrhs]
  unfold Decoupling.Flagged.flaggedError
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← sum_flaggedWeight_fiber p n j]
  have hlhs :
      2 * ((∑ x ∈ Finset.univ with bellFlagCountFin x = j, flaggedWeight p x) *
        (1 - Decoupling.Flagged.conditionalOptimum n (p : ℝ) b j)) =
      ∑ x ∈ Finset.univ with bellFlagCountFin x = j,
        flaggedWeight p x *
          (2 * (1 - Decoupling.Flagged.conditionalOptimum n (p : ℝ) b j)) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hlhs]
  apply Finset.sum_le_sum
  intro x hx
  have hcount : bellFlagCountFin x = j := (Finset.mem_filter.1 hx).2
  have hx' := two_mul_one_sub_conditionalOptimum_le_traceNorm p (bellFlagCountFin x) b
    (R.applyState (flaggedPureVector n x).state) (hR x)
  have hcj :
      2 * (1 - Decoupling.Flagged.conditionalOptimum n (p : ℝ) b (bellFlagCountFin x)) =
        2 * (1 - Decoupling.Flagged.conditionalOptimum n (p : ℝ) b j) := by
    rw [hcount]
  exact mul_le_mul_of_nonneg_left (hcj ▸ hx') (flaggedWeight_nonneg p x)

/-- Operational converse: the flagged variational error lower-bounds the IID
LOCC operational error with a deterministic Bell-pair cap. -/
theorem flaggedError_le_iidOperationalError (p : unitInterval) (n b : ℕ) :
    Decoupling.Flagged.flaggedError n (p : ℝ) b ≤
      iidOperationalError n b (flaggedQutritState p) := by
  unfold iidOperationalError
  apply le_operationalError
  intro P
  unfold protocolError
  rw [← extensionError_eq_canonicalPurificationError_of_purifies
    (effectiveChannel b P) ((flaggedQutritState p).tensorPowerBipartite n)
    (flaggedPurification p n) (flaggedPurification_purifies p n)]
  calc
    Decoupling.Flagged.flaggedError n (p : ℝ) b
      ≤ flaggedConditionalError p n (effectiveChannel b P) :=
        flaggedError_le_flaggedConditionalError p n b (effectiveChannel b P)
          (effectiveChannel_flagged_schmidtClass b P)
    _ ≤ extensionError (effectiveChannel b P) ((flaggedQutritState p).tensorPowerBipartite n)
          (flaggedPurification p n).state :=
        flaggedConditionalError_le p n (effectiveChannel b P)

end

end Decoupling.LOCC
