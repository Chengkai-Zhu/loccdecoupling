import Decoupling.LOCC.RayAlgebra
import Decoupling.LOCC.FlaggedPure
import Decoupling.LOCC.SchmidtClass
import Decoupling.LOCC.SchmidtRankOverlap
import Decoupling.Flagged.Basic

/-!
# Overlap bounds for the flagged rays

For a flag string `y` with `k = |y|`, the pure vector `|φ_y⟩` is the maximally
entangled state of its flag sector: its amplitude is `2^(-k/2)` on the diagonal
strings of the sector. For any amplitude `v`, the overlap with `|φ_y⟩` is
`2^(-k/2)` times a diagonal sum of the coefficient matrix of the projected
amplitude. The trace bound for matrices of rank at most `D` therefore gives

`|⟨φ_y|v⟩|² ≤ (D / 2^k) * ‖Π_y v‖²`,

and Cauchy–Schwarz gives `|⟨φ_y|v⟩|² ≤ ‖Π_y v‖²`. For `D = 2^(j+b)` the two
bounds combine into the paper's gain `min {1, 2^(j+b-k)}`. Summing over the
rank-one terms of an operator in the Schmidt class `2^(j+b)` gives the same
bound for the weight of the operator on the ray.
-/

open scoped BigOperators ComplexOrder MatrixOrder

open QIT

namespace Decoupling.LOCC

noncomputable section

variable {n : ℕ}

/-- Real part of `star z * z`. -/
private theorem re_star_mul (z : ℂ) : (star z * z).re = Complex.normSq z := by
  have h := Complex.normSq_eq_conj_mul_self (z := z)
  exact (congrArg Complex.re h).symm.trans (Complex.ofReal_re (Complex.normSq z))

/-- Real part of `z * star z`. -/
private theorem re_mul_star (z : ℂ) : (z * star z).re = Complex.normSq z := by
  rw [mul_comm]
  exact re_star_mul z

/-- Real part of a real multiple. -/
private theorem re_ofReal_mul (r : ℝ) (z : ℂ) : (((r : ℝ) : ℂ) * z).re = r * z.re := by simp

/-- The complex sum of real squared norms, as a sum of `star z * z`. -/
private theorem cast_sum_normSq {ι : Type} [Fintype ι] (f : ι → ℂ) :
    ((∑ i, Complex.normSq (f i) : ℝ) : ℂ) = ∑ i, star (f i) * f i := by
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => Complex.normSq_eq_conj_mul_self

/-- A sum of squared norms is one when the sum of squared norms is one. -/
private theorem sum_norm_sq_eq_one {ι : Type} [Fintype ι] {f : ι → ℂ}
    (h : ((∑ i, Complex.normSq (f i) : ℝ) : ℂ) = 1) : ∑ i, ‖f i‖ ^ 2 = 1 := by
  have hnorm : ((∑ i, ‖f i‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) :=
    calc
      ((∑ i, ‖f i‖ ^ 2 : ℝ) : ℂ) = ∑ i, ((Complex.normSq (f i) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun i _ =>
          congrArg (fun r : ℝ => (r : ℂ)) (Complex.normSq_eq_norm_sq _).symm
      _ = ((∑ i, Complex.normSq (f i) : ℝ) : ℂ) :=
        (Complex.ofReal_sum Finset.univ (fun i => Complex.normSq (f i))).symm
      _ = ((1 : ℝ) : ℂ) := h
  exact Complex.ofReal_inj.mp hnorm

/-- Whether a computational-basis state of the two registers lies in the sector
of the flag string `y`. -/
abbrev inFlagSector (y : Fin n → Fin 2) (s : QutritString n × QutritString n) : Prop :=
  stringFlags s.1 = y ∧ stringFlags s.2 = y

/-- The amplitude of a flagged ray vanishes outside its own sector. -/
theorem flaggedPureAmp_eq_zero_of_not_mem {n : ℕ} {y : Fin n → Fin 2}
    {s : QutritString n × QutritString n} (h : ¬ inFlagSector y s) :
    flaggedPureAmp n y s = 0 := by
  rw [flaggedPureAmp_eq n y s]
  rw [ite_eq_right (t := ((flagCoefficient y : ℝ) : ℂ))
    (fun hc : s.1 = s.2 ∧ stringFlags s.1 = y => h ⟨hc.2, hc.1 ▸ hc.2⟩)]

/-- Projection of an amplitude into the sector. -/
def sectorProject (y : Fin n → Fin 2) (v : QutritString n × QutritString n → ℂ) :
    QutritString n × QutritString n → ℂ :=
  fun s => if inFlagSector y s then v s else 0

/-- The sector projection is the identity inside the sector. -/
theorem sectorProject_of_mem {y : Fin n → Fin 2} {s : QutritString n × QutritString n}
    (h : inFlagSector y s) (v : QutritString n × QutritString n → ℂ) :
    sectorProject y v s = v s := by
  unfold sectorProject
  exact ite_eq_left h

/-- The sector projection vanishes outside the sector. -/
theorem sectorProject_of_not_mem {y : Fin n → Fin 2} {s : QutritString n × QutritString n}
    (h : ¬ inFlagSector y s) (v : QutritString n × QutritString n → ℂ) :
    sectorProject y v s = 0 := by
  unfold sectorProject
  exact ite_eq_right h

/-- Squared norm of the part of an amplitude inside the sector. -/
def sectorNormSq (y : Fin n → Fin 2) (v : QutritString n × QutritString n → ℂ) : ℝ :=
  ∑ s, Complex.normSq (sectorProject y v s)

/-- Overlap `⟨φ_y|v⟩` of an amplitude with the flagged ray `|φ_y⟩`. -/
def flaggedRayOverlap (y : Fin n → Fin 2) (v : QutritString n × QutritString n → ℂ) : ℂ :=
  ∑ s, star (flaggedPureAmp n y s) * v s

/-- Weight of an operator inside the sector, as a real number. -/
def sectorWeight (y : Fin n → Fin 2) (X : CMatrix (QutritString n × QutritString n)) : ℝ :=
  ∑ s, if inFlagSector y s then (X s s).re else 0

/-- The sector norm is the sum of the squared amplitudes inside the sector. -/
theorem sectorNormSq_eq (y : Fin n → Fin 2) (v : QutritString n × QutritString n → ℂ) :
    sectorNormSq y v = ∑ s, if inFlagSector y s then Complex.normSq (v s) else 0 := by
  unfold sectorNormSq
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : inFlagSector y s
  · rw [sectorProject_of_mem h, ite_eq_left h]
  · rw [sectorProject_of_not_mem h, ite_eq_right h]
    simp

/-- Hilbert–Schmidt norm of a coefficient matrix is the squared norm of the
amplitude. -/
theorem hilbertSchmidtSq_schmidtCoeff (v : QutritString n × QutritString n → ℂ) :
    hilbertSchmidtSq (schmidtCoeff v) = ∑ s, Complex.normSq (v s) := by
  have hterm : ∀ z : ℂ, ((star z * z : ℂ)).re = Complex.normSq z := re_star_mul
  rw [hilbertSchmidtSq, Matrix.star_eq_conjTranspose]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    schmidtCoeff, Matrix.of_apply]
  rw [Complex.re_sum]
  simp only [Complex.re_sum, hterm]
  exact (Fintype.sum_prod_type (fun s : QutritString n × QutritString n =>
    Complex.normSq (v s))).symm

/-- Projecting into a sector does not increase the Schmidt rank. -/
theorem schmidtRank_sectorProject_le (y : Fin n → Fin 2)
    (v : QutritString n × QutritString n → ℂ) :
    schmidtRank (sectorProject y v) ≤ schmidtRank v := by
  have h : sectorProject y v = fun s =>
      ∑ i : QutritString n, ∑ j : QutritString n,
        (if stringFlags i = y ∧ i = s.1 then (1 : ℂ) else 0) *
          (if stringFlags j = y ∧ j = s.2 then (1 : ℂ) else 0) * v (i, j) := by
    funext s
    rw [Finset.sum_eq_single s.1]
    · rw [Finset.sum_eq_single s.2]
      · by_cases h1 : stringFlags s.1 = y <;> by_cases h2 : stringFlags s.2 = y <;>
          simp [h1, h2, sectorProject, inFlagSector]
      · intro j _ hj
        simp [hj]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · intro i _ hi
      simp [hi]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  rw [h]
  exact schmidtRank_le_bilocal
    (fun i i' : QutritString n => if stringFlags i' = y ∧ i' = i then (1 : ℂ) else 0)
    (fun j j' : QutritString n => if stringFlags j' = y ∧ j' = j then (1 : ℂ) else 0) v

/-- The overlap with a flagged ray is the sector coefficient times a diagonal
sum of the projected amplitude. -/
theorem flaggedRayOverlap_eq (y : Fin n → Fin 2)
    (v : QutritString n × QutritString n → ℂ) :
    flaggedRayOverlap y v =
      ((flagCoefficient y : ℝ) : ℂ) * (schmidtCoeff (sectorProject y v)).trace := by
  have hamp : ∀ s, star (flaggedPureAmp n y s) =
      if s.1 = s.2 ∧ stringFlags s.1 = y then ((flagCoefficient y : ℝ) : ℂ) else 0 := by
    intro s
    rw [flaggedPureAmp_eq n y s]
    by_cases h : s.1 = s.2 ∧ stringFlags s.1 = y
    · rcases h with ⟨h1, h2⟩
      simp only [h1] at h2 ⊢
      simp [h2]
    · simp [h]
  have hterm : ∀ s, (if s.1 = s.2 ∧ stringFlags s.1 = y then
      ((flagCoefficient y : ℝ) : ℂ) else 0) * v s =
      ((flagCoefficient y : ℝ) : ℂ) * (if inFlagSector y s ∧ s.1 = s.2 then v s else 0) := by
    intro s
    by_cases h : s.1 = s.2 ∧ stringFlags s.1 = y
    · simp [h, inFlagSector]
    · have h2 : ¬ (inFlagSector y s ∧ s.1 = s.2) := fun hc => h ⟨hc.2, hc.1.1⟩
      simp [h, h2]
  have htrace : ∀ w : QutritString n × QutritString n → ℂ,
      (schmidtCoeff w).trace = ∑ i : QutritString n, w (i, i) := by
    intro w
    simp [Matrix.trace, Matrix.diag_apply, schmidtCoeff]
  have hsum : (∑ s : QutritString n × QutritString n,
      (if inFlagSector y s ∧ s.1 = s.2 then v s else 0)) =
      (schmidtCoeff (sectorProject y v)).trace := by
    rw [htrace]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s1 _
    rw [Finset.sum_eq_single s1]
    · by_cases h1 : inFlagSector y (s1, s1)
      · rw [ite_eq_left (⟨h1, rfl⟩ : inFlagSector y (s1, s1) ∧ s1 = s1),
          sectorProject_of_mem h1]
      · rw [ite_eq_right (fun hc : inFlagSector y (s1, s1) ∧ s1 = s1 => h1 hc.1),
          sectorProject_of_not_mem h1]
    · intro s2 _ hne
      have hnot : ¬ (inFlagSector y (s1, s2) ∧ s1 = s2) := fun hc => hne hc.2.symm
      rw [ite_eq_right hnot]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  unfold flaggedRayOverlap
  simp only [hamp, hterm]
  exact (Finset.mul_sum Finset.univ
    (fun s : QutritString n × QutritString n =>
      if inFlagSector y s ∧ s.1 = s.2 then v s else 0)
    ((flagCoefficient y : ℝ) : ℂ)).symm.trans
    (congrArg (fun z : ℂ => ((flagCoefficient y : ℝ) : ℂ) * z) hsum)

/-- The overlap sum is the overlap of pure vectors, in the convention
`⟨φ_y|Ψ⟩`. -/
theorem PureVector.overlap_eq_flaggedRayOverlap (y : Fin n → Fin 2)
    (Ψ : PureVector (QutritString n × QutritString n)) :
    (flaggedPureVector n y).overlap Ψ = flaggedRayOverlap y Ψ.amp := rfl

/-- A flagged ray is normalized. -/
theorem flaggedRayOverlap_self (y : Fin n → Fin 2) :
    flaggedRayOverlap y (flaggedPureAmp n y) = 1 := by
  have h : (flaggedPureVector n y).overlap (flaggedPureVector n y) =
      flaggedRayOverlap y (flaggedPureVector n y).amp :=
    PureVector.overlap_eq_flaggedRayOverlap y _
  rw [flaggedPureVector_overlap n y y] at h
  simp only [ite_true] at h
  exact h.symm

/-- A flagged ray is supported in its own sector. -/
theorem sectorNormSq_flaggedPureAmp (y : Fin n → Fin 2) :
    sectorNormSq y (flaggedPureAmp n y) = 1 := by
  have hsupp : ∀ s, sectorProject y (flaggedPureAmp n y) s = flaggedPureAmp n y s := by
    intro s
    by_cases h : inFlagSector y s
    · exact sectorProject_of_mem h _
    · rw [sectorProject_of_not_mem h, flaggedPureAmp_eq_zero_of_not_mem h]
  have hcast : ((∑ s, Complex.normSq (flaggedPureAmp n y s) : ℝ) : ℂ) = 1 := by
    rw [cast_sum_normSq]
    apply Eq.trans (Finset.sum_congr rfl fun s _ => by ring) (flaggedPureAmp_norm n y)
  unfold sectorNormSq
  simp only [hsupp]
  exact Complex.ofReal_inj.mp (by rw [hcast]; exact (Complex.ofReal_one).symm)

/-- Schmidt-rank bound for the squared overlap with a flagged ray. -/
theorem flaggedRayOverlap_sq_le_rank_of_le (y : Fin n → Fin 2)
    (v : QutritString n × QutritString n → ℂ) {D : ℕ} (hD : schmidtRank v ≤ D) :
    Complex.normSq (flaggedRayOverlap y v) ≤
      (D : ℝ) / 2 ^ bellFlagCount y * sectorNormSq y v := by
  rw [flaggedRayOverlap_eq, Complex.normSq_mul, Complex.normSq_ofReal]
  have hrank : Module.finrank ℂ
      (LinearMap.range (schmidtCoeff (sectorProject y v)).toEuclideanLin) ≤ (D : ℝ) := by
    exact_mod_cast (schmidtRank_sectorProject_le y v).trans hD
  have h1 := normSq_trace_le_rankBound_mul_hilbertSchmidtSq
    (schmidtCoeff (sectorProject y v)) hrank
  rw [hilbertSchmidtSq_schmidtCoeff,
    show (∑ s, Complex.normSq (sectorProject y v s)) = sectorNormSq y v from rfl] at h1
  have hcoef : flagCoefficient y * flagCoefficient y = 1 / 2 ^ bellFlagCount y := by
    rw [← pow_two, eq_div_iff (by positivity : (2 : ℝ) ^ bellFlagCount y ≠ 0)]
    exact flagCoefficient_sq y
  rw [hcoef]
  calc
    (1 / 2 ^ bellFlagCount y) * Complex.normSq
        (schmidtCoeff (sectorProject y v)).trace ≤
        (1 / 2 ^ bellFlagCount y) * ((D : ℝ) * sectorNormSq y v) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

/-- Cauchy–Schwarz bound for the squared overlap with a flagged ray. -/
theorem flaggedRayOverlap_sq_le_sector (y : Fin n → Fin 2)
    (v : QutritString n × QutritString n → ℂ) :
    Complex.normSq (flaggedRayOverlap y v) ≤ sectorNormSq y v := by
  have hproj : flaggedRayOverlap y v =
      ∑ s, star (flaggedPureAmp n y s) * sectorProject y v s := by
    unfold flaggedRayOverlap
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : inFlagSector y s
    · rw [sectorProject_of_mem h]
    · rw [sectorProject_of_not_mem h, flaggedPureAmp_eq_zero_of_not_mem h]
      simp
  have hnorm : ‖flaggedRayOverlap y v‖ ≤
      ∑ s, ‖flaggedPureAmp n y s‖ * ‖sectorProject y v s‖ := by
    rw [hproj]
    calc
      ‖∑ s, star (flaggedPureAmp n y s) * sectorProject y v s‖ ≤
          ∑ s, ‖star (flaggedPureAmp n y s) * sectorProject y v s‖ := norm_sum_le _ _
      _ = _ := by
          apply Finset.sum_congr rfl
          intro s _
          rw [norm_mul, norm_star]
  have hsq := (sq_le_sq₀ (norm_nonneg _)
    (Finset.sum_nonneg fun s _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 hnorm
  rw [Complex.normSq_eq_norm_sq]
  have hcs : (∑ s, ‖flaggedPureAmp n y s‖ * ‖sectorProject y v s‖) ^ 2 ≤
      (∑ s, ‖flaggedPureAmp n y s‖ ^ 2) * ∑ s, ‖sectorProject y v s‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hcast : ((∑ s, Complex.normSq (flaggedPureAmp n y s) : ℝ) : ℂ) = 1 := by
    rw [cast_sum_normSq]
    apply Eq.trans (Finset.sum_congr rfl fun s _ => by ring) (flaggedPureAmp_norm n y)
  rw [sum_norm_sq_eq_one hcast] at hcs
  have hw : ∑ s, ‖sectorProject y v s‖ ^ 2 = sectorNormSq y v := by
    unfold sectorNormSq
    apply Finset.sum_congr rfl
    intro s _
    exact (Complex.normSq_eq_norm_sq (sectorProject y v s)).symm
  rw [hw] at hcs
  simpa using hsq.trans hcs

/-- Powers of two with an integer exponent are quotients of natural powers. -/
theorem two_pow_zsub_eq_div (m k : ℕ) :
    (2 : ℝ) ^ ((m : ℤ) - (k : ℤ)) = (2 : ℝ) ^ m / (2 : ℝ) ^ k := by
  rw [← zpow_natCast, ← zpow_natCast, zpow_sub₀ (by norm_num)]

/-- The paper's gain: the squared overlap with a flagged ray of count `k` is at
most `min {1, 2^(j+b-k)}` times the sector norm, for any amplitude of Schmidt
rank at most `2^(j+b)`. -/
theorem flaggedRayOverlap_sq_le_gain (j b : ℕ) (y : Fin n → Fin 2)
    (v : QutritString n × QutritString n → ℂ)
    (hv : schmidtRank v ≤ 2 ^ (j + b)) :
    Complex.normSq (flaggedRayOverlap y v) ≤
      Decoupling.Flagged.gain j b (bellFlagCount y) * sectorNormSq y v := by
  rw [Decoupling.Flagged.gain]
  have hz : ((j : ℤ) + (b : ℤ) - ((bellFlagCount y : ℕ) : ℤ)) =
      (((j + b : ℕ) : ℤ) - ((bellFlagCount y : ℕ) : ℤ)) := by push_cast; ring
  rw [hz, two_pow_zsub_eq_div]
  rcases le_total 1 ((2 : ℝ) ^ (j + b) / 2 ^ bellFlagCount y) with h1 | h1
  · rw [min_eq_left h1]
    simpa using flaggedRayOverlap_sq_le_sector y v
  · rw [min_eq_right h1]
    simpa using flaggedRayOverlap_sq_le_rank_of_le y v hv

/-- The ray weight is linear in the operator. -/
theorem rayWeight_sum_smul {S : Type} [Fintype S] [DecidableEq S]
    {ι : Type} [Fintype ι] (u : PureVector S) (c : ι → ℂ) (X : ι → CMatrix S) :
    rayWeight u (∑ i, c i • X i) = ∑ i, c i * rayWeight u (X i) := by
  unfold rayWeight
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have h : ∀ s s' : S, star (u.amp s) * (∑ i, c i * X i s s') * u.amp s' =
      ∑ i, c i * (star (u.amp s) * X i s s' * u.amp s') := by
    intro s s'
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [h]
  calc
    (∑ s, ∑ s', ∑ i, c i * (star (u.amp s) * X i s s' * u.amp s')) =
        ∑ s, ∑ i, ∑ s', c i * (star (u.amp s) * X i s s' * u.amp s') :=
      Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ i, ∑ s, ∑ s', c i * (star (u.amp s) * X i s s' * u.amp s') := Finset.sum_comm
    _ = ∑ i, c i * ∑ s, ∑ s', star (u.amp s) * X i s s' * u.amp s' := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.mul_sum]

/-- The sector weight of a real combination of rank-one operators is the
weighted sum of the sector norms. -/
theorem sectorWeight_sum_rankOne {m : ℕ} (c : Fin m → ℝ)
    (v : Fin m → QutritString n × QutritString n → ℂ) (y : Fin n → Fin 2) :
    sectorWeight y (∑ i, c i • rankOneMatrix (v i)) =
      ∑ i, c i * sectorNormSq y (v i) := by
  have hentry : ∀ s, ((∑ i, c i • rankOneMatrix (v i)) s s).re =
      ∑ i, c i * Complex.normSq (v i s) := by
    intro s
    simp only [Matrix.sum_apply, Matrix.smul_apply, rankOneMatrix_apply, Complex.real_smul]
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [re_ofReal_mul, re_mul_star]
  have hpush : ∀ s, (if inFlagSector y s then (∑ i, c i * Complex.normSq (v i s)) else 0) =
      ∑ i, c i * Complex.normSq (sectorProject y (v i) s) := by
    intro s
    by_cases h : inFlagSector y s
    · rw [ite_eq_left h]
      apply Finset.sum_congr rfl
      intro i _
      rw [sectorProject_of_mem h]
    · rw [ite_eq_right h]
      symm
      apply Finset.sum_eq_zero
      intro i _
      rw [sectorProject_of_not_mem h]
      simp
  unfold sectorWeight sectorNormSq
  simp only [hentry, hpush]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

/-- Operator-level gain bound: the weight of an operator in the Schmidt class
`2^(j+b)` on a flagged ray of count `k` is at most the gain times its sector
weight. -/
theorem rayWeight_le_gain_of_schmidtClass (j b : ℕ) (y : Fin n → Fin 2)
    {X : CMatrix (QutritString n × QutritString n)}
    (hX : SchmidtClass (2 ^ (j + b)) X) :
    (rayWeight (flaggedPureVector n y) X).re ≤
      Decoupling.Flagged.gain j b (bellFlagCount y) * sectorWeight y X := by
  obtain ⟨m, c, v, hc, hv, rfl⟩ := hX
  have hsmul : (∑ i, c i • rankOneMatrix (v i)) =
      ∑ i, ((c i : ℝ) : ℂ) • rankOneMatrix (v i) :=
    Finset.sum_congr rfl fun i _ => real_smul_cMatrix (c i) (rankOneMatrix (v i))
  have hrays : rayWeight (flaggedPureVector n y) (∑ i, c i • rankOneMatrix (v i)) =
      ∑ i, ((c i : ℝ) : ℂ) * Complex.normSq (flaggedRayOverlap y (v i)) := by
    rw [hsmul, rayWeight_sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [rayWeight_rankOne]
    rfl
  rw [hrays, Complex.re_sum]
  have hre : ∀ i : Fin m,
      (((c i : ℝ) : ℂ) * ((Complex.normSq (flaggedRayOverlap y (v i)) : ℝ) : ℂ)).re =
        c i * Complex.normSq (flaggedRayOverlap y (v i)) := by
    intro i
    rw [re_ofReal_mul, Complex.ofReal_re]
  simp only [hre]
  rw [sectorWeight_sum_rankOne c v y, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    c i * Complex.normSq (flaggedRayOverlap y (v i)) ≤
        c i * (Decoupling.Flagged.gain j b (bellFlagCount y) * sectorNormSq y (v i)) :=
      mul_le_mul_of_nonneg_left (flaggedRayOverlap_sq_le_gain j b y (v i) (hv i)) (hc i)
    _ = Decoupling.Flagged.gain j b (bellFlagCount y) * (c i * sectorNormSq y (v i)) := by ring

end

end Decoupling.LOCC
