import Decoupling.LOCC.FlaggedRays

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

section Examples

variable (n : ℕ)

/-- The sector condition and the sector projection. -/
example (y : Fin n → Fin 2) (s : QutritString n × QutritString n) :
    inFlagSector y s = (stringFlags s.1 = y ∧ stringFlags s.2 = y) := rfl

example (y : Fin n → Fin 2) (v : QutritString n × QutritString n → ℂ)
    (s : QutritString n × QutritString n) :
    sectorProject y v s = if inFlagSector y s then v s else 0 := rfl

example (y : Fin n → Fin 2) (v : QutritString n × QutritString n → ℂ) :
    sectorNormSq y v = ∑ s, if inFlagSector y s then Complex.normSq (v s) else 0 :=
  sectorNormSq_eq y v

/-- The Hilbert–Schmidt norm of a coefficient matrix is the squared norm of the
amplitude. -/
example (v : QutritString n × QutritString n → ℂ) :
    hilbertSchmidtSq (schmidtCoeff v) = ∑ s, Complex.normSq (v s) :=
  hilbertSchmidtSq_schmidtCoeff v

/-- Projecting into a sector does not increase the Schmidt rank. -/
example (y : Fin n → Fin 2) (v : QutritString n × QutritString n → ℂ) :
    schmidtRank (sectorProject y v) ≤ schmidtRank v :=
  schmidtRank_sectorProject_le y v

/-- The overlap with a flagged ray is the sector coefficient times a diagonal
sum of the projected amplitude. -/
example (y : Fin n → Fin 2) (v : QutritString n × QutritString n → ℂ) :
    flaggedRayOverlap y v =
      ((flagCoefficient y : ℝ) : ℂ) * (schmidtCoeff (sectorProject y v)).trace :=
  flaggedRayOverlap_eq y v

/-- The overlap sum is the overlap of pure vectors. -/
example (y : Fin n → Fin 2) (Ψ : PureVector (QutritString n × QutritString n)) :
    (flaggedPureVector n y).overlap Ψ = flaggedRayOverlap y Ψ.amp :=
  PureVector.overlap_eq_flaggedRayOverlap y Ψ

/-- A flagged ray is normalized and supported in its own sector. -/
example (y : Fin n → Fin 2) : flaggedRayOverlap y (flaggedPureAmp n y) = 1 :=
  flaggedRayOverlap_self y

example (y : Fin n → Fin 2) : sectorNormSq y (flaggedPureAmp n y) = 1 :=
  sectorNormSq_flaggedPureAmp y

/-- Schmidt-rank bound for the squared overlap with a flagged ray. -/
example (y : Fin n → Fin 2) (v : QutritString n × QutritString n → ℂ)
    {D : ℕ} (hD : schmidtRank v ≤ D) :
    Complex.normSq (flaggedRayOverlap y v) ≤
      (D : ℝ) / 2 ^ bellFlagCount y * sectorNormSq y v :=
  flaggedRayOverlap_sq_le_rank_of_le y v hD

/-- Cauchy–Schwarz bound for the squared overlap with a flagged ray. -/
example (y : Fin n → Fin 2) (v : QutritString n × QutritString n → ℂ) :
    Complex.normSq (flaggedRayOverlap y v) ≤ sectorNormSq y v :=
  flaggedRayOverlap_sq_le_sector y v

/-- The paper's gain: `min {1, 2^(j+b-k)}` for a ray of count `k` and an
amplitude of Schmidt rank at most `2^(j+b)`. -/
example (j b : ℕ) (y : Fin n → Fin 2) (v : QutritString n × QutritString n → ℂ)
    (hv : schmidtRank v ≤ 2 ^ (j + b)) :
    Complex.normSq (flaggedRayOverlap y v) ≤
      Decoupling.Flagged.gain j b (bellFlagCount y) * sectorNormSq y v :=
  flaggedRayOverlap_sq_le_gain j b y v hv

/-- The weight of an operator on a sector, as a real number. -/
example (y : Fin n → Fin 2) (X : CMatrix (QutritString n × QutritString n)) :
    sectorWeight y X = ∑ s, if inFlagSector y s then (X s s).re else 0 := rfl

/-- The sector weight of a Schmidt-class operator is the weighted sum of the
sector norms of its rank-one terms. -/
example {m : ℕ} (c : Fin m → ℝ) (v : Fin m → QutritString n × QutritString n → ℂ)
    (y : Fin n → Fin 2) :
    sectorWeight y (∑ i, c i • rankOneMatrix (v i)) =
      ∑ i, c i * sectorNormSq y (v i) :=
  sectorWeight_sum_rankOne c v y

/-- Operator-level gain bound: the weight of an operator in the Schmidt class
`2^(j+b)` on a flagged ray of count `k` is at most the gain times its sector
weight. -/
example (j b : ℕ) (y : Fin n → Fin 2)
    {X : CMatrix (QutritString n × QutritString n)}
    (hX : SchmidtClass (2 ^ (j + b)) X) :
    (rayWeight (flaggedPureVector n y) X).re ≤
      Decoupling.Flagged.gain j b (bellFlagCount y) * sectorWeight y X :=
  rayWeight_le_gain_of_schmidtClass j b y hX

/-- Regression: the Bell ray on one copy has unit overlap with itself. -/
example : flaggedRayOverlap ![1] (flaggedPureAmp 1 ![1]) = 1 :=
  flaggedRayOverlap_self ![1]

/-- Regression: the Bell ray's sector has squared norm one. -/
example : sectorNormSq ![1] (flaggedPureAmp 1 ![1]) = 1 :=
  sectorNormSq_flaggedPureAmp ![1]

/-- The computational amplitude `|00⟩` on one copy. -/
private def basis00 : QutritString 1 × QutritString 1 → ℂ :=
  fun s => if s.1.1 = 0 ∧ s.2.1 = 0 then 1 else 0

/-- Regression: `|00⟩` is a product amplitude, so its Schmidt rank is at most
one. -/
private theorem basis00_rank : schmidtRank basis00 ≤ 1 := by
  let u : QutritString 1 → ℂ := fun s => if s.1 = 0 then 1 else 0
  have h := schmidtRank_le_bilocal (Matrix.of fun i (_ : Unit) => u i)
    (Matrix.of fun j (_ : Unit) => u j)
    (fun x : Unit × Unit => if x.1 = x.2 then (1 : ℂ) else 0)
  rw [schmidtRank_identity] at h
  have hprod : schmidtRank (fun s : QutritString 1 × QutritString 1 => u s.1 * u s.2) ≤ 1 := by
    simpa using h
  have heq : basis00 = fun s : QutritString 1 × QutritString 1 => u s.1 * u s.2 := by
    funext s
    by_cases h1 : s.1.1 = 0 <;> by_cases h2 : s.2.1 = 0 <;> simp [basis00, u, h1, h2]
  rw [heq]
  exact hprod

/-- Regression: the squared overlap of `|00⟩` with the Bell ray is `1/2`. -/
private theorem basis00_overlapSq :
    Complex.normSq (flaggedRayOverlap ![1] basis00) = (1 / 2 : ℝ) := by
  classical
  have hflags : ∀ i : QutritString 1, stringFlags i = ![1] ↔ i.1 ≠ 2 := by
    intro i
    constructor
    · intro h hi
      have h0 := congrFun h 0
      change qutritFlag i.1 = 1 at h0
      simp [qutritFlag, hi] at h0
    · intro hi
      funext t
      have ht : t = 0 := by omega
      subst ht
      change qutritFlag i.1 = 1
      simp [qutritFlag, hi]
  rw [flaggedRayOverlap_eq]
  simp only [schmidtCoeff, sectorProject, inFlagSector, hflags, basis00,
    Matrix.trace, Matrix.diag_apply, Matrix.of_apply, flagCoefficient_eq, bellFlagCount]
  have hsum : (∑ i : QutritString 1,
      if i.1 ≠ 2 ∧ i.1 ≠ 2 then if i.1 = 0 ∧ i.1 = 0 then (1 : ℂ) else 0 else 0) = 1 := by
    change (∑ i : Fin 3 × PUnit,
      if i.1 ≠ 2 ∧ i.1 ≠ 2 then if i.1 = 0 ∧ i.1 = 0 then (1 : ℂ) else 0 else 0) = 1
    rw [Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_three]
  rw [hsum]
  norm_num [bellFlagCount, Complex.normSq, Complex.ofReal_inv]

/-- The total squared norm of the computational amplitude is one. -/
private theorem basis00_totalNormSq : ∑ s, Complex.normSq (basis00 s) = 1 := by
  classical
  let s00 : QutritString 1 × QutritString 1 :=
    (((0 : Fin 3), PUnit.unit), ((0 : Fin 3), PUnit.unit))
  rw [Finset.sum_eq_single s00]
  · simp [basis00, s00]
  · intro s _ hs
    have hnot : ¬ (s.1.1 = 0 ∧ s.2.1 = 0) := by
      intro h
      apply hs
      apply Prod.ext
      · apply (tensorPowerEquiv 1).injective
        funext t
        have ht : t = 0 := by omega
        subst ht
        exact h.1
      · apply (tensorPowerEquiv 1).injective
        funext t
        have ht : t = 0 := by omega
        subst ht
        exact h.2
    simp [basis00, hnot]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- Regression: the whole normalized `|00⟩` amplitude lies in the Bell flag
sector. -/
private theorem basis00_sectorNormSq : sectorNormSq ![1] basis00 = 1 := by
  have hupper : sectorNormSq ![1] basis00 ≤ 1 := by
    rw [sectorNormSq_eq, ← basis00_totalNormSq]
    apply Finset.sum_le_sum
    intro s _
    by_cases h : inFlagSector ![1] s
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      exact Complex.normSq_nonneg _
  have hg := flaggedRayOverlap_sq_le_gain 0 0 ![1] basis00 basis00_rank
  have hgain : Decoupling.Flagged.gain 0 0 (bellFlagCount ![1]) = (1 / 2 : ℝ) := by
    norm_num [Decoupling.Flagged.gain, bellFlagCount]
  rw [basis00_overlapSq, hgain] at hg
  have hlower : 1 ≤ sectorNormSq ![1] basis00 := by linarith
  exact le_antisymm hupper hlower

/-- Sharpness regression: with `j = 0`, `b = 0` and `k = 1`, the same `|00⟩`
amplitude has Schmidt rank at most one and attains the gain bound exactly:
both sides are `1/2`. -/
example :
    Complex.normSq (flaggedRayOverlap ![1] basis00) =
      Decoupling.Flagged.gain 0 0 (bellFlagCount ![1]) * sectorNormSq ![1] basis00 := by
  rw [basis00_overlapSq, basis00_sectorNormSq]
  norm_num [Decoupling.Flagged.gain, bellFlagCount]

end Examples

end Decoupling.LOCC
