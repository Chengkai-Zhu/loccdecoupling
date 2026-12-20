import Decoupling.LOCC.FlaggedPure

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

section Examples

/-- Regression: the one-position Bell amplitude. -/
example : flagAmp 1 0 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by simp [flagAmp]

example : flagAmp 1 1 1 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by simp [flagAmp]

example : flagAmp 1 0 1 = 0 := by simp [flagAmp]

example : flagAmp 1 2 2 = 0 := by simp [flagAmp]

/-- Regression: the one-position flagged product amplitude. -/
example : flagAmp 0 2 2 = 1 := by simp [flagAmp]

example : flagAmp 0 0 0 = 0 := by simp [flagAmp]

/-- Regression: the flags of the string `(0, 2, 1)`. -/
example : stringFlags (n := 3) (Prod.mk (0 : Fin 3) (Prod.mk (2 : Fin 3) (Prod.mk (1 : Fin 3)
    PUnit.unit))) = ![1, 0, 1] := by
  funext t
  fin_cases t <;> decide

/-- One-copy matrix entries of `ω_p` in terms of the flagged amplitudes. -/
example (p : unitInterval) (i j i' j' : Fin 3) :
    (flaggedQutritState p).matrix (i, j) (i', j') =
      ((p : ℝ) : ℂ) * flagAmp 1 i j * star (flagAmp 1 i' j') +
        ((1 - (p : ℝ) : ℝ) : ℂ) * flagAmp 0 i j * star (flagAmp 0 i' j') :=
  flaggedQutritState_matrix p i j i' j'

/-- The flagged pure vectors are normalized. -/
example (n : ℕ) (x : Fin n → Fin 2) :
    (rankOneMatrix (flaggedPureVector n x).amp).trace = 1 :=
  (flaggedPureVector n x).trace_rankOne_eq_one

/-- Closed form: `|φ_x⟩` is supported on equal strings with flags `x`, where its
amplitude is the real coefficient `flagCoefficient x`. -/
example (n : ℕ) (x : Fin n → Fin 2) (s : QutritString n × QutritString n) :
    flaggedPureAmp n x s =
      if s.1 = s.2 ∧ stringFlags s.1 = x then ((flagCoefficient x : ℝ) : ℂ) else 0 :=
  flaggedPureAmp_eq n x s

/-- The coefficient is the inverse square root of the sector size. -/
example (n : ℕ) (x : Fin n → Fin 2) :
    flagCoefficient x = ((Real.sqrt 2 : ℝ)⁻¹) ^ bellFlagCount x :=
  flagCoefficient_eq x

/-- The squared coefficient is exactly the inverse Schmidt factor. -/
example (n : ℕ) (x : Fin n → Fin 2) :
    flagCoefficient x ^ 2 * (2 : ℝ) ^ bellFlagCount x = 1 :=
  flagCoefficient_sq x

example (n : ℕ) (x : Fin n → Fin 2) : 0 < flagCoefficient x :=
  flagCoefficient_pos x

/-- The flagged pure vectors are orthonormal. -/
example (n : ℕ) (x x' : Fin n → Fin 2) :
    (PureVector.overlap (flaggedPureVector n x) (flaggedPureVector n x')) =
      if x = x' then 1 else 0 :=
  flaggedPureVector_overlap n x x'

/-- The IID tensor power of `ω_p` is the flagged mixture `∑ x, p^|x| (1-p)^(n-|x|) |φ_x⟩⟨φ_x|`. -/
example (p : unitInterval) (n : ℕ) :
    ((flaggedQutritState p).tensorPowerBipartite n).matrix =
      ∑ x : Fin n → Fin 2,
        ((p : ℝ) ^ bellFlagCount x * (1 - (p : ℝ)) ^ (n - bellFlagCount x)) •
          (flaggedPureVector n x).state.matrix :=
  flaggedTensorPowerBipartite_eq_sum p n

/-- Entrywise form of the same expansion. -/
example (p : unitInterval) (n : ℕ) (s s' : QutritString n × QutritString n) :
    ((flaggedQutritState p).tensorPowerBipartite n).matrix s s' =
      ∑ x : Fin n → Fin 2,
        (((p : ℝ) ^ bellFlagCount x * (1 - (p : ℝ)) ^ (n - bellFlagCount x) : ℝ) : ℂ) *
          (flaggedPureAmp n x s * star (flaggedPureAmp n x s')) :=
  flaggedTensorPowerBipartite_matrix p n s s'

/-- There are exactly `2^|x|` qutrit strings with flags `x`. -/
example (n : ℕ) (x : Fin n → Fin 2) :
    Fintype.card {s : QutritString n // stringFlags s = x} = 2 ^ bellFlagCount x :=
  card_stringFlags x

/-- Regression: the sector for the all-`22` string has one element. -/
example (n : ℕ) : Fintype.card {s : QutritString n // stringFlags s = fun _ => 0} = 1 := by
  rw [card_stringFlags]
  simp [bellFlagCount]

private def s02 : QutritString 2 := Prod.mk (0 : Fin 3) (Prod.mk (2 : Fin 3) PUnit.unit)
private def s20 : QutritString 2 := Prod.mk (2 : Fin 3) (Prod.mk (0 : Fin 3) PUnit.unit)
private def s00 : QutritString 2 := Prod.mk (0 : Fin 3) (Prod.mk (0 : Fin 3) PUnit.unit)


/-- Regression (`n = 2`): the weight-one string `|Φ⟩|22⟩` has amplitude `1/√2`. -/
example : flaggedPureAmp 2 ![1, 0] (s02, s02) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp only [flaggedPureAmp]
  have h0 : tensorPowerEquiv 2 s02 0 = (0 : Fin 3) := rfl
  have h1 : tensorPowerEquiv 2 s02 1 = (2 : Fin 3) := rfl
  rw [Fin.prod_univ_two, h0, h1]
  simp [flagAmp]

/-- Regression (`n = 2`): a mismatched flag pattern has amplitude zero. -/
example : flaggedPureAmp 2 ![1, 0] (s02, s20) = 0 := by
  simp only [flaggedPureAmp]
  have h0 : tensorPowerEquiv 2 s02 0 = (0 : Fin 3) := rfl
  have h1 : tensorPowerEquiv 2 s02 1 = (2 : Fin 3) := rfl
  have h0' : tensorPowerEquiv 2 s20 0 = (2 : Fin 3) := rfl
  have h1' : tensorPowerEquiv 2 s20 1 = (0 : Fin 3) := rfl
  rw [Fin.prod_univ_two, h0, h1, h0', h1']
  simp [flagAmp]

/-- Regression (`n = 2`): two Bell pairs have amplitude `1/2`. -/
example : flaggedPureAmp 2 ![1, 1] (s00, s00) = (1 / 2 : ℂ) := by
  simp only [flaggedPureAmp]
  have h0 : tensorPowerEquiv 2 s00 0 = (0 : Fin 3) := rfl
  have h1 : tensorPowerEquiv 2 s00 1 = (0 : Fin 3) := rfl
  rw [Fin.prod_univ_two, h0, h1]
  simp [flagAmp, sqrt_two_inv_mul_self]

/-- Regression: the coefficient of the all-Bell sector is `1/2`. -/
example : ((flagCoefficient ![1, 1] : ℝ) : ℂ) = (1 / 2 : ℝ) := by
  simp only [flagCoefficient_eq, bellFlagCount,
    show (Finset.univ.filter fun i => (![1, 1] : Fin 2 → Fin 2) i = 1).card = 2 from by decide]
  norm_num

/-- Regression: sector sizes at `n = 2`, evaluated by the kernel. -/
example : Fintype.card {s : QutritString 2 // stringFlags s = ![1, 0]} = 2 := by decide
example : Fintype.card {s : QutritString 2 // stringFlags s = ![1, 1]} = 4 := by decide
example : Fintype.card {s : QutritString 2 // stringFlags s = ![0, 0]} = 1 := by decide

/-- Regression (`n = 2`): a diagonal entry of the IID state computed coordinate
by coordinate is `p (1-p) / 2`. -/
example (p : unitInterval) :
    ((flaggedQutritState p).tensorPowerBipartite 2).matrix (s02, s02) (s02, s02) =
      (((p : ℝ) * (1 - (p : ℝ)) / 2 : ℝ) : ℂ) := by
  rw [tensorPowerBipartite_matrix_coord]
  have h0 : tensorPowerEquiv 2 s02 0 = (0 : Fin 3) := rfl
  have h1 : tensorPowerEquiv 2 s02 1 = (2 : Fin 3) := rfl
  rw [Fin.prod_univ_two, h0, h1]
  simp [flaggedQutritState_matrix_diagonal]
  ring

end Examples

end Decoupling.LOCC
