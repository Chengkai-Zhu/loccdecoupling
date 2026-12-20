import Decoupling.LOCC.FlaggedCount
import QIT.Symmetry.SymmetricSubspace
import QIT.Util.TensorPower

/-!
# Pure flagged strings

Each copy of the flagged state is either a Bell pair on qutrit levels `0, 1` or
the product vector `|22⟩`.  A flag string `x` therefore determines a pure
product vector `|φ_x⟩` on the two `n`-qutrit registers.  This module proves the
one-copy matrix entries of `ω_p`, the normalization and orthonormality of the
vectors `|φ_x⟩`, the exact expansion

`ω_p^⊗n = ∑ x, p^|x| (1-p)^(n-|x|) |φ_x⟩⟨φ_x|`,

and the number of qutrit strings with prescribed flags.
-/

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

/-- One half of `n` qutrit pairs: Alice's or Bob's register. -/
abbrev QutritString (n : ℕ) : Type := TensorPower (Fin 3) n

/-- The flag string read coordinate by coordinate from a register of qutrits. -/
def stringFlags {n : ℕ} (s : QutritString n) : Fin n → Fin 2 :=
  fun t => qutritFlag (tensorPowerEquiv n s t)

/-- One-position amplitude of the flagged model: for flag `1` the Bell
amplitude on levels `0, 1`; for flag `0` the computational amplitude on level `2`. -/
def flagAmp (b : Fin 2) (i j : Fin 3) : ℂ :=
  if i = j ∧ qutritFlag i = b then (if b = 1 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1) else 0

/-- The amplitude of the pure state `|φ_x⟩`. -/
def flaggedPureAmp (n : ℕ) (x : Fin n → Fin 2) : QutritString n × QutritString n → ℂ :=
  fun s => ∏ t, flagAmp (x t) (tensorPowerEquiv n s.1 t) (tensorPowerEquiv n s.2 t)

/-- The common amplitude of `|φ_x⟩` on each string of its flag sector. -/
def flagCoefficient {n : ℕ} (x : Fin n → Fin 2) : ℝ :=
  ∏ t, if x t = 1 then (Real.sqrt 2)⁻¹ else 1

section OnePosition

lemma sqrt_two_inv_mul_star :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
  rw [show star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ from by simp]
  have h : (Real.sqrt 2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hsqrt_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h
  field_simp [hsqrt_ne]
  rw [← Complex.ofReal_pow]
  exact congrArg Complex.ofReal (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm

lemma sqrt_two_inv_mul_self :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
  rw [show ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ from by simp]
  exact sqrt_two_inv_mul_star

lemma complex_inv_two_add_inv_two : ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) = 1 := by
  rw [← two_mul, mul_inv_cancel₀ (by norm_num)]

/-- The embedded Bell vector has the flag-`1` amplitude. -/
theorem qutritBellVector_amp_eq (i j : Fin 3) :
    qutritBellVector.amp (i, j) = flagAmp 1 i j := by
  fin_cases i <;> fin_cases j <;> simp [qutritBellVector, flagAmp]

/-- The vector `|22⟩` has the flag-`0` amplitude. -/
theorem computationalBasisVector_22_amp_eq (i j : Fin 3) :
    (computationalBasisVector (2, 2)).amp (i, j) = flagAmp 0 i j := by
  fin_cases i <;> fin_cases j <;> simp [computationalBasisVector, flagAmp]

/-- One-copy matrix entries of `ω_p` in terms of the flagged amplitudes. -/
theorem flaggedQutritState_matrix (p : unitInterval) (i j i' j' : Fin 3) :
    (flaggedQutritState p).matrix (i, j) (i', j') =
      ((p : ℝ) : ℂ) * flagAmp 1 i j * star (flagAmp 1 i' j') +
        ((1 - (p : ℝ) : ℝ) : ℂ) * flagAmp 0 i j * star (flagAmp 0 i' j') := by
  simp only [flaggedQutritState, State.convexCombination_matrix, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, PureVector.state_matrix, rankOneMatrix_apply,
    qutritBellVector_amp_eq, computationalBasisVector_22_amp_eq]
  ring

/-- Squared norm of one Bell-position amplitude. -/
theorem sum_flagAmp_one_mul_star :
    ∑ i : Fin 3, ∑ j : Fin 3, flagAmp 1 i j * star (flagAmp 1 i j) = 1 := by
  simp [Fin.sum_univ_three, flagAmp, sqrt_two_inv_mul_self, complex_inv_two_add_inv_two]

/-- Squared norm of one flagged-product amplitude. -/
theorem sum_flagAmp_zero_mul_star :
    ∑ i : Fin 3, ∑ j : Fin 3, flagAmp 0 i j * star (flagAmp 0 i j) = 1 := by
  simp [Fin.sum_univ_three, flagAmp]

/-- One-position overlaps of the flagged amplitudes. -/
theorem sum_flagAmp_star_mul (b b' : Fin 2) :
    ∑ i : Fin 3, ∑ j : Fin 3, star (flagAmp b i j) * flagAmp b' i j =
      if b = b' then 1 else 0 := by
  fin_cases b <;> fin_cases b' <;>
    simp [Fin.sum_univ_three, flagAmp, sqrt_two_inv_mul_self, complex_inv_two_add_inv_two]

end OnePosition

section Products

/-- Product over all flags of a weight depending on the flag. -/
theorem prod_flagWeight {n : ℕ} {M : Type} [CommMonoid M] (x : Fin n → Fin 2) (f : Fin 2 → M) :
    ∏ t, f (x t) = f 1 ^ bellFlagCount x * f 0 ^ (n - bellFlagCount x) := by
  classical
  have hite : ∀ t : Fin n, f (x t) = if x t = 1 then f 1 else f 0 := by
    intro t
    rcases (by omega : x t = 0 ∨ x t = 1) with h | h <;> simp [h]
  simp only [hite, Finset.prod_ite, Finset.prod_const]
  have hcard : (Finset.univ.filter fun t : Fin n => ¬x t = 1).card = n - bellFlagCount x := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun t => x t = 1)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    simp only [bellFlagCount]
    omega
  rw [hcard]
  rfl

/-- The flagged weight as a product of one-position weights. -/
theorem prod_ite_flag {n : ℕ} (x : Fin n → Fin 2) (r : ℝ) :
    (∏ t, if x t = 1 then r else 1 - r) = r ^ bellFlagCount x * (1 - r) ^ (n - bellFlagCount x) := by
  have h := prod_flagWeight x (fun b => if b = 1 then r else 1 - r)
  simpa using h

theorem flagCoefficient_eq {n : ℕ} (x : Fin n → Fin 2) :
    flagCoefficient x = ((Real.sqrt 2)⁻¹ : ℝ) ^ bellFlagCount x := by
  classical
  unfold flagCoefficient
  rw [prod_flagWeight x (fun b => if b = 1 then (Real.sqrt 2)⁻¹ else 1)]
  simp

/-- The squared coefficient is exactly the inverse Schmidt factor. -/
theorem flagCoefficient_sq {n : ℕ} (x : Fin n → Fin 2) :
    flagCoefficient x ^ 2 * (2 : ℝ) ^ bellFlagCount x = 1 := by
  have h : ((Real.sqrt 2 : ℝ)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  rw [flagCoefficient_eq]
  have h1 : (((Real.sqrt 2 : ℝ)⁻¹) ^ bellFlagCount x) ^ 2 = ((1 / 2 : ℝ) ^ bellFlagCount x) := by
    rw [← pow_mul, mul_comm, pow_mul, h]
  rw [h1, ← mul_pow]
  ring

/-- The coefficient is positive. -/
theorem flagCoefficient_pos {n : ℕ} (x : Fin n → Fin 2) : 0 < flagCoefficient x := by
  rw [flagCoefficient_eq]
  positivity

/-- The coefficient of the flag sector of `x`, as a complex number. -/
theorem flagCoefficient_coe {n : ℕ} (x : Fin n → Fin 2) :
    ((flagCoefficient x : ℝ) : ℂ) = ∏ t, if x t = 1 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1 := by
  classical
  unfold flagCoefficient
  rw [Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro t _
  rcases (by omega : x t = 0 ∨ x t = 1) with h | h <;> simp [h]

end Products

section Registers

/-- Pairing two string functions is an equivalence. -/
def stringPairEquiv (α β : Type) (n : ℕ) : (Fin n → α) × (Fin n → β) ≃ (Fin n → α × β) where
  toFun g := fun t => (g.1 t, g.2 t)
  invFun f := (fun t => (f t).1, fun t => (f t).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- A product over positions, summed over both registers, is a product of
one-position sums. -/
theorem sum_prod_register {n : ℕ} (g : Fin n → Fin 3 → Fin 3 → ℂ) :
    (∑ s : QutritString n × QutritString n,
        ∏ t, g t (tensorPowerEquiv n s.1 t) (tensorPowerEquiv n s.2 t)) =
      ∏ t, ∑ i : Fin 3, ∑ j : Fin 3, g t i j := by
  classical
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_equiv (tensorPowerEquiv n)
      (fun a : QutritString n => ∑ b, ∏ t, g t (tensorPowerEquiv n a t) (tensorPowerEquiv n b t))
      (fun a : Fin n → Fin 3 => ∑ b, ∏ t, g t (a t) (tensorPowerEquiv n b t))
      (fun _ => rfl)]
  have hinner : ∀ a : Fin n → Fin 3,
      (∑ b : QutritString n, ∏ t, g t (a t) (tensorPowerEquiv n b t)) =
        ∑ b : Fin n → Fin 3, ∏ t, g t (a t) (b t) :=
    fun a => Fintype.sum_equiv (tensorPowerEquiv n) _ _ (fun _ => rfl)
  simp only [hinner]
  rw [show (∏ t, ∑ i : Fin 3, ∑ j : Fin 3, g t i j) =
      ∏ t, ∑ p : Fin 3 × Fin 3, g t p.1 p.2 from by
        apply Finset.prod_congr rfl
        intro t _
        exact (Fintype.sum_prod_type (fun p : Fin 3 × Fin 3 => g t p.1 p.2)).symm]
  rw [Fintype.prod_sum]
  rw [← Fintype.sum_equiv (stringPairEquiv (Fin 3) (Fin 3) n)
      (fun c : (Fin n → Fin 3) × (Fin n → Fin 3) => ∏ t, g t (c.1 t) (c.2 t))
      (fun h : Fin n → Fin 3 × Fin 3 => ∏ t, g t (h t).1 (h t).2) (fun _ => rfl)]
  rw [← Fintype.sum_prod_type
      (fun c : (Fin n → Fin 3) × (Fin n → Fin 3) => ∏ t, g t (c.1 t) (c.2 t))]

/-- Matrix entries of the bipartite tensor power, coordinate by coordinate. -/
theorem tensorPowerBipartite_matrix_coord {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) (n : ℕ)
    (xA yA : TensorPower a n) (xB yB : TensorPower b n) :
    (ρ.tensorPowerBipartite n).matrix (xA, xB) (yA, yB) =
      ∏ t, ρ.matrix (tensorPowerEquiv n xA t, tensorPowerEquiv n xB t)
        (tensorPowerEquiv n yA t, tensorPowerEquiv n yB t) := by
  classical
  rw [State.tensorPowerBipartite_matrix, Matrix.submatrix_apply, State.tensorPower_matrix_apply]
  apply Finset.prod_congr rfl
  intro t _
  have h1 := TensorPower.tensorPowerProdEquiv_fst (a := a) (b := b) n
    ((tensorPowerProdEquiv a b n).symm (xA, xB)) t
  have h2 := TensorPower.tensorPowerProdEquiv_snd (a := a) (b := b) n
    ((tensorPowerProdEquiv a b n).symm (xA, xB)) t
  have h3 := TensorPower.tensorPowerProdEquiv_fst (a := a) (b := b) n
    ((tensorPowerProdEquiv a b n).symm (yA, yB)) t
  have h4 := TensorPower.tensorPowerProdEquiv_snd (a := a) (b := b) n
    ((tensorPowerProdEquiv a b n).symm (yA, yB)) t
  simp only [Equiv.apply_symm_apply] at h1 h2 h3 h4
  rw [h1, h2, h3, h4]

end Registers

section PureVectors

/-- The flagged pure vectors are normalized. -/
theorem flaggedPureAmp_norm (n : ℕ) (x : Fin n → Fin 2) :
    (∑ s, flaggedPureAmp n x s * star (flaggedPureAmp n x s)) = 1 := by
  classical
  have hprod : ∀ s, flaggedPureAmp n x s * star (flaggedPureAmp n x s) =
      ∏ t, flagAmp (x t) (tensorPowerEquiv n s.1 t) (tensorPowerEquiv n s.2 t) *
        star (flagAmp (x t) (tensorPowerEquiv n s.1 t) (tensorPowerEquiv n s.2 t)) := by
    intro s
    rw [flaggedPureAmp, Finset.prod_mul_distrib, star_prod]
  simp only [hprod]
  rw [sum_prod_register (fun t i j => flagAmp (x t) i j * star (flagAmp (x t) i j))]
  apply Finset.prod_eq_one
  intro t _
  rcases (by omega : x t = 0 ∨ x t = 1) with h | h
  · rw [h]
    exact sum_flagAmp_zero_mul_star
  · rw [h]
    exact sum_flagAmp_one_mul_star

/-- Closed form: `|φ_x⟩` is supported on equal strings with flags `x`, where its
amplitude is the real coefficient `flagCoefficient x`. -/
theorem flaggedPureAmp_eq (n : ℕ) (x : Fin n → Fin 2) (s : QutritString n × QutritString n) :
    flaggedPureAmp n x s =
      if s.1 = s.2 ∧ stringFlags s.1 = x then ((flagCoefficient x : ℝ) : ℂ) else 0 := by
  classical
  obtain ⟨h1, h2⟩ | hsec := em (s.1 = s.2 ∧ stringFlags s.1 = x)
  · have hsec : s.1 = s.2 ∧ stringFlags s.1 = x := ⟨h1, h2⟩
    rw [ite_eq_left (t := ((flagCoefficient x : ℝ) : ℂ)) hsec]
    have h2' : stringFlags s.2 = x := by rw [← h1]; exact h2
    have hcoord : ∀ t : Fin n, tensorPowerEquiv n s.1 t = tensorPowerEquiv n s.2 t ∧
        qutritFlag (tensorPowerEquiv n s.2 t) = x t := by
      intro t
      exact ⟨congrFun (congrArg (tensorPowerEquiv n) h1) t, congrFun h2' t⟩
    unfold flaggedPureAmp
    rw [flagCoefficient_coe]
    apply Finset.prod_congr rfl
    intro t _
    obtain ⟨ha, hb⟩ := hcoord t
    rw [flagAmp, ha, hb]
    simp
  · rw [ite_eq_right (t := ((flagCoefficient x : ℝ) : ℂ)) hsec]
    unfold flaggedPureAmp
    rcases em (s.1 = s.2) with hs | hs
    · have hx : stringFlags s.1 ≠ x := fun hxv => hsec ⟨hs, hxv⟩
      have ht : ∃ t : Fin n, qutritFlag (tensorPowerEquiv n s.1 t) ≠ x t := by
        by_contra hcon
        push Not at hcon
        exact hx (funext hcon)
      obtain ⟨t, ht⟩ := ht
      apply Finset.prod_eq_zero (Finset.mem_univ t)
      simp [flagAmp, ht]
    · have ht : ∃ t : Fin n, tensorPowerEquiv n s.1 t ≠ tensorPowerEquiv n s.2 t := by
        by_contra hcon
        push Not at hcon
        exact hs ((tensorPowerEquiv n).injective (funext hcon))
      obtain ⟨t, ht⟩ := ht
      apply Finset.prod_eq_zero (Finset.mem_univ t)
      simp [flagAmp, ht]

/-- The pure flagged vector `|φ_x⟩` on the two registers. -/
def flaggedPureVector (n : ℕ) (x : Fin n → Fin 2) :
    PureVector (QutritString n × QutritString n) where
  amp := flaggedPureAmp n x
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace]
    exact flaggedPureAmp_norm n x

/-- The flagged pure vectors are orthonormal. -/
theorem flaggedPureVector_overlap (n : ℕ) (x x' : Fin n → Fin 2) :
    PureVector.overlap (flaggedPureVector n x) (flaggedPureVector n x') =
      if x = x' then 1 else 0 := by
  classical
  unfold PureVector.overlap flaggedPureVector
  have hprod : ∀ s, star (flaggedPureAmp n x s) * flaggedPureAmp n x' s =
      ∏ t, star (flagAmp (x t) (tensorPowerEquiv n s.1 t) (tensorPowerEquiv n s.2 t)) *
        flagAmp (x' t) (tensorPowerEquiv n s.1 t) (tensorPowerEquiv n s.2 t) := by
    intro s
    rw [flaggedPureAmp, flaggedPureAmp, star_prod, ← Finset.prod_mul_distrib]
  simp only [hprod]
  rw [sum_prod_register (fun t i j => star (flagAmp (x t) i j) * flagAmp (x' t) i j)]
  simp only [sum_flagAmp_star_mul]
  rcases eq_or_ne x x' with h | h
  · subst h
    simp
  · rw [ite_eq_right (t := (1 : ℂ)) h]
    have ht : ∃ t : Fin n, x t ≠ x' t := by
      by_contra hcon
      push Not at hcon
      exact h (funext hcon)
    obtain ⟨t, ht⟩ := ht
    apply Finset.prod_eq_zero (Finset.mem_univ t)
    rw [ite_eq_right (t := (1 : ℂ)) ht]

/-- The IID tensor power of `ω_p`, entry by entry: the flagged mixture. -/
theorem flaggedTensorPowerBipartite_matrix (p : unitInterval) (n : ℕ)
    (s s' : QutritString n × QutritString n) :
    ((flaggedQutritState p).tensorPowerBipartite n).matrix s s' =
      ∑ x : Fin n → Fin 2,
        (((p : ℝ) ^ bellFlagCount x * (1 - (p : ℝ)) ^ (n - bellFlagCount x) : ℝ) : ℂ) *
          (flaggedPureAmp n x s * star (flaggedPureAmp n x s')) := by
  classical
  rw [tensorPowerBipartite_matrix_coord]
  have hentry : ∀ t : Fin n,
      (flaggedQutritState p).matrix
          (tensorPowerEquiv n s.1 t, tensorPowerEquiv n s.2 t)
          (tensorPowerEquiv n s'.1 t, tensorPowerEquiv n s'.2 t) =
        ∑ b : Fin 2,
          ((if b = 1 then (p : ℝ) else 1 - (p : ℝ)) : ℂ) *
            flagAmp b (tensorPowerEquiv n s.1 t) (tensorPowerEquiv n s.2 t) *
            star (flagAmp b (tensorPowerEquiv n s'.1 t) (tensorPowerEquiv n s'.2 t)) := by
    intro t
    simp only [flaggedQutritState_matrix, Fin.sum_univ_two]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [h01, ↓reduceIte, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  simp only [hentry]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  have hweight : (∏ t, ((if x t = 1 then (p : ℝ) else 1 - (p : ℝ)) : ℂ)) =
      (((p : ℝ) ^ bellFlagCount x * (1 - (p : ℝ)) ^ (n - bellFlagCount x) : ℝ) : ℂ) := by
    have hcast : ∀ t : Fin n,
        ((if x t = 1 then (p : ℝ) else 1 - (p : ℝ) : ℂ)) =
          (((if x t = 1 then (p : ℝ) else 1 - (p : ℝ)) : ℝ) : ℂ) := by
      intro t
      rcases (by omega : x t = 0 ∨ x t = 1) with h | h <;> simp [h]
    simp only [hcast]
    rw [← Complex.ofReal_prod]
    exact congrArg Complex.ofReal (prod_ite_flag x (p : ℝ))
  unfold flaggedPureAmp
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, star_prod, hweight]
  ring

/-- The IID tensor power of `ω_p` is the flagged mixture. -/
theorem flaggedTensorPowerBipartite_eq_sum (p : unitInterval) (n : ℕ) :
    ((flaggedQutritState p).tensorPowerBipartite n).matrix =
      ∑ x : Fin n → Fin 2,
        ((p : ℝ) ^ bellFlagCount x * (1 - (p : ℝ)) ^ (n - bellFlagCount x)) •
          (flaggedPureVector n x).state.matrix := by
  classical
  ext s s'
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  rw [flaggedTensorPowerBipartite_matrix]
  apply Finset.sum_congr rfl
  intro x _
  have hsmul : ∀ (r : ℝ) (z : ℂ), r • z = ((r : ℝ) : ℂ) * z := by
    intro r z
    rw [Algebra.smul_def, Complex.coe_algebraMap]
  simp only [PureVector.state_matrix, flaggedPureVector, rankOneMatrix_apply, hsmul]

end PureVectors

section Sectors

/-- The qutrit strings with flags `x`, as a function from positions to the
levels carrying the prescribed flag. -/
def flaggedSectorEquiv (n : ℕ) (x : Fin n → Fin 2) :
    {s : QutritString n // stringFlags s = x} ≃ ((t : Fin n) → {i : Fin 3 // qutritFlag i = x t}) where
  toFun s t := ⟨tensorPowerEquiv n s.1 t, by
    have h := congrFun s.2 t
    simpa [stringFlags] using h⟩
  invFun f := ⟨(tensorPowerEquiv n).symm fun t => (f t).1, by
    funext t
    simpa [stringFlags, Equiv.symm_apply_apply] using (f t).2⟩
  left_inv s := by
    apply Subtype.ext
    exact Equiv.symm_apply_apply _ _
  right_inv f := by
    funext t
    apply Subtype.ext
    show tensorPowerEquiv n ((tensorPowerEquiv n).symm fun t' : Fin n => (f t').1) t = (f t).1
    exact congrFun (Equiv.apply_symm_apply (tensorPowerEquiv n) _) t

/-- There are exactly `2 ^ |x|` qutrit strings with flags `x`. -/
theorem card_stringFlags {n : ℕ} (x : Fin n → Fin 2) :
    Fintype.card {s : QutritString n // stringFlags s = x} = 2 ^ bellFlagCount x := by
  classical
  rw [Fintype.card_congr (flaggedSectorEquiv n x), Fintype.card_pi]
  have hpos : ∀ t : Fin n,
      Fintype.card {i : Fin 3 // qutritFlag i = x t} = if x t = 1 then 2 else 1 := by
    intro t
    rcases (by omega : x t = 0 ∨ x t = 1) with h | h
    · simp only [Fintype.card_subtype, h]
      decide
    · simp only [Fintype.card_subtype, h, ite_true]
      decide
  simp only [hpos]
  calc
    (∏ t, if x t = 1 then (2 : ℕ) else 1) =
        (if (1 : Fin 2) = 1 then (2 : ℕ) else 1) ^ bellFlagCount x *
          (if (0 : Fin 2) = 1 then (2 : ℕ) else 1) ^ (n - bellFlagCount x) :=
      prod_flagWeight x (fun b => if b = 1 then 2 else 1)
    _ = 2 ^ bellFlagCount x := by simp

end Sectors

end

end Decoupling.LOCC
