import Decoupling.LOCC.GateSimulation
import QIT.Information.Entropy.EntropyTensorPower

/-!
# Weak-pair preparation and one sign-correction stage

This module formalizes the first stage of the adaptive weak-gate construction:
a zero-Bell preparation of `cos x |00⟩ + i sin x |11⟩`, its four-outcome
controlled-measurement instrument, and the exact signed rotation on every finite
reference. It also identifies the actual two-round LOCC transcripts with the
instrument branches and proves the angle-doubling recursion.

This is only the single-stage component of issue #39. The adaptive
wrong-sign correction loop, high-angle route, finite-tree Bell budget and error
analysis remain open, so neither #39 nor the `hSim` hypothesis of #17 is
discharged here.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix

open QIT

namespace Decoupling.LOCC

noncomputable section

/-- The amplitude vector of the weak entangled pair used in one sign stage. -/
def weakPairAmp (x : ℝ) : Fin 2 × Fin 2 → ℂ :=
  fun z => if z = (0, 0) then (Real.cos x : ℂ)
    else if z = (1, 1) then Complex.I * (Real.sin x : ℂ) else 0

/-- `cos x |00⟩ + i sin x |11⟩`, normalized for every real angle. -/
def weakPair (x : ℝ) : PureVector (Fin 2 × Fin 2) where
  amp := weakPairAmp x
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace]
    simp [dotProduct, weakPairAmp, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.conj_ofReal]
    calc
      (Real.cos x : ℂ) * (Real.cos x : ℂ) -
          Complex.I * (Real.sin x : ℂ) * (Complex.I * (Real.sin x : ℂ)) =
          (Real.cos x : ℂ) ^ 2 - (Complex.I * Complex.I) * (Real.sin x : ℂ) ^ 2 := by ring
      _ = ((Real.cos x ^ 2 + Real.sin x ^ 2 : ℝ) : ℂ) := by
        rw [Complex.I_mul_I]
        push_cast
        ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq]; simp

@[simp] theorem weakPair_amp (x : ℝ) (z : Fin 2 × Fin 2) :
    (weakPair x).amp z = weakPairAmp x z := rfl

@[simp] theorem weakPair_amp_00 (x : ℝ) :
    (weakPair x).amp (0, 0) = (Real.cos x : ℂ) := by simp [weakPairAmp]

@[simp] theorem weakPair_amp_01 (x : ℝ) :
    (weakPair x).amp (0, 1) = 0 := by simp [weakPairAmp]

@[simp] theorem weakPair_amp_10 (x : ℝ) :
    (weakPair x).amp (1, 0) = 0 := by simp [weakPairAmp]

@[simp] theorem weakPair_amp_11 (x : ℝ) :
    (weakPair x).amp (1, 1) = Complex.I * (Real.sin x : ℂ) := by simp [weakPairAmp]

theorem weakPair_vector_formula (x : ℝ) (z : Fin 2 × Fin 2) :
    (weakPair x).amp z =
      (if z = (0, 0) then (Real.cos x : ℂ) else 0) +
        (if z = (1, 1) then Complex.I * (Real.sin x : ℂ) else 0) := by
  rcases z with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [weakPairAmp]

private lemma eigenvalues₀_diagonal_fin_two (d : Fin 2 → ℝ) (hd : d 1 ≤ d 0)
    (hD : (Matrix.diagonal fun i => (d i : ℂ)).IsHermitian) :
    hD.eigenvalues₀ = ![d 0, d 1] := by
  have h := hD.sort_roots_charpoly_eq_eigenvalues₀
  rw [Matrix.charpoly_diagonal, Fin.prod_univ_two,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _))] at h
  simp at h
  have hs := Multiset.sort_cons (d 0) ({d 1} : Multiset ℝ)
    (fun x1 x2 : ℝ => x2 ≤ x1) (by
      intro b hb
      rw [Multiset.mem_singleton] at hb
      subst b
      exact hd)
  rw [hs, Multiset.sort_singleton] at h
  have h0 := (List.cons.inj h).1
  have h1 := (List.cons.inj (List.cons.inj h).2).1
  funext i
  fin_cases i
  · simpa using h0.symm
  · change hD.eigenvalues₀ ⟨1, by simp⟩ = d 1
    convert h1.symm using 1
    apply congrArg hD.eigenvalues₀
    apply Fin.ext
    rfl

private lemma eigenvalues₀_diagonal_fin_two_of_le (d : Fin 2 → ℝ) (hd : d 0 ≤ d 1)
    (hD : (Matrix.diagonal fun i => (d i : ℂ)).IsHermitian) :
    hD.eigenvalues₀ = ![d 1, d 0] := by
  have h := hD.sort_roots_charpoly_eq_eigenvalues₀
  rw [Matrix.charpoly_diagonal, Fin.prod_univ_two,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _))] at h
  simp at h
  have hcomm : (d 0 ::ₘ ({d 1} : Multiset ℝ)) = (d 1 ::ₘ {d 0}) :=
    Multiset.cons_swap _ _ _
  rw [hcomm] at h
  have hs := Multiset.sort_cons (d 1) ({d 0} : Multiset ℝ)
    (fun x1 x2 : ℝ => x2 ≤ x1) (by
      intro b hb
      rw [Multiset.mem_singleton] at hb
      subst b
      exact hd)
  rw [hs, Multiset.sort_singleton] at h
  have h0 := (List.cons.inj h).1
  have h1 := (List.cons.inj (List.cons.inj h).2).1
  funext i
  fin_cases i
  · simpa using h0.symm
  · change hD.eigenvalues₀ ⟨1, by simp⟩ = d 0
    convert h1.symm using 1
    apply congrArg hD.eigenvalues₀
    apply Fin.ext
    rfl

private lemma schmidtProb_of_marginalB_eq {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ψ : PureVector (a × b)) {D : CMatrix b}
    (hm : ψ.state.marginalB.matrix = D) (hD : D.IsHermitian) (i : ℕ)
    (hi : i < Fintype.card b) :
    schmidtProb ψ i = hD.eigenvalues₀ ⟨i, hi⟩ := by
  subst D
  simp [schmidtProb, hi]

/-- The two diagonal entries before sorting. -/
private def weakPairDiagonal (x : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then Real.cos x ^ 2 else Real.sin x ^ 2

/-- The Bob marginal is diagonal with entries `cos²x, sin²x`. -/
theorem weakPair_marginalB_matrix (x : ℝ) :
    (weakPair x).state.marginalB.matrix = Matrix.diagonal
      (fun i : Fin 2 => (weakPairDiagonal x i : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [State.marginalB, partialTraceA, weakPair, weakPairAmp, weakPairDiagonal, Matrix.diagonal]
  · simp only [← Complex.ofReal_cos, Complex.conj_ofReal]
    push_cast
    ring
  · simp only [← Complex.ofReal_sin, Complex.conj_ofReal]
    calc
      -(Complex.I * (Real.sin x : ℂ) * (Complex.I * (Real.sin x : ℂ))) =
          -(Complex.I * Complex.I) * (Real.sin x : ℂ) ^ 2 := by ring
      _ = (Real.sin x : ℂ) ^ 2 := by rw [Complex.I_mul_I]; ring

theorem weakPair_schmidtProb_of_cos_dominant (x : ℝ)
    (h : Real.sin x ^ 2 ≤ Real.cos x ^ 2) :
    schmidtProb (weakPair x) 0 = Real.cos x ^ 2 ∧
      schmidtProb (weakPair x) 1 = Real.sin x ^ 2 := by
  have hD : (Matrix.diagonal fun i => (weakPairDiagonal x i : ℂ)).IsHermitian := by
    rw [← weakPair_marginalB_matrix x]
    exact (weakPair x).state.marginalB.pos.isHermitian
  have heig := eigenvalues₀_diagonal_fin_two (weakPairDiagonal x)
    (by simpa [weakPairDiagonal] using h) hD
  constructor
  · rw [schmidtProb_of_marginalB_eq (weakPair x) (weakPair_marginalB_matrix x) hD 0 (by simp),
      heig]
    simp [weakPairDiagonal]
  · rw [schmidtProb_of_marginalB_eq (weakPair x) (weakPair_marginalB_matrix x) hD 1 (by simp),
      heig]
    rfl

theorem weakPair_schmidtProb_of_sin_dominant (x : ℝ)
    (h : Real.cos x ^ 2 ≤ Real.sin x ^ 2) :
    schmidtProb (weakPair x) 0 = Real.sin x ^ 2 ∧
      schmidtProb (weakPair x) 1 = Real.cos x ^ 2 := by
  have hD : (Matrix.diagonal fun i => (weakPairDiagonal x i : ℂ)).IsHermitian := by
    rw [← weakPair_marginalB_matrix x]
    exact (weakPair x).state.marginalB.pos.isHermitian
  have heig := eigenvalues₀_diagonal_fin_two_of_le (weakPairDiagonal x)
    (by simpa [weakPairDiagonal] using h) hD
  constructor
  · rw [schmidtProb_of_marginalB_eq (weakPair x) (weakPair_marginalB_matrix x) hD 0 (by simp),
      heig]
    simp [weakPairDiagonal]
  · rw [schmidtProb_of_marginalB_eq (weakPair x) (weakPair_marginalB_matrix x) hD 1 (by simp),
      heig]
    rfl

@[simp] theorem weakPair_schmidtProb_eq_zero (x : ℝ) {i : ℕ} (hi : 2 ≤ i) :
    schmidtProb (weakPair x) i = 0 :=
  schmidtProb_eq_zero_of_card_le (weakPair x) (by simpa using hi)

/-- A canonical supplied Bell pair on two qubits. -/
def canonicalBellPair : PureVector (Fin 2 × Fin 2) :=
  PureVector.maximallyEntangled (Equiv.refl (Fin 2))

theorem canonicalBellPair_marginalB_matrix :
    canonicalBellPair.state.marginalB.matrix =
      Matrix.diagonal (fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)) := by
  have hm : canonicalBellPair.state.marginalB = State.maximallyMixed (Fin 2) :=
    PureVector.maximallyEntangled_marginalB (Equiv.refl (Fin 2))
  rw [hm, State.maximallyMixed_matrix]
  ext i j
  by_cases hij : i = j <;> simp [Matrix.diagonal, hij]

@[simp] theorem canonicalBellPair_schmidtProb_zero :
    schmidtProb canonicalBellPair 0 = 1 / 2 := by
  have hD : (Matrix.diagonal fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)).IsHermitian := by
    rw [← canonicalBellPair_marginalB_matrix]
    exact canonicalBellPair.state.marginalB.pos.isHermitian
  have heig := eigenvalues₀_diagonal_fin_two (fun _ : Fin 2 => (1 / 2 : ℝ)) le_rfl hD
  rw [schmidtProb_of_marginalB_eq canonicalBellPair canonicalBellPair_marginalB_matrix hD 0
    (by simp), heig]
  norm_num

@[simp] theorem canonicalBellPair_schmidtProb_one :
    schmidtProb canonicalBellPair 1 = 1 / 2 := by
  have hD : (Matrix.diagonal fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)).IsHermitian := by
    rw [← canonicalBellPair_marginalB_matrix]
    exact canonicalBellPair.state.marginalB.pos.isHermitian
  have heig := eigenvalues₀_diagonal_fin_two (fun _ : Fin 2 => (1 / 2 : ℝ)) le_rfl hD
  rw [schmidtProb_of_marginalB_eq canonicalBellPair canonicalBellPair_marginalB_matrix hD 1
    (by simp), heig]
  rfl

private lemma diagonal_mem_unitaryGroup {n : Type} [Fintype n] [DecidableEq n]
    (d : n → ℂ) (hd : ∀ i, star (d i) * d i = 1) :
    Matrix.diagonal d ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hct : (Matrix.diagonal d)ᴴ = Matrix.diagonal (fun i => star (d i)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.diagonal]
    · have hji : j ≠ i := Ne.symm hij
      simp [Matrix.diagonal, hij, hji]
  rw [hct, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simpa [Matrix.diagonal, mul_comm] using hd i
  · simp [Matrix.diagonal, hij]

/-- Bob's `diag(1,-1)` phase, relating `x` and `-x`. -/
def weakSignPhase : CMatrix (Fin 2) := Matrix.diagonal ![1, -1]

theorem weakSignPhase_mem_unitaryGroup : weakSignPhase ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply diagonal_mem_unitaryGroup
  intro i
  fin_cases i <;> simp

/-- The exact local-phase formula for a negative angle. -/
theorem weakPair_neg_localPhase (x : ℝ) (i j : Fin 2) :
    (weakPair (-x)).amp (i, j) = ∑ k : Fin 2,
      (weakPair x).amp (i, k) * weakSignPhase k j := by
  fin_cases i <;> fin_cases j <;>
    simp [weakPairAmp, weakSignPhase, Matrix.diagonal, Real.cos_neg, Real.sin_neg]

theorem sin_sq_le_cos_sq_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    Real.sin x ^ 2 ≤ Real.cos x ^ 2 := by
  have hx2 : x ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := (sq_le_sq).2 (by simpa using hx)
  have hs : Real.sin x ^ 2 ≤ x ^ 2 := Real.sin_sq_le_sq
  nlinarith [Real.cos_sq_add_sin_sq x]

theorem weakPair_schmidtProb_small {x : ℝ} (hx : |x| ≤ 1 / 2) :
    schmidtProb (weakPair x) 0 = Real.cos x ^ 2 ∧
      schmidtProb (weakPair x) 1 = Real.sin x ^ 2 :=
  weakPair_schmidtProb_of_cos_dominant x (sin_sq_le_cos_sq_of_abs_le_half hx)

theorem canonicalBellPair_schmidtMajorizedBy_weakPair {x : ℝ} (hx : |x| ≤ 1 / 2) :
    SchmidtMajorizedBy canonicalBellPair (weakPair x) := by
  have hp := weakPair_schmidtProb_small hx
  have hx2 : x ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := (sq_le_sq).2 (by simpa using hx)
  have hs : Real.sin x ^ 2 ≤ x ^ 2 := Real.sin_sq_le_sq
  have hcos : (1 / 2 : ℝ) ≤ Real.cos x ^ 2 := by
    nlinarith [Real.cos_sq_add_sin_sq x]
  intro k
  cases k with
  | zero => rw [schmidtPrefix_zero, schmidtPrefix_zero]
  | succ k =>
      cases k with
      | zero =>
          simp [schmidtPrefix, hp.1]
          simpa [one_div] using hcos
      | succ k =>
          rw [schmidtPrefix_eq_one_of_card_le canonicalBellPair (by simp),
            schmidtPrefix_eq_one_of_card_le (weakPair x) (by simp)]

/-- The explicit finite adaptive LOCC tree obtained from Nielsen majorization. -/
def weakPairPreparation (x : ℝ) (hx : |x| ≤ 1 / 2) :
    MultiRoundLOCC (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  Classical.choose (exists_multiRoundLOCC_of_schmidtMajorizedBy canonicalBellPair (weakPair x)
    (canonicalBellPair_schmidtMajorizedBy_weakPair hx))

theorem weakPairPreparation_maxBellCost (x : ℝ) (hx : |x| ≤ 1 / 2) :
    (weakPairPreparation x hx).maxBellCost = 0 :=
  (Classical.choose_spec (exists_multiRoundLOCC_of_schmidtMajorizedBy canonicalBellPair
    (weakPair x) (canonicalBellPair_schmidtMajorizedBy_weakPair hx))).1

theorem weakPairPreparation_realization (x : ℝ) (hx : |x| ≤ 1 / 2) :
    (weakPairPreparation x hx).realization.applyState canonicalBellPair.state = (weakPair x).state :=
  (Classical.choose_spec (exists_multiRoundLOCC_of_schmidtMajorizedBy canonicalBellPair
    (weakPair x) (canonicalBellPair_schmidtMajorizedBy_weakPair hx))).2

/-- One supplied Bell pair deterministically prepares the weak pair at zero additional cost. -/
theorem exists_weakPair_preparation {x : ℝ} (_hx0 : 0 < |x|) (hx : |x| ≤ 1 / 2) :
    ∃ P : MultiRoundLOCC (Fin 2) (Fin 2) (Fin 2) (Fin 2),
      P.maxBellCost = 0 ∧
        P.realization.applyState canonicalBellPair.state = (weakPair x).state := by
  exact ⟨weakPairPreparation x hx, weakPairPreparation_maxBellCost x hx,
    weakPairPreparation_realization x hx⟩

/-- The real row-vector amplitudes of the two X-basis outcome bras. -/
def xBra (m q : Fin 2) : ℂ :=
  (((if m = 1 ∧ q = 1 then -1 else 1 : ℝ) / Real.sqrt 2 : ℝ) : ℂ)

private lemma xBra_orthogonal (q q' : Fin 2) :
    (∑ m : Fin 2, star (xBra m q) * xBra m q') = if q = q' then 1 else 0 := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)))
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  fin_cases q <;> fin_cases q' <;>
    simp [xBra, Fin.sum_univ_two] <;> field_simp [hs] <;> ring_nf <;> rw [hs2]

/-- Controlled involution on a system qubit, with the spectator system retained. -/
def controlledInvolution {a : Type} [Fintype a] [DecidableEq a]
    (A : CMatrix a) : CMatrix (a × Fin 2) :=
  fun iq jr => if iq.2 = jr.2 then
    (if iq.2 = 0 then (1 : CMatrix a) iq.1 jr.1 else A iq.1 jr.1) else 0

/-- The local X-measurement Kraus operator after discarding the resource qubit. -/
def xMeasurementKraus {a : Type} [Fintype a] [DecidableEq a] (m : Fin 2) :
    Matrix a (a × Fin 2) ℂ :=
  fun i jq => xBra m jq.2 * (1 : CMatrix a) i jq.1

/-- Measurement after the controlled involution, as one explicit local Kraus operator. -/
def controlledXKraus {a : Type} [Fintype a] [DecidableEq a]
    (A : CMatrix a) (m : Fin 2) : Matrix a (a × Fin 2) ℂ :=
  fun i jq => xBra m jq.2 *
    (if jq.2 = 0 then (1 : CMatrix a) i jq.1 else A i jq.1)

theorem controlledXKraus_eq_measurement_mul_controlled {a : Type} [Fintype a] [DecidableEq a]
    (A : CMatrix a) (m : Fin 2) :
    controlledXKraus A m = xMeasurementKraus m * controlledInvolution A := by
  ext i jq
  rcases jq with ⟨j, q⟩
  fin_cases q <;>
    simp [controlledXKraus, xMeasurementKraus, controlledInvolution, Matrix.mul_apply,
      Fintype.sum_prod_type, Matrix.one_apply]

theorem controlledInvolution_mul_self {a : Type} [Fintype a] [DecidableEq a]
    (A : CMatrix a) (hA2 : A * A = 1) :
    controlledInvolution A * controlledInvolution A = 1 := by
  ext iq jr
  rcases iq with ⟨i, q⟩
  rcases jr with ⟨j, r⟩
  fin_cases q <;> fin_cases r <;>
    simp [controlledInvolution, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  have h := congrFun (congrFun hA2 i) j
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

private lemma xMeasurementKraus_krausAdjoint_one {a : Type} [Fintype a] [DecidableEq a] :
    MatrixMap.krausAdjoint (fun m : Fin 2 => xMeasurementKraus (a := a) m) 1 = 1 := by
  ext jq jr
  rcases jq with ⟨j, q⟩
  rcases jr with ⟨j', q'⟩
  by_cases hjj : j = j'
  · subst j'
    simp [MatrixMap.krausAdjoint, xMeasurementKraus, Matrix.mul_apply, Matrix.one_apply]
    simpa [Fin.sum_univ_two] using xBra_orthogonal q q'
  · have hjj' : j' ≠ j := Ne.symm hjj
    simp [MatrixMap.krausAdjoint, xMeasurementKraus, Matrix.mul_apply, Matrix.one_apply, hjj, hjj']

theorem controlledInvolution_isHermitian {a : Type} [Fintype a] [DecidableEq a]
    (A : CMatrix a) (hA : A.IsHermitian) :
    (controlledInvolution A).IsHermitian := by
  have hAentries : ∀ i j, star (A i j) = A j i := by
    intro i j
    have h := congrFun (congrFun hA j) i
    exact h
  ext jq ir
  rcases jq with ⟨j, q⟩
  rcases ir with ⟨i, r⟩
  fin_cases q <;> fin_cases r <;>
    simp [controlledInvolution, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
  exact (hAentries i j).symm

private lemma controlledInvolution_conjTranspose_mul_self {a : Type} [Fintype a] [DecidableEq a]
    (A : CMatrix a) (hA : A.IsHermitian) (hA2 : A * A = 1) :
    (controlledInvolution A)ᴴ * controlledInvolution A = 1 := by
  rw [(controlledInvolution_isHermitian A hA).eq]
  exact controlledInvolution_mul_self A hA2

theorem controlledXKraus_krausAdjoint_one {a : Type} [Fintype a] [DecidableEq a]
    (A : CMatrix a) (hA : A.IsHermitian) (hA2 : A * A = 1) :
    MatrixMap.krausAdjoint (controlledXKraus A) 1 = 1 := by
  have hM := xMeasurementKraus_krausAdjoint_one (a := a)
  simp only [MatrixMap.krausAdjoint, Matrix.mul_one] at hM ⊢
  simp_rw [controlledXKraus_eq_measurement_mul_controlled]
  calc
    (∑ m : Fin 2, (xMeasurementKraus (a := a) m * controlledInvolution A)ᴴ *
        (xMeasurementKraus (a := a) m * controlledInvolution A)) =
        ∑ m : Fin 2, (controlledInvolution A)ᴴ *
          ((xMeasurementKraus (a := a) m)ᴴ * xMeasurementKraus (a := a) m) *
            controlledInvolution A := by
      apply Finset.sum_congr rfl
      intro m _
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = (controlledInvolution A)ᴴ *
        (∑ m : Fin 2, (xMeasurementKraus (a := a) m)ᴴ * xMeasurementKraus (a := a) m) *
          controlledInvolution A := by
      simp only [Matrix.mul_sum, Matrix.sum_mul]
    _ = 1 := by rw [hM, Matrix.mul_one, controlledInvolution_conjTranspose_mul_self A hA hA2]

private lemma krausEffect_le_one_of_krausAdjoint_one {a b κ : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype κ] [DecidableEq κ]
    (K : κ → Matrix b a ℂ) (hsum : MatrixMap.krausAdjoint K 1 = 1) (m : κ) :
    (K m)ᴴ * K m ≤ 1 := by
  have hsum' : (∑ k : κ, (K k)ᴴ * K k) = 1 := by
    simpa [MatrixMap.krausAdjoint] using hsum
  have h := Finset.sum_erase_add (Finset.univ : Finset κ) (fun k => (K k)ᴴ * K k)
    (Finset.mem_univ m)
  rw [hsum'] at h
  have hcomp : (1 : CMatrix a) - (K m)ᴴ * K m =
      ∑ k ∈ Finset.univ.erase m, (K k)ᴴ * K k := by
    rw [← h]
    abel
  rw [Matrix.le_iff, hcomp]
  exact Matrix.posSemidef_sum _ (fun k _ => Matrix.posSemidef_conjTranspose_mul_self (K k))

/-- The total local channel obtained by forgetting the X outcome. -/
def controlledXChannel {a : Type} [Fintype a] [DecidableEq a]
    (A : CMatrix a) (hA : A.IsHermitian) (hA2 : A * A = 1) : Channel (a × Fin 2) a :=
  channelOfKraus (controlledXKraus A) (controlledXKraus_krausAdjoint_one A hA hA2)

/-- A complete two-outcome local controlled-involution/X-measurement instrument. -/
def controlledXInstrument {a : Type} [Fintype a] [DecidableEq a]
    (A : CMatrix a) (hA : A.IsHermitian) (hA2 : A * A = 1) :
    FiniteInstrument (a × Fin 2) a (Fin 2) where
  branch m := MatrixMap.ofKraus (fun _ : Unit => controlledXKraus A m)
  branchTraceNonincreasingCP m :=
    tniCP_singleKraus_of_conjTranspose_mul_le_one _
      (krausEffect_le_one_of_krausAdjoint_one (controlledXKraus A)
        (controlledXKraus_krausAdjoint_one A hA hA2) m)
  total := controlledXChannel A hA hA2
  sum_branch_eq_total := by
    apply LinearMap.ext
    intro X
    simp [controlledXChannel, channelOfKraus, MatrixMap.ofKraus]

@[simp] theorem controlledXInstrument_branch_apply {a : Type} [Fintype a] [DecidableEq a]
    (A : CMatrix a) (hA : A.IsHermitian) (hA2 : A * A = 1) (m : Fin 2) (X : CMatrix (a × Fin 2)) :
    (controlledXInstrument A hA hA2).branch m X = controlledXKraus A m * X * (controlledXKraus A m)ᴴ := by
  simp [controlledXInstrument, MatrixMap.ofKraus]

/-- The joint four-outcome Kraus operator before the middle-register permutation. -/
def stageKraus {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (A : CMatrix a) (B : CMatrix b) (mn : Fin 2 × Fin 2) :
    Matrix (a × b) ((a × Fin 2) × (b × Fin 2)) ℂ :=
  Matrix.kronecker (controlledXKraus A mn.1) (controlledXKraus B mn.2)

private lemma sum_kronecker_sum {a b c d κ ι : Type} [Fintype a] [Fintype b]
    [Fintype c] [Fintype d] [Fintype κ] [Fintype ι]
    (E : κ → Matrix a b ℂ) (F : ι → Matrix c d ℂ) :
    (∑ k, ∑ i, Matrix.kronecker (E k) (F i)) =
      Matrix.kronecker (∑ k, E k) (∑ i, F i) := by
  ext ij lm
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.sum_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma stageKraus_krausAdjoint_one {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    MatrixMap.krausAdjoint (stageKraus A B) 1 = 1 := by
  have hAsum : (∑ m : Fin 2, (controlledXKraus A m)ᴴ * controlledXKraus A m) = 1 := by
    simpa [MatrixMap.krausAdjoint] using controlledXKraus_krausAdjoint_one A hA hA2
  have hBsum : (∑ n : Fin 2, (controlledXKraus B n)ᴴ * controlledXKraus B n) = 1 := by
    simpa [MatrixMap.krausAdjoint] using controlledXKraus_krausAdjoint_one B hB hB2
  simp only [MatrixMap.krausAdjoint, Matrix.mul_one, stageKraus]
  simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  rw [Fintype.sum_prod_type]
  change (∑ m : Fin 2, ∑ n : Fin 2, Matrix.kronecker
    ((controlledXKraus A m)ᴴ * controlledXKraus A m)
    ((controlledXKraus B n)ᴴ * controlledXKraus B n)) = 1
  rw [sum_kronecker_sum, hAsum, hBsum]
  simp only [Matrix.kronecker, Matrix.one_kronecker_one]

private lemma kron_ofKraus_unit_apply {a b c d : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (K : Matrix c a ℂ) (L : Matrix d b ℂ) (X : CMatrix (a × b)) :
    MatrixMap.kron (MatrixMap.ofKraus (fun _ : Unit => K))
        (MatrixMap.ofKraus (fun _ : Unit => L)) X =
      MatrixMap.ofKraus (fun _ : Unit => Matrix.kronecker K L) X := by
  classical
  rw [MatrixMap.map_eq_sum_single (MatrixMap.kron
      (MatrixMap.ofKraus (fun _ : Unit => K)) (MatrixMap.ofKraus (fun _ : Unit => L))) X,
    MatrixMap.map_eq_sum_single
      (MatrixMap.ofKraus (fun _ : Unit => Matrix.kronecker K L)) X]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro p' _
  rcases p with ⟨i, j⟩
  rcases p' with ⟨i', j'⟩
  congr 1
  rw [single_prod_eq_kronecker_single, MatrixMap.kron_apply_kronecker]
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk,
    Fintype.univ_unit, Finset.sum_singleton]
  simp only [Matrix.kronecker]
  rw [Matrix.conjTranspose_kronecker]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

/-- All four branches form one trace-preserving finite instrument. -/
def stageInstrument {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (A : CMatrix a) (B : CMatrix b) (hA : A.IsHermitian) (hA2 : A * A = 1)
    (hB : B.IsHermitian) (hB2 : B * B = 1) :
    FiniteInstrument ((a × Fin 2) × (b × Fin 2)) (a × b) (Fin 2 × Fin 2) where
  branch mn := MatrixMap.ofKraus (fun _ : Unit => stageKraus A B mn)
  branchTraceNonincreasingCP mn :=
    tniCP_singleKraus_of_conjTranspose_mul_le_one _
      (krausEffect_le_one_of_krausAdjoint_one (stageKraus A B)
        (stageKraus_krausAdjoint_one A B hA hA2 hB hB2) mn)
  total := channelOfKraus (stageKraus A B) (stageKraus_krausAdjoint_one A B hA hA2 hB hB2)
  sum_branch_eq_total := by
    apply LinearMap.ext
    intro X
    simp [channelOfKraus, MatrixMap.ofKraus]

/-- The same construction as a two-round adaptive LOCC tree with zero Bell cost. -/
def oneSignStageProtocol {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (A : CMatrix a) (B : CMatrix b) (hA : A.IsHermitian) (hA2 : A * A = 1)
    (hB : B.IsHermitian) (hB2 : B * B = 1) :
    MultiRoundLOCC (a × Fin 2) (b × Fin 2) a b :=
  .alice (controlledXInstrument A hA hA2) (fun _ => 0) (fun _ =>
    .bob (controlledXInstrument B hB hB2) (fun _ => 0) (fun _ =>
      .terminal (Channel.idChannel a) (Channel.idChannel b)))

@[simp] theorem oneSignStageProtocol_maxBellCost {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    (oneSignStageProtocol A B hA hA2 hB hB2).maxBellCost = 0 := by
  simp [oneSignStageProtocol, MultiRoundLOCC.maxBellCost]

/-- The exact map contributed by Alice outcome `m` followed by Bob outcome `n` in
`oneSignStageProtocol`: Alice's lifted branch, then Bob's lifted branch, then the
identity terminal leaf. -/
def oneSignStageTranscriptMap {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1)
    (mn : Fin 2 × Fin 2) : MatrixMap ((a × Fin 2) × (b × Fin 2)) (a × b) :=
  ((Channel.idChannel a).prod (Channel.idChannel b)).map.comp
    (((prodIdLeft (controlledXInstrument B hB hB2) (a := a)).branch mn.2).comp
      (((controlledXInstrument A hA hA2).prodIdRight (R := b × Fin 2)).branch mn.1))

/-- A concrete two-round transcript is the tensor product of its local branch maps,
with Alice on the left and Bob on the right. -/
theorem oneSignStageTranscriptMap_apply {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1)
    (mn : Fin 2 × Fin 2) (X : CMatrix ((a × Fin 2) × (b × Fin 2))) :
    oneSignStageTranscriptMap A B hA hA2 hB hB2 mn X =
      MatrixMap.kron ((controlledXInstrument A hA hA2).branch mn.1)
        ((controlledXInstrument B hB hB2).branch mn.2) X := by
  simp only [oneSignStageTranscriptMap, FiniteInstrument.prodIdRight_branch,
    prodIdLeft_branch, Channel.prod, LinearMap.comp_apply]
  rw [kron_idChannel_idChannel_apply]
  rw [MatrixMap.kron_comp_apply_general]
  simp only [Channel.idChannel_map_eq_linearMap_id, LinearMap.comp_id, LinearMap.id_comp]

/-- Every concrete Alice/Bob transcript is exactly the corresponding joint
instrument branch, hence the `stageKraus` sandwich map. -/
theorem oneSignStageTranscriptMap_eq_stageInstrument_branch {a b : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (A : CMatrix a) (B : CMatrix b) (hA : A.IsHermitian) (hA2 : A * A = 1)
    (hB : B.IsHermitian) (hB2 : B * B = 1) (mn : Fin 2 × Fin 2) :
    oneSignStageTranscriptMap A B hA hA2 hB hB2 mn =
      (stageInstrument A B hA hA2 hB hB2).branch mn := by
  apply LinearMap.ext
  intro X
  rw [oneSignStageTranscriptMap_apply]
  change MatrixMap.kron
      (MatrixMap.ofKraus (fun _ : Unit => controlledXKraus A mn.1))
      (MatrixMap.ofKraus (fun _ : Unit => controlledXKraus B mn.2)) X =
    MatrixMap.ofKraus (fun _ : Unit => Matrix.kronecker
      (controlledXKraus A mn.1) (controlledXKraus B mn.2)) X
  exact kron_ofKraus_unit_apply _ _ _

@[simp] theorem oneSignStageTranscriptMap_apply_stageKraus {a b : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (A : CMatrix a) (B : CMatrix b) (hA : A.IsHermitian) (hA2 : A * A = 1)
    (hB : B.IsHermitian) (hB2 : B * B = 1) (mn : Fin 2 × Fin 2)
    (X : CMatrix ((a × Fin 2) × (b × Fin 2))) :
    oneSignStageTranscriptMap A B hA hA2 hB hB2 mn X =
      stageKraus A B mn * X * (stageKraus A B mn)ᴴ := by
  rw [oneSignStageTranscriptMap_eq_stageInstrument_branch]
  simp [stageInstrument, MatrixMap.ofKraus]

/-- The actual LOCC realization is exactly the sum of its four explicit
Alice-outcome/Bob-outcome transcript maps. -/
theorem oneSignStageProtocol_realization_map {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    (oneSignStageProtocol A B hA hA2 hB hB2).realization.map =
      ∑ mn : Fin 2 × Fin 2, oneSignStageTranscriptMap A B hA hA2 hB hB2 mn := by
  apply LinearMap.ext
  intro X
  simp only [oneSignStageProtocol, MultiRoundLOCC.realization, instrumentChannel,
    FiniteInstrument.prodIdRight_branch, prodIdLeft_branch, Channel.prod,
    LinearMap.sum_apply, LinearMap.comp_apply, oneSignStageTranscriptMap]
  rw [Fintype.sum_prod_type]

/-- Forgetting the classical transcript of the actual LOCC tree gives exactly the
total channel of the complete four-outcome joint instrument. -/
theorem oneSignStageProtocol_realization_map_eq_stageInstrument_total {a b : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (A : CMatrix a) (B : CMatrix b) (hA : A.IsHermitian) (hA2 : A * A = 1)
    (hB : B.IsHermitian) (hB2 : B * B = 1) :
    (oneSignStageProtocol A B hA hA2 hB hB2).realization.map =
      (stageInstrument A B hA hA2 hB hB2).total.map := by
  rw [oneSignStageProtocol_realization_map]
  simp_rw [oneSignStageTranscriptMap_eq_stageInstrument_branch]
  exact (stageInstrument A B hA hA2 hB hB2).sum_branch_eq_total

/-- Outcome parity: zero for equal outcomes and one for unequal outcomes. -/
def outcomeParity (m n : Fin 2) : Fin 2 := if m = n then 0 else 1

/-- The sign selected by outcome parity. -/
def outcomeSign (m n : Fin 2) : ℝ := if m = n then 1 else -1

private lemma xBra_zero_product (m n : Fin 2) :
    xBra m 0 * xBra n 0 = 1 / 2 := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)))
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  fin_cases m <;> fin_cases n <;> simp [xBra] <;> field_simp [hs] <;> ring_nf <;> rw [hs2]

private lemma xBra_one_product (m n : Fin 2) :
    xBra m 1 * xBra n 1 = (outcomeSign m n : ℂ) / 2 := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)))
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  fin_cases m <;> fin_cases n <;> simp [xBra, outcomeSign] <;> field_simp [hs] <;> ring_nf <;> rw [hs2]

private lemma sin_outcomeSign (m n : Fin 2) (x : ℝ) :
    Real.sin (outcomeSign m n * x) = outcomeSign m n * Real.sin x := by
  fin_cases m <;> fin_cases n <;> simp [outcomeSign, Real.sin_neg]

private lemma cos_outcomeSign (m n : Fin 2) (x : ℝ) :
    Real.cos (outcomeSign m n * x) = Real.cos x := by
  fin_cases m <;> fin_cases n <;> simp [outcomeSign, Real.cos_neg]

private lemma complex_sin_outcomeSign (m n : Fin 2) (x : ℝ) :
    Complex.sin (outcomeSign m n * (x : ℂ)) = outcomeSign m n * Complex.sin (x : ℂ) := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, sin_outcomeSign]
  simp

private lemma complex_cos_outcomeSign (m n : Fin 2) (x : ℝ) :
    Complex.cos (outcomeSign m n * (x : ℂ)) = Complex.cos (x : ℂ) := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, cos_outcomeSign]
  exact Complex.ofReal_cos x

private lemma xBra_one_product_mul_right (m n : Fin 2) (u v : ℂ) :
    xBra m 1 * u * (xBra n 1 * v) = (outcomeSign m n : ℂ) / 2 * (u * v) := by
  calc
    xBra m 1 * u * (xBra n 1 * v) = (xBra m 1 * xBra n 1) * (u * v) := by ring
    _ = (outcomeSign m n : ℂ) / 2 * (u * v) := by rw [xBra_one_product]

/-- The joint Kraus operator with the input register ordered as `(AB)(resource)`. -/
def alignedStageKraus {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (A : CMatrix a) (B : CMatrix b) (m n : Fin 2) :
    Matrix (a × b) ((a × b) × (Fin 2 × Fin 2)) ℂ :=
  fun p spq => controlledXKraus A m p.1 (spq.1.1, spq.2.1) *
    controlledXKraus B n p.2 (spq.1.2, spq.2.2)

/-- The aligned operator is exactly the tensor product of the two local Kraus operators. -/
@[simp] theorem alignedStageKraus_eq_stageKraus {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (A : CMatrix a) (B : CMatrix b) (m n : Fin 2)
    (i : a) (j : b) (i' : a) (j' : b) (q r : Fin 2) :
    alignedStageKraus A B m n (i, j) ((i', j'), (q, r)) =
      stageKraus A B (m, n) (i, j) ((i', q), (j', r)) := by
  rfl

/-- Contracting one joint Kraus operator with the weak pair gives the signed rotation. -/
theorem alignedStageKraus_weakPair_row {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (x : ℝ) (A : CMatrix a) (B : CMatrix b) (m n : Fin 2)
    (p p' : a × b) :
    (∑ qr : Fin 2 × Fin 2, alignedStageKraus A B m n p (p', qr) * (weakPair x).amp qr) =
      ((1 / 2 : ℂ) • rotationGate (outcomeSign m n * x) A B) p p' := by
  rcases p with ⟨i, j⟩
  rcases p' with ⟨i', j'⟩
  simp [alignedStageKraus, controlledXKraus, weakPairAmp, Fintype.sum_prod_type,
    Fin.sum_univ_two, xBra_zero_product, rotationGate,
    complex_sin_outcomeSign, complex_cos_outcomeSign, Matrix.kronecker, Matrix.one_apply]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj] <;>
    rw [xBra_one_product_mul_right] <;> ring

private lemma sandwich_kronecker_rankOne_of_row {s t q : Type}
    [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t] [Fintype q] [DecidableEq q]
    (K : Matrix t (s × q) ℂ) (L : Matrix t s ℂ) (w : q → ℂ) (X : CMatrix s)
    (hrow : ∀ i p, (∑ r, K i (p, r) * w r) = L i p) :
    K * Matrix.kronecker X (rankOneMatrix w) * Kᴴ = L * X * Lᴴ := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    rankOneMatrix_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Finset.sum_mul]
  have hinner : ∀ p p', (∑ r' : q, ∑ r : q,
      K i (p, r) * (X p p' * (w r * star (w r'))) * star (K j (p', r'))) =
      L i p * X p p' * star (L j p') := by
    intro p p'
    calc
      (∑ r' : q, ∑ r : q,
          K i (p, r) * (X p p' * (w r * star (w r'))) * star (K j (p', r'))) =
          (∑ r : q, K i (p, r) * w r) * X p p' *
            star (∑ r' : q, K j (p', r') * w r') := by
        simp only [star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r' _
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ = L i p * X p p' * star (L j p') := by rw [hrow, hrow]
  calc
    _ = ∑ p' : s, ∑ p : s, ∑ r' : q, ∑ r : q,
        K i (p, r) * (X p p' * (w r * star (w r'))) * star (K j (p', r')) := by
      apply Finset.sum_congr rfl
      intro p' _
      exact Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun (r' : q) (p : s) => ∑ r : q,
          K i (p, r) * (X p p' * (w r * star (w r'))) * star (K j (p', r')))
    _ = ∑ p : s, ∑ p' : s, ∑ r' : q, ∑ r : q,
        K i (p, r) * (X p p' * (w r * star (w r'))) * star (K j (p', r')) :=
      Finset.sum_comm
    _ = ∑ p : s, ∑ p' : s, L i p * X p p' * star (L j p') := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro p' _
      exact hinner p p'
    _ = _ := Finset.sum_comm

/-- The aligned joint Kraus operator tensored with an arbitrary finite reference. -/
def referenceStageKraus {r a b : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (A : CMatrix a) (B : CMatrix b) (m n : Fin 2) :
    Matrix (r × (a × b)) ((r × (a × b)) × (Fin 2 × Fin 2)) ℂ :=
  fun up vqr => if up.1 = vqr.1.1 then
    alignedStageKraus A B m n up.2 (vqr.1.2, vqr.2) else 0

theorem referenceStageKraus_weakPair_row {r a b : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (x : ℝ) (A : CMatrix a) (B : CMatrix b) (m n : Fin 2)
    (rp rp' : r × (a × b)) :
    (∑ qr : Fin 2 × Fin 2, referenceStageKraus A B m n rp (rp', qr) * (weakPair x).amp qr) =
      ((1 / 2 : ℂ) • Matrix.kronecker (1 : CMatrix r)
        (rotationGate (outcomeSign m n * x) A B)) rp rp' := by
  rcases rp with ⟨u, p⟩
  rcases rp' with ⟨v, p'⟩
  by_cases huv : u = v
  · subst v
    simpa [referenceStageKraus, Matrix.kronecker, Matrix.one_apply] using
      alignedStageKraus_weakPair_row x A B m n p p'
  · simp [referenceStageKraus, huv, Matrix.kronecker]

/-- Full branch action on every input matrix with every finite reference. -/
theorem stageBranch_action_with_reference {r a b : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (x : ℝ) (A : CMatrix a) (B : CMatrix b) (m n : Fin 2) (τ : State (r × (a × b))) :
    referenceStageKraus A B m n * Matrix.kronecker τ.matrix (weakPair x).state.matrix *
        (referenceStageKraus A B m n)ᴴ =
      ((1 / 2 : ℂ) • Matrix.kronecker (1 : CMatrix r)
        (rotationGate (outcomeSign m n * x) A B)) * τ.matrix *
        ((1 / 2 : ℂ) • Matrix.kronecker (1 : CMatrix r)
          (rotationGate (outcomeSign m n * x) A B))ᴴ := by
  change referenceStageKraus A B m n *
      Matrix.kronecker τ.matrix (rankOneMatrix (weakPair x).amp) *
        (referenceStageKraus A B m n)ᴴ = _
  apply sandwich_kronecker_rankOne_of_row
  intro rp rp'
  exact referenceStageKraus_weakPair_row x A B m n rp rp'

@[simp] theorem outcomeSign_00 : outcomeSign 0 0 = 1 := by rfl
@[simp] theorem outcomeSign_01 : outcomeSign 0 1 = -1 := by rfl
@[simp] theorem outcomeSign_10 : outcomeSign 1 0 = -1 := by rfl
@[simp] theorem outcomeSign_11 : outcomeSign 1 1 = 1 := by rfl

private lemma trace_unitary_conjugation {s : Type} [Fintype s] [DecidableEq s]
    (U X : CMatrix s) (hU : Uᴴ * U = 1) :
    (U * X * Uᴴ).trace = X.trace := by
  calc
    (U * X * Uᴴ).trace = (Uᴴ * (U * X)).trace := Matrix.trace_mul_comm _ _
    _ = ((Uᴴ * U) * X).trace := by simp only [Matrix.mul_assoc]
    _ = X.trace := by rw [hU, Matrix.one_mul]

/-- Every one of the four outcomes has probability exactly `1/4`, for every reference input. -/
theorem stageBranch_probability {r a b : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (x : ℝ) (A : CMatrix a) (B : CMatrix b) (hA : A.IsHermitian) (hA2 : A * A = 1)
    (hB : B.IsHermitian) (hB2 : B * B = 1) (m n : Fin 2) (τ : State (r × (a × b))) :
    (referenceStageKraus A B m n * Matrix.kronecker τ.matrix (weakPair x).state.matrix *
      (referenceStageKraus A B m n)ᴴ).trace = 1 / 4 := by
  rw [stageBranch_action_with_reference]
  let U : CMatrix (r × (a × b)) := Matrix.kronecker (1 : CMatrix r)
    (rotationGate (outcomeSign m n * x) A B)
  have h1 : (1 : CMatrix r) ∈ Matrix.unitaryGroup r ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simp
  have hR : rotationGate (outcomeSign m n * x) A B ∈ Matrix.unitaryGroup (a × b) ℂ :=
    rotationGate_mem_unitaryGroup _ A B hA hA2 hB hB2
  have hUmem : U ∈ Matrix.unitaryGroup (r × (a × b)) ℂ := by
    simpa [U, Matrix.kronecker] using Matrix.kronecker_mem_unitary h1 hR
  have hU : Uᴴ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hUmem
    rwa [Matrix.star_eq_conjTranspose] at h
  have htr : (U * τ.matrix * Uᴴ).trace = 1 := by
    rw [trace_unitary_conjugation U τ.matrix hU, τ.trace_eq_one]
  change (((1 / 2 : ℂ) • U) * τ.matrix * ((1 / 2 : ℂ) • U)ᴴ).trace = 1 / 4
  have hscalar : ((1 / 2 : ℂ) • U) * τ.matrix * ((1 / 2 : ℂ) • U)ᴴ =
      (1 / 4 : ℂ) • (U * τ.matrix * Uᴴ) := by
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    norm_num
  rw [hscalar, Matrix.trace_smul, htr]
  norm_num

/-- The exact finite-sum identity for the fair parity law. -/
theorem outcomeParity_finite_sum (p : Fin 2) :
    (∑ m : Fin 2, ∑ n : Fin 2, if outcomeParity m n = p then (1 / 4 : ℂ) else 0) = 1 / 2 := by
  fin_cases p <;> norm_num [Fin.sum_univ_two, outcomeParity]

/-- Outcome parity is fair independently of the input and finite reference. -/
theorem stageBranch_parity_probability {r a b : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (x : ℝ) (A : CMatrix a) (B : CMatrix b) (hA : A.IsHermitian) (hA2 : A * A = 1)
    (hB : B.IsHermitian) (hB2 : B * B = 1) (p : Fin 2) (τ : State (r × (a × b))) :
    (∑ m : Fin 2, ∑ n : Fin 2, if outcomeParity m n = p then
      (referenceStageKraus A B m n * Matrix.kronecker τ.matrix (weakPair x).state.matrix *
        (referenceStageKraus A B m n)ᴴ).trace else 0) = 1 / 2 := by
  simp_rw [stageBranch_probability x A B hA hA2 hB hB2]
  exact outcomeParity_finite_sum p

/-- Rotations generated by the same pair of involutions add their angles. -/
theorem rotationGate_mul_rotationGate {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (y z : ℝ) (A : CMatrix a) (B : CMatrix b)
    (hA2 : A * A = 1) (hB2 : B * B = 1) :
    rotationGate y A B * rotationGate z A B = rotationGate (y + z) A B := by
  have hK : Matrix.kronecker A B * Matrix.kronecker A B = 1 := by
    simp only [Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, hA2, hB2, Matrix.one_kronecker_one]
  have hprod : (Complex.I * (Real.sin y : ℂ)) * (Complex.I * (Real.sin z : ℂ)) =
      -((Real.sin y : ℂ) * (Real.sin z : ℂ)) := by
    calc
      (Complex.I * (Real.sin y : ℂ)) * (Complex.I * (Real.sin z : ℂ)) =
          (Complex.I * Complex.I) * ((Real.sin y : ℂ) * (Real.sin z : ℂ)) := by ring
      _ = -((Real.sin y : ℂ) * (Real.sin z : ℂ)) := by rw [Complex.I_mul_I]; ring
  have hcos : (Real.cos (y + z) : ℂ) =
      (Real.cos y : ℂ) * (Real.cos z : ℂ) +
        (Complex.I * (Real.sin y : ℂ)) * (Complex.I * (Real.sin z : ℂ)) := by
    calc
      (Real.cos (y + z) : ℂ) =
          (Real.cos y : ℂ) * (Real.cos z : ℂ) - (Real.sin y : ℂ) * (Real.sin z : ℂ) := by
        rw [Real.cos_add]
        push_cast
        ring
      _ = (Real.cos y : ℂ) * (Real.cos z : ℂ) +
          (Complex.I * (Real.sin y : ℂ)) * (Complex.I * (Real.sin z : ℂ)) := by
        rw [hprod]
        ring
  have hsin : Complex.I * (Real.sin (y + z) : ℂ) =
      (Real.cos y : ℂ) * (Complex.I * (Real.sin z : ℂ)) +
        (Complex.I * (Real.sin y : ℂ)) * (Real.cos z : ℂ) := by
    rw [Real.sin_add]
    push_cast
    ring
  simp only [rotationGate, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hK, hcos, hsin]
  module

/-- Accumulated angle after `j` failed sign-correction stages. -/
def accumulatedAngle (j : ℕ) (x : ℝ) : ℝ := -((2 : ℝ) ^ j - 1) * x

/-- Correction magnitude used at stage `j`. -/
def correctionAngle (j : ℕ) (x : ℝ) : ℝ := (2 : ℝ) ^ j * x

@[simp] theorem accumulatedAngle_zero (x : ℝ) : accumulatedAngle 0 x = 0 := by
  norm_num [accumulatedAngle]

@[simp] theorem correctionAngle_zero (x : ℝ) : correctionAngle 0 x = x := by
  norm_num [correctionAngle]

/-- A correct-sign outcome at stage `j` changes the accumulated angle to `x`. -/
theorem signCorrection_success_angle (j : ℕ) (x : ℝ) :
    accumulatedAngle j x + correctionAngle j x = x := by
  simp only [accumulatedAngle, correctionAngle]
  ring

/-- A wrong-sign outcome at stage `j` gives exactly the next doubled accumulated angle. -/
theorem signCorrection_failure_angle (j : ℕ) (x : ℝ) :
    accumulatedAngle j x - correctionAngle j x = accumulatedAngle (j + 1) x := by
  simp only [accumulatedAngle, correctionAngle, pow_succ]
  ring

/-- Gate-level success recursion for every natural stage index and real angle. -/
theorem rotationGate_signCorrection_success {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (j : ℕ) (x : ℝ) (A : CMatrix a) (B : CMatrix b)
    (hA2 : A * A = 1) (hB2 : B * B = 1) :
    rotationGate (accumulatedAngle j x) A B * rotationGate (correctionAngle j x) A B =
      rotationGate x A B := by
  rw [rotationGate_mul_rotationGate _ _ A B hA2 hB2, signCorrection_success_angle]

/-- Gate-level wrong-sign/doubling recursion; no branch is discarded. -/
theorem rotationGate_signCorrection_failure {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (j : ℕ) (x : ℝ) (A : CMatrix a) (B : CMatrix b)
    (hA2 : A * A = 1) (hB2 : B * B = 1) :
    rotationGate (accumulatedAngle j x) A B * rotationGate (correctionAngle j x) A B =
      rotationGate x A B ∧
    rotationGate (accumulatedAngle j x) A B * rotationGate (-correctionAngle j x) A B =
      rotationGate (accumulatedAngle (j + 1) x) A B := by
  constructor
  · exact rotationGate_signCorrection_success j x A B hA2 hB2
  · rw [rotationGate_mul_rotationGate _ _ A B hA2 hB2, ← sub_eq_add_neg,
      signCorrection_failure_angle]

end

end Decoupling.LOCC
