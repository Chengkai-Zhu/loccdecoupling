import Decoupling.Representation.GeneralStructure

/-!
# Highest-weight data and torus characters on tensor powers

Small highest-weight ingredients for `U(r)` on `(Fin n → Fin r) → ℂ`:

* `wordProfile` sums to `n` and gives the diagonal-torus weight of a word;
* dominant weights of degree `n` (weakly decreasing profiles) inject into
  `Fin (r−1) → Fin (n+1)`, yielding the diagram-count bound
  `#dominant weights ≤ (n+1)^(r−1)` matching Eq. `sm:eq:shuffleinfo`;
* diagonal phase unitaries act on word-basis deltas by the profile character
  `∏ z, phase z ^ profile z`, the scalar action `z^{Σν_i}` at the word level.
-/

open scoped BigOperators ComplexOrder MatrixOrder Kronecker

open QIT

namespace Decoupling.Representation

noncomputable section

universe u

/-- The weight of a word: its type profile sums to `n`. -/
theorem wordProfile_sum (r n : ℕ) (x : Fin n → Fin r) :
    ∑ z : Fin r, wordProfile r n x z = n := by
  have h := QIT.tensorPowerTypeProfile_sum (a := Fin r) n
    ((tensorPowerEquiv (a := Fin r) n).symm x)
  have hfun : tensorPowerTypeProfile (a := Fin r) n
      ((tensorPowerEquiv (a := Fin r) n).symm x) = wordProfile r n x :=
    funext fun z => tensorPowerTypeProfile_tensorPowerEquiv_symm r n x z
  rw [hfun] at h
  exact h

/-- Dominant weights of degree `n` for `U(r)`: weakly decreasing nonnegative
`r`-tuples summing to `n`, encoded in `Fin (n+1)` coordinates. -/
def DominantWeight (r n : ℕ) : Type :=
  {p : Fin r → Fin (n + 1) //
    (∀ i j : Fin r, i ≤ j → (p j : ℕ) ≤ (p i : ℕ)) ∧
      ∑ i : Fin r, (p i : ℕ) = n}

noncomputable instance dominantWeightFintype (r n : ℕ) : Fintype (DominantWeight r n) := by
  classical
  unfold DominantWeight
  infer_instance

/-- Drop the last (smallest) coordinate of a dominant weight. -/
def dominantWeightDrop (r n : ℕ) (p : DominantWeight (r + 1) n) :
    Fin r → Fin (n + 1) :=
  fun i => p.1 (Fin.castSucc i)

theorem dominantWeightDrop_injective (r n : ℕ) :
    Function.Injective (dominantWeightDrop r n) := by
  intro p q hpq
  apply Subtype.ext
  funext i
  cases i using Fin.lastCases with
  | last =>
      have hp := p.2.2
      have hq := q.2.2
      rw [Fin.sum_univ_castSucc] at hp hq
      have hsum : (∑ j : Fin r, (p.1 (Fin.castSucc j) : ℕ)) =
          ∑ j : Fin r, (q.1 (Fin.castSucc j) : ℕ) := by
        refine Finset.sum_congr rfl ?_
        intro j _
        exact congrArg Fin.val (congrFun hpq j)
      have hlast : (p.1 (Fin.last r) : ℕ) = (q.1 (Fin.last r) : ℕ) := by omega
      exact Fin.ext hlast
  | cast j =>
      exact congrFun hpq j

/-- The number of dominant weights of degree `n` is at most `(n+1)^(r−1)`
for `r > 0`. -/
theorem dominantWeight_card_le_pow (r n : ℕ) (hr : 0 < r) :
    Fintype.card (DominantWeight r n) ≤ (n + 1) ^ (r - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.succ_sub_one]
  calc
    Fintype.card (DominantWeight (m + 1) n)
        ≤ Fintype.card (Fin m → Fin (n + 1)) :=
          Fintype.card_le_of_injective (dominantWeightDrop m n)
            (dominantWeightDrop_injective m n)
    _ = (n + 1) ^ m := by
          simp

/-- The diagonal-torus profile character `phase ↦ ∏ z, phase z ^ p z`. -/
def wordProfileCharacter (r : ℕ) (phase : Fin r → ℂ) (p : Fin r → ℕ) : ℂ :=
  ∏ z : Fin r, phase z ^ p z

@[simp]
theorem wordProfileCharacter_apply (r : ℕ) (phase : Fin r → ℂ) (p : Fin r → ℕ) :
    wordProfileCharacter r phase p = ∏ z : Fin r, phase z ^ p z := rfl

/-- Word-basis delta vector at a word `x`. -/
def wordBasisDelta (r n : ℕ) (x : Fin n → Fin r) : WordSpace r n :=
  Pi.single x 1

theorem diagUnitaryMatrix_diagonalPhase_apply (r n : ℕ) (phase : Fin r → ℂ)
    (hphase : ∀ z : Fin r, phase z * star (phase z) = 1)
    (x y : Fin n → Fin r) :
    diagUnitaryMatrix r n (diagonalPhaseUnitary (a := Fin r) phase hphase) x y =
      if x = y then ∏ i : Fin n, phase (x i) else 0 := by
  let e : TensorPower (Fin r) n ≃ (Fin n → Fin r) := tensorPowerEquiv (a := Fin r) n
  have hdiag := matReindex_unitaryTensorPowerMatrix_eq_diagUnitaryMatrix r n
    (diagonalPhaseUnitary (a := Fin r) phase hphase)
  rw [← hdiag, WireFam.matReindex_apply]
  change (unitaryTensorPowerMatrix (a := Fin r)
      (diagonalPhaseUnitary (a := Fin r) phase hphase) n :
        CMatrix (TensorPower (Fin r) n)) (e.symm x) (e.symm y) = _
  rw [QIT.unitaryTensorPowerMatrix_diagonalPhase_apply (a := Fin r) phase hphase n]
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true]
    have hphase_eq :
        tensorWordPhase (a := Fin r) phase n (e.symm x) =
          ∏ i : Fin n, phase (x i) := by
      rw [QIT.tensorWordPhase_eq_fin_prod]
      have hx : tensorPowerEquiv (a := Fin r) n (e.symm x) = x := by
        change e (e.symm x) = x
        exact Equiv.apply_symm_apply e x
      simp only [hx]
    rw [hphase_eq]
  · have hne : e.symm x ≠ e.symm y := fun h => hxy (e.symm.injective h)
    simp [hxy, hne]

theorem fin_prod_phase_eq_wordProfileCharacter (r n : ℕ) (phase : Fin r → ℂ)
    (x : Fin n → Fin r) :
    (∏ i : Fin n, phase (x i)) =
      wordProfileCharacter r phase (wordProfile r n x) := by
  unfold wordProfileCharacter
  rw [← Finset.prod_fiberwise' (g := fun i : Fin n => x i) (f := phase)]
  congr
  ext z
  rw [Finset.prod_const]
  congr
  have hcount : Fintype.card {i : Fin n // x i = z} = wordProfile r n x z := rfl
  simpa [Fintype.card_subtype] using hcount

/-- A diagonal phase unitary acts on a word-basis delta by the profile
character of its diagonal-torus weight. -/
theorem diagUnitaryMatrix_diagonalPhase_mulVec_wordBasisDelta (r n : ℕ)
    (phase : Fin r → ℂ)
    (hphase : ∀ z : Fin r, phase z * star (phase z) = 1)
    (x : Fin n → Fin r) :
    (diagUnitaryMatrix r n (diagonalPhaseUnitary (a := Fin r) phase hphase)).mulVec
        (wordBasisDelta r n x) =
      wordProfileCharacter r phase (wordProfile r n x) • wordBasisDelta r n x := by
  have hdelta : wordBasisDelta r n x = Pi.single x (1 : ℂ) := rfl
  ext y
  rw [hdelta, Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [diagUnitaryMatrix_diagonalPhase_apply]
  by_cases hxy : y = x
  · subst hxy
    simp [fin_prod_phase_eq_wordProfileCharacter]
  · simp [hxy]

/-- The finite-dimensional weight subspace supported on a fixed type
profile `p`. -/
def wordProfileSubmodule (r n : ℕ) (p : Fin r → ℕ) : Submodule ℂ (WordSpace r n) where
  carrier := {f : WordSpace r n | ∀ x : Fin n → Fin r, wordProfile r n x ≠ p → f x = 0}
  zero_mem' := by
    intro x _
    rfl
  add_mem' := by
    intro f g hf hg x hx
    simp [hf x hx, hg x hx]
  smul_mem' := by
    intro c f hf x hx
    simp [hf x hx]

theorem mem_wordProfileSubmodule_iff {r n : ℕ} {p : Fin r → ℕ}
    {f : WordSpace r n} :
    f ∈ wordProfileSubmodule r n p ↔
      ∀ x : Fin n → Fin r, wordProfile r n x ≠ p → f x = 0 :=
  Iff.rfl

theorem wordBasisDelta_mem_wordProfileSubmodule (r n : ℕ)
    (x : Fin n → Fin r) :
    wordBasisDelta r n x ∈ wordProfileSubmodule r n (wordProfile r n x) := by
  intro y hy
  have hneq : y ≠ x := fun h => hy (by rw [h])
  simp [wordBasisDelta, hneq]

theorem wordProfileSubmodule_disjoint {r n : ℕ} {p q : Fin r → ℕ} (hpq : p ≠ q) :
    Disjoint (wordProfileSubmodule r n p) (wordProfileSubmodule r n q) := by
  rw [disjoint_iff_inf_le]
  intro f hf
  rw [Submodule.mem_inf] at hf
  obtain ⟨hp, hq⟩ := hf
  rw [Submodule.mem_bot]
  ext x
  by_cases hx : wordProfile r n x = p
  · have hne : wordProfile r n x ≠ q := by
      rw [hx]
      exact hpq
    exact hq x hne
  · exact hp x hx

/-- The word Hilbert space is the direct sum of the finite-dimensional
weight subspaces indexed by the realized tensor-power profiles. -/
theorem iSup_wordProfileSubmodule_eq_top (r n : ℕ) :
    (⨆ q : TensorPowerProfile (Fin r) n, wordProfileSubmodule r n q.1) = ⊤ := by
  apply Submodule.ext
  intro f
  constructor
  · intro _
    trivial
  · intro _
    have hsum : f = ∑ x : Fin n → Fin r, f x • wordBasisDelta r n x := by
      ext y
      simp [wordBasisDelta, Pi.single_apply]
    rw [hsum]
    refine Submodule.sum_mem _ ?_
    intro x _
    let q : TensorPowerProfile (Fin r) n :=
      ⟨tensorPowerTypeProfile (a := Fin r) n
          ((tensorPowerEquiv (a := Fin r) n).symm x),
        tensorPowerTypeProfile_mem_profiles (a := Fin r) n _⟩
    have hq : q.1 = wordProfile r n x := by
      funext z
      exact tensorPowerTypeProfile_tensorPowerEquiv_symm r n x z
    have hmem : wordBasisDelta r n x ∈ wordProfileSubmodule r n q.1 := by
      rw [hq]
      exact wordBasisDelta_mem_wordProfileSubmodule r n x
    have hle : wordProfileSubmodule r n q.1 ≤
        ⨆ q : TensorPowerProfile (Fin r) n, wordProfileSubmodule r n q.1 :=
      le_iSup (fun q : TensorPowerProfile (Fin r) n => wordProfileSubmodule r n q.1) q
    exact Submodule.smul_mem _ _ (hle hmem)

/-- The unitary commutant preserves every weight subspace. -/
theorem unitaryCommutant_mulVec_mem_wordProfileSubmodule (r n : ℕ)
    {B : CMatrix (Fin n → Fin r)} (hB : B ∈ unitaryCommutant r n)
    {p : Fin r → ℕ} {f : WordSpace r n}
    (hf : f ∈ wordProfileSubmodule r n p) :
    B.mulVec f ∈ wordProfileSubmodule r n p := by
  intro x hx
  exact unitaryCommutant_mulVec_eq_zero_of_wordProfile_ne r n hB
    (fun y hy => hf y hy) hx

/-- A diagonal phase unitary acts by the profile character on each weight
subspace. -/
theorem diagUnitaryMatrix_diagonalPhase_eq_scalar_on_wordProfileSubmodule
    (r n : ℕ) (phase : Fin r → ℂ)
    (hphase : ∀ z : Fin r, phase z * star (phase z) = 1)
    {p : Fin r → ℕ} {f : WordSpace r n}
    (hf : f ∈ wordProfileSubmodule r n p) :
    (diagUnitaryMatrix r n (diagonalPhaseUnitary (a := Fin r) phase hphase)).mulVec f =
      wordProfileCharacter r phase p • f := by
  ext y
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single y]
  · rw [diagUnitaryMatrix_diagonalPhase_apply]
    by_cases hfy : f y = 0
    · simp [hfy]
    · have hyp : wordProfile r n y = p := by
        by_contra h
        exact hfy (hf y h)
      rw [ite_eq_left rfl, fin_prod_phase_eq_wordProfileCharacter, hyp]
      simp [Pi.smul_apply, smul_eq_mul]
  · intro x _ hxy
    have hyx : y ≠ x := fun h => hxy h.symm
    rw [diagUnitaryMatrix_diagonalPhase_apply]
    simp [hyx]
  · intro hy
    exact absurd (Finset.mem_univ y) hy

end

end Decoupling.Representation
