import Decoupling.Converse.LocalizationIteration

/-!
# A comparison channel for the shifted average

A uniform mixture of single-site channels dominates conjugation by the
average of the local operators. Mixing this channel with the identity with
equal probabilities accounts for the shift and also controls the idle branch.
-/

open scoped ComplexOrder MatrixOrder
open QIT Matrix

namespace Decoupling.Converse.LocalizationPolynomial

variable {X a b : Type} [Fintype X] [DecidableEq X] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] {n : ℕ}

private theorem exists_mixture {ι : Type} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ho : ∑ i, w i = 1) (T : ι → Channel (a × b) (a × b))
    (hsep : ∀ i σ, IsSeparable σ → IsSeparable ((T i).applyState σ)) :
    ∃ Ω : Channel (a × b) (a × b), (∀ σ, IsSeparable σ → IsSeparable (Ω.applyState σ)) ∧
      ∀ Z, Ω.map Z = ∑ i, w i • (T i).map Z := by
  let L := ∑ i, w i • (T i).map
  have he (Z : CMatrix (a × b)) : L Z = ∑ i, w i • (T i).map Z := by
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply]
  have hcp : MatrixMap.IsCompletelyPositive L := by
    have h : MatrixMap.choi L = ∑ i, w i • MatrixMap.choi (T i).map := by
      ext x y
      simp only [MatrixMap.choi, he, Matrix.sum_apply, Matrix.smul_apply]
    rw [MatrixMap.IsCompletelyPositive, h]
    exact Matrix.posSemidef_sum _ fun i _ ↦ (T i).completelyPositive.smul (hw i)
  have htp : MatrixMap.IsTracePreserving L := by
    intro Z
    rw [he, Matrix.trace_sum]
    simp only [Matrix.trace_smul, fun i ↦ (T i).tracePreserving Z]
    rw [← Finset.sum_smul, ho, one_smul]
  let Ω : Channel (a × b) (a × b) :=
    ⟨L, hcp, htp, MatrixMap.isCompletelyPositive_mapsPositive L hcp⟩
  refine ⟨Ω, fun σ hσ ↦ ?_, he⟩
  let q : ι → NNReal := fun i ↦ ⟨w i, hw i⟩
  let E : Ensemble ι (a × b) :=
    { probs := q
      weights_sum := by
        apply NNReal.eq
        rw [NNReal.coe_sum, NNReal.coe_one]
        exact ho
      states := fun i ↦ (T i).applyState σ }
  have heq : Ω.applyState σ = E.averageState := State.ext (he σ.matrix)
  rw [heq]
  exact IsSeparable.averageState E (fun i ↦ hsep i σ hσ)

private theorem exists_idle_average (hn : 1 ≤ n) (Ψ : Fin n → Channel (a × b) (a × b))
    (hsep : ∀ i σ, IsSeparable σ → IsSeparable ((Ψ i).applyState σ)) :
    ∃ Ω : Channel (a × b) (a × b), (∀ σ, IsSeparable σ → IsSeparable (Ω.applyState σ)) ∧
      ∀ Z, Ω.map Z = (1 / 2 : ℝ) • (Z + (n : ℝ)⁻¹ • ∑ i, (Ψ i).map Z) := by
  let w : Option (Fin n) → ℝ
    | none => 1 / 2
    | some _ => (1 / 2) * (n : ℝ)⁻¹
  let T : Option (Fin n) → Channel (a × b) (a × b)
    | none => Channel.idChannel _
    | some i => Ψ i
  have hw (i) : 0 ≤ w i := by cases i <;> simp only [w] <;> positivity
  have ho : ∑ i, w i = 1 := by
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [Fintype.sum_option]
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have ht : ∀ i σ, IsSeparable σ → IsSeparable ((T i).applyState σ) := by
    rintro (_ | i) σ hσ
    · simpa only [T, State.idChannel_applyState] using hσ
    · exact hsep i σ hσ
  obtain ⟨Ω, hs, he⟩ := exists_mixture w hw ho T ht
  refine ⟨Ω, hs, fun Z ↦ ?_⟩
  rw [he, Fintype.sum_option, smul_add, smul_smul, Finset.smul_sum]
  simp [w, T, Channel.idChannel, MatrixMap.ofKraus]

omit [DecidableEq X] in
private theorem gram_average_le (hn : 1 ≤ n) (p : Fin n → CMatrix X) (Z : CMatrix X)
    (hz : 0 ≤ Z) :
    projectionAverage p * Z * (projectionAverage p)ᴴ ≤
      (n : ℝ)⁻¹ • ∑ i, p i * Z * (p i)ᴴ := by
  let A := projectionAverage p
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hsum : ∑ i, p i = (n : ℝ) • A := by
    rw [show A = (n : ℝ)⁻¹ • ∑ i, p i by rfl, smul_inv_smul₀ hn0]
  have h : 0 ≤ ∑ i, (p i - A) * Z * (p i - A)ᴴ :=
    Finset.sum_nonneg fun i _ ↦
      ((Matrix.nonneg_iff_posSemidef.mp hz).mul_mul_conjTranspose_same _).nonneg
  simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Finset.sum_sub_distrib,
    ← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.conjTranspose_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, hsum,
    Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul] at h
  have h' := smul_le_smul_of_nonneg_left (sub_nonneg.mp h)
    (by positivity : 0 ≤ (n : ℝ)⁻¹)
  rw [smul_sub, smul_sub, inv_smul_smul₀ hn0] at h'
  exact sub_nonneg.mp (by simpa only [sub_self] using h')

private theorem gram_shift_le (hn : 1 ≤ n) (A Z : CMatrix X) (hz : 0 ≤ Z) :
    (A + (n : ℝ)⁻¹ • (1 : CMatrix X)) * Z * (A + (n : ℝ)⁻¹ • (1 : CMatrix X))ᴴ ≤
      (2 : ℝ) • (Z + A * Z * Aᴴ) := by
  let B := (n : ℝ)⁻¹ • (1 : CMatrix X)
  have hB : B * Z * Bᴴ ≤ Z := by
    have hu : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
    have hle := (mul_le_of_le_one_left (by positivity) hu).trans hu
    have he := smul_le_smul_of_nonneg_right hle hz
    simpa only [B, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, one_smul]
      using he
  apply le_trans _ (smul_le_smul_of_nonneg_left (add_le_add_left hB (A * Z * Aᴴ))
    (by norm_num : (0 : ℝ) ≤ 2))
  rw [Matrix.le_iff]
  convert! (Matrix.nonneg_iff_posSemidef.mp hz).mul_mul_conjTranspose_same (A - B) using 1
  rw [two_smul ℝ, Matrix.conjTranspose_add, Matrix.conjTranspose_sub]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
  abel

/-- Combine local domination inequalities, paying a factor of four for the shift and
the idle branch. Positivity of the input suffices, with no commutation conditions. -/
theorem exists_average_stepBound (Φ : Channel X (a × b)) (hn : 1 ≤ n) (p : Fin n → CMatrix X)
    {R : ℝ} (hR : 1 ≤ R) (Ψ : Fin n → Channel (a × b) (a × b))
    (hsep : ∀ i σ, IsSeparable σ → IsSeparable ((Ψ i).applyState σ))
    (hdom : ∀ i Z, 0 ≤ Z → Φ.map (p i * Z * (p i)ᴴ) ≤ R • (Ψ i).map (Φ.map Z)) :
    ∃ Ω : Channel (a × b) (a × b), (∀ σ, IsSeparable σ → IsSeparable (Ω.applyState σ)) ∧
      StepBound Φ Ω (projectionAverage p + (n : ℝ)⁻¹ • (1 : CMatrix X)) (4 * R) := by
  obtain ⟨Ω, hs, he⟩ := exists_idle_average hn Ψ hsep
  refine ⟨Ω, hs, fun Z hz ↦ ?_⟩
  have hmono {U V : CMatrix X} (h : U ≤ V) : Φ.map U ≤ Φ.map V := by
    rw [Matrix.le_iff, ← map_sub]
    exact Φ.mapsPositive _ (Matrix.le_iff.mp h)
  have hpos := Φ.mapsPositive Z (Matrix.nonneg_iff_posSemidef.mp hz)
  let M := (n : ℝ)⁻¹ • ∑ i, (Ψ i).map (Φ.map Z)
  have havg : Φ.map (projectionAverage p * Z * (projectionAverage p)ᴴ) ≤ R • M := by
    apply (hmono (gram_average_le hn p Z hz)).trans
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hdom i Z hz
    rw [← Finset.smul_sum] at hsum
    rw [LinearMap.map_smul_of_tower, map_sum, show R • M =
      (n : ℝ)⁻¹ • (R • ∑ i, (Ψ i).map (Φ.map Z)) from smul_comm _ _ _]
    exact smul_le_smul_of_nonneg_left hsum (by positivity)
  have hid : Φ.map Z ≤ R • Φ.map Z := le_smul_of_one_le_left hpos.nonneg hR
  rw [he, smul_smul, show 4 * R * (1 / 2) = 2 * R by ring, mul_smul, smul_add R]
  constructor
  · apply (hmono (gram_shift_le hn (projectionAverage p) Z hz)).trans
    rw [LinearMap.map_smul_of_tower, map_add]
    exact smul_le_smul_of_nonneg_left (add_le_add hid havg) (by norm_num)
  · have hm : 0 ≤ R • M := by
      apply smul_nonneg (zero_le_one.trans hR)
      exact smul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
        ((Ψ i).mapsPositive _ hpos).nonneg)
    have h := hid.trans (le_add_of_nonneg_right hm)
    exact h.trans (le_smul_of_one_le_left (hpos.nonneg.trans h) (by norm_num))

end Decoupling.Converse.LocalizationPolynomial
