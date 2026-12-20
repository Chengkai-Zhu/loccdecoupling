import Decoupling.LOCC.GateSimulationTree
import Decoupling.LOCC.SignCorrectionSlot
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Conversion, reset stage and addressed nodes (hSim design task T2)

This module implements the node-level computations of the adaptive
sign-correction construction (issues #39–#41, task T2 of the revised design for
discharging the hypothesis `hSim` of `Decoupling.LOCC.simulation_by_LOCC`):

* `weakPair_stockAngle_schmidtMajorizedBy`, the zero-cost
  `weakPairConversion` from a reserved pair of angle `2^{-h}` to a requested
  pair of angle `θ`, and its matrix action;
* the corrected reset instrument `resetXKraus` / `resetXInstrument`, its
  completeness lemma `resetXKraus_krausAdjoint_one`, and the square joint
  reference-level operator `resetReferenceKraus` with
  `resetReferenceKraus_weakPair`;
* the addressed reset instrument on a slot register,
  `addressedResetXKraus`, `addressedResetXInstrument`,
  `addressedResetXInstrument_branch`, and the central one-slot computation
  `addressedStage_branch` in the `inOf` layout;
* the conversion node `conversionNode` with its zero cost and matrix action
  `conversionNode_map`;
* the exact zero cost `highAngleProtocol_maxBellCost` of the high-angle route,
  the node `highAngleNode`, its zero cost and its matrix action
  `highAngleNode_map`.

All cost labels in this module are zero; the two Bell pairs of a high-angle
node are stock slots, not additional charged pairs.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix

open QIT

namespace Decoupling.LOCC

noncomputable section

/-! ## Private helpers copied from `SignCorrectionStage` -/

private theorem xBra_orthogonal_t2 (q q' : Fin 2) :
    (∑ m : Fin 2, star (xBra m q) * xBra m q') = if q = q' then 1 else 0 := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)))
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  fin_cases q <;> fin_cases q' <;>
    simp [xBra, Fin.sum_univ_two] <;> field_simp [hs] <;> ring_nf <;> rw [hs2]

private theorem controlledInvolution_conjTranspose_mul_self_t2 {a : Type} [Fintype a]
    [DecidableEq a] (A : CMatrix a) (hA : A.IsHermitian) (hA2 : A * A = 1) :
    (controlledInvolution A)ᴴ * controlledInvolution A = 1 := by
  rw [(controlledInvolution_isHermitian A hA).eq]
  exact controlledInvolution_mul_self A hA2

private theorem krausEffect_le_one_of_krausAdjoint_one_t2 {a b κ : Type}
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

private theorem kron_ofKraus_unit_apply_t2 {a b c d : Type}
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

private lemma sandwich_kronecker_rankOne_of_row_t2 {s t q : Type}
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

/-! ## Conversion of a reserved pair to a requested pair -/

/-- A reserved pair of angle `2^{-h}` majorizes, and is therefore convertible
at zero Bell cost into, the requested pair of angle `θ` whenever `|θ| ≤ 2^{-h}`. -/
theorem weakPair_stockAngle_schmidtMajorizedBy {h : ℕ} (hh : 1 ≤ h) {θ : ℝ}
    (hθ : |θ| ≤ (1 / 2 : ℝ) ^ h) :
    SchmidtMajorizedBy (weakPair ((1 / 2 : ℝ) ^ h)) (weakPair θ) := by
  have hq0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ h := by positivity
  have hq_le : (1 / 2 : ℝ) ^ h ≤ 1 / 2 := by
    have hpow : (1 / 2 : ℝ) ^ h ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hh
    simpa using hpow
  have hθ_le_half : |θ| ≤ 1 / 2 := hθ.trans hq_le
  have hq_le_half : |(1 / 2 : ℝ) ^ h| ≤ 1 / 2 := by
    rw [abs_of_nonneg hq0]; exact hq_le
  have hp_stock := weakPair_schmidtProb_small hq_le_half
  have hp_θ := weakPair_schmidtProb_small hθ_le_half
  intro k
  cases k with
  | zero => simp [schmidtPrefix]
  | succ k =>
      cases k with
      | zero =>
          simp only [schmidtPrefix, Nat.zero_add, Finset.range_one, Finset.sum_singleton]
          rw [hp_stock.1, hp_θ.1]
          have hq_pi : (1 / 2 : ℝ) ^ h ≤ Real.pi := by
            linarith [Real.pi_gt_three]
          have hcos_le : Real.cos ((1 / 2 : ℝ) ^ h) ≤ Real.cos θ := by
            rw [← Real.cos_abs θ]
            exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) hq_pi hθ
          have hq_nonneg : 0 ≤ Real.cos ((1 / 2 : ℝ) ^ h) :=
            Real.cos_nonneg_of_mem_Icc
              ⟨by linarith [Real.pi_gt_three, hq0], by linarith [Real.pi_gt_three, hq_le]⟩
          have hθ_nonneg : 0 ≤ Real.cos θ := by
            rw [← Real.cos_abs θ]
            exact Real.cos_nonneg_of_mem_Icc
              ⟨by linarith [Real.pi_gt_three, abs_nonneg θ],
                by linarith [Real.pi_gt_three, hθ_le_half]⟩
          nlinarith
      | succ k =>
          rw [schmidtPrefix_eq_one_of_card_le _ (by simp),
            schmidtPrefix_eq_one_of_card_le _ (by simp)]

/-- The zero-cost conversion of a reserved pair of angle `2^{-h}` into a
requested pair of angle `θ`. -/
def weakPairConversion {h : ℕ} (hh : 1 ≤ h) (θ : ℝ) (hθ : |θ| ≤ (1 / 2 : ℝ) ^ h) :
    MultiRoundLOCC (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  Classical.choose (exists_multiRoundLOCC_map_of_schmidtMajorizedBy
    (weakPair ((1 / 2 : ℝ) ^ h)) (weakPair θ)
    (weakPair_stockAngle_schmidtMajorizedBy hh hθ))

theorem weakPairConversion_maxBellCost {h : ℕ} (hh : 1 ≤ h) (θ : ℝ)
    (hθ : |θ| ≤ (1 / 2 : ℝ) ^ h) :
    (weakPairConversion hh θ hθ).maxBellCost = 0 :=
  (Classical.choose_spec (exists_multiRoundLOCC_map_of_schmidtMajorizedBy
    (weakPair ((1 / 2 : ℝ) ^ h)) (weakPair θ)
    (weakPair_stockAngle_schmidtMajorizedBy hh hθ))).1

theorem weakPairConversion_map {h : ℕ} (hh : 1 ≤ h) (θ : ℝ)
    (hθ : |θ| ≤ (1 / 2 : ℝ) ^ h) :
    (weakPairConversion hh θ hθ).realization.map (weakPair ((1 / 2 : ℝ) ^ h)).state.matrix =
      (weakPair θ).state.matrix :=
  (Classical.choose_spec (exists_multiRoundLOCC_map_of_schmidtMajorizedBy
    (weakPair ((1 / 2 : ℝ) ^ h)) (weakPair θ)
    (weakPair_stockAngle_schmidtMajorizedBy hh hθ))).2

/-! ## Reset instrument -/

/-- Controlled involution, X measurement, reset of the measured qubit to `|0⟩`
(the corrected reset Kraus operator of finding I1). -/
def resetXKraus {a : Type} [Fintype a] [DecidableEq a] (A : CMatrix a) (m : Fin 2) :
    Matrix (a × Fin 2) (a × Fin 2) ℂ :=
  fun iq jq' => (if iq.2 = 0 then (1 : ℂ) else 0) * controlledXKraus A m iq.1 (jq'.1, jq'.2)

private theorem resetXKraus_conjTranspose_mul_self {a : Type} [Fintype a] [DecidableEq a]
    (A : CMatrix a) (m : Fin 2) :
    (resetXKraus A m)ᴴ * resetXKraus A m =
      (controlledXKraus A m)ᴴ * controlledXKraus A m := by
  classical
  ext jq jq'
  rcases jq with ⟨i', r'⟩
  rcases jq' with ⟨j', r''⟩
  have hL : ((resetXKraus A m)ᴴ * resetXKraus A m) (i', r') (j', r'') =
      ∑ i : a, (star (controlledXKraus A m i (i', r')) *
        controlledXKraus A m i (j', r'')) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    have hinner : ∀ r : Fin 2,
        star ((resetXKraus A m) (i, r) (i', r')) *
            ((resetXKraus A m) (i, r) (j', r'')) =
          (if r = 0 then (1 : ℂ) else 0) *
            (star (controlledXKraus A m i (i', r')) *
              controlledXKraus A m i (j', r'')) := by
      intro r
      simp only [resetXKraus]
      rw [star_mul]
      have hδ : star (if r = 0 then (1 : ℂ) else 0) *
          (if r = 0 then (1 : ℂ) else 0) =
          (if r = 0 then (1 : ℂ) else 0) := by
        split_ifs <;> simp
      calc
        star (controlledXKraus A m i (i', r')) * star (if r = 0 then (1 : ℂ) else 0) *
              ((if r = 0 then (1 : ℂ) else 0) *
                controlledXKraus A m i (j', r'')) =
          (star (if r = 0 then (1 : ℂ) else 0) *
              (if r = 0 then (1 : ℂ) else 0)) *
            (star (controlledXKraus A m i (i', r')) *
              controlledXKraus A m i (j', r'')) := by ring
        _ = _ := by rw [hδ]
    simp only [Matrix.conjTranspose_apply]
    simp_rw [hinner]
    rw [Fin.sum_univ_two]
    simp
  have hR : ((controlledXKraus A m)ᴴ * controlledXKraus A m) (i', r') (j', r'') =
      ∑ i : a, (star (controlledXKraus A m i (i', r')) *
        controlledXKraus A m i (j', r'')) := by
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
  rw [hL, hR]

/-- Completeness of the corrected reset instrument: `Σ_m K_mᴴ K_m = 1`. -/
theorem resetXKraus_krausAdjoint_one {a : Type} [Fintype a] [DecidableEq a] (A : CMatrix a)
    (hA : A.IsHermitian) (hA2 : A * A = 1) :
    MatrixMap.krausAdjoint (resetXKraus A) 1 = 1 := by
  have hC := controlledXKraus_krausAdjoint_one A hA hA2
  simp only [MatrixMap.krausAdjoint, Matrix.mul_one] at hC ⊢
  simp_rw [resetXKraus_conjTranspose_mul_self]
  exact hC

/-- The complete two-outcome reset instrument on `a × Fin 2`. -/
def resetXInstrument {a : Type} [Fintype a] [DecidableEq a] (A : CMatrix a)
    (hA : A.IsHermitian) (hA2 : A * A = 1) :
    FiniteInstrument (a × Fin 2) (a × Fin 2) (Fin 2) where
  branch m := MatrixMap.ofKraus (fun _ : Unit => resetXKraus A m)
  branchTraceNonincreasingCP m :=
    tniCP_singleKraus_of_conjTranspose_mul_le_one _
      (krausEffect_le_one_of_krausAdjoint_one_t2 (resetXKraus A)
        (resetXKraus_krausAdjoint_one A hA hA2) m)
  total := channelOfKraus (resetXKraus A) (resetXKraus_krausAdjoint_one A hA hA2)
  sum_branch_eq_total := by
    apply LinearMap.ext
    intro X
    simp [channelOfKraus, MatrixMap.ofKraus]

@[simp] theorem resetXInstrument_branch {a : Type} [Fintype a] [DecidableEq a]
    (A : CMatrix a) (hA : A.IsHermitian) (hA2 : A * A = 1) (m : Fin 2)
    (X : CMatrix (a × Fin 2)) :
    (resetXInstrument A hA hA2).branch m X = resetXKraus A m * X * (resetXKraus A m)ᴴ := by
  simp [resetXInstrument, MatrixMap.ofKraus]

/-- Joint reset Kraus operator with a reference: square and projecting the
output slot to `|00⟩` (finding I5.2). -/
def resetReferenceKraus {r a b : Type} [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (A : CMatrix a) (B : CMatrix b) (m n : Fin 2) :
    Matrix ((r × (a × b)) × (Fin 2 × Fin 2)) ((r × (a × b)) × (Fin 2 × Fin 2)) ℂ :=
  fun up vqr =>
    referenceStageKraus A B m n up.1 vqr * (if up.2 = (0, 0) then 1 else 0)

private theorem resetReferenceKraus_sandwich
    {r a b : Type} [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (A : CMatrix a) (B : CMatrix b) (m n : Fin 2)
    (Z : CMatrix ((r × (a × b)) × (Fin 2 × Fin 2))) :
    resetReferenceKraus A B m n * Z * (resetReferenceKraus A B m n)ᴴ =
      Matrix.kronecker (referenceStageKraus A B m n * Z * (referenceStageKraus A B m n)ᴴ)
        (rankOneMatrix deadAmp) := by
  classical
  let proj : Matrix ((r × (a × b)) × (Fin 2 × Fin 2)) (r × (a × b)) ℂ :=
    fun uz u' => (if uz.1 = u' then (1 : ℂ) else 0) * deadAmp uz.2
  have hRproj : resetReferenceKraus A B m n = proj * referenceStageKraus A B m n := by
    ext uz vqr
    rcases uz with ⟨u, z⟩
    rw [Matrix.mul_apply]
    dsimp only [proj, resetReferenceKraus]
    rw [Finset.sum_eq_single u]
    · by_cases hz : z = (0, 0)
      · simp [deadAmp, hz]
      · simp [deadAmp, hz]
    · intro u0 _ hu0
      have hu : u ≠ u0 := fun h => hu0 h.symm
      simp [hu]
    · intro h
      exact absurd (Finset.mem_univ u) h
  have hproj_sandwich : ∀ (M : CMatrix (r × (a × b))),
      proj * M * projᴴ = Matrix.kronecker M (rankOneMatrix deadAmp) := by
    intro M
    ext uz vz
    rcases uz with ⟨u, z⟩
    rcases vz with ⟨v, z'⟩
    have hstar : ∀ z : Fin 2 × Fin 2, star (deadAmp z) = deadAmp z := by
      intro z
      simp only [deadAmp]
      split_ifs <;> simp
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    dsimp only [proj]
    simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, rankOneMatrix_apply]
    have hinner : ∀ a1 : r × (a × b),
        (∑ a2 : r × (a × b),
            ((if u = a2 then (1 : ℂ) else 0) * deadAmp z) * M a2 a1) *
            star ((if v = a1 then (1 : ℂ) else 0) * deadAmp z') =
          (if a1 = v then deadAmp z * M u a1 * star (deadAmp z') else 0) := by
      intro a1
      rw [Finset.sum_eq_single u]
      · by_cases hv : v = a1
        · subst hv
          simp [hstar z']
        · have hv1 : v ≠ a1 := hv
          have hv2 : a1 ≠ v := fun h => hv h.symm
          simp [hv1, hv2]
      · intro a2 _ ha2
        have hu : u ≠ a2 := fun h => ha2 h.symm
        simp [hu]
      · intro h
        exact absurd (Finset.mem_univ u) h
    simp_rw [hinner]
    rw [Finset.sum_eq_single v]
    · simp [hstar z', mul_comm, mul_assoc]
    · intro a1 _ ha1
      simp [ha1]
    · intro h
      exact absurd (Finset.mem_univ v) h
  rw [hRproj, Matrix.conjTranspose_mul]
  calc
    proj * referenceStageKraus A B m n * Z *
        ((referenceStageKraus A B m n)ᴴ * projᴴ) =
        proj * (referenceStageKraus A B m n * Z * (referenceStageKraus A B m n)ᴴ) * projᴴ := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.kronecker
        (referenceStageKraus A B m n * Z * (referenceStageKraus A B m n)ᴴ)
        (rankOneMatrix deadAmp) := hproj_sandwich _

/-- The joint reference-level reset identity, for arbitrary matrices `X` on
`r × (a × b)`. -/
theorem resetReferenceKraus_weakPair {r a b : Type} [Fintype r] [DecidableEq r] [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] (x : ℝ) (A : CMatrix a) (B : CMatrix b)
    (m n : Fin 2) (X : CMatrix (r × (a × b))) :
    resetReferenceKraus A B m n * Matrix.kronecker X (weakPair x).state.matrix *
        (resetReferenceKraus A B m n)ᴴ =
      Matrix.kronecker (((1 / 2 : ℂ) • Matrix.kronecker (1 : CMatrix r)
            (rotationGate (outcomeSign m n * x) A B)) * X *
          ((1 / 2 : ℂ) • Matrix.kronecker (1 : CMatrix r)
            (rotationGate (outcomeSign m n * x) A B))ᴴ)
        (rankOneMatrix (fun bb : Fin 2 × Fin 2 => deadAmp bb)) := by
  rw [resetReferenceKraus_sandwich]
  congr 1
  have hZ : Matrix.kronecker X (weakPair x).state.matrix =
      Matrix.kronecker X (rankOneMatrix (weakPairAmp x)) := rfl
  rw [hZ]
  exact sandwich_kronecker_rankOne_of_row_t2 (referenceStageKraus A B m n)
    ((1 / 2 : ℂ) • Matrix.kronecker (1 : CMatrix r)
      (rotationGate (outcomeSign m n * x) A B)) (weakPairAmp x) X
    (fun rp rp' => referenceStageKraus_weakPair_row x A B m n rp rp')

/-! ## Shared layout helpers -/

private theorem inOf_apply_t2 {r a b e : Type} [Fintype r] [DecidableEq r] [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (X : CMatrix (r × (a × b))) (S : CMatrix (e × e))
    (ρ ρ' : r) (α α' : a) (β β' : b) (σ σ' τ τ' : e) :
    inOf X S (ρ, ((α, σ), (β, τ))) (ρ', ((α', σ'), (β', τ'))) =
      X (ρ, (α, β)) (ρ', (α', β')) * S (σ, τ) (σ', τ') := by
  simp only [inOf, Matrix.submatrix_apply, inputEquiv, Equiv.coe_fn_symm_mk,
    Matrix.kronecker, Matrix.kroneckerMap_apply]

private theorem reindex_map_eq_submatrix_t2 {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (e : a ≃ b) (X : CMatrix a) :
    (Channel.reindex e).map X = X.submatrix e.symm e.symm := by
  ext i j
  exact reindex_map_apply e X i j

private theorem submatrix_mul_t2 {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (e : Y ≃ X) (A B : CMatrix X) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e (fun x : X => A (e i) x * B x (e j))).symm

private theorem submatrix_conjTranspose_t2 {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : Y ≃ X) (A : CMatrix X) :
    (Aᴴ).submatrix e e = (A.submatrix e e)ᴴ := by
  ext i j
  simp [Matrix.submatrix_apply, Matrix.conjTranspose_apply]

private theorem submatrix_one_t2 {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (e : Y ≃ X) :
    (1 : CMatrix X).submatrix e e = 1 := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp
  · have h' : e i ≠ e j := fun hh => h (e.injective hh)
    simp [h, h']

private theorem submatrix_conjTranspose_mul_self_t2 {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : Y ≃ X) (M : CMatrix X) :
    (M.submatrix e e)ᴴ * M.submatrix e e = (Mᴴ * M).submatrix e e := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
  exact Equiv.sum_comp e (fun x : X => star (M x (e i)) * M x (e j))

private theorem submatrix_sum_t2 {X Y ι : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype ι] (e : Y ≃ X) (A : ι → CMatrix X) :
    (∑ i, A i).submatrix e e = ∑ i, (A i).submatrix e e := by
  ext y y'
  simp [Matrix.submatrix_apply, Matrix.sum_apply]

private theorem sum_kronecker_one_t2 {X Z ι : Type} [Fintype X] [DecidableEq X] [Fintype Z]
    [DecidableEq Z] [Fintype ι] (A : ι → CMatrix X) :
    (∑ i, Matrix.kronecker (A i) (1 : CMatrix Z)) =
      Matrix.kronecker (∑ i, A i) (1 : CMatrix Z) := by
  ext ⟨x, z⟩ ⟨x', z'⟩
  simp [Matrix.sum_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, Finset.sum_mul]

private theorem eq_of_submatrix_equiv_eq {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : X ≃ Y) {M N : CMatrix X}
    (h : M.submatrix e.symm e.symm = N.submatrix e.symm e.symm) : M = N := by
  ext x y
  have h' := congrFun (congrFun h (e x)) (e y)
  simpa [Matrix.submatrix_apply] using h'

private theorem slotSplit_apply_t2 (m' : ℕ) (p : Fin (m' + 1)) (s : Slot (m' + 1)) :
    slotSplit m' p s = (s p, Fin.removeNth p s) := rfl

private theorem slotSplit_symm_fst_apply (m' : ℕ) (p : Fin (m' + 1)) (q : Fin 2) (r : Slot m') :
    ((slotSplit m' p).symm (q, r)) p = q := by
  have h := slotSplit_apply_t2 m' p ((slotSplit m' p).symm (q, r))
  rw [Equiv.apply_symm_apply] at h
  exact ((Prod.mk.inj h).1).symm

private theorem slotSplit_symm_removeNth (m' : ℕ) (p : Fin (m' + 1)) (q : Fin 2)
    (r : Slot m') :
    Fin.removeNth p ((slotSplit m' p).symm (q, r)) = r := by
  have h := slotSplit_apply_t2 m' p ((slotSplit m' p).symm (q, r))
  rw [Equiv.apply_symm_apply] at h
  exact ((Prod.mk.inj h).2).symm

private theorem SlotCfg.pure_matrix_apply {m : ℕ} (c : SlotCfg m) (s s' t t' : Slot m) :
    c.pure.state.matrix (s, s') (t, t') = c.amp (s, s') * star (c.amp (t, t')) := by
  simp only [SlotCfg.pure, PureVector.state, rankOneMatrix_apply]

/-- The amplitude of the remaining slots after consuming the pair `q`. -/
private def restAmp {m' : ℕ} (c : SlotCfg (m' + 1)) (q : Fin c.k) :
    Slot m' × Slot m' → ℂ :=
  fun uv => ∏ i : Fin m', (c.consume q).loc ((c.pos q).succAbove i) (uv.1 i, uv.2 i)

private theorem SlotCfg.consume_amp_split_rest {m' : ℕ} (c : SlotCfg (m' + 1))
    (q : Fin c.k) (s s' : Slot (m' + 1)) :
    (c.consume q).amp (s, s') =
      deadAmp (s (c.pos q), s' (c.pos q)) *
        restAmp c q (Fin.removeNth (c.pos q) s, Fin.removeNth (c.pos q) s') := by
  unfold SlotCfg.amp restAmp
  rw [Fin.prod_univ_succAbove _ (c.pos q)]
  simp only [SlotCfg.loc_consume_pos]
  rfl

private theorem SlotCfg.amp_split_rest {m' : ℕ} (c : SlotCfg (m' + 1)) (q : Fin c.k)
    (s s' : Slot (m' + 1)) :
    c.amp (s, s') = weakPairAmp (c.ang q) (s (c.pos q), s' (c.pos q)) *
      restAmp c q (Fin.removeNth (c.pos q) s, Fin.removeNth (c.pos q) s') := by
  rw [SlotCfg.amp_split c q s s',
    SlotCfg.consume_amp_split_rest c q (Function.update s (c.pos q) 0)
      (Function.update s' (c.pos q) 0)]
  simp only [Fin.removeNth_update, Function.update_self, deadAmp_00, one_mul]

private theorem SlotCfg.amp_split_withAngle_rest {m' : ℕ} (c : SlotCfg (m' + 1))
    (q : Fin c.k) (θ : ℝ) (s s' : Slot (m' + 1)) :
    (c.withAngle q θ).amp (s, s') = weakPairAmp θ (s (c.pos q), s' (c.pos q)) *
      restAmp c q (Fin.removeNth (c.pos q) s, Fin.removeNth (c.pos q) s') := by
  rw [SlotCfg.amp_split_withAngle c q θ s s',
    SlotCfg.consume_amp_split_rest c q (Function.update s (c.pos q) 0)
      (Function.update s' (c.pos q) 0)]
  simp only [Fin.removeNth_update, Function.update_self, deadAmp_00, one_mul]


private def nodeLayout (r a b : Type) {m' : ℕ} (p : Fin (m' + 1)) :
    r × ((a × Slot (m' + 1)) × (b × Slot (m' + 1))) ≃
      ((r × (a × b)) × (Fin 2 × Fin 2)) × (Slot m' × Slot m') where
  toFun x :=
    let sA := slotSplit m' p x.2.1.2
    let sB := slotSplit m' p x.2.2.2
    (((x.1, (x.2.1.1, x.2.2.1)), (sA.1, sB.1)), (sA.2, sB.2))
  invFun y :=
    (y.1.1.1, ((y.1.1.2.1, (slotSplit m' p).symm (y.1.2.1, y.2.1)),
               (y.1.1.2.2, (slotSplit m' p).symm (y.1.2.2, y.2.2))))
  left_inv x := by
    rcases x with ⟨ρ, ⟨⟨α, σA⟩, ⟨β, σB⟩⟩⟩
    simp only [Prod.mk.eta, Equiv.symm_apply_apply]
  right_inv y := by
    rcases y with ⟨⟨⟨ρ, ⟨α, β⟩⟩, ⟨qA, qB⟩⟩, ⟨rA, rB⟩⟩
    simp only [Equiv.apply_symm_apply]

private theorem nodeLayout_symm_apply {r a b : Type} {m' : ℕ} (p : Fin (m' + 1))
    (y : ((r × (a × b)) × (Fin 2 × Fin 2)) × (Slot m' × Slot m')) :
    (nodeLayout r a b p).symm y =
      (y.1.1.1, ((y.1.1.2.1, (slotSplit m' p).symm (y.1.2.1, y.2.1)),
                 (y.1.1.2.2, (slotSplit m' p).symm (y.1.2.2, y.2.2)))) := rfl

private theorem inOf_pure_submatrix_nodeLayout {r a b : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {m' : ℕ}
    (c : SlotCfg (m' + 1)) (q : Fin c.k) (X : CMatrix (r × (a × b))) :
    (inOf X (c.pure.state.matrix)).submatrix
        (nodeLayout r a b (c.pos q)).symm (nodeLayout r a b (c.pos q)).symm =
      Matrix.kronecker
        (Matrix.kronecker X (rankOneMatrix (weakPairAmp (c.ang q))))
        (rankOneMatrix (restAmp c q)) := by
  classical
  ext y y'
  rcases y with ⟨⟨⟨ρ, ⟨α, β⟩⟩, ⟨qA, qB⟩⟩, ⟨rA, rB⟩⟩
  rcases y' with ⟨⟨⟨ρ', ⟨α', β'⟩⟩, ⟨qA', qB'⟩⟩, ⟨rA', rB'⟩⟩
  let σA : Slot (m' + 1) := (slotSplit m' (c.pos q)).symm (qA, rA)
  let σB : Slot (m' + 1) := (slotSplit m' (c.pos q)).symm (qB, rB)
  let σA' : Slot (m' + 1) := (slotSplit m' (c.pos q)).symm (qA', rA')
  let σB' : Slot (m' + 1) := (slotSplit m' (c.pos q)).symm (qB', rB')
  change inOf X (c.pure.state.matrix)
      (ρ, ((α, σA), (β, σB))) (ρ', ((α', σA'), (β', σB'))) =
    Matrix.kronecker (Matrix.kronecker X (rankOneMatrix (weakPairAmp (c.ang q))))
      (rankOneMatrix (restAmp c q))
      (((ρ, (α, β)), (qA, qB)), (rA, rB))
      (((ρ', (α', β')), (qA', qB')), (rA', rB'))
  rw [inOf_apply_t2, SlotCfg.pure_matrix_apply,
    SlotCfg.amp_split_rest c q σA σB,
    SlotCfg.amp_split_rest c q σA' σB']
  have hAp : σA (c.pos q) = qA := slotSplit_symm_fst_apply m' (c.pos q) qA rA
  have hBp : σB (c.pos q) = qB := slotSplit_symm_fst_apply m' (c.pos q) qB rB
  have hAp' : σA' (c.pos q) = qA' := slotSplit_symm_fst_apply m' (c.pos q) qA' rA'
  have hBp' : σB' (c.pos q) = qB' := slotSplit_symm_fst_apply m' (c.pos q) qB' rB'
  have hAr : Fin.removeNth (c.pos q) σA = rA :=
    slotSplit_symm_removeNth m' (c.pos q) qA rA
  have hBr : Fin.removeNth (c.pos q) σB = rB :=
    slotSplit_symm_removeNth m' (c.pos q) qB rB
  have hAr' : Fin.removeNth (c.pos q) σA' = rA' :=
    slotSplit_symm_removeNth m' (c.pos q) qA' rA'
  have hBr' : Fin.removeNth (c.pos q) σB' = rB' :=
    slotSplit_symm_removeNth m' (c.pos q) qB' rB'
  rw [hAp, hBp, hAp', hBp', hAr, hBr, hAr', hBr', star_mul]
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, rankOneMatrix_apply]
  ring

private theorem inOf_consume_submatrix_nodeLayout {r a b : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {m' : ℕ}
    (c : SlotCfg (m' + 1)) (q : Fin c.k) (X : CMatrix (r × (a × b))) :
    (inOf X ((c.consume q).pure.state.matrix)).submatrix
        (nodeLayout r a b (c.pos q)).symm (nodeLayout r a b (c.pos q)).symm =
      Matrix.kronecker
        (Matrix.kronecker X (rankOneMatrix deadAmp))
        (rankOneMatrix (restAmp c q)) := by
  classical
  ext y y'
  rcases y with ⟨⟨⟨ρ, ⟨α, β⟩⟩, ⟨qA, qB⟩⟩, ⟨rA, rB⟩⟩
  rcases y' with ⟨⟨⟨ρ', ⟨α', β'⟩⟩, ⟨qA', qB'⟩⟩, ⟨rA', rB'⟩⟩
  let σA : Slot (m' + 1) := (slotSplit m' (c.pos q)).symm (qA, rA)
  let σB : Slot (m' + 1) := (slotSplit m' (c.pos q)).symm (qB, rB)
  let σA' : Slot (m' + 1) := (slotSplit m' (c.pos q)).symm (qA', rA')
  let σB' : Slot (m' + 1) := (slotSplit m' (c.pos q)).symm (qB', rB')
  change inOf X ((c.consume q).pure.state.matrix)
      (ρ, ((α, σA), (β, σB))) (ρ', ((α', σA'), (β', σB'))) =
    Matrix.kronecker (Matrix.kronecker X (rankOneMatrix deadAmp))
      (rankOneMatrix (restAmp c q))
      (((ρ, (α, β)), (qA, qB)), (rA, rB))
      (((ρ', (α', β')), (qA', qB')), (rA', rB'))
  rw [inOf_apply_t2, SlotCfg.pure_matrix_apply,
    SlotCfg.consume_amp_split_rest c q σA σB,
    SlotCfg.consume_amp_split_rest c q σA' σB']
  have hAp : σA (c.pos q) = qA := slotSplit_symm_fst_apply m' (c.pos q) qA rA
  have hBp : σB (c.pos q) = qB := slotSplit_symm_fst_apply m' (c.pos q) qB rB
  have hAp' : σA' (c.pos q) = qA' := slotSplit_symm_fst_apply m' (c.pos q) qA' rA'
  have hBp' : σB' (c.pos q) = qB' := slotSplit_symm_fst_apply m' (c.pos q) qB' rB'
  have hAr : Fin.removeNth (c.pos q) σA = rA :=
    slotSplit_symm_removeNth m' (c.pos q) qA rA
  have hBr : Fin.removeNth (c.pos q) σB = rB :=
    slotSplit_symm_removeNth m' (c.pos q) qB rB
  have hAr' : Fin.removeNth (c.pos q) σA' = rA' :=
    slotSplit_symm_removeNth m' (c.pos q) qA' rA'
  have hBr' : Fin.removeNth (c.pos q) σB' = rB' :=
    slotSplit_symm_removeNth m' (c.pos q) qB' rB'
  rw [hAp, hBp, hAp', hBp', hAr, hBr, hAr', hBr', star_mul]
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, rankOneMatrix_apply]
  ring

/-! ## The addressed reset instrument -/

/-- Split off the slot `c.pos q` and reassociate the data register. -/
private def addrSplit {a : Type} {m' : ℕ} (p : Fin (m' + 1)) :
    a × Slot (m' + 1) ≃ (a × Fin 2) × Slot m' :=
  (Equiv.prodCongr (Equiv.refl a) (slotSplit m' p)).trans
    (Equiv.prodAssoc a (Fin 2) (Slot m')).symm

/-- The reset Kraus operator addressed at the slot of the alive pair `q`. -/
def addressedResetXKraus {a : Type} [Fintype a] [DecidableEq a] {m' : ℕ}
    (c : SlotCfg (m' + 1)) (q : Fin c.k) (A : CMatrix a) (m : Fin 2) :
    Matrix (a × Slot (m' + 1)) (a × Slot (m' + 1)) ℂ :=
  (Matrix.kronecker (resetXKraus A m) (1 : CMatrix (Slot m'))).submatrix
    (addrSplit (a := a) (c.pos q)) (addrSplit (a := a) (c.pos q))

private theorem addressedResetXKraus_def {a : Type} [Fintype a] [DecidableEq a] {m' : ℕ}
    (c : SlotCfg (m' + 1)) (q : Fin c.k) (A : CMatrix a) (m : Fin 2) :
    addressedResetXKraus c q A m =
      (Matrix.kronecker (resetXKraus A m) (1 : CMatrix (Slot m'))).submatrix
        (addrSplit (a := a) (c.pos q)) (addrSplit (a := a) (c.pos q)) := rfl

private theorem addressedResetXKraus_krausAdjoint_one {a : Type} [Fintype a] [DecidableEq a]
    {m' : ℕ} (c : SlotCfg (m' + 1)) (q : Fin c.k) (A : CMatrix a) (hA : A.IsHermitian)
    (hA2 : A * A = 1) :
    MatrixMap.krausAdjoint (addressedResetXKraus c q A) 1 = 1 := by
  classical
  have hsum : (∑ m : Fin 2, (resetXKraus A m)ᴴ * resetXKraus A m) = 1 := by
    simpa [MatrixMap.krausAdjoint, Matrix.mul_one] using
      resetXKraus_krausAdjoint_one A hA hA2
  have hterm : ∀ m : Fin 2,
      (addressedResetXKraus c q A m)ᴴ * addressedResetXKraus c q A m =
        ((Matrix.kronecker ((resetXKraus A m)ᴴ * resetXKraus A m)
          (1 : CMatrix (Slot m')))).submatrix
          (addrSplit (a := a) (c.pos q)) (addrSplit (a := a) (c.pos q)) := by
    intro m
    rw [addressedResetXKraus_def]
    rw [submatrix_conjTranspose_mul_self_t2]
    congr 1
    simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker]
    rw [← Matrix.mul_kronecker_mul]
    simp
  simp only [MatrixMap.krausAdjoint, Matrix.mul_one]
  simp_rw [hterm]
  rw [← submatrix_sum_t2]
  rw [sum_kronecker_one_t2]
  simp_rw [hsum]
  simp only [Matrix.kronecker, Matrix.one_kronecker_one]
  exact submatrix_one_t2 (addrSplit (a := a) (c.pos q))

/-- The complete two-outcome reset instrument addressed at the pair `q`. -/
def addressedResetXInstrument {a : Type} [Fintype a] [DecidableEq a] {m' : ℕ}
    (c : SlotCfg (m' + 1)) (q : Fin c.k) (A : CMatrix a) (hA : A.IsHermitian)
    (hA2 : A * A = 1) :
    FiniteInstrument (a × Slot (m' + 1)) (a × Slot (m' + 1)) (Fin 2) where
  branch m := MatrixMap.ofKraus (fun _ : Unit => addressedResetXKraus c q A m)
  branchTraceNonincreasingCP m :=
    tniCP_singleKraus_of_conjTranspose_mul_le_one _
      (krausEffect_le_one_of_krausAdjoint_one_t2 (addressedResetXKraus c q A)
        (addressedResetXKraus_krausAdjoint_one c q A hA hA2) m)
  total := channelOfKraus (addressedResetXKraus c q A)
    (addressedResetXKraus_krausAdjoint_one c q A hA hA2)
  sum_branch_eq_total := by
    apply LinearMap.ext
    intro X
    simp [channelOfKraus, MatrixMap.ofKraus]

theorem addressedResetXInstrument_branch {a : Type} [Fintype a] [DecidableEq a] {m' : ℕ}
    (c : SlotCfg (m' + 1)) (q : Fin c.k) (A : CMatrix a) (hA : A.IsHermitian)
    (hA2 : A * A = 1) (m : Fin 2) (X : CMatrix (a × Slot (m' + 1))) :
    (addressedResetXInstrument c q A hA hA2).branch m X =
      addressedResetXKraus c q A m * X * (addressedResetXKraus c q A m)ᴴ := by
  simp [addressedResetXInstrument, MatrixMap.ofKraus]

private theorem addrSplit_apply {a : Type} {m' : ℕ} (p : Fin (m' + 1)) (α : a)
    (σ : Slot (m' + 1)) :
    addrSplit (a := a) p (α, σ) = ((α, σ p), Fin.removeNth p σ) := by
  simp [addrSplit, slotSplit]

private theorem addressedResetXKraus_apply {a : Type} [Fintype a] [DecidableEq a] {m' : ℕ}
    (c : SlotCfg (m' + 1)) (q : Fin c.k) (A : CMatrix a) (m : Fin 2)
    (α α' : a) (σ σ' : Slot (m' + 1)) :
    addressedResetXKraus c q A m (α, σ) (α', σ') =
      resetXKraus A m (α, σ (c.pos q)) (α', σ' (c.pos q)) *
        (if Fin.removeNth (c.pos q) σ = Fin.removeNth (c.pos q) σ' then (1 : ℂ) else 0) := by
  rw [addressedResetXKraus_def]
  simp only [Matrix.submatrix_apply, addrSplit_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply]

private theorem referenceStageKraus_apply_t2 {r a b : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (A : CMatrix a) (B : CMatrix b) (m n : Fin 2) (ρ : r) (α : a) (β : b)
    (ρ' : r) (α' : a) (β' : b) (qA qB : Fin 2) :
    referenceStageKraus A B m n (ρ, (α, β)) ((ρ', (α', β')), (qA, qB)) =
      (if ρ = ρ' then controlledXKraus A m α (α', qA) *
          controlledXKraus B n β (β', qB) else 0) := by
  simp only [referenceStageKraus, alignedStageKraus]

private theorem resetReferenceKraus_apply_t2 {r a b : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (A : CMatrix a) (B : CMatrix b) (m n : Fin 2) (ρ : r) (α : a) (β : b)
    (qA qB : Fin 2) (ρ' : r) (α' : a) (β' : b) (qA' qB' : Fin 2) :
    resetReferenceKraus A B m n ((ρ, (α, β)), (qA, qB)) ((ρ', (α', β')), (qA', qB')) =
      (if ρ = ρ' then controlledXKraus A m α (α', qA') *
          controlledXKraus B n β (β', qB') else 0) *
        (if (qA, qB) = (0, 0) then (1 : ℂ) else 0) := by
  rw [resetReferenceKraus, referenceStageKraus_apply_t2]

private theorem ite_and_eq_t2 {A B : Type} [DecidableEq A] [DecidableEq B]
    (a a' : A) (b b' : B) :
    (if a = a' then (1 : ℂ) else 0) * (if b = b' then (1 : ℂ) else 0) =
      (if (a, b) = (a', b') then (1 : ℂ) else 0) := by
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb]

private theorem ite_pair_zero_t2 (qA qB : Fin 2) :
    (if (qA, qB) = (0, 0) then (1 : ℂ) else 0) =
      (if qA = 0 then (1 : ℂ) else 0) * (if qB = 0 then (1 : ℂ) else 0) := by
  by_cases hA : qA = 0 <;> by_cases hB : qB = 0 <;> simp [hA, hB]

private theorem ite_mul_eq_t2 (P : Prop) [Decidable P] (X : ℂ) :
    (if P then X else 0) = (if P then (1 : ℂ) else 0) * X := by
  split_ifs <;> simp

private theorem kron_mul_kron_t2 {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (A C : CMatrix a) (B D : CMatrix b) :
    Matrix.kronecker A B * Matrix.kronecker C D =
      Matrix.kronecker (A * C) (B * D) := by
  simp only [Matrix.kronecker]
  rw [← Matrix.mul_kronecker_mul]

private theorem kron_conjTranspose_t2 {a b : Type}
    (A : CMatrix a) (B : CMatrix b) :
    (Matrix.kronecker A B)ᴴ = Matrix.kronecker Aᴴ Bᴴ := by
  simp only [Matrix.kronecker]
  rw [Matrix.conjTranspose_kronecker]

private theorem nodeOperator_submatrix_nodeLayout {r a b : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {m' : ℕ}
    (c : SlotCfg (m' + 1)) (q : Fin c.k) (A : CMatrix a) (B : CMatrix b)
    (mn : Fin 2 × Fin 2) :
    (Matrix.kronecker (1 : CMatrix r)
        (Matrix.kronecker (addressedResetXKraus c q A mn.1)
          (addressedResetXKraus c q B mn.2))).submatrix
      (nodeLayout r a b (c.pos q)).symm (nodeLayout r a b (c.pos q)).symm =
    Matrix.kronecker (resetReferenceKraus A B mn.1 mn.2)
      (1 : CMatrix (Slot m' × Slot m')) := by
  classical
  ext y y'
  rcases y with ⟨⟨⟨ρ, ⟨α, β⟩⟩, ⟨qA, qB⟩⟩, ⟨rA, rB⟩⟩
  rcases y' with ⟨⟨⟨ρ', ⟨α', β'⟩⟩, ⟨qA', qB'⟩⟩, ⟨rA', rB'⟩⟩
  let σA : Slot (m' + 1) := (slotSplit m' (c.pos q)).symm (qA, rA)
  let σB : Slot (m' + 1) := (slotSplit m' (c.pos q)).symm (qB, rB)
  let σA' : Slot (m' + 1) := (slotSplit m' (c.pos q)).symm (qA', rA')
  let σB' : Slot (m' + 1) := (slotSplit m' (c.pos q)).symm (qB', rB')
  change Matrix.kronecker (1 : CMatrix r)
        (Matrix.kronecker (addressedResetXKraus c q A mn.1)
          (addressedResetXKraus c q B mn.2))
      (ρ, ((α, σA), (β, σB))) (ρ', ((α', σA'), (β', σB'))) =
    Matrix.kronecker (resetReferenceKraus A B mn.1 mn.2)
      (1 : CMatrix (Slot m' × Slot m'))
      (((ρ, (α, β)), (qA, qB)), (rA, rB))
      (((ρ', (α', β')), (qA', qB')), (rA', rB'))
  have hAp : σA (c.pos q) = qA := slotSplit_symm_fst_apply m' (c.pos q) qA rA
  have hBp : σB (c.pos q) = qB := slotSplit_symm_fst_apply m' (c.pos q) qB rB
  have hAp' : σA' (c.pos q) = qA' := slotSplit_symm_fst_apply m' (c.pos q) qA' rA'
  have hBp' : σB' (c.pos q) = qB' := slotSplit_symm_fst_apply m' (c.pos q) qB' rB'
  have hAr : Fin.removeNth (c.pos q) σA = rA :=
    slotSplit_symm_removeNth m' (c.pos q) qA rA
  have hBr : Fin.removeNth (c.pos q) σB = rB :=
    slotSplit_symm_removeNth m' (c.pos q) qB rB
  have hAr' : Fin.removeNth (c.pos q) σA' = rA' :=
    slotSplit_symm_removeNth m' (c.pos q) qA' rA'
  have hBr' : Fin.removeNth (c.pos q) σB' = rB' :=
    slotSplit_symm_removeNth m' (c.pos q) qB' rB'
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply,
    addressedResetXKraus_apply, resetReferenceKraus_apply_t2, resetXKraus,
    hAp, hBp, hAp', hBp', hAr, hBr, hAr', hBr']
  rw [ite_pair_zero_t2 qA qB, ← ite_and_eq_t2 rA rA' rB rB',
    ite_mul_eq_t2 (ρ = ρ') (controlledXKraus A mn.1 α (α', qA') *
      controlledXKraus B mn.2 β (β', qB'))]
  ring

private theorem smul_submatrix_t2 {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (e : Y ≃ X) (r : ℂ) (M : CMatrix X) :
    (r • M).submatrix e e = r • M.submatrix e e := by
  ext i j
  simp [Matrix.submatrix_apply, Matrix.smul_apply]

private theorem smul_kronecker_left_t2 {m n p q : Type}
    (r : ℂ) (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    r • (Matrix.kronecker A B) = Matrix.kronecker (r • A) B := by
  ext i j
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.smul_apply]
  ring

private theorem half_smul_sandwich_t2 {s : Type} [Fintype s] [DecidableEq s]
    (A X : CMatrix s) :
    ((1 / 2 : ℂ) • A) * X * (((1 / 2 : ℂ) • A)ᴴ) =
      (1 / 4 : ℂ) • (A * X * Aᴴ) := by
  have hstar : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hhalf, Complex.star_def, Complex.conj_ofReal]
  calc
    ((1 / 2 : ℂ) • A) * X * (((1 / 2 : ℂ) • A)ᴴ)
        = ((1 / 2 : ℂ) • (A * X)) * (((1 / 2 : ℂ) • A)ᴴ) := by
          rw [Matrix.smul_mul]
    _ = ((1 / 2 : ℂ) • (A * X)) * (star (1 / 2 : ℂ) • Aᴴ) := by
          rw [Matrix.conjTranspose_smul]
    _ = ((1 / 2 : ℂ) * star (1 / 2 : ℂ)) • ((A * X) * Aᴴ) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = (1 / 4 : ℂ) • (A * X * Aᴴ) := by
          rw [hstar]; norm_num

/-- The central one-position computation in the `inOf` layout. -/
theorem addressedStage_branch {r a b : Type} [Fintype r] [DecidableEq r] [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] {m' : ℕ} (c : SlotCfg (m' + 1)) (q : Fin c.k)
    (θ : ℝ) (hang : c.ang q = θ) (A : CMatrix a) (B : CMatrix b) (hA : A.IsHermitian)
    (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1) (mn : Fin 2 × Fin 2)
    (X : CMatrix (r × (a × b))) :
    MatrixMap.kron (Channel.idChannel r).map
        (MatrixMap.kron ((addressedResetXInstrument c q A hA hA2).branch mn.1)
          ((addressedResetXInstrument c q B hB hB2).branch mn.2))
        (inOf X (c.pure.state.matrix)) =
      (1 / 4 : ℂ) • inOf
        ((Matrix.kronecker (1 : CMatrix r) (rotationGate (outcomeSign mn.1 mn.2 * θ) A B)) * X *
          (Matrix.kronecker (1 : CMatrix r) (rotationGate (outcomeSign mn.1 mn.2 * θ) A B))ᴴ)
        ((c.consume q).pure.state.matrix) := by
  classical
  let Z := inOf X (c.pure.state.matrix)
  let KA := addressedResetXKraus c q A mn.1
  let KB := addressedResetXKraus c q B mn.2
  let T : CMatrix (r × ((a × Slot (m' + 1)) × (b × Slot (m' + 1)))) :=
    Matrix.kronecker (1 : CMatrix r) (Matrix.kronecker KA KB)
  have hL : MatrixMap.kron (Channel.idChannel r).map
        (MatrixMap.kron ((addressedResetXInstrument c q A hA hA2).branch mn.1)
          ((addressedResetXInstrument c q B hB hB2).branch mn.2))
        Z = T * Z * Tᴴ := by
    have hinnerMap : MatrixMap.kron ((addressedResetXInstrument c q A hA hA2).branch mn.1)
        ((addressedResetXInstrument c q B hB hB2).branch mn.2) =
        MatrixMap.ofKraus (fun _ : Unit => Matrix.kronecker KA KB) := by
      apply LinearMap.ext
      intro Y
      dsimp only [KA, KB]
      change MatrixMap.kron
          (MatrixMap.ofKraus (fun _ : Unit => addressedResetXKraus c q A mn.1))
          (MatrixMap.ofKraus (fun _ : Unit => addressedResetXKraus c q B mn.2)) Y =
        MatrixMap.ofKraus
          (fun _ : Unit => Matrix.kronecker (addressedResetXKraus c q A mn.1)
            (addressedResetXKraus c q B mn.2)) Y
      exact kron_ofKraus_unit_apply_t2 _ _ Y
    rw [hinnerMap]
    change MatrixMap.kron (MatrixMap.ofKraus (fun _ : Unit => (1 : CMatrix r)))
        (MatrixMap.ofKraus (fun _ : Unit => Matrix.kronecker KA KB)) Z =
      T * Z * Tᴴ
    rw [kron_ofKraus_unit_apply_t2 (1 : CMatrix r) (Matrix.kronecker KA KB) Z]
    simp [MatrixMap.ofKraus, T]
  let U0 : CMatrix (r × (a × b)) :=
    Matrix.kronecker (1 : CMatrix r) (rotationGate (outcomeSign mn.1 mn.2 * θ) A B)
  have hsub : (T * Z * Tᴴ).submatrix
        (nodeLayout r a b (c.pos q)).symm (nodeLayout r a b (c.pos q)).symm =
      ((1 / 4 : ℂ) • inOf (U0 * X * U0ᴴ) ((c.consume q).pure.state.matrix)).submatrix
        (nodeLayout r a b (c.pos q)).symm (nodeLayout r a b (c.pos q)).symm := by
    rw [submatrix_mul_t2 (nodeLayout r a b (c.pos q)).symm (T * Z) Tᴴ,
      submatrix_mul_t2 (nodeLayout r a b (c.pos q)).symm T Z,
      submatrix_conjTranspose_t2 (nodeLayout r a b (c.pos q)).symm T]
    dsimp only [T, KA, KB, Z, U0]
    rw [nodeOperator_submatrix_nodeLayout]
    rw [inOf_pure_submatrix_nodeLayout]
    rw [smul_submatrix_t2 (nodeLayout r a b (c.pos q)).symm (1 / 4)
      (inOf (Matrix.kronecker (1 : CMatrix r)
          (rotationGate (outcomeSign mn.1 mn.2 * θ) A B) * X *
          (Matrix.kronecker (1 : CMatrix r)
            (rotationGate (outcomeSign mn.1 mn.2 * θ) A B))ᴴ)
        ((c.consume q).pure.state.matrix))]
    rw [inOf_consume_submatrix_nodeLayout]
    -- simplify the conjugated tensor product
    rw [kron_conjTranspose_t2, kron_mul_kron_t2, kron_mul_kron_t2]
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    have hweak : rankOneMatrix (weakPairAmp (c.ang q)) =
        (weakPair (c.ang q)).state.matrix := rfl
    rw [hweak]
    rw [resetReferenceKraus_weakPair (c.ang q) A B mn.1 mn.2 X]
    rw [hang]
    rw [half_smul_sandwich_t2]
    rw [smul_kronecker_left_t2, smul_kronecker_left_t2]
  rw [hL]
  exact eq_of_submatrix_equiv_eq (nodeLayout r a b (c.pos q)) hsub

/-! ## Conversion node -/

private theorem inOf_withAngle_submatrix_nodeLayout {r a b : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {m' : ℕ}
    (c : SlotCfg (m' + 1)) (q : Fin c.k) (θ : ℝ) (X : CMatrix (r × (a × b))) :
    (inOf X ((c.withAngle q θ).pure.state.matrix)).submatrix
        (nodeLayout r a b (c.pos q)).symm (nodeLayout r a b (c.pos q)).symm =
      Matrix.kronecker
        (Matrix.kronecker X (rankOneMatrix (weakPairAmp θ)))
        (rankOneMatrix (restAmp c q)) := by
  classical
  ext y y'
  rcases y with ⟨⟨⟨ρ, ⟨α, β⟩⟩, ⟨qA, qB⟩⟩, ⟨rA, rB⟩⟩
  rcases y' with ⟨⟨⟨ρ', ⟨α', β'⟩⟩, ⟨qA', qB'⟩⟩, ⟨rA', rB'⟩⟩
  let σA : Slot (m' + 1) := (slotSplit m' (c.pos q)).symm (qA, rA)
  let σB : Slot (m' + 1) := (slotSplit m' (c.pos q)).symm (qB, rB)
  let σA' : Slot (m' + 1) := (slotSplit m' (c.pos q)).symm (qA', rA')
  let σB' : Slot (m' + 1) := (slotSplit m' (c.pos q)).symm (qB', rB')
  change inOf X ((c.withAngle q θ).pure.state.matrix)
      (ρ, ((α, σA), (β, σB))) (ρ', ((α', σA'), (β', σB'))) =
    Matrix.kronecker (Matrix.kronecker X (rankOneMatrix (weakPairAmp θ)))
      (rankOneMatrix (restAmp c q))
      (((ρ, (α, β)), (qA, qB)), (rA, rB))
      (((ρ', (α', β')), (qA', qB')), (rA', rB'))
  rw [inOf_apply_t2, SlotCfg.pure_matrix_apply,
    SlotCfg.amp_split_withAngle_rest c q θ σA σB,
    SlotCfg.amp_split_withAngle_rest c q θ σA' σB']
  have hAp : σA (c.pos q) = qA := slotSplit_symm_fst_apply m' (c.pos q) qA rA
  have hBp : σB (c.pos q) = qB := slotSplit_symm_fst_apply m' (c.pos q) qB rB
  have hAp' : σA' (c.pos q) = qA' := slotSplit_symm_fst_apply m' (c.pos q) qA' rA'
  have hBp' : σB' (c.pos q) = qB' := slotSplit_symm_fst_apply m' (c.pos q) qB' rB'
  have hAr : Fin.removeNth (c.pos q) σA = rA :=
    slotSplit_symm_removeNth m' (c.pos q) qA rA
  have hBr : Fin.removeNth (c.pos q) σB = rB :=
    slotSplit_symm_removeNth m' (c.pos q) qB rB
  have hAr' : Fin.removeNth (c.pos q) σA' = rA' :=
    slotSplit_symm_removeNth m' (c.pos q) qA' rA'
  have hBr' : Fin.removeNth (c.pos q) σB' = rB' :=
    slotSplit_symm_removeNth m' (c.pos q) qB' rB'
  rw [hAp, hBp, hAp', hBp', hAr, hBr, hAr', hBr', star_mul]
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, rankOneMatrix_apply]
  ring

/-! ## Channel algebra helpers for reindexing -/

private theorem idChannel_map_apply_t2 {a : Type} [Fintype a] [DecidableEq a] (M : CMatrix a) :
    (Channel.idChannel a).map M = M := by
  rw [Channel.idChannel_map_eq_linearMap_id]
  rfl

private theorem reindex_reindex_symm_map_t2 {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : X ≃ Y) (M : CMatrix Y) :
    (Channel.reindex e).map ((Channel.reindex e.symm).map M) = M := by
  rw [reindex_map_eq_submatrix_t2 e, reindex_map_eq_submatrix_t2 e.symm]
  ext i j
  simp only [Matrix.submatrix_apply, Equiv.symm_symm]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem conversion_action_entry
    {r a b : Type} [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {m' : ℕ}
    (P : MatrixMap (Fin 2 × Fin 2) (Fin 2 × Fin 2))
    (X : CMatrix (r × (a × b))) (W : CMatrix (Fin 2 × Fin 2))
    (R : CMatrix (Slot m' × Slot m'))
    (Y : CMatrix (r × (((Fin 2 × Fin 2) × (a × Slot m')) × (b × Slot m'))))
    (hY : ∀ (ρ ρ' : r) (q q' : Fin 2 × Fin 2) (α α' : a) (rA rA' : Slot m')
      (β β' : b) (rB rB' : Slot m'),
      Y (ρ, ((q, (α, rA)), (β, rB))) (ρ', ((q', (α', rA')), (β', rB'))) =
        X (ρ, (α, β)) (ρ', (α', β')) * W q q' * R (rA, rB) (rA', rB'))
    (ρ ρ' : r) (q q' : Fin 2 × Fin 2) (α α' : a) (rA rA' : Slot m')
    (β β' : b) (rB rB' : Slot m') :
    (MatrixMap.kron (Channel.idChannel r).map
        (MatrixMap.kron (MatrixMap.kron P (Channel.idChannel (a × Slot m')).map)
          (Channel.idChannel (b × Slot m')).map) Y)
        (ρ, ((q, (α, rA)), (β, rB))) (ρ', ((q', (α', rA')), (β', rB'))) =
      P W q q' * X (ρ, (α, β)) (ρ', (α', β')) * R (rA, rB) (rA', rB') := by
  classical
  let Sslice : CMatrix ((Fin 2 × Fin 2) × (a × Slot m')) :=
    fun u u' => Y (ρ, (u, (β, rB))) (ρ', (u', (β', rB')))
  rw [MatrixMap.kron_idChannel_left_apply_slice
    (Φ := MatrixMap.kron (MatrixMap.kron P (Channel.idChannel (a × Slot m')).map)
      (Channel.idChannel (b × Slot m')).map)
    (X := Y) (ad := (ρ, ((q, (α, rA)), (β, rB))))
    (ad' := (ρ', ((q', (α', rA')), (β', rB'))))]
  rw [MatrixMap.kron_idChannel_apply_slice
    (r := b × Slot m')
    (Φ := MatrixMap.kron P (Channel.idChannel (a × Slot m')).map)
    (X := fun j j' => Y (ρ, j) (ρ', j'))
    (br := ((q, (α, rA)), (β, rB)))
    (br' := ((q', (α', rA')), (β', rB')))]
  have hS : Sslice = Matrix.kronecker W
      (Matrix.kronecker (fun α0 α0' => X (ρ, (α0, β)) (ρ', (α0', β')))
        (fun rA0 rA0' => R (rA0, rB) (rA0', rB'))) := by
    ext u u'
    rcases u with ⟨q0, α0, rA0⟩
    rcases u' with ⟨q0', α0', rA0'⟩
    dsimp only [Sslice]
    rw [hY]
    change X (ρ, (α0, β)) (ρ', (α0', β')) * W q0 q0' * R (rA0, rB) (rA0', rB') =
      W q0 q0' * (X (ρ, (α0, β)) (ρ', (α0', β')) * R (rA0, rB) (rA0', rB'))
    ring
  change MatrixMap.kron P (Channel.idChannel (a × Slot m')).map Sslice
    (q, (α, rA)) (q', (α', rA')) = _
  rw [hS, MatrixMap.kron_apply_kronecker, idChannel_map_apply_t2]
  change P W q q' * (X (ρ, (α, β)) (ρ', (α', β')) * R (rA, rB) (rA', rB')) =
    P W q q' * X (ρ, (α, β)) (ρ', (α', β')) * R (rA, rB) (rA', rB')
  ring

private theorem reindex_map_single_t2 {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (e : a ≃ b) (i j : a) :
    (Channel.reindex e).map (Matrix.single i j (1 : ℂ)) =
      Matrix.single (e i) (e j) (1 : ℂ) := by
  rw [reindex_map_eq_submatrix_t2]
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.single_apply]
  have hx : i = e.symm x ↔ e i = x := by
    constructor
    · intro h; rw [h, e.apply_symm_apply]
    · intro h; apply e.injective; rw [e.apply_symm_apply, h]
  have hy : j = e.symm y ↔ e j = y := by
    constructor
    · intro h; rw [h, e.apply_symm_apply]
    · intro h; apply e.injective; rw [e.apply_symm_apply, h]
  simp only [hx, hy]

private theorem reindex_prod_t2 {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (e : a ≃ b) (f : c ≃ d) :
    (Channel.reindex e).prod (Channel.reindex f) =
      Channel.reindex (Equiv.prodCongr e f) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  rw [MatrixMap.map_eq_sum_single _ X, MatrixMap.map_eq_sum_single _ X]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rcases i with ⟨ia, ic⟩
  rcases j with ⟨ja, jc⟩
  change MatrixMap.kron (Channel.reindex e).map (Channel.reindex f).map
    (Matrix.single (ia, ic) (ja, jc) (1 : ℂ)) =
      (Channel.reindex (Equiv.prodCongr e f)).map
        (Matrix.single (ia, ic) (ja, jc) (1 : ℂ))
  rw [reindex_map_single_t2]
  rw [show Matrix.single (ia, ic) (ja, jc) (1 : ℂ) =
      Matrix.kronecker (Matrix.single ia ja (1 : ℂ)) (Matrix.single ic jc (1 : ℂ)) by
    exact single_prod_eq_kronecker_single _ _ _ _]
  rw [MatrixMap.kron_apply_kronecker, reindex_map_single_t2, reindex_map_single_t2]
  exact (single_prod_eq_kronecker_single _ _ _ _).symm

private theorem reindex_comp_t2 {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] (e : a ≃ b) (f : b ≃ c) :
    (Channel.reindex f).comp (Channel.reindex e) = Channel.reindex (e.trans f) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  simp only [Channel.comp, LinearMap.comp_apply, reindex_map_eq_submatrix_t2]
  rfl

private theorem reindex_refl_t2 {a : Type} [Fintype a] [DecidableEq a] :
    Channel.reindex (Equiv.refl a) = Channel.idChannel a := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  rw [reindex_map_eq_submatrix_t2]
  ext i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

private theorem channel_comp_assoc_t2 {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : Channel a b) (Ψ : Channel b c) (Χ : Channel c d) :
    (Χ.comp Ψ).comp Φ = Χ.comp (Ψ.comp Φ) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  simp [Channel.comp, LinearMap.comp_assoc]

private theorem prod_idChannel_comp_t2 {r a b c : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    (Φ : Channel a b) (Ψ : Channel b c) :
    (Channel.idChannel r).prod (Ψ.comp Φ) =
      ((Channel.idChannel r).prod Ψ).comp ((Channel.idChannel r).prod Φ) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  change MatrixMap.kron (Channel.idChannel r).map (Ψ.map.comp Φ.map) X =
    MatrixMap.kron (Channel.idChannel r).map Ψ.map
      (MatrixMap.kron (Channel.idChannel r).map Φ.map X)
  rw [show MatrixMap.kron (Channel.idChannel r).map Ψ.map
      (MatrixMap.kron (Channel.idChannel r).map Φ.map X) =
      MatrixMap.kron ((Channel.idChannel r).map.comp (Channel.idChannel r).map)
        (Ψ.map.comp Φ.map) X from MatrixMap.kron_comp_apply_general _ _ _ _ X]
  have hid : (Channel.idChannel r).map.comp (Channel.idChannel r).map =
      (Channel.idChannel r).map := by
    rw [Channel.idChannel_map_eq_linearMap_id]
    exact LinearMap.id_comp _
  rw [hid]

private theorem prod_idChannel_reindex_t2 {r a b : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (e : a ≃ b) :
    (Channel.idChannel r).prod (Channel.reindex e) =
      Channel.reindex (Equiv.prodCongr (Equiv.refl r) e) := by
  rw [← reindex_refl_t2 (a := r)]
  exact reindex_prod_t2 (Equiv.refl r) e

private theorem withIdle_realization_channel_t2 {a b c d a₂ b₂ : Type} [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d]
    [DecidableEq d] [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂]
    (P : MultiRoundLOCC a b c d) :
    (P.withIdle a₂ b₂).realization =
      (Channel.reindex (idleEquiv c d a₂ b₂).symm).comp
        (((P.realization.prod (Channel.idChannel a₂)).prod (Channel.idChannel b₂)).comp
          (Channel.reindex (idleEquiv a b a₂ b₂))) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  rw [MultiRoundLOCC.withIdle_realization_map]
  simp only [Channel.comp, LinearMap.comp_apply, reindex_map_eq_submatrix_t2]
  congr 1

/-! ## Conversion node -/

private def convSplit {a : Type} {m' : ℕ} (p : Fin (m' + 1)) :
    a × Slot (m' + 1) ≃ Fin 2 × (a × Slot m') where
  toFun x :=
    let s := slotSplit m' p x.2
    (s.1, (x.1, s.2))
  invFun y := (y.2.1, (slotSplit m' p).symm (y.1, y.2.2))
  left_inv x := by
    rcases x with ⟨α, σ⟩
    simp only [Prod.mk.eta, Equiv.symm_apply_apply]
  right_inv y := by
    rcases y with ⟨q, α, r⟩
    simp only [Equiv.apply_symm_apply]

/-- The zero-cost conversion of the pair at slot `c.pos q` with the rest of the
register as idler. -/
def conversionNode {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {m' : ℕ} (c : SlotCfg (m' + 1)) (q : Fin c.k) {h : ℕ} (hh : 1 ≤ h) (θ : ℝ)
    (hθ : |θ| ≤ (1 / 2 : ℝ) ^ h) (hang : c.ang q = (1 / 2 : ℝ) ^ h) :
    MultiRoundLOCC (a × Slot (m' + 1)) (b × Slot (m' + 1)) (a × Slot (m' + 1))
      (b × Slot (m' + 1)) :=
  let _ := hang
  ((weakPairConversion hh θ hθ).withIdle (a × Slot m') (b × Slot m')).reindex
    (convSplit (a := a) (c.pos q)) (convSplit (a := b) (c.pos q))
    (convSplit (a := a) (c.pos q)).symm (convSplit (a := b) (c.pos q)).symm

private def convAB {a b : Type} {m' : ℕ} (p : Fin (m' + 1)) :
    (a × Slot (m' + 1)) × (b × Slot (m' + 1)) ≃
      (Fin 2 × (a × Slot m')) × (Fin 2 × (b × Slot m')) :=
  Equiv.prodCongr (convSplit (a := a) p) (convSplit (a := b) p)

private def convIdle {a b : Type} {m' : ℕ} :
    (Fin 2 × (a × Slot m')) × (Fin 2 × (b × Slot m')) ≃
      ((Fin 2 × Fin 2) × (a × Slot m')) × (b × Slot m') :=
  idleEquiv (Fin 2) (Fin 2) (a × Slot m') (b × Slot m')

private def convFull {a b : Type} {m' : ℕ} (p : Fin (m' + 1)) :
    (a × Slot (m' + 1)) × (b × Slot (m' + 1)) ≃
      ((Fin 2 × Fin 2) × (a × Slot m')) × (b × Slot m') :=
  (convAB (a := a) (b := b) p).trans (convIdle (a := a) (b := b) (m' := m'))

private def convReorder (r a b : Type) {m' : ℕ} :
    r × (((Fin 2 × Fin 2) × (a × Slot m')) × (b × Slot m')) ≃
      ((r × (a × b)) × (Fin 2 × Fin 2)) × (Slot m' × Slot m') where
  toFun x :=
    (((x.1, (x.2.1.2.1, x.2.2.1)), x.2.1.1), (x.2.1.2.2, x.2.2.2))
  invFun y :=
    (y.1.1.1, ((y.1.2, (y.1.1.2.1, y.2.1)), (y.1.1.2.2, y.2.2)))
  left_inv x := by
    rcases x with ⟨ρ, ⟨⟨⟨qA, qB⟩, ⟨α, rA⟩⟩, ⟨β, rB⟩⟩⟩
    rfl
  right_inv y := by
    rcases y with ⟨⟨⟨ρ, ⟨α, β⟩⟩, ⟨qA, qB⟩⟩, ⟨rA, rB⟩⟩
    rfl

private theorem nodeLayout_eq_conv {r a b : Type} {m' : ℕ} (p : Fin (m' + 1)) :
    nodeLayout r a b p =
      ((Equiv.prodCongr (Equiv.refl r) (convFull (a := a) (b := b) (m' := m') p)).trans
        (convReorder r a b (m' := m'))) := by
  apply Equiv.ext
  intro x
  rcases x with ⟨ρ, ⟨⟨α, σA⟩, ⟨β, σB⟩⟩⟩
  unfold nodeLayout convFull convAB convIdle convSplit convReorder idleEquiv slotSplit
  rfl

private theorem conversionNode_realization_eq {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {m' : ℕ} (c : SlotCfg (m' + 1)) (q : Fin c.k)
    {h : ℕ} (hh : 1 ≤ h) (θ : ℝ) (hθ : |θ| ≤ (1 / 2 : ℝ) ^ h)
    (hang : c.ang q = (1 / 2 : ℝ) ^ h) :
    let M : Channel (((Fin 2 × Fin 2) × (a × Slot m')) × (b × Slot m'))
        (((Fin 2 × Fin 2) × (a × Slot m')) × (b × Slot m')) :=
      ((weakPairConversion hh θ hθ).realization.prod (Channel.idChannel (a × Slot m'))).prod
        (Channel.idChannel (b × Slot m'))
    (conversionNode (a := a) (b := b) c q hh θ hθ hang).realization =
      (Channel.reindex (convFull (a := a) (b := b) (m' := m') (c.pos q)).symm).comp
        (M.comp (Channel.reindex (convFull (a := a) (b := b) (m' := m') (c.pos q)))) := by
  intro M
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  unfold conversionNode
  rw [MultiRoundLOCC.reindex_realization_map]
  rw [show ((weakPairConversion hh θ hθ).withIdle (a × Slot m') (b × Slot m')).realization =
      (Channel.reindex (convIdle (a := a) (b := b) (m' := m')).symm).comp
        (M.comp (Channel.reindex (convIdle (a := a) (b := b) (m' := m')))) from by
    simpa only [M, convIdle] using
      (withIdle_realization_channel_t2 (a := Fin 2) (b := Fin 2) (c := Fin 2) (d := Fin 2)
        (a₂ := a × Slot m') (b₂ := b × Slot m') (weakPairConversion hh θ hθ))]
  simp only [Channel.comp, LinearMap.comp_apply, reindex_map_eq_submatrix_t2]
  simp [Matrix.submatrix_submatrix, convFull, convAB, convIdle]

theorem conversionNode_maxBellCost {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {m' : ℕ} (c : SlotCfg (m' + 1)) (q : Fin c.k) {h : ℕ} (hh : 1 ≤ h)
    (θ : ℝ) (hθ : |θ| ≤ (1 / 2 : ℝ) ^ h) (hang : c.ang q = (1 / 2 : ℝ) ^ h) :
    (conversionNode (a := a) (b := b) c q hh θ hθ hang).maxBellCost = 0 := by
  unfold conversionNode
  rw [MultiRoundLOCC.reindex_maxBellCost, MultiRoundLOCC.withIdle_maxBellCost,
    weakPairConversion_maxBellCost]

theorem conversionNode_map {r a b : Type} [Fintype r] [DecidableEq r] [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] {m' : ℕ} (c : SlotCfg (m' + 1)) (q : Fin c.k)
    {h : ℕ} (hh : 1 ≤ h) (θ : ℝ) (hθ : |θ| ≤ (1 / 2 : ℝ) ^ h)
    (hang : c.ang q = (1 / 2 : ℝ) ^ h) (X : CMatrix (r × (a × b))) :
    ((Channel.idChannel r).prod
        (conversionNode (a := a) (b := b) c q hh θ hθ hang).realization).map
        (inOf X (c.pure.state.matrix)) =
      inOf X ((c.withAngle q θ).pure.state.matrix) := by
  let _ : Fintype (((Fin 2 × Fin 2) × (a × Slot m')) × (b × Slot m')) := inferInstance
  let _ : DecidableEq (((Fin 2 × Fin 2) × (a × Slot m')) × (b × Slot m')) := inferInstance
  let _ : Fintype (r × ((a × Slot (m' + 1)) × (b × Slot (m' + 1)))) := inferInstance
  let _ : DecidableEq (r × ((a × Slot (m' + 1)) × (b × Slot (m' + 1)))) := inferInstance
  let Pconv := weakPairConversion hh θ hθ
  let M : Channel (((Fin 2 × Fin 2) × (a × Slot m')) × (b × Slot m'))
      (((Fin 2 × Fin 2) × (a × Slot m')) × (b × Slot m')) :=
    ((Pconv.realization.prod (Channel.idChannel (a × Slot m'))).prod
      (Channel.idChannel (b × Slot m')))
  let eFull := convFull (a := a) (b := b) (m' := m') (c.pos q)
  let K : r × ((a × Slot (m' + 1)) × (b × Slot (m' + 1))) ≃
      r × (((Fin 2 × Fin 2) × (a × Slot m')) × (b × Slot m')) :=
    Equiv.prodCongr (Equiv.refl r) eFull
  let L := convReorder r a b (m' := m')
  let e := nodeLayout r a b (c.pos q)
  let Z := inOf X (c.pure.state.matrix)
  let Y := (Channel.reindex K).map Z
  let Wst := rankOneMatrix (weakPairAmp (c.ang q))
  let Rm := rankOneMatrix (restAmp c q)
  have hconv : (conversionNode (a := a) (b := b) c q hh θ hθ hang).realization =
      (Channel.reindex eFull.symm).comp (M.comp (Channel.reindex eFull)) := by
    have h := conversionNode_realization_eq (a := a) (b := b) c q hh θ hθ hang
    simpa only [M, Pconv] using h
  have hchan : (Channel.idChannel r).prod
        (conversionNode (a := a) (b := b) c q hh θ hθ hang).realization =
      (Channel.reindex K.symm).comp
        (((Channel.idChannel r).prod M).comp (Channel.reindex K)) := by
    rw [hconv, prod_idChannel_comp_t2, prod_idChannel_comp_t2,
      prod_idChannel_reindex_t2, prod_idChannel_reindex_t2]
    rfl
  have hKtransL : e = K.trans L := by
    dsimp only [e, K, L, eFull]
    exact nodeLayout_eq_conv (c.pos q)
  have hZnode : (Channel.reindex e).map Z =
      Matrix.kronecker (Matrix.kronecker X Wst) Rm := by
    dsimp only [Z, e, Wst, Rm]
    rw [reindex_map_eq_submatrix_t2]
    exact inOf_pure_submatrix_nodeLayout c q X
  have hLY : (Channel.reindex L).map Y =
      Matrix.kronecker (Matrix.kronecker X Wst) Rm := by
    have h : (Channel.reindex e).map Z = (Channel.reindex L).map Y := by
      dsimp only [Y]
      rw [hKtransL, ← reindex_comp_t2 K L]
      simp only [Channel.comp, LinearMap.comp_apply]
    rw [← h, hZnode]
  have hYentry : ∀ (ρ ρ' : r) (q0 q0' : Fin 2 × Fin 2) (α0 α0' : a) (rA0 rA0' : Slot m')
      (β0 β0' : b) (rB0 rB0' : Slot m'),
      Y (ρ, ((q0, (α0, rA0)), (β0, rB0)))
          (ρ', ((q0', (α0', rA0')), (β0', rB0'))) =
        X (ρ, (α0, β0)) (ρ', (α0', β0')) * Wst q0 q0' * Rm (rA0, rB0) (rA0', rB0') := by
    intro ρ ρ' q0 q0' α0 α0' rA0 rA0' β0 β0' rB0 rB0'
    have hpt := congrFun (congrFun hLY (L (ρ, ((q0, (α0, rA0)), (β0, rB0)))))
      (L (ρ', ((q0', (α0', rA0')), (β0', rB0'))))
    rw [reindex_map_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hpt
    rw [hpt]
    simp only [L, convReorder]
    change (Matrix.kronecker X Wst) ((ρ, (α0, β0)), q0) ((ρ', (α0', β0')), q0') *
        Rm (rA0, rB0) (rA0', rB0') =
      X (ρ, (α0, β0)) (ρ', (α0', β0')) * Wst q0 q0' * Rm (rA0, rB0) (rA0', rB0')
    change (X (ρ, (α0, β0)) (ρ', (α0', β0')) * Wst q0 q0') *
        Rm (rA0, rB0) (rA0', rB0') = _
    ring
  have hLHS_std : (Channel.reindex e).map
        (((Channel.idChannel r).prod
          (conversionNode (a := a) (b := b) c q hh θ hθ hang).realization).map Z) =
      (Channel.reindex L).map (((Channel.idChannel r).prod M).map Y) := by
    rw [hchan]
    change (Channel.reindex e).map ((Channel.reindex K.symm).map
      ((((Channel.idChannel r).prod M).map) ((Channel.reindex K).map Z))) = _
    rw [show (Channel.reindex K).map Z = Y from rfl]
    rw [hKtransL, ← reindex_comp_t2 K L]
    change (Channel.reindex L).map ((Channel.reindex K).map
      ((Channel.reindex K.symm).map (((Channel.idChannel r).prod M).map Y))) = _
    rw [reindex_reindex_symm_map_t2 K (((Channel.idChannel r).prod M).map Y)]
  have hstd : (Channel.reindex L).map (((Channel.idChannel r).prod M).map Y) =
      Matrix.kronecker (Matrix.kronecker X (Pconv.realization.map Wst)) Rm := by
    ext y y'
    rcases y with ⟨⟨⟨ρ, ⟨α, β⟩⟩, ⟨qA, qB⟩⟩, ⟨rA, rB⟩⟩
    rcases y' with ⟨⟨⟨ρ', ⟨α', β'⟩⟩, ⟨qA', qB'⟩⟩, ⟨rA', rB'⟩⟩
    rw [reindex_map_apply]
    change MatrixMap.kron (Channel.idChannel r).map M.map Y
      (ρ, (((qA, qB), (α, rA)), (β, rB)))
      (ρ', (((qA', qB'), (α', rA')), (β', rB'))) =
      (Matrix.kronecker (Matrix.kronecker X (Pconv.realization.map Wst)) Rm)
        (((ρ, (α, β)), (qA, qB)), (rA, rB))
        (((ρ', (α', β')), (qA', qB')), (rA', rB'))
    have hMmap : M.map = MatrixMap.kron (MatrixMap.kron Pconv.realization.map
        (Channel.idChannel (a × Slot m')).map) (Channel.idChannel (b × Slot m')).map := rfl
    rw [hMmap]
    rw [conversion_action_entry Pconv.realization.map X Wst Rm Y hYentry
      ρ ρ' (qA, qB) (qA', qB') α α' rA rA' β β' rB rB']
    change Pconv.realization.map Wst (qA, qB) (qA', qB') *
        X (ρ, (α, β)) (ρ', (α', β')) * Rm (rA, rB) (rA', rB') =
      (X (ρ, (α, β)) (ρ', (α', β')) *
        Pconv.realization.map Wst (qA, qB) (qA', qB')) * Rm (rA, rB) (rA', rB')
    ring
  have hPW : Pconv.realization.map Wst = rankOneMatrix (weakPairAmp θ) := by
    have hw : Wst = (weakPair ((1 / 2 : ℝ) ^ h)).state.matrix := by
      dsimp only [Wst]
      rw [hang]
      rfl
    rw [hw]
    change (weakPairConversion hh θ hθ).realization.map
      (weakPair ((1 / 2 : ℝ) ^ h)).state.matrix = _
    rw [weakPairConversion_map hh θ hθ]
    rfl
  apply eq_of_submatrix_equiv_eq e
  rw [← reindex_map_eq_submatrix_t2 e
    (((Channel.idChannel r).prod
      (conversionNode (a := a) (b := b) c q hh θ hθ hang).realization).map Z)]
  rw [hLHS_std, hstd, hPW]
  rw [show (inOf X ((c.withAngle q θ).pure.state.matrix)).submatrix e.symm e.symm =
      Matrix.kronecker (Matrix.kronecker X (rankOneMatrix (weakPairAmp θ)))
        (rankOneMatrix (restAmp c q)) from by
    dsimp only [e]
    exact inOf_withAngle_submatrix_nodeLayout c q θ X]

/-! ## Channel helpers for the high-angle node -/

private theorem channel_id_comp_t2 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (Φ : Channel a b) : (Channel.idChannel b).comp Φ = Φ := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  rw [Channel.comp, LinearMap.comp_apply, Channel.idChannel_map_eq_linearMap_id]
  rfl

private theorem channel_comp_id_t2 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (Φ : Channel a b) : Φ.comp (Channel.idChannel a) = Φ := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  rw [Channel.comp, LinearMap.comp_apply, Channel.idChannel_map_eq_linearMap_id]
  rfl

private theorem reindex_prodCongr_refl_t2 {c d : Type} [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] :
    Channel.reindex (Equiv.prodCongr (Equiv.refl c) (Equiv.refl d)) =
      Channel.idChannel (c × d) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro M
  rw [reindex_map_eq_submatrix_t2, idChannel_map_apply_t2]
  ext i j
  have he : (Equiv.prodCongr (Equiv.refl c) (Equiv.refl d)).symm = Equiv.refl (c × d) := by
    apply Equiv.ext
    intro x
    rcases x with ⟨x1, x2⟩
    rfl
  simp [Matrix.submatrix_apply, he]

private theorem reindex_realization_channel_t2 {a b c d a' b' c' d' : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    [Fintype c'] [DecidableEq c'] [Fintype d'] [DecidableEq d']
    (P : MultiRoundLOCC a b c d) (eA : a' ≃ a) (eB : b' ≃ b) (eC : c ≃ c') (eD : d ≃ d') :
    (P.reindex eA eB eC eD).realization =
      (Channel.reindex (Equiv.prodCongr eC eD)).comp
        (P.realization.comp (Channel.reindex (Equiv.prodCongr eA eB))) := by
  rw [Channel.mk.injEq]
  exact MultiRoundLOCC.reindex_realization_map P eA eB eC eD

/-! ## High-angle protocol cost and node -/

/-- The exported cost of the high-angle tree is exactly zero: every internal cost
label is zero and the two Bell pairs are the stock slots. -/
theorem highAngleProtocol_maxBellCost {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (x : ℝ) (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    (highAngleProtocol x A B hA hA2 hB hB2).maxBellCost = 0 := by
  let P₀ := MultiRoundLOCC.terminal (highAngleAlicePreChannel a)
    (highAngleBobPreChannel B hB hB2)
  let P₁ := reverseTwoSpectatorTeleportationProtocol (Fin 2) (Prod b (Fin 2))
    (Prod a (Fin 2))
  let P₂ := MultiRoundLOCC.terminal (highAngleMiddleAliceChannel x A hA hA2)
    (highAngleMiddleBobChannel b)
  let P₃ := twoSpectatorTeleportationProtocol (Fin 2) a b
  let P₄ := MultiRoundLOCC.terminal (Channel.reindex (highAngleFinalAliceEquiv a))
    (highAngleFinalBobChannel B hB hB2)
  have h₀ := MultiRoundLOCC.seq'_maxBellCost_le P₀ P₁
  have h₁ := MultiRoundLOCC.seq'_maxBellCost_le (P₀.seq' P₁) P₂
  have h₂ := MultiRoundLOCC.seq'_maxBellCost_le ((P₀.seq' P₁).seq' P₂) P₃
  have h₃ := MultiRoundLOCC.seq'_maxBellCost_le (((P₀.seq' P₁).seq' P₂).seq' P₃) P₄
  change ((((P₀.seq' P₁).seq' P₂).seq' P₃).seq' P₄).maxBellCost = 0
  have hP₀ : P₀.maxBellCost = 0 := rfl
  have hP₁ : P₁.maxBellCost = 0 :=
    reverseTwoSpectatorTeleportationProtocol_maxBellCost _ _ _
  have hP₂ : P₂.maxBellCost = 0 := rfl
  have hP₃ : P₃.maxBellCost = 0 :=
    twoSpectatorTeleportationProtocol_maxBellCost _ _ _
  have hP₄ : P₄.maxBellCost = 0 := rfl
  omega

/-- Split the two leading slots into two Bell halves and the remaining slots. -/
private def highAngleSlotSplit (m' : ℕ) :
    Slot (m' + 2) ≃ BellHalf 2 × Slot m' :=
  (slotSplitTwo m').trans
    (Equiv.prodCongr twoBellHalfEquiv.symm (Equiv.refl (Slot m')))

private def highAngleSplitA {a : Type} {m' : ℕ} :
    a × Slot (m' + 2) ≃ (a × BellHalf 2) × Slot m' :=
  (Equiv.prodCongr (Equiv.refl a) (highAngleSlotSplit m')).trans
    (Equiv.prodAssoc a (BellHalf 2) (Slot m')).symm

/-- Two leading Bell slots, `highAngleProtocol` with `Slot m'` as idler. -/
def highAngleNode {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {m' : ℕ} (c : SlotCfg (m' + 2)) (x : ℝ) (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    MultiRoundLOCC (a × Slot (m' + 2)) (b × Slot (m' + 2)) (a × Slot m') (b × Slot m') :=
  let _ := c
  ((highAngleProtocol x A B hA hA2 hB hB2).withIdle (Slot m') (Slot m')).reindex
    (highAngleSplitA (a := a) (m' := m')) (highAngleSplitA (a := b) (m' := m'))
    (Equiv.refl (a × Slot m')) (Equiv.refl (b × Slot m'))

theorem highAngleNode_maxBellCost {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {m' : ℕ} (c : SlotCfg (m' + 2)) (x : ℝ) (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    (highAngleNode c x A B hA hA2 hB hB2).maxBellCost = 0 := by
  unfold highAngleNode
  rw [MultiRoundLOCC.reindex_maxBellCost, MultiRoundLOCC.withIdle_maxBellCost,
    highAngleProtocol_maxBellCost]

private theorem slotSplitTwo_apply_t2 (m' : ℕ) (s : Slot (m' + 2)) :
    slotSplitTwo m' s = ((s 0, s 1), fun i => s (shiftTwo m' i)) := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · rfl
  · funext i
    simp only [slotSplitTwo, slotSplit, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.prodAssoc_symm_apply]
    change s (Fin.succ (Fin.succ i)) = s (shiftTwo m' i)
    congr 1

private def haFullIn (a b : Type) {m' : ℕ} :
    (a × Slot (m' + 2)) × (b × Slot (m' + 2)) ≃
      (((a × BellHalf 2) × (b × BellHalf 2)) × Slot m') × Slot m' where
  toFun x :=
    let sA := slotSplitTwo m' x.1.2
    let sB := slotSplitTwo m' x.2.2
    ((((x.1.1, twoBellHalfEquiv.symm sA.1), (x.2.1, twoBellHalfEquiv.symm sB.1)),
      sA.2), sB.2)
  invFun y :=
    ((y.1.1.1.1, (slotSplitTwo m').symm (twoBellHalfEquiv y.1.1.1.2, y.1.2)),
     (y.1.1.2.1, (slotSplitTwo m').symm (twoBellHalfEquiv y.1.1.2.2, y.2)))
  left_inv x := by
    rcases x with ⟨⟨α, σA⟩, ⟨β, σB⟩⟩
    simp only [Prod.mk.eta, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  right_inv y := by
    rcases y with ⟨⟨⟨⟨α, xA⟩, ⟨β, xB⟩⟩, rA⟩, rB⟩
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private def haReorderIn (r a b : Type) {m' : ℕ} :
    r × ((((a × BellHalf 2) × (b × BellHalf 2)) × Slot m') × Slot m') ≃
      ((r × (a × b)) × (BellHalf 2 × BellHalf 2)) × (Slot m' × Slot m') where
  toFun x :=
    (((x.1, (x.2.1.1.1.1, x.2.1.1.2.1)), (x.2.1.1.1.2, x.2.1.1.2.2)),
      (x.2.1.2, x.2.2))
  invFun y :=
    (y.1.1.1,
      ((((y.1.1.2.1, y.1.2.1), (y.1.1.2.2, y.1.2.2)), y.2.1), y.2.2))
  left_inv x := by
    rcases x with ⟨ρ, ⟨⟨⟨⟨α, xA⟩, ⟨β, xB⟩⟩, rA⟩, rB⟩⟩
    rfl
  right_inv y := by
    rcases y with ⟨⟨⟨ρ, ⟨α, β⟩⟩, ⟨xA, xB⟩⟩, ⟨rA, rB⟩⟩
    rfl

private def haReorderOut (r a b : Type) {m' : ℕ} :
    r × (((a × b) × Slot m') × Slot m') ≃
      (r × (a × b)) × (Slot m' × Slot m') where
  toFun x := ((x.1, x.2.1.1), (x.2.1.2, x.2.2))
  invFun y := (y.1.1, ((y.1.2, y.2.1), y.2.2))
  left_inv x := by
    rcases x with ⟨ρ, ⟨⟨⟨α, β⟩, rA⟩, rB⟩⟩
    rfl
  right_inv y := by
    rcases y with ⟨⟨ρ, ⟨α, β⟩⟩, ⟨rA, rB⟩⟩
    rfl

private def haInputLayout (r a b : Type) {m' : ℕ} :
    r × ((a × Slot (m' + 2)) × (b × Slot (m' + 2))) ≃
      ((r × (a × b)) × (BellHalf 2 × BellHalf 2)) × (Slot m' × Slot m') :=
  (Equiv.prodCongr (Equiv.refl r) (haFullIn a b)).trans (haReorderIn r a b)

private theorem reindex_inOf_t2 {r a b e : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (Y : CMatrix (r × (a × b))) (S : CMatrix (e × e)) :
    (Channel.reindex (inputEquiv r a b e).symm).map (inOf Y S) =
      Matrix.kronecker Y S := by
  rw [reindex_map_eq_submatrix_t2]
  unfold inOf
  rw [Matrix.submatrix_submatrix]
  simp

private theorem reindex_inOf_haOutputLayout {r a b : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {m' : ℕ}
    (Y : CMatrix (r × (a × b))) (S : CMatrix (Slot m' × Slot m')) :
    (Channel.reindex (inputEquiv r a b (Slot m')).symm).map (inOf Y S) =
      Matrix.kronecker Y S :=
  reindex_inOf_t2 Y S

private def bellAmpPair (xA xB : BellHalf 2) : ℂ :=
  bellAmp ((twoBellHalfEquiv xA).1, (twoBellHalfEquiv xB).1) *
    bellAmp ((twoBellHalfEquiv xA).2, (twoBellHalfEquiv xB).2)

private theorem bellResource_two_apply_t2 (xA xB xA' xB' : BellHalf 2) :
    (bellResource 2).matrix (xA, xB) (xA', xB') =
      bellAmpPair xA xB * star (bellAmpPair xA' xB') := by
  have h := congrFun (congrFun (bellResource_two_eq PUnit (1 : CMatrix PUnit))
    (PUnit.unit, (xA, xB))) (PUnit.unit, (xA', xB'))
  simpa [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
    rankOneMatrix_apply, bellAmpPair, Equiv.prodCongr] using h

private theorem appendBellResource_map_ref_t2 {r a b : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (budget : ℕ)
    (X : CMatrix (r × (a × b))) :
    (MatrixMap.kron (Channel.idChannel r).map
        (appendBellResource (a := a) (b := b) budget).map) X =
      (Matrix.kronecker X (bellResource budget).matrix).submatrix
        (inputEquiv r a b (BellHalf budget)).symm
        (inputEquiv r a b (BellHalf budget)).symm := by
  classical
  ext ad ad'
  rcases ad with ⟨ρ, ⟨⟨α, xA⟩, ⟨β, xB⟩⟩⟩
  rcases ad' with ⟨ρ', ⟨⟨α', xA'⟩, ⟨β', xB'⟩⟩⟩
  rw [MatrixMap.kron_idChannel_left_apply_slice
    (Φ := (appendBellResource (a := a) (b := b) budget).map)
    (X := X) (ad := (ρ, ((α, xA), (β, xB))))
    (ad' := (ρ', ((α', xA'), (β', xB'))))]
  rw [appendBellResource_map budget (fun j j' => X (ρ, j) (ρ', j'))]
  simp only [Matrix.submatrix_apply, resourceInputEquiv, Equiv.coe_fn_symm_mk,
    inputEquiv, Matrix.kronecker, Matrix.kroneckerMap_apply]
  rfl

private theorem kron_one_conj_entry_t2 {r s : Type} [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s] (R : CMatrix s) (X : CMatrix (r × s)) (ρ ρ' : r)
    (u u' : s) :
    (Matrix.kronecker (1 : CMatrix r) R * X * (Matrix.kronecker (1 : CMatrix r) R)ᴴ)
        (ρ, u) (ρ', u') =
      (R * (show CMatrix s from fun a a' => X (ρ, a) (ρ', a')) * Rᴴ) u u' := by
  have hmap : Matrix.kronecker (1 : CMatrix r) R * X *
        (Matrix.kronecker (1 : CMatrix r) R)ᴴ =
      MatrixMap.kron (Channel.idChannel r).map
        (MatrixMap.ofKraus (fun _ : Unit => R)) X := by
    have h := kron_ofKraus_unit_apply_t2 (1 : CMatrix r) R X
    rw [show (Channel.idChannel r).map =
      MatrixMap.ofKraus (fun _ : Unit => (1 : CMatrix r)) from rfl, h]
    simp [MatrixMap.ofKraus]
  rw [hmap]
  rw [MatrixMap.kron_idChannel_left_apply_slice
    (Φ := MatrixMap.ofKraus (fun _ : Unit => R)) (X := X)
    (ad := (ρ, u)) (ad' := (ρ', u'))]
  simp [MatrixMap.ofKraus]

private theorem slotSplitTwo_symm_apply_zero (m' : ℕ) (xA : BellHalf 2) (r : Slot m') :
    ((slotSplitTwo m').symm (twoBellHalfEquiv xA, r)) 0 = (twoBellHalfEquiv xA).1 := by
  have h := slotSplitTwo_apply_t2 m' ((slotSplitTwo m').symm (twoBellHalfEquiv xA, r))
  rw [Equiv.apply_symm_apply] at h
  have h1 := congrArg (fun z : (Fin 2 × Fin 2) × Slot m' => z.1.1) h
  simpa using h1.symm

private theorem slotSplitTwo_symm_apply_one (m' : ℕ) (xA : BellHalf 2) (r : Slot m') :
    ((slotSplitTwo m').symm (twoBellHalfEquiv xA, r)) 1 = (twoBellHalfEquiv xA).2 := by
  have h := slotSplitTwo_apply_t2 m' ((slotSplitTwo m').symm (twoBellHalfEquiv xA, r))
  rw [Equiv.apply_symm_apply] at h
  have h1 := congrArg (fun z : (Fin 2 × Fin 2) × Slot m' => z.1.2) h
  simpa using h1.symm

private theorem slotSplitTwo_symm_apply_shift (m' : ℕ) (xA : BellHalf 2) (r : Slot m') :
    (fun i => ((slotSplitTwo m').symm (twoBellHalfEquiv xA, r)) (shiftTwo m' i)) = r := by
  have h := slotSplitTwo_apply_t2 m' ((slotSplitTwo m').symm (twoBellHalfEquiv xA, r))
  rw [Equiv.apply_symm_apply] at h
  exact (Prod.mk.inj h).2

private theorem haFullIn_symm_apply {a b : Type} {m' : ℕ}
    (α : a) (β : b) (xA xB : BellHalf 2) (rA rB : Slot m') :
    (haFullIn a b (m' := m')).symm ((((α, xA), (β, xB)), rA), rB) =
      ((α, (slotSplitTwo m').symm (twoBellHalfEquiv xA, rA)),
       (β, (slotSplitTwo m').symm (twoBellHalfEquiv xB, rB))) := rfl

private theorem haFullIn_eq_comp {a b : Type} {m' : ℕ} :
    haFullIn a b (m' := m') =
      (Equiv.prodCongr (highAngleSplitA (a := a) (m' := m'))
        (highAngleSplitA (a := b) (m' := m'))).trans
        (idleEquiv (a × BellHalf 2) (b × BellHalf 2) (Slot m') (Slot m')) := by
  apply Equiv.ext
  intro x
  rcases x with ⟨⟨α, σA⟩, ⟨β, σB⟩⟩
  rfl

private theorem haReorderIn_symm_apply (r a b : Type) {m' : ℕ}
    (ρ : r) (α : a) (β : b) (xA xB : BellHalf 2) (rA rB : Slot m') :
    (haReorderIn r a b (m' := m')).symm (((ρ, (α, β)), (xA, xB)), (rA, rB)) =
      (ρ, ((((α, xA), (β, xB)), rA), rB)) := rfl

private theorem haReorderOut_symm_apply (r a b : Type) {m' : ℕ}
    (ρ : r) (α : a) (β : b) (rA rB : Slot m') :
    (haReorderOut r a b (m' := m')).symm ((ρ, (α, β)), (rA, rB)) =
      (ρ, (((α, β), rA), rB)) := rfl

private theorem kout_trans_hout (r a b : Type) {m' : ℕ} :
    (Equiv.prodCongr (Equiv.refl r) (idleEquiv a b (Slot m') (Slot m')).symm).trans
      (inputEquiv r a b (Slot m')).symm =
    haReorderOut r a b (m' := m') := by
  apply Equiv.ext
  intro y
  rcases y with ⟨ρ, ⟨⟨⟨α, β⟩, rA⟩, rB⟩⟩
  simp [Equiv.prodCongr, idleEquiv, inputEquiv, haReorderOut]

private theorem appendBellResource_map_eq_reindex_t2 {a b : Type} [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] (budget : ℕ) (Y : CMatrix (a × b)) :
    (appendBellResource (a := a) (b := b) budget).map Y =
      (Channel.reindex (resourceInputEquiv a b (BellHalf budget))).map
        (Matrix.kronecker Y (bellResource budget).matrix) := by
  rw [appendBellResource_map budget Y, reindex_map_eq_submatrix_t2]

private theorem effectiveChannel_map_apply_t2 {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (X : CMatrix (a × b)) :
    (effectiveChannel budget P).map X =
      P.realization.map ((appendBellResource (a := a) (b := b) budget).map X) := rfl

private theorem reindex_map_reindex_map_t2 {X Y Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (e : X ≃ Y) (f : Y ≃ Z) (M : CMatrix X) :
    (Channel.reindex f).map ((Channel.reindex e).map M) =
      (Channel.reindex (e.trans f)).map M := by
  rw [reindex_map_eq_submatrix_t2 f, reindex_map_eq_submatrix_t2 e,
    reindex_map_eq_submatrix_t2 (e.trans f)]
  ext i j
  simp [Matrix.submatrix_apply]

theorem highAngleNode_map {r a b : Type} [Fintype r] [DecidableEq r] [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] {m' t : ℕ} (c : SlotCfg (m' + 2))
    (ht : c.tele = t + 1) (x : ℝ) (A : CMatrix a) (B : CMatrix b) (hA : A.IsHermitian)
    (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1) (X : CMatrix (r × (a × b))) :
    ((Channel.idChannel r).prod (highAngleNode c x A B hA hA2 hB hB2).realization).map
        (inOf X (c.pure.state.matrix)) =
      inOf (Matrix.kronecker (1 : CMatrix r) (rotationGate x A B) * X *
          (Matrix.kronecker (1 : CMatrix r) (rotationGate x A B))ᴴ)
        ((c.teleport ht).pure.state.matrix) := by
  let _ : Fintype ((a × BellHalf 2) × (b × BellHalf 2)) := inferInstance
  let _ : DecidableEq ((a × BellHalf 2) × (b × BellHalf 2)) := inferInstance
  let _ : Fintype ((((a × BellHalf 2) × (b × BellHalf 2)) × Slot m')) := inferInstance
  let _ : DecidableEq ((((a × BellHalf 2) × (b × BellHalf 2)) × Slot m')) := inferInstance
  let _ : Fintype ((((a × BellHalf 2) × (b × BellHalf 2)) × Slot m') × Slot m') := inferInstance
  let _ : DecidableEq ((((a × BellHalf 2) × (b × BellHalf 2)) × Slot m') × Slot m') := inferInstance
  let _ : Fintype ((((a × b) × Slot m') × Slot m')) := inferInstance
  let _ : DecidableEq ((((a × b) × Slot m') × Slot m')) := inferInstance
  let _ : Fintype (((a × b) × Slot m')) := inferInstance
  let _ : DecidableEq (((a × b) × Slot m')) := inferInstance
  let _ : Fintype (r × (a × b)) := inferInstance
  let _ : DecidableEq (r × (a × b)) := inferInstance
  let _ : Fintype ((r × (a × b)) × (Slot m' × Slot m')) := inferInstance
  let _ : DecidableEq ((r × (a × b)) × (Slot m' × Slot m')) := inferInstance
  let _ : Fintype (((r × (a × b)) × (BellHalf 2 × BellHalf 2)) × (Slot m' × Slot m')) :=
    inferInstance
  let _ : DecidableEq (((r × (a × b)) × (BellHalf 2 × BellHalf 2)) × (Slot m' × Slot m')) :=
    inferInstance
  let _ : Fintype (r × ((a × Slot m') × (b × Slot m'))) := inferInstance
  let _ : DecidableEq (r × ((a × Slot m') × (b × Slot m'))) := inferInstance
  let _ : Fintype (r × ((a × Slot (m' + 2)) × (b × Slot (m' + 2)))) := inferInstance
  let _ : DecidableEq (r × ((a × Slot (m' + 2)) × (b × Slot (m' + 2)))) := inferInstance
  let P0 := highAngleProtocol x A B hA hA2 hB hB2
  let M : Channel
      ((((a × BellHalf 2) × (b × BellHalf 2)) × Slot m') × Slot m')
      ((((a × b) × Slot m') × Slot m')) :=
    ((P0.realization.prod (Channel.idChannel (Slot m'))).prod
      (Channel.idChannel (Slot m')))
  let eIdleIn := idleEquiv (a × BellHalf 2) (b × BellHalf 2) (Slot m') (Slot m')
  let eIdleOut := idleEquiv a b (Slot m') (Slot m')
  let K_in : r × ((a × Slot (m' + 2)) × (b × Slot (m' + 2))) ≃
      r × ((((a × BellHalf 2) × (b × BellHalf 2)) × Slot m') × Slot m') :=
    Equiv.prodCongr (Equiv.refl r) (haFullIn a b (m' := m'))
  let K_out : r × ((((a × b) × Slot m') × Slot m')) ≃
      r × ((a × Slot m') × (b × Slot m')) :=
    Equiv.prodCongr (Equiv.refl r) eIdleOut.symm
  let Z := inOf X (c.pure.state.matrix)
  let Y := (Channel.reindex K_in).map Z
  let restMat := (c.teleport ht).pure.state.matrix
  have hreal : (highAngleNode c x A B hA hA2 hB hB2).realization =
      (Channel.reindex eIdleOut.symm).comp
        (M.comp (Channel.reindex (haFullIn a b (m' := m')))) := by
    unfold highAngleNode
    rw [reindex_realization_channel_t2]
    rw [reindex_prodCongr_refl_t2, channel_id_comp_t2]
    rw [show (P0.withIdle (Slot m') (Slot m')).realization =
        (Channel.reindex eIdleOut.symm).comp (M.comp (Channel.reindex eIdleIn)) from by
      simpa only [P0, M, eIdleOut, eIdleIn] using
        (withIdle_realization_channel_t2 (a := a × BellHalf 2) (b := b × BellHalf 2)
          (c := a) (d := b) (a₂ := Slot m') (b₂ := Slot m')
          (highAngleProtocol x A B hA hA2 hB hB2))]
    rw [channel_comp_assoc_t2, channel_comp_assoc_t2]
    rw [reindex_comp_t2, ← haFullIn_eq_comp]
  have hchannel : (Channel.idChannel r).prod
        (highAngleNode c x A B hA hA2 hB hB2).realization =
      (Channel.reindex K_out).comp
        (((Channel.idChannel r).prod M).comp (Channel.reindex K_in)) := by
    rw [hreal, prod_idChannel_comp_t2, prod_idChannel_comp_t2,
      prod_idChannel_reindex_t2, prod_idChannel_reindex_t2]
  have hLHS : ((Channel.idChannel r).prod
        (highAngleNode c x A B hA hA2 hB hB2).realization).map Z =
      (Channel.reindex K_out).map (((Channel.idChannel r).prod M).map Y) := by
    rw [hchannel]
    change (Channel.reindex K_out).map (((Channel.idChannel r).prod M).map
      ((Channel.reindex K_in).map Z)) = _
    rfl
  have hYentry : ∀ (ρ ρ' : r) (α α' : a) (xA xA' : BellHalf 2) (β β' : b)
      (xB xB' : BellHalf 2) (rA rA' : Slot m') (rB rB' : Slot m'),
      Y (ρ, ((((α, xA), (β, xB)), rA), rB))
          (ρ', ((((α', xA'), (β', xB')), rA'), rB')) =
        X (ρ, (α, β)) (ρ', (α', β')) *
          (bellResource 2).matrix (xA, xB) (xA', xB') * restMat (rA, rB) (rA', rB') := by
    intro ρ ρ' α α' xA xA' β β' xB xB' rA rA' rB rB'
    let σA : Slot (m' + 2) := (slotSplitTwo m').symm (twoBellHalfEquiv xA, rA)
    let σB : Slot (m' + 2) := (slotSplitTwo m').symm (twoBellHalfEquiv xB, rB)
    let σA' : Slot (m' + 2) := (slotSplitTwo m').symm (twoBellHalfEquiv xA', rA')
    let σB' : Slot (m' + 2) := (slotSplitTwo m').symm (twoBellHalfEquiv xB', rB')
    have hKpre : K_in.symm (ρ, ((((α, xA), (β, xB)), rA), rB)) =
        (ρ, ((α, σA), (β, σB))) := by
      dsimp only [K_in, σA, σB]
      change (ρ, (haFullIn a b (m' := m')).symm ((((α, xA), (β, xB)), rA), rB)) = _
      rw [haFullIn_symm_apply]
    have hKpre' : K_in.symm (ρ', ((((α', xA'), (β', xB')), rA'), rB')) =
        (ρ', ((α', σA'), (β', σB'))) := by
      dsimp only [K_in, σA', σB']
      change (ρ', (haFullIn a b (m' := m')).symm ((((α', xA'), (β', xB')), rA'), rB')) = _
      rw [haFullIn_symm_apply]
    dsimp only [Y]
    rw [reindex_map_apply, hKpre, hKpre']
    dsimp only [Z]
    change inOf X (c.pure.state.matrix) (ρ, ((α, σA), (β, σB)))
        (ρ', ((α', σA'), (β', σB'))) = _
    rw [inOf_apply_t2, SlotCfg.pure_matrix_apply,
      SlotCfg.amp_teleport c ht σA σB,
      SlotCfg.amp_teleport c ht σA' σB']
    have hA0 : σA 0 = (twoBellHalfEquiv xA).1 :=
      slotSplitTwo_symm_apply_zero m' xA rA
    have hA1 : σA 1 = (twoBellHalfEquiv xA).2 :=
      slotSplitTwo_symm_apply_one m' xA rA
    have hB0 : σB 0 = (twoBellHalfEquiv xB).1 :=
      slotSplitTwo_symm_apply_zero m' xB rB
    have hB1 : σB 1 = (twoBellHalfEquiv xB).2 :=
      slotSplitTwo_symm_apply_one m' xB rB
    have hA0' : σA' 0 = (twoBellHalfEquiv xA').1 :=
      slotSplitTwo_symm_apply_zero m' xA' rA'
    have hA1' : σA' 1 = (twoBellHalfEquiv xA').2 :=
      slotSplitTwo_symm_apply_one m' xA' rA'
    have hB0' : σB' 0 = (twoBellHalfEquiv xB').1 :=
      slotSplitTwo_symm_apply_zero m' xB' rB'
    have hB1' : σB' 1 = (twoBellHalfEquiv xB').2 :=
      slotSplitTwo_symm_apply_one m' xB' rB'
    have hAsh : (fun i => σA (shiftTwo m' i)) = rA :=
      slotSplitTwo_symm_apply_shift m' xA rA
    have hBsh : (fun i => σB (shiftTwo m' i)) = rB :=
      slotSplitTwo_symm_apply_shift m' xB rB
    have hAsh' : (fun i => σA' (shiftTwo m' i)) = rA' :=
      slotSplitTwo_symm_apply_shift m' xA' rA'
    have hBsh' : (fun i => σB' (shiftTwo m' i)) = rB' :=
      slotSplitTwo_symm_apply_shift m' xB' rB'
    rw [hA0, hA1, hB0, hB1, hA0', hA1', hB0', hB1', hAsh, hBsh, hAsh', hBsh']
    dsimp only [restMat]
    rw [SlotCfg.pure_matrix_apply, bellResource_two_apply_t2 xA xB xA' xB']
    simp only [bellAmpPair, star_mul]
    ring
  have hZstd : (Channel.reindex (haInputLayout r a b (m' := m'))).map Z =
      Matrix.kronecker (Matrix.kronecker X (bellResource 2).matrix) restMat := by
    change (Channel.reindex
        ((Equiv.prodCongr (Equiv.refl r) (haFullIn a b (m' := m'))).trans
          (haReorderIn r a b (m' := m')))).map Z = _
    rw [← reindex_comp_t2 (Equiv.prodCongr (Equiv.refl r) (haFullIn a b (m' := m')))
      (haReorderIn r a b (m' := m'))]
    simp only [Channel.comp, LinearMap.comp_apply]
    change (Channel.reindex (haReorderIn r a b (m' := m'))).map Y = _
    ext y y'
    rcases y with ⟨⟨⟨ρ, ⟨α, β⟩⟩, ⟨xA, xB⟩⟩, ⟨rA, rB⟩⟩
    rcases y' with ⟨⟨⟨ρ', ⟨α', β'⟩⟩, ⟨xA', xB'⟩⟩, ⟨rA', rB'⟩⟩
    rw [reindex_map_apply, haReorderIn_symm_apply, haReorderIn_symm_apply]
    rw [hYentry ρ ρ' α α' xA xA' β β' xB xB' rA rA' rB rB']
    change _ = (X (ρ, (α, β)) (ρ', (α', β')) *
        (bellResource 2).matrix (xA, xB) (xA', xB')) * restMat (rA, rB) (rA', rB')
    ring
  have hstd : (Channel.reindex (haReorderOut r a b (m' := m'))).map
      ((((Channel.idChannel r).prod M).map) Y) =
      Matrix.kronecker
        (Matrix.kronecker (1 : CMatrix r) (rotationGate x A B) * X *
          (Matrix.kronecker (1 : CMatrix r) (rotationGate x A B))ᴴ) restMat := by
    have hMmap : M.map = MatrixMap.kron
        (MatrixMap.kron P0.realization.map (Channel.idChannel (Slot m')).map)
        (Channel.idChannel (Slot m')).map := rfl
    ext y y'
    rcases y with ⟨⟨ρ, ⟨α, β⟩⟩, ⟨rA, rB⟩⟩
    rcases y' with ⟨⟨ρ', ⟨α', β'⟩⟩, ⟨rA', rB'⟩⟩
    rw [reindex_map_apply, haReorderOut_symm_apply, haReorderOut_symm_apply]
    let Xres : CMatrix (a × b) := fun p p' => X (ρ, p) (ρ', p')
    let restB : CMatrix (Slot m') := fun rA0 rA0' => restMat (rA0, rB) (rA0', rB')
    let Pmat : CMatrix ((a × BellHalf 2) × (b × BellHalf 2)) :=
      (Channel.reindex (resourceInputEquiv a b (BellHalf 2))).map
        (Matrix.kronecker Xres (bellResource 2).matrix)
    let Sslice : CMatrix (((a × BellHalf 2) × (b × BellHalf 2)) × Slot m') :=
      fun u u' => Y (ρ, (u, rB)) (ρ', (u', rB'))
    change MatrixMap.kron (Channel.idChannel r).map M.map Y
      (ρ, (((α, β), rA), rB)) (ρ', (((α', β'), rA'), rB')) = _
    rw [hMmap]
    rw [MatrixMap.kron_idChannel_left_apply_slice
      (Φ := MatrixMap.kron (MatrixMap.kron P0.realization.map
          (Channel.idChannel (Slot m')).map) (Channel.idChannel (Slot m')).map)
      (X := Y) (ad := (ρ, (((α, β), rA), rB)))
      (ad' := (ρ', (((α', β'), rA'), rB')))]
    rw [MatrixMap.kron_idChannel_apply_slice
      (r := Slot m')
      (Φ := MatrixMap.kron P0.realization.map (Channel.idChannel (Slot m')).map)
      (X := fun j j' => Y (ρ, j) (ρ', j'))
      (br := (((α, β), rA), rB)) (br' := (((α', β'), rA'), rB'))]
    change MatrixMap.kron P0.realization.map (Channel.idChannel (Slot m')).map Sslice
      ((α, β), rA) ((α', β'), rA') = _
    have hS : Sslice = Matrix.kronecker Pmat restB := by
      ext u u'
      rcases u with ⟨⟨⟨α0, xA0⟩, ⟨β0, xB0⟩⟩, rA0⟩
      rcases u' with ⟨⟨⟨α0', xA0'⟩, ⟨β0', xB0'⟩⟩, rA0'⟩
      dsimp only [Sslice]
      rw [hYentry ρ ρ' α0 α0' xA0 xA0' β0 β0' xB0 xB0' rA0 rA0' rB rB']
      simp only [Matrix.kronecker, Matrix.kroneckerMap_apply]
      dsimp only [Pmat, restB]
      rw [reindex_map_apply]
      simp only [resourceInputEquiv, Equiv.coe_fn_symm_mk, Matrix.kronecker,
        Matrix.kroneckerMap_apply]
      dsimp only [Xres]
    rw [hS, MatrixMap.kron_apply_kronecker, idChannel_map_apply_t2]
    have hPmat_prod : P0.realization.map Pmat =
        rotationGate x A B * Xres * (rotationGate x A B)ᴴ := by
      have hPmat_eq : Pmat = (appendBellResource (a := a) (b := b) 2).map Xres := by
        dsimp only [Pmat]
        rw [appendBellResource_map_eq_reindex_t2]
      rw [hPmat_eq]
      have hmap := highAngleProtocol_effectiveChannel_map x A B hA hA2 hB hB2 Xres
      rw [effectiveChannel_map_apply_t2] at hmap
      dsimp only [P0]
      exact hmap
    rw [hPmat_prod]
    change (rotationGate x A B * Xres * (rotationGate x A B)ᴴ) (α, β) (α', β') *
        restB rA rA' =
      (Matrix.kronecker
        (Matrix.kronecker (1 : CMatrix r) (rotationGate x A B) * X *
          (Matrix.kronecker (1 : CMatrix r) (rotationGate x A B))ᴴ) restMat)
        ((ρ, (α, β)), (rA, rB)) ((ρ', (α', β')), (rA', rB'))
    change (rotationGate x A B * Xres * (rotationGate x A B)ᴴ) (α, β) (α', β') *
        restB rA rA' =
      (Matrix.kronecker (1 : CMatrix r) (rotationGate x A B) * X *
          (Matrix.kronecker (1 : CMatrix r) (rotationGate x A B))ᴴ)
        (ρ, (α, β)) (ρ', (α', β')) * restMat (rA, rB) (rA', rB')
    rw [kron_one_conj_entry_t2 (rotationGate x A B) X ρ ρ' (α, β) (α', β')]
  let Hout : r × ((a × Slot m') × (b × Slot m')) ≃
      (r × (a × b)) × (Slot m' × Slot m') :=
    (inputEquiv r a b (Slot m')).symm
  let Yfinal : CMatrix (r × (a × b)) :=
    Matrix.kronecker (1 : CMatrix r) (rotationGate x A B) * X *
      (Matrix.kronecker (1 : CMatrix r) (rotationGate x A B))ᴴ
  apply eq_of_submatrix_equiv_eq Hout
  rw [← reindex_map_eq_submatrix_t2 Hout
    (((Channel.idChannel r).prod
      (highAngleNode c x A B hA hA2 hB hB2).realization).map Z)]
  rw [← reindex_map_eq_submatrix_t2 Hout (inOf Yfinal restMat)]
  rw [reindex_inOf_t2 Yfinal restMat]
  change (Channel.reindex Hout).map
      (((Channel.idChannel r).prod
        (highAngleNode c x A B hA hA2 hB hB2).realization).map Z) =
    Matrix.kronecker Yfinal restMat
  rw [hLHS, reindex_map_reindex_map_t2 K_out Hout]
  have hkout : K_out.trans Hout = haReorderOut r a b (m' := m') := by
    dsimp only [K_out, eIdleOut, Hout]
    exact kout_trans_hout r a b (m' := m')
  rw [hkout]
  exact hstd

end

end Decoupling.LOCC
