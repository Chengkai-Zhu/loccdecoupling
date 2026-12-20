import Decoupling.Achievability.TargetExpectations
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Maps.Proper.Basic
import QIT.Util.Matrix.PosSqrt

/-!
# Concentration of the polar control modulo a scalar phase

This module formalizes Lemma `sm:lem:packet` (Eq. `sm:eq:packet`) of
Supplement S2.2 on the integrated Hilbert–Schmidt sphere `MatSphere r` of
issue #11. The operator norm and the Hilbert–Schmidt norm are kept distinct:
`opNorm` is the norm of the associated continuous linear map, while matrix
norm notation keeps the Frobenius scope of the sphere model.

* `phaseDistance X` is the operator-norm distance `min_{|z| = 1} ‖X − z • 1‖`
  of a matrix to the scalar unitaries. `phaseDistance_attained` proves that the
  minimum over the compact unit circle is attained.
* `sphereControl A` is a polar maximizer of `Re Tr(UᴴA)` at every sphere
  point, singular matrices included. It is the limit of measurable finite-net
  approximants: `measurable_sphereControl` proves Borel measurability and
  `sphereControl_maximizes` proves that the limit maximizes exactly.
* `packetMeasure n D` is the law `dπ = |f|² dγ`, the sphere measure with
  density `symDim r n • ‖Tr(AᴴD)‖^(2n)`; `isProbabilityMeasure_packetMeasure`
  proves its normalization. `packetPairMeasure n D control` is the pushforward
  of that law under `A ↦ (x, xᴴA)`, whose first coordinate is the control `x`.
  Positive semidefiniteness of the second coordinate and the normalization of
  the pushforward law are not proved here.
* `concentration_modulo_phase_sphereControl` and
  `concentration_modulo_phase_pair_sphereControl` prove, for every `r ≥ 1`,
  `n ≥ 1`, every `0 < p` and every positive semidefinite `D` with `Tr(D²) = 1`
  and `√p • 1 ≤ D`,

  `E_π exp(n p Δ(x)² / 16) ≤ 2^(r² − 1)`,

  with no hypothesis on the control. The premise `√p • 1 ≤ D` makes `p` any
  positive lower bound on the least eigenvalue of `D²`; the paper's `p_*` is
  the largest such value, and its admissibility is left to the caller.
  `concentration_modulo_phase_of_control` and `concentration_modulo_phase` are
  the same bounds for an arbitrary supplied almost-everywhere measurable
  polar-maximizing control.

The proof is the paper's chain: the polar estimate `p Δ(x)² ≤ 8 (1 − y)` with
`y = ‖Tr(AᴴD)‖²` (`polar_phase_bound`), the moment identity
`symDim r j • ∫ y^j dγ = 1` (`integral_overlap_moment`), the elementary
inequality `y^n e^{n(1 − y)/2} ≤ y^⌊n/2⌋` (`pow_mul_exp_le_floor_pow`) and the
dimension ratio `symDim r n / symDim r (n / 2) ≤ 2^(r² − 1)`
(`symDim_div_floor_two_le`). `polarUnitary` is an auxiliary compact-maximizer
selection and is not the canonical control.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix Topology Classical Pointwise
open MeasureTheory Metric Set Filter

namespace Decoupling.Achievability

noncomputable section

open scoped Matrix.Norms.Frobenius

/-- The `L²` operator norm of a matrix, without changing the Frobenius norm
instance on the underlying matrix type. -/
def opNorm {r : ℕ} (A : Mat r) : ℝ := ‖(Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ)) A‖

/-- Scalar unitaries, viewed in the space carrying the operator norm. -/
def scalarUnitaries (r : ℕ) :
    Set (EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)) :=
  (fun z : ℂ => z • (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ)) (1 : Mat r)) '' Metric.sphere 0 1

/-- Distance to the nearest scalar phase in operator norm. -/
def phaseDistance {r : ℕ} (X : Mat r) : ℝ :=
  Metric.infDist ((Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ)) X) (scalarUnitaries r)

private lemma ascFactorial_ratio_aux (n m k : ℕ) (h : n ≤ 2 * m + 1) :
    (n + 1).ascFactorial k ≤ 2 ^ k * (m + 1).ascFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ, pow_succ]
      have hfactor : n + 1 + k ≤ 2 * (m + 1 + k) := by omega
      calc
        (n + 1 + k) * (n + 1).ascFactorial k
            ≤ (2 * (m + 1 + k)) * (2 ^ k * (m + 1).ascFactorial k) :=
          Nat.mul_le_mul hfactor ih
        _ = 2 ^ k * 2 * ((m + 1 + k) * (m + 1).ascFactorial k) := by ring

/-- Cross-multiplied form of the dimension-factor estimate. -/
private lemma choose_ratio_nat (n m d : ℕ) (hd : 0 < d) (h : n ≤ 2 * m + 1) :
    Nat.choose (n + d - 1) (d - 1) ≤
      2 ^ (d - 1) * Nat.choose (m + d - 1) (d - 1) := by
  apply Nat.le_of_mul_le_mul_left (c := (d - 1).factorial) _ (Nat.factorial_pos _)
  have hn := Nat.ascFactorial_eq_factorial_mul_choose n (d - 1)
  have hm := Nat.ascFactorial_eq_factorial_mul_choose m (d - 1)
  have htopn : n + d - 1 = n + (d - 1) := by omega
  have htopm : m + d - 1 = m + (d - 1) := by omega
  rw [htopn, ← hn, htopm]
  calc
    (n + 1).ascFactorial (d - 1) ≤
        2 ^ (d - 1) * (m + 1).ascFactorial (d - 1) := ascFactorial_ratio_aux n m _ h
    _ = (d - 1).factorial * (2 ^ (d - 1) * (m + (d - 1)).choose (d - 1)) := by
      rw [hm]
      ring

/-- The exact ratio bound used in Lemma `sm:lem:packet`. -/
theorem symDim_div_floor_two_le (r n : ℕ) (hr : 0 < r) :
    (symDim r n : ℝ) / symDim r (n / 2) ≤ (2 : ℝ) ^ (r * r - 1) := by
  have hd : 0 < r * r := Nat.mul_pos hr hr
  have hdenNat : 0 < symDim r (n / 2) := by
    unfold symDim
    apply Nat.choose_pos
    omega
  have hden : (0 : ℝ) < symDim r (n / 2) := by exact_mod_cast hdenNat
  rw [div_le_iff₀ hden]
  have h := choose_ratio_nat n (n / 2) (r * r) hd (by omega)
  exact_mod_cast h

/-- The small example `D₁ / D₀ = 4 ≤ 8` in dimension `d = 4`. -/
theorem symDim_one_div_zero_r_two :
    (symDim 2 1 : ℝ) / symDim 2 0 = 4 ∧ (4 : ℝ) ≤ 8 := by
  norm_num [symDim]

private lemma scalarUnitaries_nonempty (r : ℕ) : (scalarUnitaries r).Nonempty := by
  refine ⟨(Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ)) (1 : Mat r), 1, ?_, ?_⟩
  · simp
  · simp

private lemma scalarUnitaries_compact (r : ℕ) : IsCompact (scalarUnitaries r) := by
  apply IsCompact.image (isCompact_sphere (0 : ℂ) 1)
  exact continuous_id.smul (continuous_const :
    Continuous (fun _ : ℂ => (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ)) (1 : Mat r)))

private lemma continuous_toEuclideanCLM (r : ℕ) :
    Continuous (fun A : Mat r => (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ)) A) := by
  let L : Mat r →ₗ[ℂ] (EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)) :=
    { toFun := fun A => (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ)) A
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  exact LinearMap.continuous_of_finiteDimensional L

/-- The scalar-phase distance is continuous, hence Borel measurable. -/
theorem continuous_phaseDistance (r : ℕ) : Continuous (fun X : Mat r => phaseDistance X) :=
  (Metric.continuous_infDist_pt (scalarUnitaries r)).comp (continuous_toEuclideanCLM r)

/-- The infimum defining `phaseDistance` is attained on the compact unit circle. -/
theorem phaseDistance_attained {r : ℕ} (X : Mat r) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ phaseDistance X = opNorm (X - z • (1 : Mat r)) := by
  obtain ⟨y, hy, hdist⟩ := (scalarUnitaries_compact r).exists_infDist_eq_dist
    (scalarUnitaries_nonempty r) ((Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ)) X)
  rcases hy with ⟨z, hz, rfl⟩
  refine ⟨z, by simpa [dist_eq_norm] using hz, ?_⟩
  simpa [phaseDistance, opNorm, dist_eq_norm] using hdist

/-- `Δ(x)` is no larger than the deviation at any particular unit-modulus phase. -/
theorem phaseDistance_le {r : ℕ} (X : Mat r) (z : ℂ) (hz : ‖z‖ = 1) :
    phaseDistance X ≤ opNorm (X - z • (1 : Mat r)) := by
  have hmem : z • (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ)) (1 : Mat r) ∈
      scalarUnitaries r := ⟨z, by simpa [dist_eq_norm] using hz, rfl⟩
  have h := Metric.infDist_le_dist_of_mem
    (x := (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ)) X) hmem
  simpa [phaseDistance, opNorm, dist_eq_norm] using h

@[simp]
theorem phaseDistance_nonneg {r : ℕ} (X : Mat r) : 0 ≤ phaseDistance X :=
  Metric.infDist_nonneg

/-- Realignment of `Tr(UᴴA)`, maximized over the full unitary group. -/
def polarObjective {r : ℕ} (A : Mat r) (U : Matrix.unitaryGroup (Fin r) ℂ) : ℝ :=
  (((U : Mat r)ᴴ * A).trace).re

private lemma continuous_polarObjective {r : ℕ} (A : Mat r) :
    Continuous (fun U : Matrix.unitaryGroup (Fin r) ℂ => polarObjective A U) := by
  unfold polarObjective
  fun_prop

private lemma frobenius_norm_sq_eq_sum {r : ℕ} (A : Mat r) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two]

private lemma unitaryGroup_isCompact' (r : ℕ) :
    IsCompact {U : Mat r | U ∈ Matrix.unitaryGroup (Fin r) ℂ} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have hset : {U : Mat r | U ∈ Matrix.unitaryGroup (Fin r) ℂ} =
        {U | U * Uᴴ = 1} := by
      ext U
      exact Matrix.mem_unitaryGroup_iff
    rw [hset]
    exact isClosed_eq (by fun_prop) continuous_const
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨(r : ℝ), ?_⟩
    intro U hU
    have hsq : ‖U‖ ^ 2 ≤ (r : ℝ) ^ 2 := by
      rw [frobenius_norm_sq_eq_sum]
      calc
        (∑ i, ∑ j, ‖U i j‖ ^ 2) ≤ ∑ _i : Fin r, ∑ _j : Fin r, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          have he := entry_norm_bound_of_unitary hU i j
          nlinarith [norm_nonneg (U i j)]
        _ = (r : ℝ) ^ 2 := by simp; ring
    have hr : (0 : ℝ) ≤ r := by positivity
    nlinarith [norm_nonneg U]

private lemma exists_polar_maximizer {r : ℕ} (A : Mat r) :
    ∃ X : Matrix.unitaryGroup (Fin r) ℂ, ∀ U, polarObjective A U ≤ polarObjective A X := by
  let _ : CompactSpace (Matrix.unitaryGroup (Fin r) ℂ) :=
    isCompact_iff_compactSpace.mp (unitaryGroup_isCompact' r)
  obtain ⟨X, -, hX⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (Set.univ : Set (Matrix.unitaryGroup (Fin r) ℂ)).Nonempty)
    (continuous_polarObjective A).continuousOn
  exact ⟨X, fun U => hX (Set.mem_univ U)⟩

/-- A polar control chosen by compact maximization.  This is defined at every
matrix, including singular matrices; no invertibility branch is hidden. -/
def polarUnitary {r : ℕ} (A : Mat r) : Matrix.unitaryGroup (Fin r) ℂ :=
  Classical.choose (exists_polar_maximizer A)

/-- The chosen control has the polar maximization property for every matrix. -/
theorem polarUnitary_maximizes {r : ℕ} (A : Mat r)
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    polarObjective A U ≤ polarObjective A (polarUnitary A) := by
  exact Classical.choose_spec (exists_polar_maximizer A) U

/-- A measurable first-success choice from a finite list. -/
private def listSelect {α β : Type*} (default : β) (l : List β)
    (P : β → α → Prop) : α → β :=
  match l with
  | [] => fun _ => default
  | b :: bs => fun a => if P b a then b else listSelect default bs P a

private lemma measurable_listSelect {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (default : β) (l : List β) (P : β → α → Prop)
    (hP : ∀ b ∈ l, MeasurableSet {a | P b a}) :
    Measurable (listSelect default l P) := by
  induction l with
  | nil => exact measurable_const
  | cons b bs ih =>
      simp only [listSelect]
      apply Measurable.ite (hP b (by simp)) measurable_const
      apply ih
      intro c hc
      exact hP c (by simp [hc])

private lemma listSelect_property {α β : Type*} (default : β) (l : List β)
    (P : β → α → Prop) (a : α) (h : ∃ b ∈ l, P b a) :
    P (listSelect default l P a) a := by
  induction l with
  | nil => simp at h
  | cons b bs ih =>
      by_cases hb : P b a
      · simp [listSelect, hb]
      · have h' : ∃ c ∈ bs, P c a := by
          obtain ⟨c, hc, hPc⟩ := h
          have hcb : c ≠ b := by
            intro heq
            subst c
            exact hb hPc
          exact ⟨c, by simpa [hcb] using hc, hPc⟩
        simpa [listSelect, hb] using ih h'

private theorem unitaryCompactSpace (r : ℕ) :
    CompactSpace (Matrix.unitaryGroup (Fin r) ℂ) :=
  isCompact_iff_compactSpace.mp (unitaryGroup_isCompact' r)

private def polarEps (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

private lemma polarEps_pos (n : ℕ) : 0 < polarEps n := by
  unfold polarEps
  positivity

private noncomputable def unitaryNet (r n : ℕ) :
    Finset (Matrix.unitaryGroup (Fin r) ℂ) :=
  let _ := unitaryCompactSpace r
  Classical.choose (isCompact_univ.elim_finite_subcover
    (fun X : Matrix.unitaryGroup (Fin r) ℂ => Metric.ball X (polarEps n))
    (fun _ => Metric.isOpen_ball)
    (fun X _ => Set.mem_iUnion.mpr ⟨X, Metric.mem_ball_self (polarEps_pos n)⟩))

private lemma unitaryNet_covers (r n : ℕ) (X : Matrix.unitaryGroup (Fin r) ℂ) :
    ∃ z ∈ unitaryNet r n, dist z X < polarEps n := by
  let _ := unitaryCompactSpace r
  have hspec := Classical.choose_spec (isCompact_univ.elim_finite_subcover
    (fun X : Matrix.unitaryGroup (Fin r) ℂ => Metric.ball X (polarEps n))
    (fun _ => Metric.isOpen_ball)
    (fun X _ => Set.mem_iUnion.mpr ⟨X, Metric.mem_ball_self (polarEps_pos n)⟩))
  have hX := hspec (Set.mem_univ X)
  simp only [Set.mem_iUnion] at hX
  obtain ⟨z, hznet, hzX⟩ := hX
  refine ⟨z, ?_, ?_⟩
  · simpa [unitaryNet, unitaryCompactSpace] using hznet
  · simpa [Metric.mem_ball, dist_comm] using hzX

private def nearPolarMaximizer {r : ℕ} (A : MatSphere r)
    (z : Matrix.unitaryGroup (Fin r) ℂ) (ε : ℝ) : Prop :=
  ∃ X : Matrix.unitaryGroup (Fin r) ℂ,
    (∀ V, polarObjective A.1 V ≤ polarObjective A.1 X) ∧ dist z X ≤ ε

private lemma isClosed_nearPolarMaximizer {r : ℕ}
    (z : Matrix.unitaryGroup (Fin r) ℂ) (ε : ℝ) :
    IsClosed {A : MatSphere r | nearPolarMaximizer A z ε} := by
  let _ := unitaryCompactSpace r
  let S : Set (MatSphere r × Matrix.unitaryGroup (Fin r) ℂ) :=
    {p | (∀ V, polarObjective p.1.1 V ≤ polarObjective p.1.1 p.2) ∧ dist z p.2 ≤ ε}
  have hobj : Continuous (fun p : MatSphere r × Matrix.unitaryGroup (Fin r) ℂ =>
      polarObjective p.1.1 p.2) := by
    unfold polarObjective
    fun_prop
  have hobjV (V : Matrix.unitaryGroup (Fin r) ℂ) :
      Continuous (fun p : MatSphere r × Matrix.unitaryGroup (Fin r) ℂ =>
        polarObjective p.1.1 V) := by
    unfold polarObjective
    fun_prop
  have hgraph : IsClosed {p : MatSphere r × Matrix.unitaryGroup (Fin r) ℂ |
      ∀ V, polarObjective p.1.1 V ≤ polarObjective p.1.1 p.2} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun V => isClosed_le (hobjV V) hobj
  have hdist : IsClosed {p : MatSphere r × Matrix.unitaryGroup (Fin r) ℂ |
      dist z p.2 ≤ ε} := isClosed_le (by fun_prop) continuous_const
  have hS : IsClosed S := hgraph.inter hdist
  have himage := (isClosedMap_fst_of_compactSpace
    (X := MatSphere r) (Y := Matrix.unitaryGroup (Fin r) ℂ)) S hS
  convert himage using 1
  ext A
  simp [S, nearPolarMaximizer]

private noncomputable def polarApprox (r : ℕ) :
    ℕ → MatSphere r → Matrix.unitaryGroup (Fin r) ℂ
  | 0 => listSelect 1 (unitaryNet r 0).toList
      (fun z A => nearPolarMaximizer A z (polarEps 0))
  | n + 1 => listSelect 1 (unitaryNet r (n + 1)).toList
      (fun z A => nearPolarMaximizer A z (polarEps (n + 1)) ∧
        dist z (polarApprox r n A) ≤ polarEps n + polarEps (n + 1))

private lemma measurable_polarApprox (r n : ℕ) : Measurable (polarApprox r n) := by
  induction n with
  | zero =>
      simp only [polarApprox]
      apply measurable_listSelect
      intro z _
      exact (isClosed_nearPolarMaximizer z (polarEps 0)).measurableSet
  | succ n ih =>
      simp only [polarApprox]
      apply measurable_listSelect
      intro z _
      apply MeasurableSet.inter
      · exact (isClosed_nearPolarMaximizer z (polarEps (n + 1))).measurableSet
      · exact measurableSet_le (@Measurable.dist (Matrix.unitaryGroup (Fin r) ℂ) (MatSphere r)
          _ Subtype.instMeasurableSpace
          (inferInstanceAs (OpensMeasurableSpace
            {X : Mat r // X ∈ Matrix.unitaryGroup (Fin r) ℂ})) _ _
          (fun _ : MatSphere r => z) (polarApprox r n) measurable_const ih) measurable_const

private lemma polarApprox_zero_property (r : ℕ) (A : MatSphere r) :
    nearPolarMaximizer A (polarApprox r 0 A) (polarEps 0) := by
  simp only [polarApprox]
  apply listSelect_property (P := fun (z : Matrix.unitaryGroup (Fin r) ℂ)
    (A : MatSphere r) => nearPolarMaximizer A z (polarEps 0))
  obtain ⟨X, hX⟩ := exists_polar_maximizer A.1
  obtain ⟨z, hznet, hzX⟩ := unitaryNet_covers r 0 X
  exact ⟨z, by simpa using hznet, ⟨X, hX, hzX.le⟩⟩

private lemma polarApprox_succ_property (r n : ℕ) (A : MatSphere r)
    (hprev : nearPolarMaximizer A (polarApprox r n A) (polarEps n)) :
    nearPolarMaximizer A (polarApprox r (n + 1) A) (polarEps (n + 1)) ∧
      dist (polarApprox r (n + 1) A) (polarApprox r n A) ≤
        polarEps n + polarEps (n + 1) := by
  simp only [polarApprox]
  apply listSelect_property (P := fun (z : Matrix.unitaryGroup (Fin r) ℂ)
    (A : MatSphere r) => nearPolarMaximizer A z (polarEps (n + 1)) ∧
      dist z (polarApprox r n A) ≤ polarEps n + polarEps (n + 1))
  obtain ⟨X, hXmax, hprevX⟩ := hprev
  obtain ⟨z, hznet, hzX⟩ := unitaryNet_covers r (n + 1) X
  refine ⟨z, by simpa using hznet, ⟨⟨X, hXmax, hzX.le⟩, ?_⟩⟩
  calc
    dist z (polarApprox r n A) ≤ dist z X + dist X (polarApprox r n A) :=
      dist_triangle _ _ _
    _ ≤ polarEps (n + 1) + polarEps n := by
      exact add_le_add hzX.le (by simpa [dist_comm] using hprevX)
    _ = polarEps n + polarEps (n + 1) := add_comm _ _

private lemma polarApprox_near (r n : ℕ) (A : MatSphere r) :
    nearPolarMaximizer A (polarApprox r n A) (polarEps n) := by
  induction n with
  | zero => exact polarApprox_zero_property r A
  | succ n ih => exact (polarApprox_succ_property r n A ih).1

private lemma polarApprox_dist (r n : ℕ) (A : MatSphere r) :
    dist (polarApprox r (n + 1) A) (polarApprox r n A) ≤
      polarEps n + polarEps (n + 1) :=
  (polarApprox_succ_property r n A (polarApprox_near r n A)).2

private lemma cauchy_polarApprox (r : ℕ) (A : MatSphere r) :
    CauchySeq (fun n => polarApprox r n A) := by
  apply cauchySeq_of_le_geometric (r := (1 / 2 : ℝ)) (C := 3 / 2) (by norm_num)
  intro n
  calc
    dist (polarApprox r n A) (polarApprox r (n + 1) A) =
        dist (polarApprox r (n + 1) A) (polarApprox r n A) := dist_comm _ _
    _ ≤ polarEps n + polarEps (n + 1) := polarApprox_dist r n A
    _ = (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
      unfold polarEps
      rw [pow_succ]
      ring

/-- The measurable polar control, obtained as the limit of measurable finite-net
approximations. It is defined at every sphere point, including singular points. -/
def sphereControl {r : ℕ} (A : MatSphere r) : Matrix.unitaryGroup (Fin r) ℂ :=
  Filter.limUnder atTop (fun n => polarApprox r n A)

private lemma tendsto_polarApprox (r : ℕ) (A : MatSphere r) :
    Tendsto (fun n => polarApprox r n A) atTop (𝓝 (sphereControl A)) := by
  let _ := unitaryCompactSpace r
  exact (cauchy_polarApprox r A).tendsto_limUnder

/-- The canonical sphere control is Borel measurable, without excluding singular matrices. -/
theorem measurable_sphereControl (r : ℕ) : Measurable (sphereControl (r := r)) := by
  let _ : TopologicalSpace.PseudoMetrizableSpace (Mat r) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin r → Fin r → ℂ))
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix.unitaryGroup (Fin r) ℂ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace
      {X : Fin r → Fin r → ℂ // X ∈ Matrix.unitaryGroup (Fin r) ℂ})
  let _ : BorelSpace (Matrix.unitaryGroup (Fin r) ℂ) :=
    inferInstanceAs (BorelSpace {X : Mat r // X ∈ Matrix.unitaryGroup (Fin r) ℂ})
  apply measurable_of_tendsto_metrizable (fun n => measurable_polarApprox r n)
  rw [tendsto_pi_nhds]
  intro A
  exact tendsto_polarApprox r A

private def polarMaximizerSet {r : ℕ} (A : MatSphere r) :
    Set (Matrix.unitaryGroup (Fin r) ℂ) :=
  {X | ∀ V, polarObjective A.1 V ≤ polarObjective A.1 X}

private lemma polarMaximizerSet_nonempty {r : ℕ} (A : MatSphere r) :
    (polarMaximizerSet A).Nonempty := by
  obtain ⟨X, hX⟩ := exists_polar_maximizer A.1
  exact ⟨X, hX⟩

private lemma isClosed_polarMaximizerSet {r : ℕ} (A : MatSphere r) :
    IsClosed (polarMaximizerSet A) := by
  unfold polarMaximizerSet
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun V =>
    isClosed_le continuous_const (continuous_polarObjective A.1)

private lemma polarApprox_infDist (r n : ℕ) (A : MatSphere r) :
    Metric.infDist (polarApprox r n A) (polarMaximizerSet A) ≤ polarEps n := by
  obtain ⟨X, hX, hdist⟩ := polarApprox_near r n A
  have hXmem : X ∈ polarMaximizerSet A := hX
  exact (Metric.infDist_le_dist_of_mem hXmem).trans hdist

/-- The measurable canonical control maximizes the polar objective at every point. -/
theorem sphereControl_maximizes {r : ℕ} (A : MatSphere r)
    (V : Matrix.unitaryGroup (Fin r) ℂ) :
    polarObjective A.1 V ≤ polarObjective A.1 (sphereControl A) := by
  have hmem : sphereControl A ∈ polarMaximizerSet A := by
    have hlim : Tendsto (fun n => Metric.infDist (polarApprox r n A) (polarMaximizerSet A))
        atTop (𝓝 (Metric.infDist (sphereControl A) (polarMaximizerSet A))) :=
      (Metric.continuous_infDist_pt (polarMaximizerSet A)).continuousAt.tendsto.comp
        (tendsto_polarApprox r A)
    have heps : Tendsto polarEps atTop (𝓝 0) := by
      unfold polarEps
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hle : Metric.infDist (sphereControl A) (polarMaximizerSet A) ≤ 0 :=
      le_of_tendsto_of_tendsto hlim heps
        (Filter.Eventually.of_forall (fun n => polarApprox_infDist r n A))
    have hzero : Metric.infDist (sphereControl A) (polarMaximizerSet A) = 0 :=
      le_antisymm hle Metric.infDist_nonneg
    exact ((isClosed_polarMaximizerSet A).mem_iff_infDist_zero
      (polarMaximizerSet_nonempty A)).mpr hzero
  exact hmem V

/-- Almost-everywhere measurability of the canonical control in the matrix-valued form used
by the concentration theorem. -/
theorem aemeasurable_sphereControl (r : ℕ) :
    AEMeasurable (fun A : MatSphere r => (sphereControl A : Mat r)) (sphereMeasure r) :=
  (measurable_subtype_coe.comp (measurable_sphereControl r)).aemeasurable

/-- Phase distance of the chosen control on the sphere register. -/
def sphereControlDistance {r : ℕ} (A : MatSphere r) : ℝ :=
  phaseDistance (sphereControl A : Mat r)

private lemma sum_norm_mul_le {r : ℕ} (A B : Mat r) :
    (∑ k : Fin (r * r), ‖matWordEquiv r A k‖ * ‖matWordEquiv r B k‖) ≤ ‖A‖ * ‖B‖ := by
  apply (sq_le_sq₀ (by positivity) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, ← matWordEquiv_norm, ← matWordEquiv_norm]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k : Fin (r * r) => ‖matWordEquiv r A k‖) (fun k => ‖matWordEquiv r B k‖)

private lemma trace_conjTranspose_mul_eq_sum' {r : ℕ} (A B : Mat r) :
    (Aᴴ * B).trace = ∑ k, star (matWordEquiv r A k) * matWordEquiv r B k := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  calc
    (∑ i, ∑ j, star (A j i) * B j i) = ∑ j, ∑ i, star (A j i) * B j i := Finset.sum_comm
    _ = ∑ p : Fin r × Fin r, star (A p.1 p.2) * B p.1 p.2 :=
      (Fintype.sum_prod_type (fun p : Fin r × Fin r => star (A p.1 p.2) * B p.1 p.2)).symm
    _ = ∑ k, star (matWordEquiv r A k) * matWordEquiv r B k := by
      symm
      exact Fintype.sum_equiv finProdFinEquiv.symm
        (fun k => star (matWordEquiv r A k) * matWordEquiv r B k)
        (fun p : Fin r × Fin r => star (A p.1 p.2) * B p.1 p.2) (fun _ => rfl)

/-- Hilbert--Schmidt Cauchy--Schwarz in trace form. -/
theorem trace_conjTranspose_mul_norm_le {r : ℕ} (A B : Mat r) :
    ‖(Aᴴ * B).trace‖ ≤ ‖A‖ * ‖B‖ := by
  calc
    ‖(Aᴴ * B).trace‖ = ‖∑ k, star (matWordEquiv r A k) * matWordEquiv r B k‖ := by
      rw [trace_conjTranspose_mul_eq_sum']
    _ ≤ ∑ k, ‖star (matWordEquiv r A k) * matWordEquiv r B k‖ := norm_sum_le _ _
    _ = ∑ k : Fin (r * r), ‖matWordEquiv r A k‖ * ‖matWordEquiv r B k‖ := by
      apply Finset.sum_congr rfl
      intro k _
      simp
    _ ≤ ‖A‖ * ‖B‖ := sum_norm_mul_le A B

/-- The real-part form of Hilbert--Schmidt Cauchy--Schwarz. -/
theorem trace_conjTranspose_mul_re_le {r : ℕ} (A B : Mat r) :
    ((Aᴴ * B).trace).re ≤ ‖A‖ * ‖B‖ :=
  (Complex.re_le_norm _).trans (trace_conjTranspose_mul_norm_le A B)

/-- The `L²` operator norm is bounded by the Hilbert--Schmidt norm. -/
theorem opNorm_le_frobenius {r : ℕ} (A : Mat r) : opNorm A ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, frobenius_norm_sq_eq_sum]
  simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM]
  calc
    (∑ i, ‖(A *ᵥ v.ofLp) i‖ ^ 2) ≤
        ∑ i, (∑ j, ‖A i j‖ ^ 2) * (∑ j, ‖v.ofLp j‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      have hnorm : ‖(A *ᵥ v.ofLp) i‖ ≤ ∑ j, ‖A i j‖ * ‖v.ofLp j‖ := by
        simp only [Matrix.mulVec, dotProduct]
        calc
          ‖∑ j, A i j * v.ofLp j‖ ≤ ∑ j, ‖A i j * v.ofLp j‖ := norm_sum_le _ _
          _ = ∑ j, ‖A i j‖ * ‖v.ofLp j‖ := by simp
      calc
        ‖(A *ᵥ v.ofLp) i‖ ^ 2 ≤ (∑ j, ‖A i j‖ * ‖v.ofLp j‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
        _ ≤ (∑ j, ‖A i j‖ ^ 2) * (∑ j, ‖v.ofLp j‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = (∑ i, ∑ j, ‖A i j‖ ^ 2) * (∑ j, ‖v.ofLp j‖ ^ 2) := by
      rw [Finset.sum_mul]

/-- The phase distance is bounded by any Hilbert--Schmidt phase deviation. -/
theorem phaseDistance_le_frobenius {r : ℕ} (X : Mat r) (z : ℂ) (hz : ‖z‖ = 1) :
    phaseDistance X ≤ ‖X - z • (1 : Mat r)‖ :=
  (phaseDistance_le X z hz).trans (opNorm_le_frobenius _)

private lemma re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm, Complex.mul_conj,
    Complex.ofReal_re]

private lemma frobenius_norm_sq_eq_trace_re {r : ℕ} (A : Mat r) :
    ‖A‖ ^ 2 = ((Aᴴ * A).trace).re := by
  rw [frobenius_norm_sq_eq_sum]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, re_star_mul_self]
  exact Finset.sum_comm

private lemma trace_conjTranspose_mul_re_comm {r : ℕ} (A B : Mat r) :
    ((Aᴴ * B).trace).re = ((Bᴴ * A).trace).re := by
  calc
    ((Aᴴ * B).trace).re = (star ((Aᴴ * B).trace)).re := by simp
    _ = (((Aᴴ * B)ᴴ).trace).re := by rw [Matrix.trace_conjTranspose]
    _ = ((Bᴴ * A).trace).re := by simp

private lemma frobenius_norm_sub_sq {r : ℕ} (A B : Mat r) :
    ‖A - B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * ((Aᴴ * B).trace).re := by
  rw [frobenius_norm_sq_eq_trace_re, Matrix.conjTranspose_sub, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.trace_sub, Complex.sub_re]
  rw [frobenius_norm_sq_eq_trace_re, frobenius_norm_sq_eq_trace_re,
    trace_conjTranspose_mul_re_comm B A]
  ring

/-- The phase aligning `z * Tr(AᴴD)` with the positive real axis.  The arbitrary
value `1` at zero inner product is explicit and is also minimizing. -/
def optimalPhase (c : ℂ) : ℂ := if c = 0 then 1 else star c / (‖c‖ : ℂ)

/-- Phase used for the Hilbert--Schmidt minimization. -/
def minimizingPhase {r : ℕ} (A D : Mat r) : ℂ := optimalPhase ((Aᴴ * D).trace)

@[simp]
theorem optimalPhase_norm (c : ℂ) : ‖optimalPhase c‖ = 1 := by
  unfold optimalPhase
  split_ifs with hc
  · simp
  · simp [hc]

private lemma optimalPhase_mul (c : ℂ) : optimalPhase c * c = (‖c‖ : ℂ) := by
  unfold optimalPhase
  split_ifs with hc
  · simp [hc]
  · rw [div_mul_eq_mul_div, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    field_simp

private lemma optimalPhase_mul_re (c : ℂ) : (optimalPhase c * c).re = ‖c‖ := by
  rw [optimalPhase_mul, Complex.ofReal_re]

private lemma phase_deviation_sq {r : ℕ} (A D : Mat r) (z : ℂ)
    (hA : ‖A‖ = 1) (hD : ‖D‖ = 1) (hz : ‖z‖ = 1) :
    ‖A - z • D‖ ^ 2 = 2 - 2 * (z * (Aᴴ * D).trace).re := by
  rw [frobenius_norm_sub_sq, hA, norm_smul, hD, hz]
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Exact squared Hilbert--Schmidt deviation at the minimizing phase. -/
theorem minimizing_phase_deviation_sq {r : ℕ} (A D : Mat r)
    (hA : ‖A‖ = 1) (hD : ‖D‖ = 1) :
    ‖A - minimizingPhase A D • D‖ ^ 2 = 2 * (1 - ‖(Aᴴ * D).trace‖) := by
  unfold minimizingPhase
  rw [phase_deviation_sq A D _ hA hD (optimalPhase_norm _)]
  rw [optimalPhase_mul_re]
  ring

/-- The aligned phase minimizes every unit-modulus Hilbert--Schmidt deviation. -/
theorem minimizing_phase_le {r : ℕ} (A D : Mat r) (z : ℂ)
    (hA : ‖A‖ = 1) (hD : ‖D‖ = 1) (hz : ‖z‖ = 1) :
    ‖A - minimizingPhase A D • D‖ ≤ ‖A - z • D‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [minimizing_phase_deviation_sq A D hA hD, phase_deviation_sq A D z hA hD hz]
  have hre : (z * (Aᴴ * D).trace).re ≤ ‖(Aᴴ * D).trace‖ := by
    calc
      (z * (Aᴴ * D).trace).re ≤ ‖z * (Aᴴ * D).trace‖ := Complex.re_le_norm _
      _ = ‖(Aᴴ * D).trace‖ := by rw [norm_mul, hz, one_mul]
  linarith

/-- The squared inner product is at most one on the unit Hilbert--Schmidt sphere. -/
theorem inner_norm_le_one {r : ℕ} (A D : Mat r) (hA : ‖A‖ = 1) (hD : ‖D‖ = 1) :
    ‖(Aᴴ * D).trace‖ ≤ 1 := by
  have h := trace_conjTranspose_mul_norm_le A D
  rwa [hA, hD, mul_one] at h

private lemma star_mul_self_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

/-- A unit-modulus complex number as a scalar matrix unitary. -/
def phaseUnitary {r : ℕ} (z : ℂ) (hz : ‖z‖ = 1) : Matrix.unitaryGroup (Fin r) ℂ := by
  refine ⟨z • (1 : Mat r), ?_⟩
  rw [Matrix.mem_unitaryGroup_iff]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [star_mul_self_of_norm_one hz]
  simp

private lemma polar_first_inequality {r : ℕ} (A D : Mat r)
    (X : Matrix.unitaryGroup (Fin r) ℂ) (z : ℂ) (hz : ‖z‖ = 1)
    (hmax : ∀ U, polarObjective A U ≤ polarObjective A X) :
    (((1 : Mat r) - z • (X : Mat r)ᴴ) * D).trace.re ≤
      ((((X : Mat r) - z • (1 : Mat r))ᴴ *
        (A - z • D)).trace).re := by
  have hmaxz := hmax (phaseUnitary z hz)
  change (((z • (1 : Mat r))ᴴ * A).trace).re ≤ (((X : Mat r)ᴴ * A).trace).re at hmaxz
  have hzstar : star z * z = 1 := star_mul_self_of_norm_one hz
  have hid :
      ((X : Mat r) - z • (1 : Mat r))ᴴ * (A - z • D) -
          ((1 : Mat r) - z • (X : Mat r)ᴴ) * D =
        (X : Mat r)ᴴ * A - (z • (1 : Mat r))ᴴ * A := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      smul_sub, smul_smul]
    rw [mul_comm z (star z), hzstar]
    module
  have hre := congrArg (fun M : Mat r => M.trace.re) hid
  simp only [Matrix.trace_sub, Complex.sub_re] at hre
  linarith

private lemma deviation_conjTranspose_mul_self {r : ℕ}
    (X : Matrix.unitaryGroup (Fin r) ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    ((X : Mat r) - z • (1 : Mat r))ᴴ * ((X : Mat r) - z • (1 : Mat r)) =
      ((1 : Mat r) - z • (X : Mat r)ᴴ) +
        ((1 : Mat r) - z • (X : Mat r)ᴴ)ᴴ := by
  have hX : (X : Mat r)ᴴ * (X : Mat r) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self X
  have hzstar : star z * z = 1 := star_mul_self_of_norm_one hz
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.conjTranspose_conjTranspose, smul_sub, smul_smul]
  rw [hX, mul_comm z (star z), hzstar]
  module

private lemma trace_conjTranspose_mul_eq_star {r : ℕ} (B D : Mat r)
    (hD : D.IsHermitian) : (Bᴴ * D).trace = star ((B * D).trace) := by
  calc
    (Bᴴ * D).trace = ((D * B)ᴴ).trace := by rw [Matrix.conjTranspose_mul, hD.eq]
    _ = star ((D * B).trace) := Matrix.trace_conjTranspose _
    _ = star ((B * D).trace) := by rw [Matrix.trace_mul_comm]

private lemma polar_middle_equality {r : ℕ} (D : Mat r) (hD : D.IsHermitian)
    (X : Matrix.unitaryGroup (Fin r) ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    (((1 : Mat r) - z • (X : Mat r)ᴴ) * D).trace.re =
      (1 / 2 : ℝ) * (((((X : Mat r) - z • (1 : Mat r))ᴴ *
        ((X : Mat r) - z • (1 : Mat r))) * D).trace).re := by
  have hmat := congrArg (fun M : Mat r => (M * D).trace.re)
    (deviation_conjTranspose_mul_self X z hz)
  simp only [Matrix.add_mul, Matrix.trace_add, Complex.add_re] at hmat
  rw [trace_conjTranspose_mul_eq_star _ D hD] at hmat
  simp at hmat
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Complex.star_def] at hmat ⊢
  linarith

private lemma trace_mul_re_nonneg_of_posSemidef {r : ℕ} {P Q : Mat r}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ (P * Q).trace.re := by
  let S := QIT.psdSqrt P
  let T := QIT.psdSqrt Q
  have hS : Sᴴ = S := (QIT.psdSqrt_isHermitian P).eq
  have hT : Tᴴ = T := (QIT.psdSqrt_isHermitian Q).eq
  have hPS : S * S = P := QIT.psdSqrt_mul_self_of_posSemidef hP
  have hQT : T * T = Q := QIT.psdSqrt_mul_self_of_posSemidef hQ
  have hmat : (S * T)ᴴ * (S * T) = T * P * T := by
    rw [Matrix.conjTranspose_mul, hS, hT]
    calc
      T * S * (S * T) = T * (S * S) * T := by noncomm_ring
      _ = T * P * T := by rw [hPS]
  have hnon : 0 ≤ (((S * T)ᴴ * (S * T)).trace).re := by
    rw [← frobenius_norm_sq_eq_trace_re]
    positivity
  rw [hmat, Matrix.trace_mul_cycle, hQT] at hnon
  rw [Matrix.trace_mul_comm] at hnon
  exact hnon

private lemma trace_deviation_lower {r : ℕ} (D E : Mat r) (p : ℝ)
    (hpD : ((Real.sqrt p : ℝ) : ℂ) • (1 : Mat r) ≤ D) :
    Real.sqrt p * ‖E‖ ^ 2 ≤ ((Eᴴ * E) * D).trace.re := by
  have hQ : (D - ((Real.sqrt p : ℝ) : ℂ) • (1 : Mat r)).PosSemidef :=
    Matrix.le_iff.mp hpD
  have hP : (Eᴴ * E).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self E
  have hprod : 0 ≤ ((Eᴴ * E) *
      (D - ((Real.sqrt p : ℝ) : ℂ) • (1 : Mat r))).trace.re :=
    trace_mul_re_nonneg_of_posSemidef hP hQ
  have hdecomp : D = (D - ((Real.sqrt p : ℝ) : ℂ) • (1 : Mat r)) +
      ((Real.sqrt p : ℝ) : ℂ) • (1 : Mat r) := by abel
  rw [hdecomp, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  have hscalar : (((Eᴴ * E) * (((Real.sqrt p : ℝ) : ℂ) • (1 : Mat r))).trace).re =
      Real.sqrt p * ‖E‖ ^ 2 := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul]
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rw [frobenius_norm_sq_eq_trace_re]
  rw [hscalar]
  linarith

/-- Eq. `sm:eq:polar`, including its positive-semidefinite lower bound. -/
theorem polar_trace_lower_bound {r : ℕ} (A D : Mat r) (hD : D.IsHermitian)
    (X : Matrix.unitaryGroup (Fin r) ℂ) (z : ℂ) (hz : ‖z‖ = 1) (p : ℝ)
    (hpD : ((Real.sqrt p : ℝ) : ℂ) • (1 : Mat r) ≤ D)
    (hmax : ∀ U, polarObjective A U ≤ polarObjective A X) :
    (Real.sqrt p / 2) * ‖(X : Mat r) - z • (1 : Mat r)‖ ^ 2 ≤
      ((((X : Mat r) - z • (1 : Mat r))ᴴ * (A - z • D)).trace).re := by
  have hfirst := polar_first_inequality A D X z hz hmax
  have hmiddle := polar_middle_equality D hD X z hz
  have hlower := trace_deviation_lower D ((X : Mat r) - z • (1 : Mat r)) p hpD
  linarith

/-- The pointwise concentration estimate for every polar maximizing control. -/
theorem polar_phase_bound {r : ℕ} (A D : Mat r) (hA : ‖A‖ = 1) (hDnorm : ‖D‖ = 1)
    (hD : D.IsHermitian) (X : Matrix.unitaryGroup (Fin r) ℂ) (p : ℝ) (hp : 0 < p)
    (hpD : ((Real.sqrt p : ℝ) : ℂ) • (1 : Mat r) ≤ D)
    (hmax : ∀ U, polarObjective A U ≤ polarObjective A X) :
    p * phaseDistance (X : Mat r) ^ 2 ≤ 8 * (1 - ‖(Aᴴ * D).trace‖ ^ 2) := by
  let z := minimizingPhase A D
  let E : Mat r := (X : Mat r) - z • (1 : Mat r)
  let F : Mat r := A - z • D
  have hz : ‖z‖ = 1 := optimalPhase_norm _
  have hlow : (Real.sqrt p / 2) * ‖E‖ ^ 2 ≤ ((Eᴴ * F).trace).re :=
    polar_trace_lower_bound A D hD X z hz p hpD hmax
  have hcs : ((Eᴴ * F).trace).re ≤ ‖E‖ * ‖F‖ := trace_conjTranspose_mul_re_le E F
  have hlin : Real.sqrt p * ‖E‖ ≤ 2 * ‖F‖ := by
    by_cases hE : ‖E‖ = 0
    · rw [hE, mul_zero]
      positivity
    · have hEpos : 0 < ‖E‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hE)
      apply le_of_mul_le_mul_right _ hEpos
      calc
        (Real.sqrt p * ‖E‖) * ‖E‖ = 2 * ((Real.sqrt p / 2) * ‖E‖ ^ 2) := by ring
        _ ≤ 2 * (‖E‖ * ‖F‖) := by
          exact mul_le_mul_of_nonneg_left (hlow.trans hcs) (by positivity)
        _ = (2 * ‖F‖) * ‖E‖ := by ring
  have hsquare : (Real.sqrt p * ‖E‖) ^ 2 ≤ (2 * ‖F‖) ^ 2 :=
    (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (by positivity)).mpr hlin
  have hdelta : phaseDistance (X : Mat r) ^ 2 ≤ ‖E‖ ^ 2 := by
    apply (sq_le_sq₀ (phaseDistance_nonneg _) (norm_nonneg _)).mpr
    exact phaseDistance_le_frobenius (X : Mat r) z hz
  have hbound : p * phaseDistance (X : Mat r) ^ 2 ≤ 4 * ‖F‖ ^ 2 := by
    calc
      p * phaseDistance (X : Mat r) ^ 2 = Real.sqrt p ^ 2 * phaseDistance (X : Mat r) ^ 2 := by
        rw [Real.sq_sqrt hp.le]
      _ ≤ Real.sqrt p ^ 2 * ‖E‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hdelta (sq_nonneg _)
      _ = (Real.sqrt p * ‖E‖) ^ 2 := by ring
      _ ≤ (2 * ‖F‖) ^ 2 := hsquare
      _ = 4 * ‖F‖ ^ 2 := by ring
  have hF : ‖F‖ ^ 2 = 2 * (1 - ‖(Aᴴ * D).trace‖) := minimizing_phase_deviation_sq A D hA hDnorm
  have hsle : ‖(Aᴴ * D).trace‖ ≤ 1 := inner_norm_le_one A D hA hDnorm
  have hsnonneg : 0 ≤ ‖(Aᴴ * D).trace‖ := norm_nonneg _
  rw [hF] at hbound
  calc
    p * phaseDistance (X : Mat r) ^ 2 ≤ 4 * (2 * (1 - ‖(Aᴴ * D).trace‖)) := hbound
    _ ≤ 8 * (1 - ‖(Aᴴ * D).trace‖ ^ 2) := by nlinarith

private lemma star_trace_conjTranspose_mul_eq_sum' {r : ℕ} (A B : Mat r) :
    star ((Aᴴ * B).trace) = ∑ k, matWordEquiv r A k * star (matWordEquiv r B k) := by
  rw [trace_conjTranspose_mul_eq_sum', star_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [star_mul, star_star]
  ring

private lemma sum_pow' (d n : ℕ) (f : Fin d → ℂ) :
    (∑ k, f k) ^ n = ∑ x : Fin n → Fin d, ∏ i, f (x i) := by
  calc
    (∑ k, f k) ^ n = ∏ _i : Fin n, ∑ k, f k := by simp
    _ = ∑ x : Fin n → Fin d, ∏ i, f (x i) := Fintype.prod_sum _

private lemma permMatrix_mulVec_wordProd' (d n : ℕ) (g : Fin d → ℂ)
    (σ : Equiv.Perm (Fin n)) :
    (Decoupling.Representation.permMatrix (α := Fin d) n σ).mulVec
      (fun w => ∏ i, g (w i)) = (fun w => ∏ i, g (w i)) := by
  ext w
  rw [Decoupling.Representation.permMatrix_mulVec,
    Decoupling.Representation.permActionLinearMap_apply]
  exact Equiv.prod_comp σ (fun k => g (w k))

private lemma wordSymmetricProjector_mulVec_wordProd' (d n : ℕ) (g : Fin d → ℂ) :
    (Decoupling.Representation.wordSymmetricProjector d n).mulVec (fun w => ∏ i, g (w i)) =
      (fun w => ∏ i, g (w i)) :=
  Decoupling.Representation.mem_wordSymmetricSubspace_iff.mp
    (Decoupling.Representation.mem_wordSymmetricSubspace_iff_perm_invariant.mpr
      (permMatrix_mulVec_wordProd' d n g))

private lemma sum_wordSymmetricProjector_prod' (d n : ℕ) (g h : Fin d → ℂ) :
    (∑ x : Fin n → Fin d, ∑ y : Fin n → Fin d,
      (∏ i, g (x i)) * Decoupling.Representation.wordSymmetricProjector d n x y *
        (∏ i, h (y i))) = ∑ x : Fin n → Fin d, ∏ i, g (x i) * h (x i) := by
  have hP := wordSymmetricProjector_mulVec_wordProd' d n h
  calc
    (∑ x : Fin n → Fin d, ∑ y : Fin n → Fin d,
      (∏ i, g (x i)) * Decoupling.Representation.wordSymmetricProjector d n x y *
        (∏ i, h (y i))) =
        ∑ x : Fin n → Fin d, (∏ i, g (x i)) *
          ((Decoupling.Representation.wordSymmetricProjector d n).mulVec
            (fun y => ∏ i, h (y i))) x := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = ∑ x : Fin n → Fin d, (∏ i, g (x i)) * (∏ i, h (x i)) := by rw [hP]
    _ = ∑ x : Fin n → Fin d, ∏ i, g (x i) * h (x i) := by
      simp only [Finset.prod_mul_distrib]

private lemma star_trace_pow_mul_trace_pow' {r : ℕ} (n : ℕ) (A D H : Mat r) :
    star ((Aᴴ * D).trace) ^ n * ((Aᴴ * H).trace) ^ n =
      ∑ x : Fin n → Fin (r * r), ∑ y : Fin n → Fin (r * r),
        ((∏ i, star (matWordEquiv r D (x i))) * (∏ i, matWordEquiv r H (y i))) *
          (∏ i, matWordEquiv r A (x i) * star (matWordEquiv r A (y i))) := by
  rw [star_trace_conjTranspose_mul_eq_sum', trace_conjTranspose_mul_eq_sum',
    sum_pow', sum_pow', Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [Finset.prod_mul_distrib]
  ring

private lemma diagonal_word_sum' {r : ℕ} (D H : Mat r) (hD : D.IsHermitian) :
    (∑ k, star (matWordEquiv r D k) * matWordEquiv r H k) = (D * H).trace := by
  calc
    (∑ k, star (matWordEquiv r D k) * matWordEquiv r H k) =
        ∑ p : Fin r × Fin r, star (D p.1 p.2) * H p.1 p.2 := by
      exact Fintype.sum_equiv finProdFinEquiv.symm
        (fun k => star (matWordEquiv r D k) * matWordEquiv r H k)
        (fun p : Fin r × Fin r => star (D p.1 p.2) * H p.1 p.2) (fun _ => rfl)
    _ = ∑ a, ∑ b, star (D a b) * H a b := Fintype.sum_prod_type _
    _ = ∑ a, ∑ b, D b a * H a b := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [← Matrix.conjTranspose_apply, hD.eq]
    _ = (D * H).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [Finset.sum_comm]

private lemma integral_trace_moment' {r : ℕ} (j : ℕ) (hr : 0 < r) (D H : Mat r) :
    (∫ A : MatSphere r, (symDim r j : ℂ) *
      (star (((A.1)ᴴ * D).trace) ^ j * (((A.1)ᴴ * H).trace) ^ j) ∂sphereMeasure r) =
      (∑ k, star (matWordEquiv r D k) * matWordEquiv r H k) ^ j := by
  have hc : (symDim r j : ℂ) ≠ 0 := by
    have hpos : 0 < symDim r j := by
      unfold symDim
      apply Nat.choose_pos
      have : 0 < r * r := Nat.mul_pos hr hr
      omega
    exact_mod_cast (Nat.ne_of_gt hpos)
  have hintegrable (x y : Fin j → Fin (r * r)) :
      Integrable (fun A : MatSphere r =>
        (∏ i, matWordEquiv r A.1 (x i) * star (matWordEquiv r A.1 (y i))))
        (sphereMeasure r) :=
    integrable_of_continuous (continuous_tensorPowerProjector_entry r j
      (continuous_matWordEquiv r) x y)
  rw [integral_const_mul]
  simp_rw [star_trace_pow_mul_trace_pow']
  have hswap :
      (∫ A : MatSphere r, ∑ x : Fin j → Fin (r * r), ∑ y : Fin j → Fin (r * r),
        ((∏ i, star (matWordEquiv r D (x i))) * (∏ i, matWordEquiv r H (y i))) *
          (∏ i, matWordEquiv r A.1 (x i) * star (matWordEquiv r A.1 (y i))) ∂sphereMeasure r) =
        ∑ x : Fin j → Fin (r * r), ∑ y : Fin j → Fin (r * r),
          ((∏ i, star (matWordEquiv r D (x i))) * (∏ i, matWordEquiv r H (y i))) *
            (∫ A : MatSphere r,
              (∏ i, matWordEquiv r A.1 (x i) * star (matWordEquiv r A.1 (y i)))
                ∂sphereMeasure r) := by
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro x _
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro y _
        rw [integral_const_mul]
      · intro y _
        exact (hintegrable x y).const_mul _
    · intro x _
      exact integrable_finsetSum Finset.univ fun y _ => (hintegrable x y).const_mul _
  rw [hswap]
  simp_rw [integral_tensorPowerProjector_apply r j hr]
  have hcancel (x y : Fin j → Fin (r * r)) :
      (symDim r j : ℂ) * (((∏ i, star (matWordEquiv r D (x i))) *
        (∏ i, matWordEquiv r H (y i))) *
          ((symDim r j : ℂ)⁻¹ * Decoupling.Representation.wordSymmetricProjector (r * r) j x y)) =
        ((∏ i, star (matWordEquiv r D (x i))) *
          Decoupling.Representation.wordSymmetricProjector (r * r) j x y) *
            (∏ i, matWordEquiv r H (y i)) := by
    calc
      _ = ((symDim r j : ℂ) * (symDim r j : ℂ)⁻¹) *
          (((∏ i, star (matWordEquiv r D (x i))) *
            Decoupling.Representation.wordSymmetricProjector (r * r) j x y) *
              (∏ i, matWordEquiv r H (y i))) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hc, one_mul]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  simp_rw [hcancel]
  rw [sum_pow']
  exact sum_wordSymmetricProjector_prod' (r * r) j
    (fun k => star (matWordEquiv r D k)) (fun k => matWordEquiv r H k)

/-- Complex form of the scalar overlap moment, computed from Eq. `sm:eq:sym`. -/
theorem integral_overlap_moment_complex {r : ℕ} (j : ℕ) (hr : 0 < r)
    (D : Mat r) (hD : D.IsHermitian) :
    (∫ A : MatSphere r, (symDim r j : ℂ) *
      (star (((A.1)ᴴ * D).trace) ^ j * (((A.1)ᴴ * D).trace) ^ j) ∂sphereMeasure r) =
      ((D * D).trace) ^ j := by
  rw [integral_trace_moment' j hr, diagonal_word_sum' D D hD]

/-- The normalized real overlap moments on the actual matrix sphere. -/
theorem integral_overlap_moment {r : ℕ} (j : ℕ) (hr : 0 < r)
    (D : Mat r) (hD : D.IsHermitian) (htr : (D * D).trace = 1) :
    (∫ A : MatSphere r, (symDim r j : ℝ) * (‖((A.1)ᴴ * D).trace‖ ^ 2) ^ j
      ∂sphereMeasure r) = 1 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow,
    Complex.ofReal_one]
  have h := integral_overlap_moment_complex j hr D hD
  rw [htr, one_pow] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards [] with A
  congr 1
  rw [← mul_pow, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- `y = |Tr(AᴴD)|²` on the matrix sphere. -/
def overlapY {r : ℕ} (D : Mat r) (A : MatSphere r) : ℝ :=
  ‖((A.1)ᴴ * D).trace‖ ^ 2

/-- The real density `D_n y^n`, equal to `|f|²`. -/
def packetWeightReal {r : ℕ} (n : ℕ) (D : Mat r) (A : MatSphere r) : ℝ :=
  symDim r n * overlapY D A ^ n

/-- The density `|f|²` as a nonnegative real. -/
def packetWeight {r : ℕ} (n : ℕ) (D : Mat r) (A : MatSphere r) : NNReal :=
  ⟨packetWeightReal n D A, by
    unfold packetWeightReal overlapY
    positivity⟩

/-- The probability law `dπ = |f|² dγ` on the integrated sphere register. -/
def packetMeasure {r : ℕ} (n : ℕ) (D : Mat r) : Measure (MatSphere r) :=
  (sphereMeasure r).withDensity (fun A => (packetWeight n D A : ENNReal))

@[simp]
theorem coe_packetWeight {r : ℕ} (n : ℕ) (D : Mat r) (A : MatSphere r) :
    (packetWeight n D A : ℝ) = packetWeightReal n D A := rfl

private lemma continuous_overlap {r : ℕ} (D : Mat r) :
    Continuous (fun A : MatSphere r => ((A.1)ᴴ * D).trace) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (((matEntryCLM j i).continuous.comp continuous_subtype_val).star).mul continuous_const

private lemma continuous_overlapY {r : ℕ} (D : Mat r) :
    Continuous (fun A : MatSphere r => overlapY D A) := by
  exact (continuous_overlap D).norm.pow 2

private lemma continuous_packetWeightReal {r : ℕ} (n : ℕ) (D : Mat r) :
    Continuous (fun A : MatSphere r => packetWeightReal n D A) := by
  exact continuous_const.mul ((continuous_overlapY D).pow n)

private lemma continuous_packetWeight {r : ℕ} (n : ℕ) (D : Mat r) :
    Continuous (fun A : MatSphere r => packetWeight n D A) := by
  exact Continuous.subtype_mk (continuous_packetWeightReal n D) _

/-- Restatement of the moment computation in density notation. -/
theorem integral_packetWeightReal {r : ℕ} (j : ℕ) (hr : 0 < r)
    (D : Mat r) (hD : D.IsHermitian) (htr : (D * D).trace = 1) :
    (∫ A : MatSphere r, packetWeightReal j D A ∂sphereMeasure r) = 1 :=
  integral_overlap_moment j hr D hD htr

/-- The tilted sphere law is normalized, with no restriction to invertible `A`. -/
theorem isProbabilityMeasure_packetMeasure {r : ℕ} (n : ℕ) (hr : 0 < r)
    (D : Mat r) (hD : D.IsHermitian) (htr : (D * D).trace = 1) :
    IsProbabilityMeasure (packetMeasure n D) := by
  rw [MeasureTheory.isProbabilityMeasure_iff]
  rw [packetMeasure, withDensity_apply _ .univ]
  simp only [Measure.restrict_univ]
  rw [lintegral_coe_eq_integral]
  · change ENNReal.ofReal (∫ A : MatSphere r, packetWeightReal n D A ∂sphereMeasure r) = 1
    rw [integral_packetWeightReal n hr D hD htr, ENNReal.ofReal_one]
  · exact integrable_of_continuous (continuous_packetWeightReal n D)

private lemma matSphere_norm_one {r : ℕ} (A : MatSphere r) : ‖A.1‖ = 1 := by
  have h := Metric.mem_sphere.mp A.2
  rwa [dist_zero_right] at h

private lemma frobenius_norm_eq_one_of_trace {r : ℕ} (D : Mat r)
    (hD : D.IsHermitian) (htr : (D * D).trace = 1) : ‖D‖ = 1 := by
  have hsq : ‖D‖ ^ 2 = 1 := by
    rw [frobenius_norm_sq_eq_trace_re, hD.eq, htr]
    norm_num
  nlinarith [norm_nonneg D]

/-- The scalar inequality behind the passage from `y^n` to `y^(⌊n/2⌋)`. -/
theorem pow_mul_exp_le_floor_pow {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (n : ℕ) :
    y ^ n * Real.exp ((n : ℝ) * (1 - y) / 2) ≤ y ^ (n / 2) := by
  by_cases hy : y = 0
  · subst y
    cases n with
    | zero => simp
    | succ n =>
        simp only [Nat.cast_succ, zero_pow (Nat.succ_ne_zero n), zero_mul]
        positivity
  · have hypos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy)
    have hlog : 1 - y ≤ -Real.log y := by
      have h := Real.log_le_sub_one_of_pos hypos
      linarith
    have hL : 0 ≤ -Real.log y := by
      have h := Real.log_nonpos hy0 hy1
      linarith
    have hbase := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)
    have hnm : n ≤ 2 * (n - n / 2) := by omega
    have hnmR : (n : ℝ) ≤ ((2 * (n - n / 2) : ℕ) : ℝ) := by exact_mod_cast hnm
    push_cast at hnmR
    rw [Nat.cast_sub (Nat.div_le_self n 2)] at hnmR
    have hmul := mul_le_mul_of_nonneg_right hnmR hL
    have hexponent : (n : ℝ) * Real.log y + (n : ℝ) * (1 - y) / 2 ≤
        ((n / 2 : ℕ) : ℝ) * Real.log y := by
      nlinarith
    have hpow (k : ℕ) : y ^ k = Real.exp ((k : ℝ) * Real.log y) := by
      rw [Real.exp_nat_mul, Real.exp_log hypos]
    rw [hpow n, hpow (n / 2), ← Real.exp_add]
    exact Real.exp_le_exp.mpr hexponent

private lemma integral_scaled_floor_overlap {r : ℕ} (n : ℕ) (hr : 0 < r)
    (D : Mat r) (hD : D.IsHermitian) (htr : (D * D).trace = 1) :
    (∫ A : MatSphere r, (symDim r n : ℝ) * overlapY D A ^ (n / 2) ∂sphereMeasure r) =
      (symDim r n : ℝ) / symDim r (n / 2) := by
  have hm := integral_overlap_moment (n / 2) hr D hD htr
  change (∫ A : MatSphere r, (symDim r (n / 2) : ℝ) * overlapY D A ^ (n / 2)
    ∂sphereMeasure r) = 1 at hm
  rw [integral_const_mul] at hm
  have hyint : (∫ A : MatSphere r, overlapY D A ^ (n / 2) ∂sphereMeasure r) =
      (symDim r (n / 2) : ℝ)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using hm)
  rw [integral_const_mul, hyint, div_eq_mul_inv]

private lemma integral_concentration_of_pointwise {r : ℕ} (n : ℕ) (hr : 0 < r)
    (D : Mat r) (hD : D.IsHermitian) (htr : (D * D).trace = 1)
    (p : ℝ) (δ : MatSphere r → ℝ)
    (hδmeas : AEMeasurable δ (sphereMeasure r))
    (hy0 : ∀ A, 0 ≤ overlapY D A) (hy1 : ∀ A, overlapY D A ≤ 1)
    (hpoint : ∀ A, p * δ A ^ 2 ≤ 8 * (1 - overlapY D A)) :
    (∫ A : MatSphere r, Real.exp ((n : ℝ) * p * δ A ^ 2 / 16) ∂packetMeasure n D) ≤
      (2 : ℝ) ^ (r * r - 1) := by
  let F : MatSphere r → ℝ := fun A =>
    (symDim r n : ℝ) * overlapY D A ^ n * Real.exp ((n : ℝ) * (1 - overlapY D A) / 2)
  let G : MatSphere r → ℝ := fun A => (symDim r n : ℝ) * overlapY D A ^ (n / 2)
  have hupper (A : MatSphere r) : (n : ℝ) * p * δ A ^ 2 / 16 ≤
      (n : ℝ) * (1 - overlapY D A) / 2 := by
    have hmul := mul_le_mul_of_nonneg_left (hpoint A)
      (show (0 : ℝ) ≤ (n : ℝ) / 16 by positivity)
    calc
      (n : ℝ) * p * δ A ^ 2 / 16 = ((n : ℝ) / 16) * (p * δ A ^ 2) := by ring
      _ ≤ ((n : ℝ) / 16) * (8 * (1 - overlapY D A)) := hmul
      _ = (n : ℝ) * (1 - overlapY D A) / 2 := by ring
  have hexp_le (A : MatSphere r) :
      Real.exp ((n : ℝ) * p * δ A ^ 2 / 16) ≤ Real.exp ((n : ℝ) / 2) := by
    apply Real.exp_le_exp.mpr
    calc
      (n : ℝ) * p * δ A ^ 2 / 16 ≤ (n : ℝ) * (1 - overlapY D A) / 2 := hupper A
      _ ≤ (n : ℝ) / 2 := by
        have h := mul_le_mul_of_nonneg_left (show 1 - overlapY D A ≤ 1 by linarith [hy0 A])
          (Nat.cast_nonneg n)
        linarith
  have hδtwo : AEMeasurable (fun A => δ A ^ 2) (sphereMeasure r) := by
    have heq : (δ * δ) = (fun A => δ A ^ 2) := by
      ext A
      simp [pow_two]
    rw [← heq]
    exact hδmeas.mul hδmeas
  have hexpmeas : AEMeasurable (fun A => (n : ℝ) * p * δ A ^ 2 / 16) (sphereMeasure r) :=
    (hδtwo.const_mul ((n : ℝ) * p)).div_const 16
  have hgInt : Integrable (fun A => Real.exp ((n : ℝ) * p * δ A ^ 2 / 16))
      (sphereMeasure r) := by
    apply Integrable.of_bound hexpmeas.exp.aestronglyMeasurable (Real.exp ((n : ℝ) / 2))
    filter_upwards [] with A
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hexp_le A
  have hweight_bound (A : MatSphere r) : ‖(packetWeight n D A : ℝ)‖ ≤ (symDim r n : ℝ) := by
    rw [coe_packetWeight, Real.norm_eq_abs, abs_of_nonneg (by
      unfold packetWeightReal overlapY
      positivity)]
    have hypow : overlapY D A ^ n ≤ 1 := by
      simpa using pow_le_pow_of_le_one (hy0 A) (hy1 A) (Nat.zero_le n)
    have h := mul_le_mul_of_nonneg_left hypow (Nat.cast_nonneg (symDim r n))
    simpa [packetWeightReal] using h
  have hleftInt : Integrable
      (fun A => (packetWeight n D A : ℝ) * Real.exp ((n : ℝ) * p * δ A ^ 2 / 16))
      (sphereMeasure r) := by
    exact hgInt.bdd_mul (continuous_packetWeightReal n D).aestronglyMeasurable
      (Filter.Eventually.of_forall hweight_bound)
  have hY : Continuous (fun A : MatSphere r => overlapY D A) := continuous_overlapY D
  have hFcont : Continuous F := by
    exact (continuous_const.mul (hY.pow n)).mul
      (Real.continuous_exp.comp ((continuous_const.mul (continuous_const.sub hY)).div_const 2))
  have hGcont : Continuous G := continuous_const.mul (hY.pow (n / 2))
  have hFint : Integrable F (sphereMeasure r) := integrable_of_continuous hFcont
  have hGint : Integrable G (sphereMeasure r) := integrable_of_continuous hGcont
  have hfirst (A : MatSphere r) :
      (packetWeight n D A : ℝ) * Real.exp ((n : ℝ) * p * δ A ^ 2 / 16) ≤ F A := by
    rw [coe_packetWeight]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hupper A)) (by
      unfold packetWeightReal overlapY
      positivity)
  have hsecond (A : MatSphere r) : F A ≤ G A := by
    dsimp [F, G]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_mul_exp_le_floor_pow (hy0 A) (hy1 A) n)
      (Nat.cast_nonneg (symDim r n))
  calc
    (∫ A : MatSphere r, Real.exp ((n : ℝ) * p * δ A ^ 2 / 16) ∂packetMeasure n D) =
        ∫ A : MatSphere r, (packetWeight n D A : ℝ) *
          Real.exp ((n : ℝ) * p * δ A ^ 2 / 16) ∂sphereMeasure r := by
      rw [packetMeasure, integral_withDensity_eq_integral_smul (continuous_packetWeight n D).measurable]
      simp only [NNReal.smul_def, smul_eq_mul]
    _ ≤ ∫ A, F A ∂sphereMeasure r :=
      integral_mono_ae hleftInt hFint (Filter.Eventually.of_forall hfirst)
    _ ≤ ∫ A, G A ∂sphereMeasure r := integral_mono hFint hGint hsecond
    _ = (symDim r n : ℝ) / symDim r (n / 2) := integral_scaled_floor_overlap n hr D hD htr
    _ ≤ (2 : ℝ) ^ (r * r - 1) := symDim_div_floor_two_le r n hr

/-- Concentration for any almost-everywhere measurable control which is a polar
maximizer at every sphere point.  The exponent and bound are exactly those of
Lemma `sm:lem:packet`, and the theorem applies for every `n ≥ 1`. -/
theorem concentration_modulo_phase_of_control {r : ℕ} (n : ℕ) (hr : 0 < r) (_hn : 1 ≤ n)
    (D : Mat r) (hDpsd : D.PosSemidef) (htr : (D * D).trace = 1)
    (p : ℝ) (hp : 0 < p) (hpD : ((Real.sqrt p : ℝ) : ℂ) • (1 : Mat r) ≤ D)
    (control : MatSphere r → Matrix.unitaryGroup (Fin r) ℂ)
    (hmax : ∀ A U, polarObjective A.1 U ≤ polarObjective A.1 (control A))
    (hmeas : AEMeasurable (fun A => (control A : Mat r)) (sphereMeasure r)) :
    (∫ A : MatSphere r, Real.exp ((n : ℝ) * p * phaseDistance (control A : Mat r) ^ 2 / 16)
      ∂packetMeasure n D) ≤ (2 : ℝ) ^ (r * r - 1) := by
  have hD : D.IsHermitian := hDpsd.isHermitian
  have hDnorm : ‖D‖ = 1 := frobenius_norm_eq_one_of_trace D hD htr
  have hδmeas : AEMeasurable (fun A : MatSphere r => phaseDistance (control A : Mat r))
      (sphereMeasure r) := by
    have h := (continuous_phaseDistance r).measurable.comp_aemeasurable hmeas
    simpa [Function.comp_def] using h
  have hy0 (A : MatSphere r) : 0 ≤ overlapY D A := by
    unfold overlapY
    positivity
  have hy1 (A : MatSphere r) : overlapY D A ≤ 1 := by
    have h := inner_norm_le_one A.1 D (matSphere_norm_one A) hDnorm
    unfold overlapY
    nlinarith [norm_nonneg (((A.1)ᴴ * D).trace)]
  apply integral_concentration_of_pointwise n hr D hD htr p _ hδmeas hy0 hy1
  intro A
  exact polar_phase_bound A.1 D (matSphere_norm_one A) hDnorm hD (control A) p hp hpD (hmax A)

/-- The polar pair on the sphere, including singular `A`, with `Q = xᴴA`. -/
def polarPair {r : ℕ} (control : MatSphere r → Matrix.unitaryGroup (Fin r) ℂ)
    (A : MatSphere r) : Mat r × Mat r :=
  ((control A : Mat r), (control A : Mat r)ᴴ * A.1)

/-- Law of the polar pair `(x,Q)` induced by `dπ = |f|²dγ`. -/
def packetPairMeasure {r : ℕ} (n : ℕ) (D : Mat r)
    (control : MatSphere r → Matrix.unitaryGroup (Fin r) ℂ) : Measure (Mat r × Mat r) :=
  Measure.map (polarPair control) (packetMeasure n D)

/-- Lemma `sm:lem:packet` for the law of the actual sphere-induced pair `(x,Q)`.
Almost-everywhere measurability is part of the given control random variable;
all concentration, polar and moment estimates are proved here. -/
theorem concentration_modulo_phase {r : ℕ} (n : ℕ) (hr : 0 < r) (hn : 1 ≤ n)
    (D : Mat r) (hDpsd : D.PosSemidef) (htr : (D * D).trace = 1)
    (p : ℝ) (hp : 0 < p) (hpD : ((Real.sqrt p : ℝ) : ℂ) • (1 : Mat r) ≤ D)
    (control : MatSphere r → Matrix.unitaryGroup (Fin r) ℂ)
    (hmax : ∀ A U, polarObjective A.1 U ≤ polarObjective A.1 (control A))
    (hmeas : AEMeasurable (fun A => (control A : Mat r)) (sphereMeasure r)) :
    (∫ xQ : Mat r × Mat r, Real.exp ((n : ℝ) * p * phaseDistance xQ.1 ^ 2 / 16)
      ∂packetPairMeasure n D control) ≤ (2 : ℝ) ^ (r * r - 1) := by
  let _ : TopologicalSpace.PseudoMetrizableSpace (Mat r) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin r → Fin r → ℂ))
  let _ : SecondCountableTopology (Mat r) :=
    inferInstanceAs (SecondCountableTopology (Fin r → Fin r → ℂ))
  have hX : AEMeasurable (fun A : MatSphere r => (control A : Mat r)) (packetMeasure n D) := by
    apply hmeas.mono_ac
    exact withDensity_absolutelyContinuous _ _
  have hA : AEMeasurable (fun A : MatSphere r => A.1) (packetMeasure n D) :=
    measurable_subtype_coe.aemeasurable
  have hXadj : AEMeasurable (fun A : MatSphere r => (control A : Mat r)ᴴ)
      (packetMeasure n D) := by
    have h := continuous_id.matrix_conjTranspose.measurable.comp_aemeasurable hX
    simpa [Function.comp_def] using h
  have hQ : AEMeasurable (fun A : MatSphere r => (control A : Mat r)ᴴ * A.1)
      (packetMeasure n D) := by
    have h := hXadj.aestronglyMeasurable.mul hA.aestronglyMeasurable
    exact h.aemeasurable
  have hmap : AEMeasurable (polarPair control) (packetMeasure n D) :=
    hX.prodMk hQ
  have hint : Measurable (fun xQ : Mat r × Mat r =>
      Real.exp ((n : ℝ) * p * phaseDistance xQ.1 ^ 2 / 16)) := by
    exact (((measurable_const.mul measurable_const).mul
      (((continuous_phaseDistance r).measurable.comp measurable_fst).pow_const 2)).div_const 16).exp
  rw [packetPairMeasure, integral_map hmap hint.aestronglyMeasurable]
  exact concentration_modulo_phase_of_control n hr hn D hDpsd htr p hp hpD control hmax hmeas

/-- Unconditional concentration for the canonical measurable sphere control. -/
theorem concentration_modulo_phase_sphereControl {r : ℕ}
    (n : ℕ) (hr : 0 < r) (hn : 1 ≤ n)
    (D : Mat r) (hDpsd : D.PosSemidef) (htr : (D * D).trace = 1)
    (p : ℝ) (hp : 0 < p) (hpD : ((Real.sqrt p : ℝ) : ℂ) • (1 : Mat r) ≤ D) :
    (∫ A : MatSphere r,
      Real.exp ((n : ℝ) * p * phaseDistance (sphereControl A : Mat r) ^ 2 / 16)
      ∂packetMeasure n D) ≤ (2 : ℝ) ^ (r * r - 1) := by
  exact concentration_modulo_phase_of_control n hr hn D hDpsd htr p hp hpD
    sphereControl (fun A U => sphereControl_maximizes A U) (aemeasurable_sphereControl r)

/-- Unconditional concentration for the canonical sphere-induced pair law `(x,Q)`. -/
theorem concentration_modulo_phase_pair_sphereControl {r : ℕ}
    (n : ℕ) (hr : 0 < r) (hn : 1 ≤ n)
    (D : Mat r) (hDpsd : D.PosSemidef) (htr : (D * D).trace = 1)
    (p : ℝ) (hp : 0 < p) (hpD : ((Real.sqrt p : ℝ) : ℂ) • (1 : Mat r) ≤ D) :
    (∫ xQ : Mat r × Mat r,
      Real.exp ((n : ℝ) * p * phaseDistance xQ.1 ^ 2 / 16)
      ∂packetPairMeasure n D sphereControl) ≤ (2 : ℝ) ^ (r * r - 1) := by
  exact concentration_modulo_phase n hr hn D hDpsd htr p hp hpD
    sphereControl (fun A U => sphereControl_maximizes A U) (aemeasurable_sphereControl r)

end

end Decoupling.Achievability
