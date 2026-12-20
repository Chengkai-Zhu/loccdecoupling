import Decoupling.LOCC.SchmidtClass
import Decoupling.LOCC.SchmidtRankDiagonal
import QIT.States.Purification.Canonical
import QIT.States.TraceNorm.Spectral
import QIT.Util.TensorPower
import Decoupling.LOCC.Operational

/-!
# Schmidt number of a state

The Schmidt number of a bipartite state is the least natural number `D` for
which its matrix lies in `SchmidtClass D`.  Equivalently it is the least `D`
for which the state admits a convex decomposition into pure states of Schmidt
rank at most `D`.  The class `SchmidtClass D` is closed under tensor products
with multiplicity `D * E`, under local operations, and under adaptive
multi-round LOCC realizations, which yields monotonicity of the Schmidt
number.

This file also builds the elementary Schmidt decomposition interface used by
the exact-replacement construction: an amplitude of Schmidt rank at most `D`
factors through `Fin D` with orthonormal right vectors.
-/

open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace

open QIT

namespace Decoupling.LOCC

noncomputable section

universe u v w x

section Basic

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The Schmidt rank of an amplitude is at most the size of the left local
system. -/
theorem schmidtRank_le_card_left (v : a × b → ℂ) :
    schmidtRank v ≤ Fintype.card a := by
  unfold schmidtRank
  have h := LinearMap.finrank_range_add_finrank_ker (schmidtCoeff v).toEuclideanLin
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ a) = Fintype.card a :=
    finrank_euclideanSpace
  omega

/-- The Schmidt rank of an amplitude is at most the size of the right local
system. -/
theorem schmidtRank_le_card_right (v : a × b → ℂ) :
    schmidtRank v ≤ Fintype.card b := by
  unfold schmidtRank
  exact (Submodule.finrank_le _).trans (le_of_eq finrank_euclideanSpace)

end Basic

section ZeroAndClass

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- An amplitude has Schmidt rank zero exactly when it vanishes. -/
theorem schmidtRank_eq_zero_iff (v : a × b → ℂ) :
    schmidtRank v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hrange : LinearMap.range (schmidtCoeff v).toEuclideanLin = ⊥ :=
      Submodule.finrank_eq_zero.mp h
    have hlin : (schmidtCoeff v).toEuclideanLin = 0 := by
      rw [← LinearMap.range_eq_bot]
      exact hrange
    funext x
    rcases x with ⟨i, j⟩
    have hvec : (schmidtCoeff v).toEuclideanLin
        (WithLp.toLp 2 (Pi.single i (1 : ℂ))) = 0 := by
      rw [hlin]
      simp
    have hof := congr_arg WithLp.ofLp hvec
    have hmul : Matrix.mulVec (schmidtCoeff v) (Pi.single i (1 : ℂ)) = 0 := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hof
    have hj := congr_fun hmul j
    simpa [Matrix.mulVec, dotProduct, schmidtCoeff, Pi.single_apply] using hj
  · intro hv
    rw [hv]
    exact schmidtRank_zero

/-- The zero operator is the only member of Schmidt class zero. -/
theorem SchmidtClass.eq_zero_of_zero {X : CMatrix (Prod a b)}
    (hX : SchmidtClass 0 X) : X = 0 := by
  obtain ⟨m, c, v, _hc, hv, rfl⟩ := hX
  have hv0 : ∀ i, v i = 0 := fun i =>
    (schmidtRank_eq_zero_iff (v i)).mp (Nat.le_zero.mp (hv i))
  simp [hv0, rankOneMatrix]

namespace SchmidtClass

/-- The Schmidt classes are monotone in the Schmidt-rank bound. -/
theorem mono {D D' : ℕ} (hDD : D ≤ D') {X : CMatrix (Prod a b)}
    (hX : SchmidtClass D X) : SchmidtClass D' X := by
  obtain ⟨m, c, v, hc, hv, rfl⟩ := hX
  exact ⟨m, c, v, hc, fun i => (hv i).trans hDD, rfl⟩

/-- Dividing by a positive scalar preserves Schmidt-class membership. -/
theorem of_smul_pos {D : ℕ} {c : ℝ} (hc : 0 < c) {X : CMatrix (Prod a b)}
    (hX : SchmidtClass D (c • X)) : SchmidtClass D X := by
  have h := hX.smul (inv_nonneg.mpr hc.le)
  have h2 : c⁻¹ • (c • X) = X := by
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  rwa [h2] at h

end SchmidtClass

/-- Every positive semidefinite matrix on `a × b` lies in the Schmidt class
`card a`, via the columns of its positive square root. -/
theorem posSemidef_mem_schmidtClass {D : ℕ} {X : CMatrix (Prod a b)}
    (hX : X.PosSemidef) (hD : Fintype.card a ≤ D) : SchmidtClass D X := by
  classical
  let S : CMatrix (Prod a b) := psdSqrt X
  have hSsq : S * S = X := psdSqrt_mul_self_of_posSemidef hX
  have hS : S.IsHermitian := psdSqrt_isHermitian X
  have hmat : X = ∑ k : Prod a b, rankOneMatrix (fun x : Prod a b => S x k) := by
    ext x y
    calc
      X x y = (S * S) x y := by rw [hSsq]
      _ = ∑ k : Prod a b, S x k * S k y := by rw [Matrix.mul_apply]
      _ = ∑ k : Prod a b, S x k * star (S y k) := by
            apply Finset.sum_congr rfl
            intro k _
            rw [← hS.apply k y]
      _ = (∑ k : Prod a b, rankOneMatrix (fun x : Prod a b => S x k)) x y := by
            rw [Matrix.sum_apply]
            simp [rankOneMatrix_apply]
  let e := Fintype.equivFin (Prod a b)
  refine ⟨Fintype.card (Prod a b), fun _ => (1 : ℝ),
    fun i => fun x => S x (e.symm i), fun _ => zero_le_one, ?_, ?_⟩
  · intro i
    exact (schmidtRank_le_card_left _).trans hD
  · rw [hmat]
    exact Fintype.sum_equiv e
      (fun k : Prod a b => rankOneMatrix (fun x : Prod a b => S x k))
      (fun i : Fin (Fintype.card (Prod a b)) =>
        (1 : ℝ) • rankOneMatrix (fun x : Prod a b => S x (e.symm i)))
      (fun k => by simp [e])

end ZeroAndClass

section SchmidtNumberDef

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Every bipartite state lies in some Schmidt class. -/
theorem exists_schmidtClass_state (σ : State (Prod a b)) :
    ∃ D : ℕ, SchmidtClass D σ.matrix :=
  ⟨Fintype.card a, posSemidef_mem_schmidtClass σ.pos (le_refl _)⟩

/-- The Schmidt number of a bipartite state: the least `D` for which the state
matrix lies in `SchmidtClass D`. -/
noncomputable def schmidtNumber (σ : State (Prod a b)) : ℕ := by
  classical
  exact Nat.find (exists_schmidtClass_state σ)

/-- The defining membership of the Schmidt number. -/
theorem schmidtNumber_spec (σ : State (Prod a b)) :
    SchmidtClass (schmidtNumber σ) σ.matrix := by
  classical
  exact Nat.find_spec (exists_schmidtClass_state σ)

/-- `schmidtNumber σ` is the least bound for membership in a Schmidt class. -/
theorem schmidtNumber_le_iff {σ : State (Prod a b)} {D : ℕ} :
    schmidtNumber σ ≤ D ↔ SchmidtClass D σ.matrix := by
  classical
  constructor
  · intro h
    exact SchmidtClass.mono h (schmidtNumber_spec σ)
  · intro h
    exact Nat.find_min' (exists_schmidtClass_state σ) h

/-- Any Schmidt-class decomposition bounds the Schmidt number. -/
theorem schmidtNumber_le_of_schmidtClass {σ : State (Prod a b)} {D : ℕ}
    (h : SchmidtClass D σ.matrix) : schmidtNumber σ ≤ D :=
  schmidtNumber_le_iff.mpr h

/-- A normalized state has positive Schmidt number. -/
theorem schmidtNumber_pos (σ : State (Prod a b)) : 0 < schmidtNumber σ := by
  by_contra h
  have h0 : schmidtNumber σ = 0 := Nat.eq_zero_of_not_pos h
  have hmem : SchmidtClass 0 σ.matrix := by
    rw [← h0]
    exact schmidtNumber_spec σ
  have hzero : σ.matrix = 0 := SchmidtClass.eq_zero_of_zero hmem
  have htrace := σ.trace_eq_one
  rw [hzero] at htrace
  simp at htrace

/-- A normalized state has Schmidt number at least one. -/
theorem one_le_schmidtNumber (σ : State (Prod a b)) : 1 ≤ schmidtNumber σ :=
  schmidtNumber_pos σ

end SchmidtNumberDef

section PureDecomposition

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
private lemma range_smul_of_ne_zero_fin
    {f : EuclideanSpace ℂ a →ₗ[ℂ] EuclideanSpace ℂ b} {c : ℂ} (hc : c ≠ 0) :
    LinearMap.range (c • f) = LinearMap.range f := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨c • x, ?_⟩
    simp [LinearMap.smul_apply, map_smul]
  · rintro ⟨x, rfl⟩
    refine ⟨c⁻¹ • x, ?_⟩
    simp [LinearMap.smul_apply, map_smul, smul_smul, inv_mul_cancel₀ hc]

theorem schmidtCoeff_cmul {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (c : ℂ) (v : a × b → ℂ) :
    schmidtCoeff (fun x => c * v x) = c • schmidtCoeff v := by
  ext j i
  simp [schmidtCoeff]

/-- Multiplying an amplitude by a nonzero scalar leaves its Schmidt rank
unchanged. -/
theorem schmidtRank_cmul_ne_zero {c : ℂ} (hc : c ≠ 0) (v : a × b → ℂ) :
    schmidtRank (fun x => c * v x) = schmidtRank v := by
  unfold schmidtRank
  rw [schmidtCoeff_cmul]
  have hlin : (c • schmidtCoeff v).toEuclideanLin =
      c • (schmidtCoeff v).toEuclideanLin :=
    map_smul Matrix.toEuclideanLin c (schmidtCoeff v)
  rw [hlin, range_smul_of_ne_zero_fin hc]

/-- A nonzero amplitude has a positive rank-one trace. -/
theorem rankOneMatrix_trace_re_pos_of_ne_zero
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {v : a × b → ℂ} (hv : v ≠ 0) :
    0 < (rankOneMatrix v).trace.re := by
  apply State.posSemidef_trace_pos_of_ne_zero (rankOneMatrix_pos v)
  intro hzero
  apply hv
  funext x
  have hxx : (rankOneMatrix v) x x = 0 := by rw [hzero]; rfl
  rw [rankOneMatrix_apply] at hxx
  rcases mul_eq_zero.mp hxx with h | h
  · exact h
  · exact star_eq_zero.mp h

/-- A product amplitude has Schmidt rank at most one. -/
theorem schmidtRank_product_le_one (u : a → ℂ) (w : b → ℂ) :
    schmidtRank (fun x : a × b => u x.1 * w x.2) ≤ 1 := by
  have h := schmidtRank_le_bilocal (Matrix.of fun (i : a) (_ : Unit) => u i)
      (Matrix.of fun (j : b) (_ : Unit) => w j)
      (fun x : Unit × Unit => if x.1 = x.2 then (1 : ℂ) else 0)
  rw [schmidtRank_identity] at h
  have hcard : Fintype.card Unit = 1 := Fintype.card_unit
  rw [hcard] at h
  convert h using 2
  funext x
  simp [Matrix.of_apply]

/-- The standard basis pure vector concentrated at one point. -/
private def deltaPureVector (x : Prod a b) : PureVector (Prod a b) where
  amp := fun y => if y = x then (1 : ℂ) else 0
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace]
    simp [dotProduct]

private lemma deltaPureVector_amp_schmidtRank_le_one (x : Prod a b) :
    schmidtRank (deltaPureVector x).amp ≤ 1 := by
  rcases x with ⟨x₁, x₂⟩
  have hfun : (deltaPureVector (x₁, x₂)).amp =
      (fun y : a × b => (fun i => if i = x₁ then (1 : ℂ) else 0) y.1 *
        (fun j => if j = x₂ then (1 : ℂ) else 0) y.2) := by
    funext y
    rcases y with ⟨i, j⟩
    change (if (i, j) = (x₁, x₂) then (1 : ℂ) else 0) =
      (if i = x₁ then (1 : ℂ) else 0) * (if j = x₂ then (1 : ℂ) else 0)
    by_cases hi : i = x₁ <;> by_cases hj : j = x₂ <;> simp [hi, hj]
  rw [hfun]
  exact schmidtRank_product_le_one (a := a) (b := b)
    (fun i : a => if i = x₁ then (1 : ℂ) else 0)
    (fun j : b => if j = x₂ then (1 : ℂ) else 0)

/-- **Paper definition.**  A state lies in `SchmidtClass D` exactly when it has
a pure-state decomposition whose members have Schmidt rank at most `D`. -/
theorem schmidtClass_iff_pureDecomposition {D : ℕ} (σ : State (Prod a b)) :
    SchmidtClass D σ.matrix ↔
      ∃ (m : ℕ) (p : Fin m → ℝ) (ψ : Fin m → PureVector (Prod a b)),
        (∀ i, 0 ≤ p i) ∧ (∀ i, schmidtRank (ψ i).amp ≤ D) ∧
          σ.matrix = ∑ i, p i • (ψ i).state.matrix := by
  constructor
  · rintro ⟨m, c, v, hc, hv, hX⟩
    classical
    by_cases hD0 : D = 0
    · exfalso
      subst hD0
      have hz : σ.matrix = 0 := SchmidtClass.eq_zero_of_zero ⟨m, c, v, hc, hv, hX⟩
      have htrace := σ.trace_eq_one
      rw [hz] at htrace
      simp at htrace
    · have hD1 : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr hD0
      have hne : Nonempty (Prod a b) := σ.nonempty
      let x₀ : Prod a b := Classical.choice hne
      let p : Fin m → ℝ := fun i => c i * (rankOneMatrix (v i)).trace.re
      let ψ : Fin m → PureVector (Prod a b) := fun i =>
        if hvi : v i = 0 then deltaPureVector x₀
        else PureVector.normalize (v i) (rankOneMatrix_trace_re_pos_of_ne_zero hvi)
      refine ⟨m, p, ψ, ?_, ?_, ?_⟩
      · intro i
        exact mul_nonneg (hc i)
          (Matrix.PosSemidef.trace_nonneg (rankOneMatrix_pos (v i))).1
      · intro i
        by_cases hvi : v i = 0
        · have hψ : ψ i = deltaPureVector x₀ := by
            dsimp [ψ]
            rw [dite_eq_left hvi]
          rw [hψ]
          exact (deltaPureVector_amp_schmidtRank_le_one x₀).trans hD1
        · have hpos := rankOneMatrix_trace_re_pos_of_ne_zero hvi
          have hψ : ψ i = PureVector.normalize (v i) hpos := by
            dsimp [ψ]
            rw [dite_eq_right hvi]
          have hscalar : (((Real.sqrt (rankOneMatrix (v i)).trace.re)⁻¹ : ℝ) : ℂ) ≠ 0 := by
            have hsqrt : Real.sqrt (rankOneMatrix (v i)).trace.re ≠ 0 :=
              ne_of_gt (Real.sqrt_pos.mpr hpos)
            have hinv : (Real.sqrt (rankOneMatrix (v i)).trace.re)⁻¹ ≠ 0 :=
              inv_ne_zero hsqrt
            exact_mod_cast hinv
          rw [hψ]
          change schmidtRank (fun x => (((Real.sqrt (rankOneMatrix (v i)).trace.re)⁻¹ : ℝ) : ℂ) * v i x) ≤ D
          rw [schmidtRank_cmul_ne_zero hscalar]
          exact hv i
      · rw [hX]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hvi : v i = 0
        · have hzero : rankOneMatrix (v i) = 0 := by simp [hvi, rankOneMatrix]
          have hp0 : p i = 0 := by
            dsimp [p]
            rw [hzero]
            simp
          rw [hzero, hp0]
          simp
        · have hpos := rankOneMatrix_trace_re_pos_of_ne_zero hvi
          have hψ : ψ i = PureVector.normalize (v i) hpos := by
            dsimp [ψ]
            rw [dite_eq_right hvi]
          have hrank : rankOneMatrix (v i) =
              (rankOneMatrix (v i)).trace.re •
                (PureVector.normalize (v i) hpos).state.matrix := by
            rw [PureVector.normalize_state_matrix, ← real_smul_cMatrix, smul_smul,
              mul_inv_cancel₀ hpos.ne', one_smul]
          rw [hψ, hrank, ← smul_smul]
  · rintro ⟨m, p, ψ, hp, hψ, hX⟩
    refine ⟨m, p, fun i => (ψ i).amp, hp, hψ, ?_⟩
    rw [hX]
    simp [PureVector.state_matrix]

end PureDecomposition

section Factorization

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

private lemma finrank_range_toEuclideanLin_eq_mulVecLin
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) :
    Module.finrank ℂ (LinearMap.range M.toEuclideanLin) =
      Module.finrank ℂ (LinearMap.range M.mulVecLin) := by
  let e_m : EuclideanSpace ℂ m ≃ₗ[ℂ] (m → ℂ) := WithLp.linearEquiv 2 ℂ (m → ℂ)
  let e_n : EuclideanSpace ℂ n ≃ₗ[ℂ] (n → ℂ) := WithLp.linearEquiv 2 ℂ (n → ℂ)
  have hcomp : M.toEuclideanLin =
      e_m.symm.toLinearMap ∘ₗ (M.mulVecLin ∘ₗ e_n.toLinearMap) := by
    ext x
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, e_m, e_n,
      WithLp.linearEquiv]
  rw [hcomp, LinearMap.range_comp]
  have hsurj : LinearMap.range (M.mulVecLin ∘ₗ e_n.toLinearMap) =
      LinearMap.range M.mulVecLin := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  rw [hsurj]
  exact e_m.symm.finrank_map_eq (LinearMap.range M.mulVecLin)

/-- The Schmidt rank of an amplitude equals the matrix rank of its coefficient
matrix. -/
theorem schmidtRank_eq_rank (v : a × b → ℂ) :
    schmidtRank v = (schmidtCoeff v).rank := by
  unfold schmidtRank Matrix.rank
  exact finrank_range_toEuclideanLin_eq_mulVecLin (schmidtCoeff v)

/-- An amplitude that factors through `r` product terms has Schmidt rank at
most `r`. -/
theorem schmidtRank_le_of_factorization {r : ℕ} {A : a → Fin r → ℂ}
    {B : b → Fin r → ℂ} (v : a × b → ℂ)
    (hv : ∀ x y, v (x, y) = ∑ k, A x k * B y k) :
    schmidtRank v ≤ r := by
  rw [schmidtRank_eq_rank]
  let Am : Matrix a (Fin r) ℂ := Matrix.of A
  let Bm : Matrix b (Fin r) ℂ := Matrix.of B
  have hM : schmidtCoeff v = Bm * Matrix.transpose Am := by
    ext y x
    simp only [schmidtCoeff, Matrix.mul_apply, Matrix.transpose_apply, Am, Bm,
      Matrix.of_apply]
    rw [hv x y]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hM]
  calc
    (Bm * Matrix.transpose Am).rank ≤ Bm.rank := Matrix.rank_mul_le_left Bm _
    _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width Bm
    _ = r := by simp

/-- **Schmidt decomposition.**  Every amplitude of Schmidt rank `r` admits a
factorization through `Fin r` whose right vectors are orthonormal. -/
theorem exists_schmidt_factorization (v : a × b → ℂ) :
    ∃ (A : a → Fin (schmidtRank v) → ℂ) (B : b → Fin (schmidtRank v) → ℂ),
      (∀ x y, v (x, y) = ∑ k, A x k * B y k) ∧
      (∀ k l, ∑ y, B y k * star (B y l) = if k = l then (1 : ℂ) else 0) := by
  classical
  let M := schmidtCoeff v
  let V : Submodule ℂ (EuclideanSpace ℂ b) := LinearMap.range M.toEuclideanLin
  let bV : OrthonormalBasis (Fin (schmidtRank v)) ℂ V := stdOrthonormalBasis ℂ V
  let Bval : Fin (schmidtRank v) → EuclideanSpace ℂ b := fun k => (bV k : EuclideanSpace ℂ b)
  let B : b → Fin (schmidtRank v) → ℂ := fun y k => Bval k y
  have hmem : ∀ x : a,
      (WithLp.toLp 2 (fun y : b => v (x, y)) : EuclideanSpace ℂ b) ∈ V := by
    intro x
    refine ⟨WithLp.toLp 2 (Pi.single x (1 : ℂ)), ?_⟩
    ext y
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      schmidtCoeff, M]
  let A : a → Fin (schmidtRank v) → ℂ := fun x k =>
    bV.repr ⟨WithLp.toLp 2 (fun y : b => v (x, y)), hmem x⟩ k
  refine ⟨A, B, ?_, ?_⟩
  · intro x y
    let z : V := ⟨WithLp.toLp 2 (fun y : b => v (x, y)), hmem x⟩
    have hsum := congrArg (fun w : V => ((w : EuclideanSpace ℂ b)) y) (bV.sum_repr z)
    have hsum' : (∑ k, A x k * B y k) = v (x, y) := by
      simpa [A, B, Bval, z, Finset.sum_apply] using hsum
    exact hsum'.symm
  · intro k l
    have hinner : ⟪Bval l, Bval k⟫_ℂ = if k = l then (1 : ℂ) else 0 := by
      have h := bV.inner_eq_ite l k
      have h' : ⟪Bval l, Bval k⟫_ℂ = if l = k then (1 : ℂ) else 0 := h
      rw [h']
      by_cases hkl : k = l
      · subst hkl; simp
      · have hlk : l ≠ k := fun h => hkl h.symm
        simp [hkl, hlk]
    calc
      ∑ y, B y k * star (B y l)
          = ∑ y, ⟪Bval l y, Bval k y⟫_ℂ := by
            apply Finset.sum_congr rfl
            intro y _
            simp [B, inner]
      _ = ⟪Bval l, Bval k⟫_ℂ :=
            (PiLp.inner_apply (𝕜 := ℂ) (ι := b) (f := fun _ : b => ℂ)
              (Bval l) (Bval k)).symm
      _ = if k = l then (1 : ℂ) else 0 := hinner

end Factorization

section TensorProduct

/-- Pointwise tensor product of bipartite amplitudes, with the left and right
registers regrouped as `(a × c) × (b × d)`. -/
def tensorAmplitude {a b c d : Type} (v : a × b → ℂ) (w : c × d → ℂ) :
    Prod (Prod a c) (Prod b d) → ℂ :=
  fun x => v (x.1.1, x.2.1) * w (x.1.2, x.2.2)

/-- The Schmidt rank of a tensor product of amplitudes is at most the product of
the Schmidt ranks. -/
theorem schmidtRank_tensorAmplitude_le {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (v : a × b → ℂ) (w : c × d → ℂ) :
    schmidtRank (tensorAmplitude v w) ≤ schmidtRank v * schmidtRank w := by
  classical
  obtain ⟨Av, Bv, hfv, _⟩ := exists_schmidt_factorization v
  obtain ⟨Aw, Bw, hfw, _⟩ := exists_schmidt_factorization w
  let e := finProdFinEquiv (m := schmidtRank v) (n := schmidtRank w)
  let A : Prod a c → Fin (schmidtRank v * schmidtRank w) → ℂ :=
    fun x k => (Av x.1 (e.symm k).1) * (Aw x.2 (e.symm k).2)
  let B : Prod b d → Fin (schmidtRank v * schmidtRank w) → ℂ :=
    fun y k => (Bv y.1 (e.symm k).1) * (Bw y.2 (e.symm k).2)
  apply schmidtRank_le_of_factorization (tensorAmplitude v w) (A := A) (B := B)
  intro x y
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  calc
    tensorAmplitude v w ((x1, x2), (y1, y2))
        = (∑ k, Av x1 k * Bv y1 k) * (∑ l, Aw x2 l * Bw y2 l) := by
            simp [tensorAmplitude, hfv, hfw]
    _ = ∑ kl : Fin (schmidtRank v) × Fin (schmidtRank w),
          ((Av x1 kl.1 * Aw x2 kl.2) * (Bv y1 kl.1 * Bw y2 kl.2)) := by
            rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
            apply Finset.sum_congr rfl
            intro k _
            apply Finset.sum_congr rfl
            intro l _
            ring
    _ = ∑ k : Fin (schmidtRank v * schmidtRank w), A (x1, x2) k * B (y1, y2) k := by
            exact Fintype.sum_equiv e
              (fun kl : Fin (schmidtRank v) × Fin (schmidtRank w) =>
                (Av x1 kl.1 * Aw x2 kl.2) * (Bv y1 kl.1 * Bw y2 kl.2))
              (fun k => A (x1, x2) k * B (y1, y2) k)
              (fun kl => by
                change (Av x1 kl.1 * Aw x2 kl.2) * (Bv y1 kl.1 * Bw y2 kl.2) =
                  (Av x1 (e.symm (e kl)).1 * Aw x2 (e.symm (e kl)).2) *
                    (Bv y1 (e.symm (e kl)).1 * Bw y2 (e.symm (e kl)).2)
                rw [e.symm_apply_apply])

/-- Reorder the four registers of a product state as `(a × c) × (b × d)`. -/
def swapFactorsEquiv (a b c d : Type) :
    Prod (Prod a b) (Prod c d) ≃ Prod (Prod a c) (Prod b d) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun y := ((y.1.1, y.2.1), (y.1.2, y.2.2))
  left_inv x := by rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
  right_inv y := by rcases y with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

/-- Product of bipartite states, with Alice holding `a × c` and Bob `b × d`. -/
def bipartiteProd {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (ρ : State (Prod a b)) (τ : State (Prod c d)) : State (Prod (Prod a c) (Prod b d)) :=
  (ρ.prod τ).reindex (swapFactorsEquiv a b c d)

/-- Tensor products multiply Schmidt-class bounds. -/
theorem bipartiteProd_schmidtClass {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {D E : ℕ} {ρ : State (Prod a b)} {τ : State (Prod c d)}
    (hρ : SchmidtClass D ρ.matrix) (hτ : SchmidtClass E τ.matrix) :
    SchmidtClass (D * E) (bipartiteProd ρ τ).matrix := by
  classical
  obtain ⟨m, c, v, hc, hv, hρeq⟩ := hρ
  obtain ⟨m', d, w, hd, hw, hτeq⟩ := hτ
  let e := finProdFinEquiv (m := m) (n := m')
  refine ⟨m * m', fun k => c (e.symm k).1 * d (e.symm k).2,
    fun k => tensorAmplitude (v (e.symm k).1) (w (e.symm k).2), ?_, ?_, ?_⟩
  · intro k
    exact mul_nonneg (hc _) (hd _)
  · intro k
    exact (schmidtRank_tensorAmplitude_le _ _).trans
      (Nat.mul_le_mul (hv _) (hw _))
  · ext x y
    rcases x with ⟨⟨xa, xc⟩, ⟨yb, yd⟩⟩
    rcases y with ⟨⟨xa', xc'⟩, ⟨yb', yd'⟩⟩
    have hL : (bipartiteProd ρ τ).matrix ((xa, xc), (yb, yd)) ((xa', xc'), (yb', yd')) =
        ρ.matrix (xa, yb) (xa', yb') * τ.matrix (xc, yd) (xc', yd') := by
      simp [bipartiteProd, State.reindex_matrix, Matrix.submatrix_apply, State.prod,
        Matrix.kronecker, Matrix.kroneckerMap_apply, swapFactorsEquiv]
    have hρ' : ρ.matrix (xa, yb) (xa', yb') =
        ∑ i : Fin m, (c i : ℂ) * (v i (xa, yb) * star (v i (xa', yb'))) := by
      rw [hρeq, Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [real_smul_cMatrix, Matrix.smul_apply, smul_eq_mul, rankOneMatrix_apply]
    have hτ' : τ.matrix (xc, yd) (xc', yd') =
        ∑ j : Fin m', (d j : ℂ) * (w j (xc, yd) * star (w j (xc', yd'))) := by
      rw [hτeq, Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [real_smul_cMatrix, Matrix.smul_apply, smul_eq_mul, rankOneMatrix_apply]
    have hR : (∑ k : Fin (m * m'),
        (c (e.symm k).1 * d (e.symm k).2) •
          rankOneMatrix (tensorAmplitude (v (e.symm k).1) (w (e.symm k).2)))
        ((xa, xc), (yb, yd)) ((xa', xc'), (yb', yd')) =
        ∑ k : Fin (m * m'),
          ((c (e.symm k).1 * d (e.symm k).2 : ℝ) : ℂ) *
            (tensorAmplitude (v (e.symm k).1) (w (e.symm k).2) ((xa, xc), (yb, yd)) *
              star (tensorAmplitude (v (e.symm k).1) (w (e.symm k).2)
                ((xa', xc'), (yb', yd')))) := by
      rw [Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [real_smul_cMatrix, Matrix.smul_apply, smul_eq_mul, rankOneMatrix_apply]
    have hterm : ∀ (i : Fin m) (j : Fin m'),
        ((c i : ℂ) * (v i (xa, yb) * star (v i (xa', yb')))) *
          ((d j : ℂ) * (w j (xc, yd) * star (w j (xc', yd')))) =
        ((c i * d j : ℝ) : ℂ) *
          (tensorAmplitude (v i) (w j) ((xa, xc), (yb, yd)) *
            star (tensorAmplitude (v i) (w j) ((xa', xc'), (yb', yd')))) := by
      intro i j
      simp only [tensorAmplitude, star_mul]
      push_cast
      ring
    rw [hL, hρ', hτ', Finset.sum_mul_sum, hR]
    let F : Fin m × Fin m' → ℂ := fun kl =>
      ((c kl.1 : ℂ) * (v kl.1 (xa, yb) * star (v kl.1 (xa', yb')))) *
        ((d kl.2 : ℂ) * (w kl.2 (xc, yd) * star (w kl.2 (xc', yd'))))
    let G : Fin (m * m') → ℂ := fun k =>
      ((c (e.symm k).1 * d (e.symm k).2 : ℝ) : ℂ) *
        (tensorAmplitude (v (e.symm k).1) (w (e.symm k).2) ((xa, xc), (yb, yd)) *
          star (tensorAmplitude (v (e.symm k).1) (w (e.symm k).2)
            ((xa', xc'), (yb', yd'))))
    have hdouble : (∑ i, ∑ j,
        ((c i : ℂ) * (v i (xa, yb) * star (v i (xa', yb')))) *
          ((d j : ℂ) * (w j (xc, yd) * star (w j (xc', yd'))))) =
        ∑ kl : Fin m × Fin m', F kl := by
      simpa [F] using (Fintype.sum_prod_type (f := F)).symm
    rw [hdouble]
    exact Fintype.sum_equiv e F G (fun kl => by
      dsimp [F, G]
      rw [e.symm_apply_apply]
      exact hterm kl.1 kl.2)

end TensorProduct

section Monotonicity

/-- The Schmidt number is monotone under every adaptive multi-round LOCC
realization. -/
theorem schmidtNumber_realization_applyState_le {a b c d : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (P : MultiRoundLOCC a b c d) (σ : State (Prod a b)) :
    schmidtNumber (P.realization.applyState σ) ≤ schmidtNumber σ := by
  rw [schmidtNumber_le_iff]
  exact MultiRoundLOCC.schmidtClass_realization (schmidtNumber σ) P (schmidtNumber_spec σ)

/-- Tensor products satisfy `SN(ρ ⊗ τ) ≤ SN ρ · SN τ`. -/
theorem schmidtNumber_bipartiteProd_le {a b c d : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (ρ : State (Prod a b)) (τ : State (Prod c d)) :
    schmidtNumber (bipartiteProd ρ τ) ≤ schmidtNumber ρ * schmidtNumber τ :=
  schmidtNumber_le_of_schmidtClass
    (bipartiteProd_schmidtClass (schmidtNumber_spec ρ) (schmidtNumber_spec τ))

/-- The `2^b`-qubit Bell-pair resource lies in Schmidt class `2^b`. -/
theorem bellResource_schmidtClass (budget : ℕ) :
    SchmidtClass (2 ^ budget) (bellResource budget).matrix := by
  apply posSemidef_mem_schmidtClass (bellResource budget).pos
  unfold BellHalf
  rw [tensorPower_card]
  simp

/-- **Bell-pair bound.**  Adjoining `b` Bell pairs multiplies the Schmidt number
by at most `2 ^ b`. -/
theorem schmidtNumber_bipartiteProd_bellResource_le {a b : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (σ : State (Prod a b)) (budget : ℕ) :
    schmidtNumber (bipartiteProd σ (bellResource budget)) ≤
      2 ^ budget * schmidtNumber σ := by
  have h := schmidtNumber_bipartiteProd_le σ (bellResource budget)
  have hbell := bellResource_schmidtClass budget
  have h' : schmidtNumber (bellResource budget) ≤ 2 ^ budget :=
    schmidtNumber_le_of_schmidtClass hbell
  calc
    schmidtNumber (bipartiteProd σ (bellResource budget))
        ≤ schmidtNumber σ * schmidtNumber (bellResource budget) := h
    _ ≤ schmidtNumber σ * 2 ^ budget :=
          Nat.mul_le_mul_left _ h'
    _ = 2 ^ budget * schmidtNumber σ := Nat.mul_comm _ _

/-- The physical Bell-resource append produces the bipartite product state. -/
theorem appendBellResource_applyState_eq_bipartiteProd {a b : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (σ : State (Prod a b)) (budget : ℕ) :
    (appendBellResource (a := a) (b := b) budget).applyState σ =
      bipartiteProd σ (bellResource budget) := by
  rw [appendBellResource_applyState]
  apply State.ext
  rfl

/-- **Bell-assisted LOCC bound.**  The effective channel of an adaptive protocol
with budget `b` maps a state into Schmidt class `2^b · SN(σ)`. -/
theorem schmidtNumber_effectiveChannel_applyState_le {a b : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (σ : State (Prod a b)) :
    schmidtNumber ((effectiveChannel budget P).applyState σ) ≤
      2 ^ budget * schmidtNumber σ := by
  have h1 : (effectiveChannel budget P).applyState σ =
      P.realization.applyState (bipartiteProd σ (bellResource budget)) := by
    rw [effectiveChannel, Channel.applyState_comp]
    congr 1
    exact appendBellResource_applyState_eq_bipartiteProd σ budget
  rw [h1]
  exact (schmidtNumber_realization_applyState_le P _).trans
    (schmidtNumber_bipartiteProd_bellResource_le σ budget)

end Monotonicity
