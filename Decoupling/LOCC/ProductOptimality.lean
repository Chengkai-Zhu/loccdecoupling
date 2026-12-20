import Decoupling.LOCC.EntanglementCost
import Decoupling.LOCC.ResourceMonotonicity
import QIT.Util.TensorPower
import QIT.Symmetry.TensorPowerSplit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Product optimality of the entanglement cost

This module formalizes Corollary `cor:po` of the paper: for any state
`ω_XY` with `X = A₁ B₁` and `Y = A₂ B₂`, regarded across the cut
`A₁ A₂ : B₁ B₂`,

  `E_C(ω_XY) ≥ E_C(ω_X ⊗ ω_Y)`.

The universal decoupling theorem `th:universal` (Eq. `eq:free`) is **not**
proved here.  It is stated as the explicit hypothesis `eqFree ρ`: constants
`K ∈ ℕ`, `C, c > 0` and, for every `n` and `1 ≤ h ≤ n`, a single adaptive
multi-round LOCC protocol with deterministic physical Bell cap `K * h` whose
worst-case extension error on `ρ^⊗n` is at most `C exp(-c h²/n)`.  The
hypothesis is used exactly at this strength (no one-way or non-adaptive
weakening).
-/

open scoped BigOperators ComplexOrder MatrixOrder ENNReal Topology

open Filter QIT

namespace Decoupling.LOCC

noncomputable section

/-- A thin wrapper around `Prod` decidability that keeps the instance term
small for deeply nested register types.  It unfolds definitionally to the
standard product instance. -/
private instance (priority := 2000) instDecEqProdFast {α β : Type}
    [DecidableEq α] [DecidableEq β] : DecidableEq (Prod α β) :=
  instDecidableEqProd

/-! ## Elementary matrix-map and channel identities -/

private theorem channel_eq_of_map_eq {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {R S : Channel a b} (h : R.map = S.map) : R = S := by
  cases R
  cases S
  cases h
  rfl

private theorem idChannel_map_eq_id {a : Type} [Fintype a] [DecidableEq a] :
    (Channel.idChannel a).map = LinearMap.id := by
  apply LinearMap.ext
  intro X
  simp [Channel.idChannel, MatrixMap.ofKraus]

private theorem idChannel_map_comp_self {a : Type} [Fintype a] [DecidableEq a] :
    (Channel.idChannel a).map.comp (Channel.idChannel a).map =
      (Channel.idChannel a).map := by
  rw [idChannel_map_eq_id]
  rfl

private theorem reindex_map_apply {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (e : a ≃ b) (X : CMatrix a) :
    (Channel.reindex e).map X = X.submatrix e.symm e.symm := by
  ext i j
  have hmap : ((Channel.reindex e).map X) i j =
      ((ReferenceIsometry.ofEquiv e).matrix * X *
        Matrix.conjTranspose (ReferenceIsometry.ofEquiv e).matrix) i j :=
    congrFun (congrFun (MatrixMap.ofReferenceIsometry_apply
      (ReferenceIsometry.ofEquiv e) X) i) j
  refine hmap.trans ?_
  show (∑ y : a, (∑ x : a, (if i = e x then (1 : ℂ) else 0) * X x y) *
      (starRingEnd ℂ) (if j = e y then 1 else 0)) = X (e.symm i) (e.symm j)
  rw [Finset.sum_eq_single (e.symm j)]
  · rw [Finset.sum_eq_single (e.symm i)]
    · simp
    · intro x _ hx
      have hne : i ≠ e x := by
        intro hi
        apply hx
        simp [hi]
      simp [hne]
    · simp
  · intro x _ hx
    have hne : j ≠ e x := by
      intro hj
      apply hx
      simp [hj]
    simp [hne]
  · simp

private theorem reindex_map_single {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (e : a ≃ b) (i j : a) :
    (Channel.reindex e).map (Matrix.single i j (1 : ℂ)) =
      Matrix.single (e i) (e j) (1 : ℂ) := by
  rw [reindex_map_apply]
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.single_apply]
  have hx : i = e.symm x ↔ e i = x := by
    constructor
    · intro h
      rw [h, e.apply_symm_apply]
    · intro h
      apply e.injective
      rw [e.apply_symm_apply, h]
  have hy : j = e.symm y ↔ e j = y := by
    constructor
    · intro h
      rw [h, e.apply_symm_apply]
    · intro h
      apply e.injective
      rw [e.apply_symm_apply, h]
  simp only [hx, hy]

private theorem idChannel_map_single {a : Type} [Fintype a] [DecidableEq a] (i j : a) :
    (Channel.idChannel a).map (Matrix.single i j (1 : ℂ)) = Matrix.single i j (1 : ℂ) := by
  rw [idChannel_map_eq_id]
  rfl

private theorem reindex_symm_comp_map {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (e : a ≃ b) :
    (Channel.reindex e.symm).map.comp (Channel.reindex e).map =
      (Channel.idChannel a).map := by
  apply LinearMap.ext
  intro X
  rw [LinearMap.comp_apply, reindex_map_apply, reindex_map_apply,
    idChannel_map_eq_id]
  change (X.submatrix e.symm e.symm).submatrix e e = X
  ext i j
  simp [Matrix.submatrix_apply]

private theorem reindex_comp_map {a b c : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] (e : a ≃ b) (f : b ≃ c) :
    (Channel.reindex f).map.comp (Channel.reindex e).map =
      (Channel.reindex (e.trans f)).map := by
  apply LinearMap.ext
  intro X
  rw [LinearMap.comp_apply, reindex_map_apply, reindex_map_apply, reindex_map_apply]
  ext i j
  simp [Matrix.submatrix_apply]

private theorem prodCongr_refl_symm {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (e : a ≃ b) (F : Type) :
    (Equiv.prodCongr e (Equiv.refl F)).symm =
      Equiv.prodCongr e.symm (Equiv.refl F) := by
  ext x <;> rfl

private theorem idChannel_map_eq_reindex_refl {a : Type} [Fintype a] [DecidableEq a] :
    (Channel.idChannel a).map = (Channel.reindex (Equiv.refl a)).map := by
  apply LinearMap.ext
  intro X
  rw [idChannel_map_eq_id, reindex_map_apply]
  change X = X.submatrix (Equiv.refl a).symm (Equiv.refl a).symm
  ext i j
  rfl

private theorem reindex_prod_map {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (e : a ≃ c) (f : b ≃ d) :
    MatrixMap.kron (Channel.reindex e).map (Channel.reindex f).map =
      (Channel.reindex (Equiv.prodCongr e f)).map := by
  apply LinearMap.ext
  intro X
  rw [MatrixMap.map_eq_sum_single
    (MatrixMap.kron (Channel.reindex e).map (Channel.reindex f).map) X]
  rw [MatrixMap.map_eq_sum_single (Channel.reindex (Equiv.prodCongr e f)).map X]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun i' _ => ?_
  rcases i with ⟨i1, i2⟩
  rcases i' with ⟨i1', i2'⟩
  congr 1
  conv_lhs =>
    rw [single_prod_eq_kronecker_single i1 i1' i2 i2', MatrixMap.kron_apply_kronecker,
      reindex_map_single e i1 i1', reindex_map_single f i2 i2']
  rw [reindex_map_single (Equiv.prodCongr e f) (i1, i2) (i1', i2')]
  change Matrix.kronecker (Matrix.single (e i1) (e i1') (1 : ℂ))
      (Matrix.single (f i2) (f i2') (1 : ℂ)) =
    Matrix.single (e i1, f i2) (e i1', f i2') (1 : ℂ)
  rw [single_prod_eq_kronecker_single (e i1) (e i1') (f i2) (f i2')]

private theorem idChannel_prod_map {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] :
    (Channel.idChannel (Prod a b)).map =
      MatrixMap.kron (Channel.idChannel a).map (Channel.idChannel b).map := by
  rw [idChannel_map_eq_reindex_refl (a := Prod a b),
    idChannel_map_eq_reindex_refl (a := a),
    idChannel_map_eq_reindex_refl (a := b),
    reindex_prod_map (Equiv.refl a) (Equiv.refl b)]
  apply LinearMap.ext
  intro X
  rw [reindex_map_apply, reindex_map_apply]
  ext i j
  simp [Matrix.submatrix_apply, Equiv.prodCongr]

private theorem kron_add_left {A A' C C' : Type}
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']
    (Φ Γ : MatrixMap A A') (Ψ : MatrixMap C C') :
    MatrixMap.kron (Φ + Γ) Ψ = MatrixMap.kron Φ Ψ + MatrixMap.kron Γ Ψ := by
  apply LinearMap.ext
  intro X
  ext i j
  simp only [MatrixMap.kron, LinearMap.add_apply, Matrix.add_apply]
  show (∑ jc : C, ∑ jc' : C, ∑ ia : A, ∑ ia' : A,
      X (ia, jc) (ia', jc') * (Φ (Matrix.single ia ia' 1) i.1 j.1 +
        Γ (Matrix.single ia ia' 1) i.1 j.1) *
        Ψ (Matrix.single jc jc' 1) i.2 j.2) =
    ((∑ jc : C, ∑ jc' : C, ∑ ia : A, ∑ ia' : A,
        X (ia, jc) (ia', jc') * Φ (Matrix.single ia ia' 1) i.1 j.1 *
          Ψ (Matrix.single jc jc' 1) i.2 j.2) +
    (∑ jc : C, ∑ jc' : C, ∑ ia : A, ∑ ia' : A,
        X (ia, jc) (ia', jc') * Γ (Matrix.single ia ia' 1) i.1 j.1 *
          Ψ (Matrix.single jc jc' 1) i.2 j.2))
  simp only [mul_add, add_mul, Finset.sum_add_distrib]

private theorem kron_sum_left {A A' C C' I : Type}
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C'] [Fintype I]
    (Φ : I → MatrixMap A A') (Ψ : MatrixMap C C') :
    MatrixMap.kron (∑ i, Φ i) Ψ = ∑ i, MatrixMap.kron (Φ i) Ψ := by
  classical
  have hsum : ∀ s : Finset I,
      MatrixMap.kron (∑ i ∈ s, Φ i) Ψ = ∑ i ∈ s, MatrixMap.kron (Φ i) Ψ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        apply LinearMap.ext
        intro X
        ext i j
        simp [MatrixMap.kron]
        rfl
    | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        rw [kron_add_left, ih]
  simpa using hsum Finset.univ

private theorem kron_comp_maps {α β γ δ η θ : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    [Fintype η] [DecidableEq η] [Fintype θ] [DecidableEq θ]
    (Φ₁ : MatrixMap α β) (Ψ₁ : MatrixMap γ δ)
    (Φ₂ : MatrixMap η α) (Ψ₂ : MatrixMap θ γ) :
    (MatrixMap.kron Φ₁ Ψ₁).comp (MatrixMap.kron Φ₂ Ψ₂) =
      MatrixMap.kron (Φ₁.comp Φ₂) (Ψ₁.comp Ψ₂) := by
  apply LinearMap.ext
  intro X
  exact MatrixMap.kron_comp_apply_general Φ₁ Ψ₁ Φ₂ Ψ₂ X

private theorem kron_comp_id_right_map {α β γ F : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype F] [DecidableEq F]
    (A : MatrixMap β γ) (B : MatrixMap α β) :
    MatrixMap.kron (A.comp B) (Channel.idChannel F).map =
      (MatrixMap.kron A (Channel.idChannel F).map).comp
        (MatrixMap.kron B (Channel.idChannel F).map) := by
  rw [kron_comp_maps A (Channel.idChannel F).map B (Channel.idChannel F).map,
    idChannel_map_eq_id]
  simp

private theorem kron_comp_id_left_map {A C C' D : Type}
    [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    [Fintype C'] [DecidableEq C'] [Fintype D] [DecidableEq D]
    (Ψ₁ : MatrixMap C C') (Ψ₂ : MatrixMap D C) :
    MatrixMap.kron (Channel.idChannel A).map (Ψ₁.comp Ψ₂) =
      (MatrixMap.kron (Channel.idChannel A).map Ψ₁).comp
        (MatrixMap.kron (Channel.idChannel A).map Ψ₂) := by
  rw [kron_comp_maps (Channel.idChannel A).map Ψ₁ (Channel.idChannel A).map Ψ₂,
    idChannel_map_eq_id]
  simp

private theorem regroupRef_kron_single
    {A A' B B' R : Type}
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    [Fintype R] [DecidableEq R]
    (PhiA : MatrixMap A A') (PhiB : MatrixMap B B')
    (i j : Prod (Prod A R) B) :
    (Channel.reindex (loccReferenceRegroupEquiv A' B' R)).map
        (MatrixMap.kron (MatrixMap.kron PhiA PhiB) (Channel.idChannel R).map
          ((Channel.reindex (loccReferenceRegroupEquiv A B R).symm).map
            (Matrix.single i j (1 : ℂ)))) =
      MatrixMap.kron (MatrixMap.kron PhiA (Channel.idChannel R).map) PhiB
        (Matrix.single i j (1 : ℂ)) := by
  rw [reindex_map_single]
  rw [show Matrix.single
      ((loccReferenceRegroupEquiv A B R).symm i)
      ((loccReferenceRegroupEquiv A B R).symm j) (1 : ℂ) =
        Matrix.kronecker
          (Matrix.single (i.1.1, i.2) (j.1.1, j.2) (1 : ℂ))
          (Matrix.single i.1.2 j.1.2 (1 : ℂ)) by
      simpa [loccReferenceRegroupEquiv] using
        (single_prod_eq_kronecker_single
          (i.1.1, i.2) (j.1.1, j.2) i.1.2 j.1.2)]
  rw [MatrixMap.kron_apply_kronecker]
  rw [show Matrix.single (i.1.1, i.2) (j.1.1, j.2) (1 : ℂ) =
        Matrix.kronecker
          (Matrix.single i.1.1 j.1.1 (1 : ℂ))
          (Matrix.single i.2 j.2 (1 : ℂ)) by
      exact single_prod_eq_kronecker_single _ _ _ _]
  rw [MatrixMap.kron_apply_kronecker]
  rw [show Matrix.single i j (1 : ℂ) =
        Matrix.kronecker
          (Matrix.single i.1 j.1 (1 : ℂ))
          (Matrix.single i.2 j.2 (1 : ℂ)) by
      exact single_prod_eq_kronecker_single _ _ _ _]
  rw [MatrixMap.kron_apply_kronecker]
  rw [show Matrix.single i.1 j.1 (1 : ℂ) =
        Matrix.kronecker
          (Matrix.single i.1.1 j.1.1 (1 : ℂ))
          (Matrix.single i.1.2 j.1.2 (1 : ℂ)) by
      exact single_prod_eq_kronecker_single _ _ _ _]
  rw [MatrixMap.kron_apply_kronecker, reindex_map_apply]
  ext k l
  simp [loccReferenceRegroupEquiv, Matrix.kronecker,
    mul_assoc, mul_comm, mul_left_comm]

/-- The three-factor regrouping identity for carrying a register on Alice's
side: `((a × d), b) ↔ ((a, b), d)`. -/
private theorem regroupRef_kron_map
    {A A' B B' R : Type}
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    [Fintype R] [DecidableEq R]
    (PhiA : MatrixMap A A') (PhiB : MatrixMap B B') :
    (Channel.reindex (loccReferenceRegroupEquiv A' B' R)).map.comp
        ((MatrixMap.kron (MatrixMap.kron PhiA PhiB) (Channel.idChannel R).map).comp
          (Channel.reindex (loccReferenceRegroupEquiv A B R).symm).map) =
      MatrixMap.kron (MatrixMap.kron PhiA (Channel.idChannel R).map) PhiB := by
  apply LinearMap.ext
  intro X
  rw [MatrixMap.map_eq_sum_single
    ((Channel.reindex (loccReferenceRegroupEquiv A' B' R)).map.comp
      ((MatrixMap.kron (MatrixMap.kron PhiA PhiB) (Channel.idChannel R).map).comp
        (Channel.reindex (loccReferenceRegroupEquiv A B R).symm).map)) X]
  rw [MatrixMap.map_eq_sum_single
    (MatrixMap.kron (MatrixMap.kron PhiA (Channel.idChannel R).map) PhiB) X]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simpa [LinearMap.comp_apply] using regroupRef_kron_single PhiA PhiB i j

/-- Inverse (commuted) form of `regroupRef_kron_map`. -/
private theorem regroupRef_kron_map_symm
    {A A' B B' R : Type}
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    [Fintype R] [DecidableEq R]
    (PhiA : MatrixMap A A') (PhiB : MatrixMap B B') :
    (Channel.reindex (loccReferenceRegroupEquiv A' B' R).symm).map.comp
        (MatrixMap.kron (MatrixMap.kron PhiA (Channel.idChannel R).map) PhiB) =
      (MatrixMap.kron (MatrixMap.kron PhiA PhiB) (Channel.idChannel R).map).comp
        (Channel.reindex (loccReferenceRegroupEquiv A B R).symm).map := by
  apply LinearMap.ext
  intro X
  simp only [LinearMap.comp_apply]
  have h := LinearMap.congr_fun (regroupRef_kron_map PhiA PhiB) X
  simp only [LinearMap.comp_apply] at h
  have hstep : ((Channel.reindex (loccReferenceRegroupEquiv A' B' R).symm).map)
      ((MatrixMap.kron (MatrixMap.kron PhiA (Channel.idChannel R).map) PhiB) X)
      = ((Channel.reindex (loccReferenceRegroupEquiv A' B' R).symm).map)
        (((Channel.reindex (loccReferenceRegroupEquiv A' B' R)).map)
          ((MatrixMap.kron (MatrixMap.kron PhiA PhiB) (Channel.idChannel R).map)
            (((Channel.reindex (loccReferenceRegroupEquiv A B R).symm).map) X))) :=
    congrArg (fun Y => ((Channel.reindex (loccReferenceRegroupEquiv A' B' R).symm).map) Y)
      h.symm
  refine hstep.trans ?_
  have hcomp := LinearMap.congr_fun
    (reindex_symm_comp_map (loccReferenceRegroupEquiv A' B' R))
    ((MatrixMap.kron (MatrixMap.kron PhiA PhiB) (Channel.idChannel R).map)
      (((Channel.reindex (loccReferenceRegroupEquiv A B R).symm).map) X))
  simp only [LinearMap.comp_apply] at hcomp
  refine hcomp.trans ?_
  rw [idChannel_map_eq_id]
  rfl

private theorem regroupB_kron_single
    {A A' B B' R : Type}
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    [Fintype R] [DecidableEq R]
    (PhiA : MatrixMap A A') (PhiB : MatrixMap B B')
    (i j : Prod A (Prod B R)) :
    (Channel.reindex (Equiv.prodAssoc A' B' R)).map
        (MatrixMap.kron (MatrixMap.kron PhiA PhiB) (Channel.idChannel R).map
          ((Channel.reindex (Equiv.prodAssoc A B R).symm).map
            (Matrix.single i j (1 : ℂ)))) =
      MatrixMap.kron PhiA (MatrixMap.kron PhiB (Channel.idChannel R).map)
        (Matrix.single i j (1 : ℂ)) := by
  rw [reindex_map_single]
  rw [show Matrix.single
      ((Equiv.prodAssoc A B R).symm i)
      ((Equiv.prodAssoc A B R).symm j) (1 : ℂ) =
        Matrix.kronecker
          (Matrix.single (i.1, i.2.1) (j.1, j.2.1) (1 : ℂ))
          (Matrix.single i.2.2 j.2.2 (1 : ℂ)) by
      simpa [Equiv.prodAssoc] using
        (single_prod_eq_kronecker_single
          (i.1, i.2.1) (j.1, j.2.1) i.2.2 j.2.2)]
  rw [MatrixMap.kron_apply_kronecker]
  rw [show Matrix.single (i.1, i.2.1) (j.1, j.2.1) (1 : ℂ) =
        Matrix.kronecker
          (Matrix.single i.1 j.1 (1 : ℂ))
          (Matrix.single i.2.1 j.2.1 (1 : ℂ)) by
      exact single_prod_eq_kronecker_single _ _ _ _]
  rw [MatrixMap.kron_apply_kronecker, idChannel_map_single]
  rw [show Matrix.single i j (1 : ℂ) =
        Matrix.kronecker
          (Matrix.single i.1 j.1 (1 : ℂ))
          (Matrix.single i.2 j.2 (1 : ℂ)) by
      exact single_prod_eq_kronecker_single _ _ _ _]
  rw [MatrixMap.kron_apply_kronecker]
  rw [show Matrix.single i.2 j.2 (1 : ℂ) =
        Matrix.kronecker
          (Matrix.single i.2.1 j.2.1 (1 : ℂ))
          (Matrix.single i.2.2 j.2.2 (1 : ℂ)) by
      exact single_prod_eq_kronecker_single _ _ _ _]
  rw [MatrixMap.kron_apply_kronecker, idChannel_map_single, reindex_map_apply]
  ext k l
  simp [Equiv.prodAssoc, Matrix.kronecker,
    mul_comm, mul_left_comm]

private theorem regroupB_kron_map
    {A A' B B' R : Type}
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    [Fintype R] [DecidableEq R]
    (PhiA : MatrixMap A A') (PhiB : MatrixMap B B') :
    (Channel.reindex (Equiv.prodAssoc A' B' R)).map.comp
        ((MatrixMap.kron (MatrixMap.kron PhiA PhiB) (Channel.idChannel R).map).comp
          (Channel.reindex (Equiv.prodAssoc A B R).symm).map) =
      MatrixMap.kron PhiA (MatrixMap.kron PhiB (Channel.idChannel R).map) := by
  apply LinearMap.ext
  intro X
  rw [MatrixMap.map_eq_sum_single
    ((Channel.reindex (Equiv.prodAssoc A' B' R)).map.comp
      ((MatrixMap.kron (MatrixMap.kron PhiA PhiB) (Channel.idChannel R).map).comp
        (Channel.reindex (Equiv.prodAssoc A B R).symm).map)) X]
  rw [MatrixMap.map_eq_sum_single
    (MatrixMap.kron PhiA (MatrixMap.kron PhiB (Channel.idChannel R).map)) X]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simpa [LinearMap.comp_apply] using regroupB_kron_single PhiA PhiB i j

private theorem regroupB_kron_map_symm
    {A A' B B' R : Type}
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    [Fintype R] [DecidableEq R]
    (PhiA : MatrixMap A A') (PhiB : MatrixMap B B') :
    (Channel.reindex (Equiv.prodAssoc A' B' R).symm).map.comp
        (MatrixMap.kron PhiA (MatrixMap.kron PhiB (Channel.idChannel R).map)) =
      (MatrixMap.kron (MatrixMap.kron PhiA PhiB) (Channel.idChannel R).map).comp
        (Channel.reindex (Equiv.prodAssoc A B R).symm).map := by
  apply LinearMap.ext
  intro X
  simp only [LinearMap.comp_apply]
  have h := LinearMap.congr_fun (regroupB_kron_map PhiA PhiB) X
  simp only [LinearMap.comp_apply] at h
  have hstep : ((Channel.reindex (Equiv.prodAssoc A' B' R).symm).map)
      ((MatrixMap.kron PhiA (MatrixMap.kron PhiB (Channel.idChannel R).map)) X)
      = ((Channel.reindex (Equiv.prodAssoc A' B' R).symm).map)
        (((Channel.reindex (Equiv.prodAssoc A' B' R)).map)
          ((MatrixMap.kron (MatrixMap.kron PhiA PhiB) (Channel.idChannel R).map)
            (((Channel.reindex (Equiv.prodAssoc A B R).symm).map) X))) :=
    congrArg (fun Y => ((Channel.reindex (Equiv.prodAssoc A' B' R).symm).map) Y)
      h.symm
  refine hstep.trans ?_
  have hcomp := LinearMap.congr_fun
    (reindex_symm_comp_map (Equiv.prodAssoc A' B' R))
    ((MatrixMap.kron (MatrixMap.kron PhiA PhiB) (Channel.idChannel R).map)
      (((Channel.reindex (Equiv.prodAssoc A B R).symm).map) X))
  simp only [LinearMap.comp_apply] at hcomp
  refine hcomp.trans ?_
  rw [idChannel_map_eq_id]
  rfl

/-! ## Lifting a protocol by carried registers -/

/-- Carry an extra register `E` on Alice's side through a protocol. -/
private def liftAlice {a b c d : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (E : Type) [Fintype E] [DecidableEq E]
    (P : MultiRoundLOCC a b c d) : MultiRoundLOCC (Prod a E) b (Prod c E) d := by
  induction P with
  | terminal Φ Ψ => exact .terminal (Φ.prod (Channel.idChannel E)) Ψ
  | alice M cost next ih => exact .alice (M.prodIdRight (R := E)) cost ih
  | bob M cost next ih => exact .bob M cost ih

/-- Carry an extra register `F` on Bob's side through a protocol. -/
private def liftBob {a b c d : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (F : Type) [Fintype F] [DecidableEq F]
    (P : MultiRoundLOCC a b c d) : MultiRoundLOCC a (Prod b F) c (Prod d F) := by
  induction P with
  | terminal Φ Ψ => exact .terminal Φ (Ψ.prod (Channel.idChannel F))
  | alice M cost next ih => exact .alice M cost ih
  | bob M cost next ih => exact .bob (M.prodIdRight (R := F)) cost ih

private theorem liftAlice_alice_map {a b c d a' outcome : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype a'] [DecidableEq a'] [Fintype outcome]
    (E : Type) [Fintype E] [DecidableEq E]
    (M : FiniteInstrument a a' outcome) (cost : outcome → ℕ)
    (next : outcome → MultiRoundLOCC a' b c d)
    (ih : ∀ r : outcome,
      (liftAlice E (next r)).realization.map =
        (Channel.reindex (loccReferenceRegroupEquiv c d E)).map.comp
          ((MatrixMap.kron (next r).realization.map (Channel.idChannel E).map).comp
            (Channel.reindex (loccReferenceRegroupEquiv a' b E).symm).map)) :
    (liftAlice E (MultiRoundLOCC.alice M cost next)).realization.map =
      (Channel.reindex (loccReferenceRegroupEquiv c d E)).map.comp
        ((MatrixMap.kron
          (MultiRoundLOCC.alice M cost next).realization.map
          (Channel.idChannel E).map).comp
          (Channel.reindex (loccReferenceRegroupEquiv a b E).symm).map) := by
  have hL : (liftAlice E (MultiRoundLOCC.alice M cost next)).realization =
      instrumentChannel ((M.prodIdRight (R := E)).prodIdRight (R := b))
        (fun r => (liftAlice E (next r)).realization) := rfl
  have hR : (MultiRoundLOCC.alice M cost next).realization =
      instrumentChannel (M.prodIdRight (R := b))
        (fun r => (next r).realization) := rfl
  rw [hL, hR]
  apply LinearMap.ext
  intro X
  simp only [instrumentChannel, LinearMap.sum_apply, LinearMap.comp_apply,
    FiniteInstrument.prodIdRight_branch]
  have hsum : (MatrixMap.kron
      (∑ r : outcome, ((next r).realization.map).comp
        (MatrixMap.kron (M.branch r) (Channel.idChannel b).map))
      (Channel.idChannel E).map) =
      ∑ r : outcome, MatrixMap.kron
        (((next r).realization.map).comp
          (MatrixMap.kron (M.branch r) (Channel.idChannel b).map))
        (Channel.idChannel E).map := by
    rw [kron_sum_left]
  rw [hsum]
  simp only [LinearMap.sum_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ih r]
  simp only [LinearMap.comp_apply]
  congr 1
  have hcomm := LinearMap.congr_fun (regroupRef_kron_map_symm (R := E) (M.branch r)
      (Channel.idChannel b).map) X
  simp only [LinearMap.comp_apply] at hcomm
  rw [hcomm, MatrixMap.kron_comp_apply_general, idChannel_map_comp_self]

private theorem liftAlice_bob_map {a b b' c d outcome : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype b'] [DecidableEq b']
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype outcome]
    (E : Type) [Fintype E] [DecidableEq E]
    (M : FiniteInstrument b b' outcome) (cost : outcome → ℕ)
    (next : outcome → MultiRoundLOCC a b' c d)
    (ih : ∀ r : outcome,
      (liftAlice E (next r)).realization.map =
        (Channel.reindex (loccReferenceRegroupEquiv c d E)).map.comp
          ((MatrixMap.kron (next r).realization.map (Channel.idChannel E).map).comp
            (Channel.reindex (loccReferenceRegroupEquiv a b' E).symm).map)) :
    (liftAlice E (MultiRoundLOCC.bob M cost next)).realization.map =
      (Channel.reindex (loccReferenceRegroupEquiv c d E)).map.comp
        ((MatrixMap.kron
          (MultiRoundLOCC.bob M cost next).realization.map
          (Channel.idChannel E).map).comp
          (Channel.reindex (loccReferenceRegroupEquiv a b E).symm).map) := by
  have hL : (liftAlice E (MultiRoundLOCC.bob M cost next)).realization =
      instrumentChannel (prodIdLeft M (a := Prod a E))
        (fun r => (liftAlice E (next r)).realization) := rfl
  have hR : (MultiRoundLOCC.bob M cost next).realization =
      instrumentChannel (prodIdLeft M (a := a))
        (fun r => (next r).realization) := rfl
  rw [hL, hR]
  apply LinearMap.ext
  intro X
  simp only [instrumentChannel, LinearMap.sum_apply, LinearMap.comp_apply,
    prodIdLeft_branch]
  have hsum : (MatrixMap.kron
      (∑ r : outcome, ((next r).realization.map).comp
        (MatrixMap.kron (Channel.idChannel a).map (M.branch r)))
      (Channel.idChannel E).map) =
      ∑ r : outcome, MatrixMap.kron
        (((next r).realization.map).comp
          (MatrixMap.kron (Channel.idChannel a).map (M.branch r)))
        (Channel.idChannel E).map := by
    rw [kron_sum_left]
  rw [hsum]
  simp only [LinearMap.sum_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ih r]
  simp only [LinearMap.comp_apply]
  congr 1
  have hcomm := LinearMap.congr_fun
    (regroupRef_kron_map_symm (R := E) (Channel.idChannel a).map (M.branch r)) X
  simp only [LinearMap.comp_apply] at hcomm
  rw [← idChannel_prod_map] at hcomm
  rw [hcomm, MatrixMap.kron_comp_apply_general, idChannel_map_comp_self]

private theorem liftAlice_realization_map {a b c d : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (E : Type) [Fintype E] [DecidableEq E]
    (P : MultiRoundLOCC a b c d) :
    (liftAlice E P).realization.map =
      (Channel.reindex (loccReferenceRegroupEquiv c d E)).map.comp
        ((MatrixMap.kron P.realization.map (Channel.idChannel E).map).comp
          (Channel.reindex (loccReferenceRegroupEquiv a b E).symm).map) := by
  induction P with
  | terminal Φ Ψ =>
      rw [show liftAlice E (MultiRoundLOCC.terminal Φ Ψ) =
          MultiRoundLOCC.terminal (Φ.prod (Channel.idChannel E)) Ψ from rfl]
      have hL : (MultiRoundLOCC.terminal (Φ.prod (Channel.idChannel E)) Ψ).realization =
          (Φ.prod (Channel.idChannel E)).prod Ψ := rfl
      have hR : (MultiRoundLOCC.terminal Φ Ψ).realization = Φ.prod Ψ := rfl
      rw [hL, hR]
      exact (regroupRef_kron_map Φ.map Ψ.map).symm
  | alice M cost next ih =>
      exact liftAlice_alice_map E M cost next ih
  | bob M cost next ih =>
      exact liftAlice_bob_map E M cost next ih

private theorem liftBob_alice_map {a a' b c d outcome : Type}
    [Fintype a] [DecidableEq a] [Fintype a'] [DecidableEq a']
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] [Fintype outcome]
    (F : Type) [Fintype F] [DecidableEq F]
    (M : FiniteInstrument a a' outcome) (cost : outcome → ℕ)
    (next : outcome → MultiRoundLOCC a' b c d)
    (ih : ∀ r : outcome,
      (liftBob F (next r)).realization.map =
        (Channel.reindex (Equiv.prodAssoc c d F)).map.comp
          ((MatrixMap.kron (next r).realization.map (Channel.idChannel F).map).comp
            (Channel.reindex (Equiv.prodAssoc a' b F).symm).map)) :
    (liftBob F (MultiRoundLOCC.alice M cost next)).realization.map =
      (Channel.reindex (Equiv.prodAssoc c d F)).map.comp
        ((MatrixMap.kron
          (MultiRoundLOCC.alice M cost next).realization.map
          (Channel.idChannel F).map).comp
          (Channel.reindex (Equiv.prodAssoc a b F).symm).map) := by
  have hL : (liftBob F (MultiRoundLOCC.alice M cost next)).realization =
      instrumentChannel (M.prodIdRight (R := Prod b F))
        (fun r => (liftBob F (next r)).realization) := rfl
  have hR : (MultiRoundLOCC.alice M cost next).realization =
      instrumentChannel (M.prodIdRight (R := b))
        (fun r => (next r).realization) := rfl
  rw [hL, hR]
  apply LinearMap.ext
  intro X
  simp only [instrumentChannel, LinearMap.sum_apply, LinearMap.comp_apply,
    FiniteInstrument.prodIdRight_branch]
  have hsum : (MatrixMap.kron
      (∑ r : outcome, ((next r).realization.map).comp
        (MatrixMap.kron (M.branch r) (Channel.idChannel b).map))
      (Channel.idChannel F).map) =
      ∑ r : outcome, MatrixMap.kron
        (((next r).realization.map).comp
          (MatrixMap.kron (M.branch r) (Channel.idChannel b).map))
        (Channel.idChannel F).map := by
    rw [kron_sum_left]
  rw [hsum]
  simp only [LinearMap.sum_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ih r]
  simp only [LinearMap.comp_apply]
  congr 1
  have hcomm := LinearMap.congr_fun
    (regroupB_kron_map_symm (R := F) (M.branch r) (Channel.idChannel b).map) X
  simp only [LinearMap.comp_apply] at hcomm
  rw [← idChannel_prod_map] at hcomm
  rw [hcomm, MatrixMap.kron_comp_apply_general, idChannel_map_comp_self]

private theorem liftBob_bob_map {a b b' c d outcome : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype b'] [DecidableEq b']
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype outcome]
    (F : Type) [Fintype F] [DecidableEq F]
    (M : FiniteInstrument b b' outcome) (cost : outcome → ℕ)
    (next : outcome → MultiRoundLOCC a b' c d)
    (ih : ∀ r : outcome,
      (liftBob F (next r)).realization.map =
        (Channel.reindex (Equiv.prodAssoc c d F)).map.comp
          ((MatrixMap.kron (next r).realization.map (Channel.idChannel F).map).comp
            (Channel.reindex (Equiv.prodAssoc a b' F).symm).map)) :
    (liftBob F (MultiRoundLOCC.bob M cost next)).realization.map =
      (Channel.reindex (Equiv.prodAssoc c d F)).map.comp
        ((MatrixMap.kron
          (MultiRoundLOCC.bob M cost next).realization.map
          (Channel.idChannel F).map).comp
          (Channel.reindex (Equiv.prodAssoc a b F).symm).map) := by
  have hL : (liftBob F (MultiRoundLOCC.bob M cost next)).realization =
      instrumentChannel (prodIdLeft (M.prodIdRight (R := F)) (a := a))
        (fun r => (liftBob F (next r)).realization) := rfl
  have hR : (MultiRoundLOCC.bob M cost next).realization =
      instrumentChannel (prodIdLeft M (a := a))
        (fun r => (next r).realization) := rfl
  rw [hL, hR]
  apply LinearMap.ext
  intro X
  simp only [instrumentChannel, LinearMap.sum_apply, LinearMap.comp_apply,
    prodIdLeft_branch, FiniteInstrument.prodIdRight_branch]
  have hsum : (MatrixMap.kron
      (∑ r : outcome, ((next r).realization.map).comp
        (MatrixMap.kron (Channel.idChannel a).map (M.branch r)))
      (Channel.idChannel F).map) =
      ∑ r : outcome, MatrixMap.kron
        (((next r).realization.map).comp
          (MatrixMap.kron (Channel.idChannel a).map (M.branch r)))
        (Channel.idChannel F).map := by
    rw [kron_sum_left]
  rw [hsum]
  simp only [LinearMap.sum_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ih r]
  simp only [LinearMap.comp_apply]
  congr 1
  have hcomm := LinearMap.congr_fun
    (regroupB_kron_map_symm (R := F) (Channel.idChannel a).map (M.branch r)) X
  simp only [LinearMap.comp_apply] at hcomm
  rw [hcomm, MatrixMap.kron_comp_apply_general, idChannel_map_comp_self]

private theorem liftBob_realization_map {a b c d : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (F : Type) [Fintype F] [DecidableEq F]
    (P : MultiRoundLOCC a b c d) :
    (liftBob F P).realization.map =
      (Channel.reindex (Equiv.prodAssoc c d F)).map.comp
        ((MatrixMap.kron P.realization.map (Channel.idChannel F).map).comp
          (Channel.reindex (Equiv.prodAssoc a b F).symm).map) := by
  induction P with
  | terminal Φ Ψ =>
      rw [show liftBob F (MultiRoundLOCC.terminal Φ Ψ) =
          MultiRoundLOCC.terminal Φ (Ψ.prod (Channel.idChannel F)) from rfl]
      have hL : (MultiRoundLOCC.terminal Φ (Ψ.prod (Channel.idChannel F))).realization =
          Φ.prod (Ψ.prod (Channel.idChannel F)) := rfl
      have hR : (MultiRoundLOCC.terminal Φ Ψ).realization = Φ.prod Ψ := rfl
      rw [hL, hR]
      exact (regroupB_kron_map Φ.map Ψ.map).symm
  | alice M cost next ih =>
      exact liftBob_alice_map F M cost next ih
  | bob M cost next ih =>
      exact liftBob_bob_map F M cost next ih


/-! ## Sequential composition of protocols and full register lifting -/

private def seqProtocol {a b c d c' d' : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype c'] [DecidableEq c'] [Fintype d'] [DecidableEq d']
    (P : MultiRoundLOCC a b c d) (Q : MultiRoundLOCC c d c' d') :
    MultiRoundLOCC a b c' d' := by
  induction P with
  | terminal Φ Ψ => exact (Q.prependAlice Φ).prependBob Ψ
  | alice M cost next ih => exact .alice M cost (fun r => ih r Q)
  | bob M cost next ih => exact .bob M cost (fun r => ih r Q)

private theorem kron_id_comp_maps {a b c d : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : MatrixMap a c) (Ψ : MatrixMap b d) :
    (MatrixMap.kron Φ (Channel.idChannel d).map).comp
      (MatrixMap.kron (Channel.idChannel a).map Ψ) =
    MatrixMap.kron Φ Ψ := by
  rw [kron_comp_maps Φ (Channel.idChannel d).map (Channel.idChannel a).map Ψ,
    idChannel_map_eq_id, idChannel_map_eq_id]
  simp only [LinearMap.comp_id, LinearMap.id_comp]

private theorem seqProtocol_terminal_map {a b c d c' d' : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype c'] [DecidableEq c'] [Fintype d'] [DecidableEq d']
    (Φ : Channel a c) (Ψ : Channel b d) (Q : MultiRoundLOCC c d c' d') :
    (seqProtocol (MultiRoundLOCC.terminal Φ Ψ) Q).realization.map =
      Q.realization.map.comp (MatrixMap.kron Φ.map Ψ.map) := by
  rw [show seqProtocol (MultiRoundLOCC.terminal Φ Ψ) Q =
      (Q.prependAlice Φ).prependBob Ψ from rfl]
  rw [MultiRoundLOCC.prependBob_realization_map,
    MultiRoundLOCC.prependAlice_realization_map]
  change (Q.realization.map.comp (MatrixMap.kron Φ.map (Channel.idChannel d).map)).comp
      (MatrixMap.kron (Channel.idChannel a).map Ψ.map) =
    Q.realization.map.comp (MatrixMap.kron Φ.map Ψ.map)
  rw [LinearMap.comp_assoc, kron_id_comp_maps Φ.map Ψ.map]

private theorem seqProtocol_realization_map {a b c d c' d' : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype c'] [DecidableEq c'] [Fintype d'] [DecidableEq d']
    (P : MultiRoundLOCC a b c d) (Q : MultiRoundLOCC c d c' d') :
    (seqProtocol P Q).realization.map = Q.realization.map.comp P.realization.map := by
  induction P with
  | terminal Φ Ψ => exact seqProtocol_terminal_map Φ Ψ Q
  | alice M cost next ih =>
      have hL : (seqProtocol (MultiRoundLOCC.alice M cost next) Q).realization =
          instrumentChannel M.prodIdRight
            (fun r => (seqProtocol (next r) Q).realization) := rfl
      have hR : (MultiRoundLOCC.alice M cost next).realization =
          instrumentChannel M.prodIdRight (fun r => (next r).realization) := rfl
      rw [hL, hR]
      apply LinearMap.ext
      intro X
      simp only [instrumentChannel, LinearMap.sum_apply, LinearMap.comp_apply,
        FiniteInstrument.prodIdRight_branch]
      simp_rw [fun r => ih r Q]
      simp only [LinearMap.comp_apply]
      rw [map_sum]
  | bob M cost next ih =>
      have hL : (seqProtocol (MultiRoundLOCC.bob M cost next) Q).realization =
          instrumentChannel (prodIdLeft M)
            (fun r => (seqProtocol (next r) Q).realization) := rfl
      have hR : (MultiRoundLOCC.bob M cost next).realization =
          instrumentChannel (prodIdLeft M) (fun r => (next r).realization) := rfl
      rw [hL, hR]
      apply LinearMap.ext
      intro X
      simp only [instrumentChannel, LinearMap.sum_apply, LinearMap.comp_apply,
        prodIdLeft_branch]
      simp_rw [fun r => ih r Q]
      simp only [LinearMap.comp_apply]
      rw [map_sum]

private theorem kron_triple_comp_id_map {α β γ δ F : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    [Fintype F] [DecidableEq F]
    (A : MatrixMap β γ) (B : MatrixMap α β) (C : MatrixMap δ α) :
    MatrixMap.kron (A.comp (B.comp C)) (Channel.idChannel F).map =
      (MatrixMap.kron A (Channel.idChannel F).map).comp
        ((MatrixMap.kron B (Channel.idChannel F).map).comp
          (MatrixMap.kron C (Channel.idChannel F).map)) := by
  rw [← LinearMap.comp_assoc,
    kron_comp_id_right_map (F := F) (A.comp B) C,
    kron_comp_id_right_map (F := F) A B, LinearMap.comp_assoc]

private def liftInEquiv (a b E F : Type) :
    Prod (Prod (Prod a b) E) F ≃ Prod (Prod a E) (Prod b F) :=
  (Equiv.prodCongr (loccReferenceRegroupEquiv a b E) (Equiv.refl F)).trans
    (Equiv.prodAssoc (Prod a E) b F)

private def liftOutEquiv (c d E F : Type) :
    Prod (Prod (Prod c d) E) F ≃ Prod (Prod c E) (Prod d F) :=
  (Equiv.prodCongr (loccReferenceRegroupEquiv c d E) (Equiv.refl F)).trans
    (Equiv.prodAssoc (Prod c E) d F)

private def liftBoth {a b c d : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (E F : Type) [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    (P : MultiRoundLOCC a b c d) :
    MultiRoundLOCC (Prod a E) (Prod b F) (Prod c E) (Prod d F) :=
  liftBob F (liftAlice E P)

private theorem liftBoth_realization_map {a b c d : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (E F : Type) [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    (P : MultiRoundLOCC a b c d) :
    (liftBoth E F P).realization.map =
      (Channel.reindex (liftOutEquiv c d E F)).map.comp
        ((MatrixMap.kron
          (MatrixMap.kron P.realization.map (Channel.idChannel E).map)
          (Channel.idChannel F).map).comp
          (Channel.reindex (liftInEquiv a b E F).symm).map) := by
  rw [liftBoth, liftBob_realization_map F (liftAlice E P),
    liftAlice_realization_map E P]
  have hRout : MatrixMap.kron
      (Channel.reindex (loccReferenceRegroupEquiv c d E)).map
      (Channel.idChannel F).map =
      (Channel.reindex (Equiv.prodCongr (loccReferenceRegroupEquiv c d E)
        (Equiv.refl F))).map := by
    rw [idChannel_map_eq_reindex_refl (a := F)]
    exact reindex_prod_map _ _
  have hRin : MatrixMap.kron
      (Channel.reindex (loccReferenceRegroupEquiv a b E).symm).map
      (Channel.idChannel F).map =
      (Channel.reindex (Equiv.prodCongr (loccReferenceRegroupEquiv a b E)
        (Equiv.refl F)).symm).map := by
    rw [idChannel_map_eq_reindex_refl (a := F),
      prodCongr_refl_symm (loccReferenceRegroupEquiv a b E) F]
    exact reindex_prod_map _ _
  rw [kron_triple_comp_id_map (F := F)
    ((Channel.reindex (loccReferenceRegroupEquiv c d E)).map)
    ((MatrixMap.kron P.realization.map (Channel.idChannel E).map))
    ((Channel.reindex (loccReferenceRegroupEquiv a b E).symm).map)]
  rw [hRout, hRin]
  have hout : (Channel.reindex (Equiv.prodAssoc (Prod c E) d F)).map.comp
      (Channel.reindex (Equiv.prodCongr (loccReferenceRegroupEquiv c d E)
        (Equiv.refl F))).map =
      (Channel.reindex (liftOutEquiv c d E F)).map := by
    rw [reindex_comp_map]
    rfl
  have hin : (Channel.reindex (Equiv.prodCongr (loccReferenceRegroupEquiv a b E)
        (Equiv.refl F)).symm).map.comp
      (Channel.reindex (Equiv.prodAssoc (Prod a E) b F).symm).map =
      (Channel.reindex (liftInEquiv a b E F).symm).map := by
    rw [reindex_comp_map]
    congr 1
  simp only [LinearMap.comp_assoc]
  rw [show (Channel.reindex (Equiv.prodAssoc (Prod c E) d F)).map.comp
      ((Channel.reindex (Equiv.prodCongr (loccReferenceRegroupEquiv c d E)
        (Equiv.refl F))).map.comp
        ((MatrixMap.kron (MatrixMap.kron P.realization.map (Channel.idChannel E).map)
          (Channel.idChannel F).map).comp
          ((Channel.reindex (Equiv.prodCongr (loccReferenceRegroupEquiv a b E)
            (Equiv.refl F)).symm).map.comp
            (Channel.reindex (Equiv.prodAssoc (Prod a E) b F).symm).map))) =
    ((Channel.reindex (Equiv.prodAssoc (Prod c E) d F)).map.comp
      (Channel.reindex (Equiv.prodCongr (loccReferenceRegroupEquiv c d E)
        (Equiv.refl F))).map).comp
      ((MatrixMap.kron (MatrixMap.kron P.realization.map (Channel.idChannel E).map)
        (Channel.idChannel F).map).comp
        ((Channel.reindex (Equiv.prodCongr (loccReferenceRegroupEquiv a b E)
          (Equiv.refl F)).symm).map.comp
          (Channel.reindex (Equiv.prodAssoc (Prod a E) b F).symm).map)) from by
    simp only [LinearMap.comp_assoc]]
  rw [hout, hin]

/-! ## State transport and tensor-power coordinates -/

private theorem state_reindex_trans {α β γ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (ρ : State α) (e : α ≃ β) (f : β ≃ γ) :
    (ρ.reindex e).reindex f = ρ.reindex (e.trans f) := by
  apply State.ext
  ext i j
  simp [State.reindex_matrix, Matrix.submatrix_apply]

private theorem state_reindex_eq_of {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) {ρ σ : State α}
    (h : ρ.reindex e = σ.reindex e) : ρ = σ := by
  apply State.ext
  ext i j
  have := congrArg (fun τ : State β => τ.matrix (e i) (e j)) h
  simpa [State.reindex_matrix, Matrix.submatrix_apply] using this

private theorem state_reindex_symm {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (ρ : State α) (e : α ≃ β) :
    (ρ.reindex e).reindex e.symm = ρ := by
  apply State.ext
  ext i j
  simp [State.reindex_matrix, Matrix.submatrix_apply]

private theorem state_prod_reindex {α α' β β' : Type}
    [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α']
    [Fintype β] [DecidableEq β] [Fintype β'] [DecidableEq β']
    (ρ : State α) (σ : State β) (e : α ≃ α') (f : β ≃ β') :
    (ρ.prod σ).reindex (Equiv.prodCongr e f) = (ρ.reindex e).prod (σ.reindex f) := by
  apply State.ext
  ext i j
  rcases i with ⟨i1, i2⟩
  rcases j with ⟨j1, j2⟩
  simp [State.prod, State.reindex_matrix, Matrix.kronecker, Matrix.kroneckerMap_apply]

private theorem marginalB_reindex_prodCongr {α α' β β' : Type}
    [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α']
    [Fintype β] [DecidableEq β] [Fintype β'] [DecidableEq β']
    (ρ : State (Prod α β)) (e : α ≃ α') (f : β ≃ β') :
    (ρ.reindex (Equiv.prodCongr e f)).marginalB = (ρ.marginalB).reindex f := by
  apply State.ext
  ext i j
  simp only [State.marginalB, partialTraceA, State.reindex_matrix, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp e.symm (fun a => ρ.matrix (a, f.symm i) (a, f.symm j))]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rfl

private theorem tensorPower_matrix_eq_tensorPowMatrix {α : Type}
    [Fintype α] [DecidableEq α] (ρ : State α) (n : ℕ) :
    (ρ.tensorPower n).matrix = TensorPower.tensorPowMatrix ρ.matrix n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Matrix.kronecker ρ.matrix (ρ.tensorPower n).matrix =
        Matrix.kronecker ρ.matrix (TensorPower.tensorPowMatrix ρ.matrix n)
      rw [ih]

private theorem tensorPowerBipartite_pi_matrix {α β : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ : State (Prod α β)) (n : ℕ)
    (x x' : Fin n → α) (y y' : Fin n → β) :
    ((ρ.tensorPowerBipartite n).reindex
      (Equiv.prodCongr (tensorPowerEquiv (a := α) n) (tensorPowerEquiv (a := β) n))).matrix
        (x, y) (x', y') =
      ∏ i : Fin n, ρ.matrix (x i, y i) (x' i, y' i) := by
  rw [State.reindex_matrix, State.tensorPowerBipartite_matrix,
    tensorPower_matrix_eq_tensorPowMatrix]
  have h := congrFun (congrFun
    (TensorPower.matReindex_tensorPowerProdEquiv_tensorPowMatrix ρ.matrix n) (x, y)) (x', y')
  rw [TensorPower.tensorPowMatrixPair_apply, QIT.WireFam.matReindex_apply,
    QIT.WireFam.matReindex_apply] at h
  exact h

private def piPairEquiv (α β : Type) (n : ℕ) :
    Prod (Fin n → α) (Fin n → β) ≃ (Fin n → Prod α β) where
  toFun t i := (t.1 i, t.2 i)
  invFun f := (fun i => (f i).1, fun i => (f i).2)
  left_inv t := by
    rcases t with ⟨t1, t2⟩
    exact Prod.ext (funext fun i => rfl) (funext fun i => rfl)
  right_inv f := by
    funext i
    exact Prod.mk.eta

private theorem sum_pi_prod {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {n : ℕ} (g : Fin n → Prod α β → ℂ) :
    (∑ t : Prod (Fin n → α) (Fin n → β), ∏ i : Fin n, g i (t.1 i, t.2 i))
      = ∏ i : Fin n, ∑ p : Prod α β, g i p := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (piPairEquiv α β n)
    (fun t : Prod (Fin n → α) (Fin n → β) => ∏ i : Fin n, g i (t.1 i, t.2 i))
    (fun f : Fin n → Prod α β => ∏ i : Fin n, g i (f i))
    (fun t => rfl)

def productOptimalityCutEquiv (a₁ b₁ a₂ b₂ : Type) :
    Prod (Prod a₁ b₁) (Prod a₂ b₂) ≃ Prod (Prod a₁ a₂) (Prod b₁ b₂) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun y := ((y.1.1, y.2.1), (y.1.2, y.2.2))
  left_inv x := by rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
  right_inv y := by rcases y with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

def productOptimalityRefEquiv (a₁ b₁ a₂ b₂ : Type) (n : ℕ) :
    Prod (TensorPower (Prod a₁ a₂) n) (TensorPower (Prod b₁ b₂) n) ≃
      Prod (Prod (TensorPower a₂ n) (TensorPower b₂ n))
        (Prod (TensorPower a₁ n) (TensorPower b₁ n)) where
  toFun x :=
    (((tensorPowerProdEquiv a₁ a₂ n x.1).2, (tensorPowerProdEquiv b₁ b₂ n x.2).2),
      ((tensorPowerProdEquiv a₁ a₂ n x.1).1, (tensorPowerProdEquiv b₁ b₂ n x.2).1))
  invFun y :=
    ((tensorPowerProdEquiv a₁ a₂ n).symm (y.2.1, y.1.1),
      (tensorPowerProdEquiv b₁ b₂ n).symm (y.2.2, y.1.2))
  left_inv x := by
    rcases x with ⟨u, v⟩
    simp
  right_inv y := by
    rcases y with ⟨⟨ya, yb⟩, ⟨xa, xb⟩⟩
    simp

private def piCutEquiv (a₁ b₁ a₂ b₂ : Type) (n : ℕ) :
    Prod (Fin n → Prod a₁ a₂) (Fin n → Prod b₁ b₂) ≃
      Prod (Prod (Fin n → a₂) (Fin n → b₂))
        (Prod (Fin n → a₁) (Fin n → b₁)) where
  toFun x :=
    (((fun i => (x.1 i).2), (fun i => (x.2 i).2)),
      ((fun i => (x.1 i).1), (fun i => (x.2 i).1)))
  invFun y :=
    ((fun i => (y.2.1 i, y.1.1 i)), (fun i => (y.2.2 i, y.1.2 i)))
  left_inv x := by
    rcases x with ⟨x1, x2⟩
    refine Prod.ext (funext fun i => Prod.mk.eta) (funext fun i => Prod.mk.eta)
  right_inv y := by
    rcases y with ⟨⟨y1a, y2a⟩, ⟨y1b, y2b⟩⟩
    rfl

private theorem prodCongr_apply_pair {α β γ δ : Type} (e : α ≃ γ) (f : β ≃ δ)
    (x : α) (y : β) :
    Equiv.prodCongr e f (x, y) = (e x, f y) := rfl

private theorem piCutEquiv_symm_apply (a₁ b₁ a₂ b₂ : Type) (n : ℕ)
    (y : Prod (Fin n → a₂) (Fin n → b₂)) (x : Prod (Fin n → a₁) (Fin n → b₁)) :
    (piCutEquiv a₁ b₁ a₂ b₂ n).symm (y, x) =
      ((fun i : Fin n => (x.1 i, y.1 i)), (fun i : Fin n => (x.2 i, y.2 i))) := rfl

private theorem productOptimalityRefEquiv_trans_pi {a₁ b₁ a₂ b₂ : Type}
    [Fintype a₁] [DecidableEq a₁] [Fintype b₁] [DecidableEq b₁]
    [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂] (n : ℕ) :
    (productOptimalityRefEquiv a₁ b₁ a₂ b₂ n).trans
        (Equiv.prodCongr
          (Equiv.prodCongr (tensorPowerEquiv (a := a₂) n) (tensorPowerEquiv (a := b₂) n))
          (Equiv.prodCongr (tensorPowerEquiv (a := a₁) n) (tensorPowerEquiv (a := b₁) n))) =
      (Equiv.prodCongr (tensorPowerEquiv (a := Prod a₁ a₂) n)
        (tensorPowerEquiv (a := Prod b₁ b₂) n)).trans (piCutEquiv a₁ b₁ a₂ b₂ n) := by
  apply Equiv.ext
  rintro ⟨u, v⟩
  change (((tensorPowerEquiv (a := a₂) n) ((tensorPowerProdEquiv a₁ a₂ n u).2),
        (tensorPowerEquiv (a := b₂) n) ((tensorPowerProdEquiv b₁ b₂ n v).2)),
      ((tensorPowerEquiv (a := a₁) n) ((tensorPowerProdEquiv a₁ a₂ n u).1),
        (tensorPowerEquiv (a := b₁) n) ((tensorPowerProdEquiv b₁ b₂ n v).1)))
    =
    (((fun i => (tensorPowerEquiv (a := Prod a₁ a₂) n u i).2),
        (fun i => (tensorPowerEquiv (a := Prod b₁ b₂) n v i).2)),
      ((fun i => (tensorPowerEquiv (a := Prod a₁ a₂) n u i).1),
        (fun i => (tensorPowerEquiv (a := Prod b₁ b₂) n v i).1)))
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · funext i
    exact TensorPower.tensorPowerProdEquiv_snd (a := a₁) (b := a₂) n u i
  · funext i
    exact TensorPower.tensorPowerProdEquiv_snd (a := b₁) (b := b₂) n v i
  · funext i
    exact TensorPower.tensorPowerProdEquiv_fst (a := a₁) (b := a₂) n u i
  · funext i
    exact TensorPower.tensorPowerProdEquiv_fst (a := b₁) (b := b₂) n v i

private theorem cut_tensor_pi_entry
    {a₁ b₁ a₂ b₂ : Type}
    [Fintype a₁] [DecidableEq a₁] [Fintype b₁] [DecidableEq b₁]
    [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂]
    (ω : State (Prod (Prod a₁ b₁) (Prod a₂ b₂))) (n : ℕ)
    (x x' : Prod (Fin n → a₁) (Fin n → b₁))
    (y y' : Prod (Fin n → a₂) (Fin n → b₂)) :
    ((((ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)).tensorPowerBipartite n).reindex
        (productOptimalityRefEquiv a₁ b₁ a₂ b₂ n)).reindex
        (Equiv.prodCongr
          (Equiv.prodCongr (tensorPowerEquiv (a := a₂) n) (tensorPowerEquiv (a := b₂) n))
          (Equiv.prodCongr (tensorPowerEquiv (a := a₁) n) (tensorPowerEquiv (a := b₁) n)))).matrix
      (y, x) (y', x') =
    ∏ i : Fin n, ω.matrix ((x.1 i, x.2 i), (y.1 i, y.2 i))
      ((x'.1 i, x'.2 i), (y'.1 i, y'.2 i)) := by
  have hre : (((ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)).tensorPowerBipartite n).reindex
        (productOptimalityRefEquiv a₁ b₁ a₂ b₂ n)).reindex
        (Equiv.prodCongr
          (Equiv.prodCongr (tensorPowerEquiv (a := a₂) n) (tensorPowerEquiv (a := b₂) n))
          (Equiv.prodCongr (tensorPowerEquiv (a := a₁) n) (tensorPowerEquiv (a := b₁) n))) =
      (((ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)).tensorPowerBipartite n).reindex
        (Equiv.prodCongr (tensorPowerEquiv (a := Prod a₁ a₂) n)
          (tensorPowerEquiv (a := Prod b₁ b₂) n))).reindex (piCutEquiv a₁ b₁ a₂ b₂ n) := by
    rw [state_reindex_trans, state_reindex_trans, productOptimalityRefEquiv_trans_pi]
  rw [hre, State.reindex_matrix, Matrix.submatrix_apply,
    piCutEquiv_symm_apply, piCutEquiv_symm_apply]
  rw [tensorPowerBipartite_pi_matrix (ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)) n
    (fun i : Fin n => (x.1 i, y.1 i)) (fun i : Fin n => (x'.1 i, y'.1 i))
    (fun i : Fin n => (x.2 i, y.2 i)) (fun i : Fin n => (x'.2 i, y'.2 i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [State.reindex_matrix, Matrix.submatrix_apply]
  rw [show (productOptimalityCutEquiv a₁ b₁ a₂ b₂).symm ((x.1 i, y.1 i), (x.2 i, y.2 i)) =
      ((x.1 i, x.2 i), (y.1 i, y.2 i)) from rfl,
    show (productOptimalityCutEquiv a₁ b₁ a₂ b₂).symm ((x'.1 i, y'.1 i), (x'.2 i, y'.2 i)) =
      ((x'.1 i, x'.2 i), (y'.1 i, y'.2 i)) from rfl]

private theorem cut_tensor_reindex_marginalB
    {a₁ b₁ a₂ b₂ : Type}
    [Fintype a₁] [DecidableEq a₁] [Fintype b₁] [DecidableEq b₁]
    [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂]
    (ω : State (Prod (Prod a₁ b₁) (Prod a₂ b₂))) (n : ℕ) :
    (((ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)).tensorPowerBipartite n).reindex
        (productOptimalityRefEquiv a₁ b₁ a₂ b₂ n)).marginalB =
      ω.marginalA.tensorPowerBipartite n := by
  let toPiR : Prod (TensorPower a₂ n) (TensorPower b₂ n) ≃
      Prod (Fin n → a₂) (Fin n → b₂) :=
    Equiv.prodCongr (tensorPowerEquiv (a := a₂) n) (tensorPowerEquiv (a := b₂) n)
  let toPiX : Prod (TensorPower a₁ n) (TensorPower b₁ n) ≃
      Prod (Fin n → a₁) (Fin n → b₁) :=
    Equiv.prodCongr (tensorPowerEquiv (a := a₁) n) (tensorPowerEquiv (a := b₁) n)
  apply state_reindex_eq_of toPiX
  have hmarg := marginalB_reindex_prodCongr
    (((ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)).tensorPowerBipartite n).reindex
      (productOptimalityRefEquiv a₁ b₁ a₂ b₂ n)) toPiR toPiX
  rw [← hmarg]
  apply State.ext
  ext i j
  rcases i with ⟨xa, xb⟩
  rcases j with ⟨xa', xb'⟩
  trans (∑ y : Prod (Fin n → a₂) (Fin n → b₂),
      ∏ i : Fin n, ω.matrix ((xa i, xb i), (y.1 i, y.2 i))
        ((xa' i, xb' i), (y.1 i, y.2 i)))
  · change (∑ y : Prod (Fin n → a₂) (Fin n → b₂),
      ((((ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)).tensorPowerBipartite n).reindex
        (productOptimalityRefEquiv a₁ b₁ a₂ b₂ n)).reindex (Equiv.prodCongr toPiR toPiX)).matrix
          (y, (xa, xb)) (y, (xa', xb'))) = _
    refine Finset.sum_congr rfl fun y _ => ?_
    exact cut_tensor_pi_entry ω n (xa, xb) (xa', xb') y y
  · rw [show ((ω.marginalA.tensorPowerBipartite n).reindex toPiX).matrix (xa, xb) (xa', xb') =
        ∏ i : Fin n, ω.marginalA.matrix (xa i, xb i) (xa' i, xb' i) from
      tensorPowerBipartite_pi_matrix ω.marginalA n xa xa' xb xb']
    rw [sum_pi_prod (fun i (p : Prod a₂ b₂) =>
      ω.matrix ((xa i, xb i), p) ((xa' i, xb' i), p))]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [State.marginalA, partialTraceB]

private theorem cut_tensor_reindex_marginalA
    {a₁ b₁ a₂ b₂ : Type}
    [Fintype a₁] [DecidableEq a₁] [Fintype b₁] [DecidableEq b₁]
    [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂]
    (ω : State (Prod (Prod a₁ b₁) (Prod a₂ b₂))) (n : ℕ) :
    (((ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)).tensorPowerBipartite n).reindex
        (productOptimalityRefEquiv a₁ b₁ a₂ b₂ n)).marginalA =
      ω.marginalB.tensorPowerBipartite n := by
  let toPiR : Prod (TensorPower a₂ n) (TensorPower b₂ n) ≃
      Prod (Fin n → a₂) (Fin n → b₂) :=
    Equiv.prodCongr (tensorPowerEquiv (a := a₂) n) (tensorPowerEquiv (a := b₂) n)
  let toPiX : Prod (TensorPower a₁ n) (TensorPower b₁ n) ≃
      Prod (Fin n → a₁) (Fin n → b₁) :=
    Equiv.prodCongr (tensorPowerEquiv (a := a₁) n) (tensorPowerEquiv (a := b₁) n)
  apply state_reindex_eq_of toPiR
  have hmarg := State.marginalA_reindex_prodCongr
    (((ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)).tensorPowerBipartite n).reindex
      (productOptimalityRefEquiv a₁ b₁ a₂ b₂ n)) toPiR toPiX
  rw [← hmarg]
  apply State.ext
  ext i j
  rcases i with ⟨ya, yb⟩
  rcases j with ⟨ya', yb'⟩
  trans (∑ x : Prod (Fin n → a₁) (Fin n → b₁),
      ∏ i : Fin n, ω.matrix ((x.1 i, x.2 i), (ya i, yb i))
        ((x.1 i, x.2 i), (ya' i, yb' i)))
  · change (∑ x : Prod (Fin n → a₁) (Fin n → b₁),
      ((((ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)).tensorPowerBipartite n).reindex
        (productOptimalityRefEquiv a₁ b₁ a₂ b₂ n)).reindex (Equiv.prodCongr toPiR toPiX)).matrix
          ((ya, yb), x) ((ya', yb'), x)) = _
    refine Finset.sum_congr rfl fun x _ => ?_
    exact cut_tensor_pi_entry ω n x x (ya, yb) (ya', yb')
  · rw [show ((ω.marginalB.tensorPowerBipartite n).reindex toPiR).matrix (ya, yb) (ya', yb') =
        ∏ i : Fin n, ω.marginalB.matrix (ya i, yb i) (ya' i, yb' i) from
      tensorPowerBipartite_pi_matrix ω.marginalB n ya ya' yb yb']
    rw [sum_pi_prod (fun i (p : Prod a₁ b₁) =>
      ω.matrix (p, (ya i, yb i)) (p, (ya' i, yb' i)))]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [State.marginalB, partialTraceA]

/-! ## Product-of-marginals identity across the cut -/

private theorem cut_product_tensor_reindex
    {a₁ b₁ a₂ b₂ : Type}
    [Fintype a₁] [DecidableEq a₁] [Fintype b₁] [DecidableEq b₁]
    [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂]
    (ω : State (Prod (Prod a₁ b₁) (Prod a₂ b₂))) (n : ℕ) :
    (((ω.marginalA.prod ω.marginalB).reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)).tensorPowerBipartite n).reindex
        (productOptimalityRefEquiv a₁ b₁ a₂ b₂ n) =
      (ω.marginalB.tensorPowerBipartite n).prod (ω.marginalA.tensorPowerBipartite n) := by
  let toPiR : Prod (TensorPower a₂ n) (TensorPower b₂ n) ≃
      Prod (Fin n → a₂) (Fin n → b₂) :=
    Equiv.prodCongr (tensorPowerEquiv (a := a₂) n) (tensorPowerEquiv (a := b₂) n)
  let toPiX : Prod (TensorPower a₁ n) (TensorPower b₁ n) ≃
      Prod (Fin n → a₁) (Fin n → b₁) :=
    Equiv.prodCongr (tensorPowerEquiv (a := a₁) n) (tensorPowerEquiv (a := b₁) n)
  apply state_reindex_eq_of (Equiv.prodCongr toPiR toPiX)
  have hR : ((ω.marginalB.tensorPowerBipartite n).prod (ω.marginalA.tensorPowerBipartite n)).reindex
      (Equiv.prodCongr toPiR toPiX) =
      ((ω.marginalB.tensorPowerBipartite n).reindex toPiR).prod
        ((ω.marginalA.tensorPowerBipartite n).reindex toPiX) :=
    state_prod_reindex _ _ toPiR toPiX
  rw [hR]
  apply State.ext
  ext i j
  rcases i with ⟨y, x⟩
  rcases j with ⟨y', x'⟩
  have hb : ((ω.marginalB.tensorPowerBipartite n).reindex toPiR).matrix y y' =
      ∏ i : Fin n, ω.marginalB.matrix (y.1 i, y.2 i) (y'.1 i, y'.2 i) :=
    tensorPowerBipartite_pi_matrix ω.marginalB n y.1 y'.1 y.2 y'.2
  have ha : ((ω.marginalA.tensorPowerBipartite n).reindex toPiX).matrix x x' =
      ∏ i : Fin n, ω.marginalA.matrix (x.1 i, x.2 i) (x'.1 i, x'.2 i) :=
    tensorPowerBipartite_pi_matrix ω.marginalA n x.1 x'.1 x.2 x'.2
  trans (∏ i : Fin n, (ω.marginalA.matrix (x.1 i, x.2 i) (x'.1 i, x'.2 i) *
      ω.marginalB.matrix (y.1 i, y.2 i) (y'.1 i, y'.2 i)))
  · have h1 := cut_tensor_pi_entry (ω.marginalA.prod ω.marginalB) n x x' y y'
    refine h1.trans ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [State.prod, Matrix.kronecker, Matrix.kronecker_apply]
  · simp only [State.prod, Matrix.kronecker, Matrix.kronecker_apply]
    rw [hb, ha, Finset.prod_mul_distrib, mul_comm]


/-! ## Eq. `eq:free` and the rate-above-cost lemma -/

/-- The paper's Eq. `eq:free` (Theorem `th:universal`) for a fixed state `ρ` on
`a × b`: constants `K ∈ ℕ` and `C, c > 0` together with, for every `n` and
`1 ≤ h ≤ n`, a single adaptive multi-round LOCC protocol with deterministic
physical Bell cap `K * h` whose worst-case extension error on `ρ^⊗n` is at most
`C exp(-c h² / n)`.  This is an explicit hypothesis; `th:universal` is not
proved here. -/
def eqFree {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) : Prop :=
  ∃ (K : ℕ) (C c : ℝ), 0 < C ∧ 0 < c ∧
    ∀ (n h : ℕ), 1 ≤ h → h ≤ n →
      ∃ P : MultiRoundLOCC
        (Prod (TensorPower a n) (BellHalf (K * h)))
        (Prod (TensorPower b n) (BellHalf (K * h)))
        (TensorPower a n) (TensorPower b n),
        protocolError (K * h) P (ρ.tensorPowerBipartite n)
          ≤ C * Real.exp (-c * (h : ℝ) ^ 2 / (n : ℝ))

/-- Every rate strictly above the entanglement cost is achievable. -/
theorem achievablePrepRate_of_lt_entanglementCost {a b : Type} [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] (ρ : State (Prod a b))
    {r : ℝ≥0∞} (hr : entanglementCost ρ < r) : achievablePrepRate ρ r := by
  by_contra h
  have hle : r ≤ entanglementCost ρ :=
    le_entanglementCost (ρ := ρ) (q := r) (fun q hq => by
      by_contra hqr
      exact h (achievablePrepRate_mono (le_of_lt (not_le.mp hqr)) hq))
  exact not_lt_of_ge hle hr

/-! ## Splitting the physical Bell resource -/

private theorem takeDropEquiv_pi (m k : ℕ) (x : BellHalf (m + k)) :
    Equiv.prodCongr (tensorPowerEquiv (a := Fin 2) m) (tensorPowerEquiv (a := Fin 2) k)
      (TensorPower.takeDropEquiv (Fin 2) m k x) =
    TensorPower.finTakeDropEquiv (Fin 2) m k
      (tensorPowerEquiv (a := Fin 2) (m + k) x) := by
  simp only [TensorPower.takeDropEquiv, Equiv.trans_apply]
  change (Equiv.prodCongr (tensorPowerEquiv (a := Fin 2) m) (tensorPowerEquiv (a := Fin 2) k))
    ((Equiv.prodCongr (tensorPowerEquiv (a := Fin 2) m) (tensorPowerEquiv (a := Fin 2) k)).symm
      (TensorPower.finTakeDropEquiv (Fin 2) m k
        (tensorPowerEquiv (a := Fin 2) (m + k) x))) = _
  rw [Equiv.apply_symm_apply]

private def bellPiSplit (m k : ℕ) :
    Prod (Fin (m + k) → Fin 2) (Fin (m + k) → Fin 2) ≃
      Prod (Prod (Fin m → Fin 2) (Fin m → Fin 2))
        (Prod (Fin k → Fin 2) (Fin k → Fin 2)) :=
  (Equiv.prodCongr (TensorPower.finTakeDropEquiv (Fin 2) m k)
      (TensorPower.finTakeDropEquiv (Fin 2) m k)).trans
    (productOptimalityCutEquiv (Fin m → Fin 2) (Fin k → Fin 2) (Fin m → Fin 2) (Fin k → Fin 2))

private theorem takeDrop_bell_equiv (m k : ℕ) :
    ((Equiv.prodCongr (TensorPower.takeDropEquiv (Fin 2) m k)
        (TensorPower.takeDropEquiv (Fin 2) m k)).trans
      (productOptimalityCutEquiv (BellHalf m) (BellHalf k) (BellHalf m) (BellHalf k))).trans
      (Equiv.prodCongr
        (Equiv.prodCongr (tensorPowerEquiv (a := Fin 2) m) (tensorPowerEquiv (a := Fin 2) m))
        (Equiv.prodCongr (tensorPowerEquiv (a := Fin 2) k) (tensorPowerEquiv (a := Fin 2) k))) =
    (Equiv.prodCongr (tensorPowerEquiv (a := Fin 2) (m + k))
        (tensorPowerEquiv (a := Fin 2) (m + k))).trans (bellPiSplit m k) := by
  apply Equiv.ext
  rintro ⟨u, v⟩
  have hu := takeDropEquiv_pi m k u
  have hv := takeDropEquiv_pi m k v
  simp only [Equiv.trans_apply, bellPiSplit, productOptimalityCutEquiv, prodCongr_apply_pair]
  rw [← hu, ← hv]
  rfl

private theorem bellPiSplit_symm_apply (m k : ℕ)
    (am bm : Fin m → Fin 2) (ak bk : Fin k → Fin 2) :
    (bellPiSplit m k).symm ((am, bm), (ak, bk)) =
      (fun i : Fin (m + k) => Fin.addCases (motive := fun _ => Fin 2)
          (fun i : Fin m => am i) (fun j : Fin k => ak j) i,
       fun i : Fin (m + k) => Fin.addCases (motive := fun _ => Fin 2)
          (fun i : Fin m => bm i) (fun j : Fin k => bk j) i) := by
  apply Prod.ext
  · funext i
    refine Fin.addCases (motive := fun i => _) (fun j => ?_) (fun j => ?_) i <;>
      simp [bellPiSplit, productOptimalityCutEquiv, TensorPower.finTakeDropEquiv]
  · funext i
    refine Fin.addCases (motive := fun i => _) (fun j => ?_) (fun j => ?_) i <;>
      simp [bellPiSplit, productOptimalityCutEquiv, TensorPower.finTakeDropEquiv]

private theorem bellResource_add_reindex (m k : ℕ) :
    (bellResource (m + k)).reindex
      ((Equiv.prodCongr (TensorPower.takeDropEquiv (Fin 2) m k)
        (TensorPower.takeDropEquiv (Fin 2) m k)).trans
        (productOptimalityCutEquiv (BellHalf m) (BellHalf k) (BellHalf m) (BellHalf k))) =
      (bellResource m).prod (bellResource k) := by
  let pv : (b : ℕ) → BellHalf b ≃ (Fin b → Fin 2) := fun b => tensorPowerEquiv (a := Fin 2) b
  let toPiZ : Prod (Prod (BellHalf m) (BellHalf m)) (Prod (BellHalf k) (BellHalf k)) ≃
      Prod (Prod (Fin m → Fin 2) (Fin m → Fin 2)) (Prod (Fin k → Fin 2) (Fin k → Fin 2)) :=
    Equiv.prodCongr (Equiv.prodCongr (pv m) (pv m)) (Equiv.prodCongr (pv k) (pv k))
  apply state_reindex_eq_of toPiZ
  rw [state_reindex_trans, takeDrop_bell_equiv m k]
  rw [state_prod_reindex (bellResource m) (bellResource k)
    (Equiv.prodCongr (pv m) (pv m)) (Equiv.prodCongr (pv k) (pv k))]
  apply State.ext
  ext i j
  rcases i with ⟨⟨am, bm⟩, ⟨ak, bk⟩⟩
  rcases j with ⟨⟨am', bm'⟩, ⟨ak', bk'⟩⟩
  change ((((bellResource (m + k)).reindex
      (Equiv.prodCongr (tensorPowerEquiv (a := Fin 2) (m + k))
        (tensorPowerEquiv (a := Fin 2) (m + k)))).reindex (bellPiSplit m k)).matrix
      ((am, bm), (ak, bk)) ((am', bm'), (ak', bk'))) =
    ((((bellResource m).reindex (Equiv.prodCongr (pv m) (pv m))).prod
      ((bellResource k).reindex (Equiv.prodCongr (pv k) (pv k)))).matrix
      ((am, bm), (ak, bk)) ((am', bm'), (ak', bk')))
  rw [State.reindex_matrix, Matrix.submatrix_apply]
  rw [bellPiSplit_symm_apply m k am bm ak bk,
    bellPiSplit_symm_apply m k am' bm' ak' bk']
  unfold bellResource
  rw [tensorPowerBipartite_pi_matrix (State.maximallyEntangled (Equiv.refl (Fin 2)))
    (m + k)
    (fun i : Fin (m + k) => Fin.addCases (motive := fun _ => Fin 2)
      (fun i : Fin m => am i) (fun j : Fin k => ak j) i)
    (fun i : Fin (m + k) => Fin.addCases (motive := fun _ => Fin 2)
      (fun i : Fin m => am' i) (fun j : Fin k => ak' j) i)
    (fun i : Fin (m + k) => Fin.addCases (motive := fun _ => Fin 2)
      (fun i : Fin m => bm i) (fun j : Fin k => bk j) i)
    (fun i : Fin (m + k) => Fin.addCases (motive := fun _ => Fin 2)
      (fun i : Fin m => bm' i) (fun j : Fin k => bk' j) i)]
  rw [Fin.prod_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  simp only [State.prod, Matrix.kronecker, Matrix.kroneckerMap_apply]
  rw [tensorPowerBipartite_pi_matrix (State.maximallyEntangled (Equiv.refl (Fin 2))) m
      am am' bm bm',
    tensorPowerBipartite_pi_matrix (State.maximallyEntangled (Equiv.refl (Fin 2))) k
      ak ak' bk bk']

/-! ## Explicit maps for the appended Bell resource -/

private theorem fqswAppendStateRight_map {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (τ : State β) (X : CMatrix α) :
    (fqswAppendStateRight (α := α) τ).map X = X.kronecker τ.matrix := by
  unfold fqswAppendStateRight
  change MatrixMap.kron (Channel.idChannel α).map
    (Channel.prepare (fun _ : PUnit => τ)).map
      ((Channel.reindex (fqswAppendRightUnitEquiv α)).map X) = _
  rw [reindex_map_apply]
  have hunit : X.submatrix (fqswAppendRightUnitEquiv α).symm
      (fqswAppendRightUnitEquiv α).symm = X.kronecker (1 : CMatrix PUnit) := by
    ext i j
    rcases i with ⟨x, ⟨⟩⟩
    rcases j with ⟨y, ⟨⟩⟩
    simp [fqswAppendRightUnitEquiv, Matrix.kronecker, Matrix.kroneckerMap_apply]
  rw [hunit]
  have hprep : (Channel.prepare (fun _ : PUnit => τ)).map (1 : CMatrix PUnit) = τ.matrix := by
    rw [Channel.prepare_map]
    simp
  rw [MatrixMap.kron_apply_kronecker, hprep, idChannel_map_eq_id]
  rfl

private theorem appendBellResource_map_apply {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ) (X : CMatrix (Prod a b)) :
    (appendBellResource (a := a) (b := b) budget).map X =
      (X.kronecker (bellResource budget).matrix).submatrix
        (resourceInputEquiv a b (BellHalf budget)).symm
        (resourceInputEquiv a b (BellHalf budget)).symm := by
  unfold appendBellResource
  change (Channel.reindex (resourceInputEquiv a b (BellHalf budget))).map
    ((fqswAppendStateRight (bellResource budget)).map X) = _
  rw [fqswAppendStateRight_map, reindex_map_apply]

private theorem kron_id_appendStateRight_map {R α Z : Type}
    [Fintype R] [DecidableEq R] [Fintype α] [DecidableEq α]
    [Fintype Z] [DecidableEq Z] (τ : State Z) (W : CMatrix (Prod R α)) :
    MatrixMap.kron (Channel.idChannel R).map
      (fqswAppendStateRight (α := α) τ).map W =
      (Channel.reindex (Equiv.prodAssoc R α Z)).map (W.kronecker τ.matrix) := by
  ext out out'
  rcases out with ⟨r, xz⟩
  rcases xz with ⟨x, z⟩
  rcases out' with ⟨r', xz'⟩
  rcases xz' with ⟨x', z'⟩
  rw [MatrixMap.kron_idChannel_left_apply_slice]
  let slice : CMatrix α := fun j j' => W (r, j) (r', j')
  change (fqswAppendStateRight (α := α) τ).map slice (x, z) (x', z') = _
  rw [fqswAppendStateRight_map τ slice]
  rw [reindex_map_apply, Matrix.submatrix_apply]
  change Matrix.kroneckerMap (fun a b : ℂ => a * b) slice τ.matrix (x, z) (x', z') =
    Matrix.kroneckerMap (fun a b : ℂ => a * b) W τ.matrix ((r, x), z) ((r', x'), z')
  rw [Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply]

private theorem kron_id_appendBellResource_map {R a b : Type}
    [Fintype R] [DecidableEq R] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (k : ℕ) (W : CMatrix (Prod R (Prod a b))) :
    MatrixMap.kron (Channel.idChannel R).map
      (appendBellResource (a := a) (b := b) k).map W =
      (Channel.reindex ((Equiv.prodAssoc R (Prod a b) (Prod (BellHalf k) (BellHalf k))).trans
        (Equiv.prodCongr (Equiv.refl R) (resourceInputEquiv a b (BellHalf k))))).map
        (W.kronecker (bellResource k).matrix) := by
  let Z := Prod (BellHalf k) (BellHalf k)
  have happ : (appendBellResource (a := a) (b := b) k).map =
      ((Channel.reindex (resourceInputEquiv a b (BellHalf k))).map).comp
        (fqswAppendStateRight (α := Prod a b) (bellResource k)).map := rfl
  have h1 : MatrixMap.kron (Channel.idChannel R).map
        (Channel.reindex (resourceInputEquiv a b (BellHalf k))).map =
      (Channel.reindex (Equiv.prodCongr (Equiv.refl R)
        (resourceInputEquiv a b (BellHalf k)))).map := by
    rw [idChannel_map_eq_reindex_refl (a := R)]
    exact reindex_prod_map _ _
  rw [happ, kron_comp_id_left_map (A := R)
    ((Channel.reindex (resourceInputEquiv a b (BellHalf k))).map)
    (fqswAppendStateRight (α := Prod a b) (bellResource k)).map,
    LinearMap.comp_apply, h1]
  rw [show (MatrixMap.kron (Channel.idChannel R).map
        (fqswAppendStateRight (α := Prod a b) (bellResource k)).map) W =
      (Channel.reindex (Equiv.prodAssoc R (Prod a b) Z)).map
        (W.kronecker (bellResource k).matrix) from
      kron_id_appendStateRight_map (bellResource k) W]
  rw [← reindex_comp_map (Equiv.prodAssoc R (Prod a b) Z)
    (Equiv.prodCongr (Equiv.refl R) (resourceInputEquiv a b (BellHalf k)))]
  simp only [LinearMap.comp_apply]


/-! ## The composite preparation-then-decoupling protocol -/

private def splitBellLeft (X : Type) (m k : ℕ) :
    Prod X (BellHalf (m + k)) ≃ Prod (Prod X (BellHalf m)) (BellHalf k) :=
  (Equiv.prodCongr (Equiv.refl X) (TensorPower.takeDropEquiv (Fin 2) m k)).trans
    (Equiv.prodAssoc X (BellHalf m) (BellHalf k)).symm

private def regroupLeft (a₁ a₂ : Type) (n k : ℕ) :
    Prod (TensorPower (Prod a₁ a₂) n) (BellHalf k) ≃
      Prod (Prod (TensorPower a₁ n) (BellHalf k)) (TensorPower a₂ n) where
  toFun x :=
    (((tensorPowerProdEquiv a₁ a₂ n x.1).1, x.2), (tensorPowerProdEquiv a₁ a₂ n x.1).2)
  invFun y :=
    ((tensorPowerProdEquiv a₁ a₂ n).symm (y.1.1, y.2), y.1.2)
  left_inv x := by
    rcases x with ⟨u, e⟩
    simp
  right_inv y := by
    rcases y with ⟨⟨xa, e⟩, ya⟩
    simp

private def bIn (xA xB yA yB K : Type) :
    Prod (Prod (Prod (Prod xA K) (Prod xB K)) yA) yB ≃
      Prod (Prod yA yB) (Prod (Prod xA K) (Prod xB K)) where
  toFun z := ((z.1.2, z.2), (z.1.1.1, z.1.1.2))
  invFun w := (((w.2.1, w.2.2), w.1.1), w.1.2)
  left_inv z := by rcases z with ⟨⟨⟨a, b⟩, c⟩, d⟩; rfl
  right_inv w := by rcases w with ⟨⟨c, d⟩, ⟨a, b⟩⟩; rfl

private def bOut (xA xB yA yB : Type) :
    Prod (Prod (Prod xA xB) yA) yB ≃ Prod (Prod yA yB) (Prod xA xB) where
  toFun z := ((z.1.2, z.2), (z.1.1.1, z.1.1.2))
  invFun w := (((w.2.1, w.2.2), w.1.1), w.1.2)
  left_inv z := by rcases z with ⟨⟨⟨a, b⟩, c⟩, d⟩; rfl
  right_inv w := by rcases w with ⟨⟨c, d⟩, ⟨a, b⟩⟩; rfl

private def prepInEquiv (PA PB : Type) (m k : ℕ) :
    Prod (Prod PA (BellHalf (m + k))) (Prod PB (BellHalf (m + k))) ≃
      Prod (Prod (Prod (Prod PA (BellHalf m)) (Prod PB (BellHalf m)))
        (BellHalf k)) (BellHalf k) :=
  ((Equiv.prodCongr (Equiv.refl (Prod PA (BellHalf (m + k))))
      (splitBellLeft PB m k)).trans
    (Equiv.prodCongr (splitBellLeft PA m k)
      (Equiv.refl (Prod (Prod PB (BellHalf m)) (BellHalf k))))).trans
    (liftInEquiv (Prod PA (BellHalf m)) (Prod PB (BellHalf m))
      (BellHalf k) (BellHalf k)).symm

private def runInEquiv (a₁ b₁ a₂ b₂ : Type) (n k : ℕ) :
    Prod (Prod (TensorPower (Prod a₁ a₂) n) (BellHalf k))
      (Prod (TensorPower (Prod b₁ b₂) n) (BellHalf k)) ≃
    Prod (Prod (Prod (Prod (TensorPower a₁ n) (BellHalf k))
        (Prod (TensorPower b₁ n) (BellHalf k))) (TensorPower a₂ n))
      (TensorPower b₂ n) :=
  ((Equiv.prodCongr (Equiv.refl (Prod (TensorPower (Prod a₁ a₂) n) (BellHalf k)))
      (regroupLeft b₁ b₂ n k)).trans
    (Equiv.prodCongr (regroupLeft a₁ a₂ n k)
      (Equiv.refl (Prod (Prod (TensorPower b₁ n) (BellHalf k)) (TensorPower b₂ n))))).trans
    (liftInEquiv (Prod (TensorPower a₁ n) (BellHalf k))
      (Prod (TensorPower b₁ n) (BellHalf k)) (TensorPower a₂ n) (TensorPower b₂ n)).symm

private def runOutEquiv (a₁ b₁ a₂ b₂ : Type) (n _k : ℕ) :
    Prod (Prod (Prod (TensorPower a₁ n) (TensorPower b₁ n)) (TensorPower a₂ n))
        (TensorPower b₂ n) ≃
      Prod (TensorPower (Prod a₁ a₂) n) (TensorPower (Prod b₁ b₂) n) :=
  (liftOutEquiv (TensorPower a₁ n) (TensorPower b₁ n)
    (TensorPower a₂ n) (TensorPower b₂ n)).trans
    (Equiv.prodCongr (tensorPowerProdEquiv a₁ a₂ n).symm
      (tensorPowerProdEquiv b₁ b₂ n).symm)

private def prepComposite {a₁ b₁ a₂ b₂ : Type}
    [Fintype a₁] [DecidableEq a₁] [Fintype b₁] [DecidableEq b₁]
    [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂]
    (n m k : ℕ)
    (P : MultiRoundLOCC
      (Prod (TensorPower (Prod a₁ a₂) n) (BellHalf m))
      (Prod (TensorPower (Prod b₁ b₂) n) (BellHalf m))
      (TensorPower (Prod a₁ a₂) n) (TensorPower (Prod b₁ b₂) n)) :
    MultiRoundLOCC
      (Prod (TensorPower (Prod a₁ a₂) n) (BellHalf (m + k)))
      (Prod (TensorPower (Prod b₁ b₂) n) (BellHalf (m + k)))
      (Prod (TensorPower (Prod a₁ a₂) n) (BellHalf k))
      (Prod (TensorPower (Prod b₁ b₂) n) (BellHalf k)) :=
  ((liftBoth (BellHalf k) (BellHalf k) P).prependAlice
      (Channel.reindex (splitBellLeft (TensorPower (Prod a₁ a₂) n) m k))).prependBob
    (Channel.reindex (splitBellLeft (TensorPower (Prod b₁ b₂) n) m k))

private def runComposite {a₁ b₁ a₂ b₂ : Type}
    [Fintype a₁] [DecidableEq a₁] [Fintype b₁] [DecidableEq b₁]
    [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂]
    (n k : ℕ)
    (Q : MultiRoundLOCC
      (Prod (TensorPower a₁ n) (BellHalf k))
      (Prod (TensorPower b₁ n) (BellHalf k))
      (TensorPower a₁ n) (TensorPower b₁ n)) :
    MultiRoundLOCC
      (Prod (TensorPower (Prod a₁ a₂) n) (BellHalf k))
      (Prod (TensorPower (Prod b₁ b₂) n) (BellHalf k))
      (TensorPower (Prod a₁ a₂) n) (TensorPower (Prod b₁ b₂) n) :=
  ((((liftBoth (TensorPower a₂ n) (TensorPower b₂ n) Q).prependAlice
      (Channel.reindex (regroupLeft a₁ a₂ n k))).prependBob
      (Channel.reindex (regroupLeft b₁ b₂ n k))).postprocessAlice
      (Channel.reindex (tensorPowerProdEquiv a₁ a₂ n).symm)).postprocessBob
      (Channel.reindex (tensorPowerProdEquiv b₁ b₂ n).symm)

private def compositeProtocol {a₁ b₁ a₂ b₂ : Type}
    [Fintype a₁] [DecidableEq a₁] [Fintype b₁] [DecidableEq b₁]
    [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂]
    (n m k : ℕ)
    (P : MultiRoundLOCC
      (Prod (TensorPower (Prod a₁ a₂) n) (BellHalf m))
      (Prod (TensorPower (Prod b₁ b₂) n) (BellHalf m))
      (TensorPower (Prod a₁ a₂) n) (TensorPower (Prod b₁ b₂) n))
    (Q : MultiRoundLOCC
      (Prod (TensorPower a₁ n) (BellHalf k))
      (Prod (TensorPower b₁ n) (BellHalf k))
      (TensorPower a₁ n) (TensorPower b₁ n)) :
    MultiRoundLOCC
      (Prod (TensorPower (Prod a₁ a₂) n) (BellHalf (m + k)))
      (Prod (TensorPower (Prod b₁ b₂) n) (BellHalf (m + k)))
      (TensorPower (Prod a₁ a₂) n) (TensorPower (Prod b₁ b₂) n) :=
  seqProtocol (prepComposite n m k P) (runComposite n k Q)

private theorem prepComposite_realization_map
    {a₁ b₁ a₂ b₂ : Type}
    [Fintype a₁] [DecidableEq a₁] [Fintype b₁] [DecidableEq b₁]
    [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂]
    (n m k : ℕ)
    (P : MultiRoundLOCC
      (Prod (TensorPower (Prod a₁ a₂) n) (BellHalf m))
      (Prod (TensorPower (Prod b₁ b₂) n) (BellHalf m))
      (TensorPower (Prod a₁ a₂) n) (TensorPower (Prod b₁ b₂) n)) :
    (prepComposite n m k P).realization.map =
      ((Channel.reindex (liftOutEquiv (TensorPower (Prod a₁ a₂) n)
          (TensorPower (Prod b₁ b₂) n) (BellHalf k) (BellHalf k))).map).comp
        ((MatrixMap.kron
          (MatrixMap.kron P.realization.map (Channel.idChannel (BellHalf k)).map)
          (Channel.idChannel (BellHalf k)).map).comp
          ((Channel.reindex (prepInEquiv (TensorPower (Prod a₁ a₂) n)
            (TensorPower (Prod b₁ b₂) n) m k)).map)) := by
  have hKA : MatrixMap.kron
      (Channel.reindex (splitBellLeft (TensorPower (Prod a₁ a₂) n) m k)).map
      (Channel.idChannel (Prod (Prod (TensorPower (Prod b₁ b₂) n) (BellHalf m))
        (BellHalf k))).map =
      (Channel.reindex (Equiv.prodCongr
        (splitBellLeft (TensorPower (Prod a₁ a₂) n) m k)
        (Equiv.refl (Prod (Prod (TensorPower (Prod b₁ b₂) n) (BellHalf m))
          (BellHalf k))))).map := by
    rw [idChannel_map_eq_reindex_refl
      (a := Prod (Prod (TensorPower (Prod b₁ b₂) n) (BellHalf m)) (BellHalf k))]
    exact reindex_prod_map _ _
  have hKB : MatrixMap.kron
      (Channel.idChannel (Prod (TensorPower (Prod a₁ a₂) n) (BellHalf (m + k)))).map
      (Channel.reindex (splitBellLeft (TensorPower (Prod b₁ b₂) n) m k)).map =
      (Channel.reindex (Equiv.prodCongr
        (Equiv.refl (Prod (TensorPower (Prod a₁ a₂) n) (BellHalf (m + k))))
        (splitBellLeft (TensorPower (Prod b₁ b₂) n) m k))).map := by
    rw [idChannel_map_eq_reindex_refl
      (a := Prod (TensorPower (Prod a₁ a₂) n) (BellHalf (m + k)))]
    exact reindex_prod_map _ _
  rw [prepComposite, MultiRoundLOCC.prependBob_realization_map,
    MultiRoundLOCC.prependAlice_realization_map]
  simp only [Channel.prod]
  rw [hKA, hKB, liftBoth_realization_map]
  simp only [LinearMap.comp_assoc]
  rw [reindex_comp_map
      (Equiv.prodCongr (Equiv.refl (Prod (TensorPower (Prod a₁ a₂) n) (BellHalf (m + k))))
        (splitBellLeft (TensorPower (Prod b₁ b₂) n) m k))
      (Equiv.prodCongr (splitBellLeft (TensorPower (Prod a₁ a₂) n) m k)
        (Equiv.refl (Prod (Prod (TensorPower (Prod b₁ b₂) n) (BellHalf m)) (BellHalf k)))),
    reindex_comp_map
      ((Equiv.prodCongr (Equiv.refl (Prod (TensorPower (Prod a₁ a₂) n) (BellHalf (m + k))))
        (splitBellLeft (TensorPower (Prod b₁ b₂) n) m k)).trans
        (Equiv.prodCongr (splitBellLeft (TensorPower (Prod a₁ a₂) n) m k)
          (Equiv.refl (Prod (Prod (TensorPower (Prod b₁ b₂) n) (BellHalf m)) (BellHalf k)))))
      (liftInEquiv (Prod (TensorPower (Prod a₁ a₂) n) (BellHalf m))
        (Prod (TensorPower (Prod b₁ b₂) n) (BellHalf m)) (BellHalf k) (BellHalf k)).symm]
  rfl

private theorem backProdCongr_eq (a₁ b₁ a₂ b₂ : Type) (n : ℕ) :
    (Equiv.prodCongr (tensorPowerProdEquiv a₁ a₂ n).symm
        (Equiv.refl (Prod (TensorPower b₁ n) (TensorPower b₂ n)))).trans
      (Equiv.prodCongr (Equiv.refl (TensorPower (Prod a₁ a₂) n))
        (tensorPowerProdEquiv b₁ b₂ n).symm) =
    Equiv.prodCongr (tensorPowerProdEquiv a₁ a₂ n).symm
      (tensorPowerProdEquiv b₁ b₂ n).symm := by
  apply Equiv.ext
  intro x
  rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  rfl

private theorem runComposite_realization_map
    {a₁ b₁ a₂ b₂ : Type}
    [Fintype a₁] [DecidableEq a₁] [Fintype b₁] [DecidableEq b₁]
    [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂]
    (n k : ℕ)
    (Q : MultiRoundLOCC
      (Prod (TensorPower a₁ n) (BellHalf k))
      (Prod (TensorPower b₁ n) (BellHalf k))
      (TensorPower a₁ n) (TensorPower b₁ n)) :
    (runComposite n k Q).realization.map =
      ((Channel.reindex (runOutEquiv a₁ b₁ a₂ b₂ n k)).map).comp
        ((MatrixMap.kron
          (MatrixMap.kron Q.realization.map (Channel.idChannel (TensorPower a₂ n)).map)
          (Channel.idChannel (TensorPower b₂ n)).map).comp
          ((Channel.reindex (runInEquiv a₁ b₁ a₂ b₂ n k)).map)) := by
  have hL1 : MatrixMap.kron
      (Channel.reindex (regroupLeft a₁ a₂ n k)).map
      (Channel.idChannel (Prod (Prod (TensorPower b₁ n) (BellHalf k))
        (TensorPower b₂ n))).map =
      (Channel.reindex (Equiv.prodCongr (regroupLeft a₁ a₂ n k)
        (Equiv.refl (Prod (Prod (TensorPower b₁ n) (BellHalf k))
          (TensorPower b₂ n))))).map := by
    rw [idChannel_map_eq_reindex_refl
      (a := Prod (Prod (TensorPower b₁ n) (BellHalf k)) (TensorPower b₂ n))]
    exact reindex_prod_map _ _
  have hL2 : MatrixMap.kron
      (Channel.idChannel (Prod (TensorPower (Prod a₁ a₂) n) (BellHalf k))).map
      (Channel.reindex (regroupLeft b₁ b₂ n k)).map =
      (Channel.reindex (Equiv.prodCongr
        (Equiv.refl (Prod (TensorPower (Prod a₁ a₂) n) (BellHalf k)))
        (regroupLeft b₁ b₂ n k))).map := by
    rw [idChannel_map_eq_reindex_refl
      (a := Prod (TensorPower (Prod a₁ a₂) n) (BellHalf k))]
    exact reindex_prod_map _ _
  have hM1 : MatrixMap.kron
      (Channel.reindex (tensorPowerProdEquiv a₁ a₂ n).symm).map
      (Channel.idChannel (Prod (TensorPower b₁ n) (TensorPower b₂ n))).map =
      (Channel.reindex (Equiv.prodCongr (tensorPowerProdEquiv a₁ a₂ n).symm
        (Equiv.refl (Prod (TensorPower b₁ n) (TensorPower b₂ n))))).map := by
    rw [idChannel_map_eq_reindex_refl
      (a := Prod (TensorPower b₁ n) (TensorPower b₂ n))]
    exact reindex_prod_map _ _
  have hM2 : MatrixMap.kron
      (Channel.idChannel (TensorPower (Prod a₁ a₂) n)).map
      (Channel.reindex (tensorPowerProdEquiv b₁ b₂ n).symm).map =
      (Channel.reindex (Equiv.prodCongr (Equiv.refl (TensorPower (Prod a₁ a₂) n))
        (tensorPowerProdEquiv b₁ b₂ n).symm)).map := by
    rw [idChannel_map_eq_reindex_refl (a := TensorPower (Prod a₁ a₂) n)]
    exact reindex_prod_map _ _
  rw [runComposite, MultiRoundLOCC.postprocessBob_realization_map,
    MultiRoundLOCC.postprocessAlice_realization_map,
    MultiRoundLOCC.prependBob_realization_map,
    MultiRoundLOCC.prependAlice_realization_map]
  simp only [Channel.prod]
  rw [hM2, hM1, liftBoth_realization_map (TensorPower a₂ n) (TensorPower b₂ n) Q,
    hL1, hL2]
  simp only [LinearMap.comp_assoc]
  rw [reindex_comp_map
      (Equiv.prodCongr (Equiv.refl (Prod (TensorPower (Prod a₁ a₂) n) (BellHalf k)))
        (regroupLeft b₁ b₂ n k))
      (Equiv.prodCongr (regroupLeft a₁ a₂ n k)
        (Equiv.refl (Prod (Prod (TensorPower b₁ n) (BellHalf k))
          (TensorPower b₂ n))))]
  rw [reindex_comp_map
      ((Equiv.prodCongr (Equiv.refl (Prod (TensorPower (Prod a₁ a₂) n) (BellHalf k)))
        (regroupLeft b₁ b₂ n k)).trans
        (Equiv.prodCongr (regroupLeft a₁ a₂ n k)
          (Equiv.refl (Prod (Prod (TensorPower b₁ n) (BellHalf k))
            (TensorPower b₂ n)))))
      (liftInEquiv (Prod (TensorPower a₁ n) (BellHalf k))
        (Prod (TensorPower b₁ n) (BellHalf k)) (TensorPower a₂ n) (TensorPower b₂ n)).symm]
  rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
    reindex_comp_map
      (Equiv.prodCongr (tensorPowerProdEquiv a₁ a₂ n).symm
        (Equiv.refl (Prod (TensorPower b₁ n) (TensorPower b₂ n))))
      (Equiv.prodCongr (Equiv.refl (TensorPower (Prod a₁ a₂) n))
        (tensorPowerProdEquiv b₁ b₂ n).symm),
    reindex_comp_map
      (liftOutEquiv (TensorPower a₁ n) (TensorPower b₁ n)
        (TensorPower a₂ n) (TensorPower b₂ n))
      ((Equiv.prodCongr (tensorPowerProdEquiv a₁ a₂ n).symm
        (Equiv.refl (Prod (TensorPower b₁ n) (TensorPower b₂ n)))).trans
        (Equiv.prodCongr (Equiv.refl (TensorPower (Prod a₁ a₂) n))
          (tensorPowerProdEquiv b₁ b₂ n).symm)),
    backProdCongr_eq a₁ b₁ a₂ b₂ n]
  rfl


private theorem single_prod_entry {α β : Type} [DecidableEq α] [DecidableEq β]
    (a a' : α) (b b' : β) (x u : α) (y v : β) :
    Matrix.single (a, b) (a', b') (1 : ℂ) (x, y) (u, v) =
      Matrix.single a a' (1 : ℂ) x u * Matrix.single b b' (1 : ℂ) y v := by
  rw [single_prod_eq_kronecker_single a a' b b']
  change Matrix.kroneckerMap (fun p q : ℂ => p * q)
    (Matrix.single a a' (1 : ℂ)) (Matrix.single b b' (1 : ℂ)) (x, y) (u, v) =
      Matrix.single a a' (1 : ℂ) x u * Matrix.single b b' (1 : ℂ) y v
  rw [Matrix.kroneckerMap_apply]

private theorem kron_kron_apply_kronecker {α β γ δ E F : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    (P : MatrixMap (Prod α β) (Prod γ δ)) (Y : CMatrix (Prod α β))
    (τ : CMatrix (Prod E F)) :
    MatrixMap.kron (MatrixMap.kron P (Channel.idChannel E).map) (Channel.idChannel F).map
      ((Channel.reindex (Equiv.prodAssoc (Prod α β) E F).symm).map (Y.kronecker τ)) =
    (Channel.reindex (Equiv.prodAssoc (Prod γ δ) E F).symm).map
      ((P Y).kronecker τ) := by
  apply Matrix.ext
  intro out out'
  rcases out with ⟨u, f⟩
  rcases out' with ⟨u', f'⟩
  rcases u with ⟨cd, e⟩
  rcases u' with ⟨cd', e'⟩
  rcases cd with ⟨c, d⟩
  rcases cd' with ⟨c', d'⟩
  rw [MatrixMap.kron_idChannel_apply_slice]
  dsimp only
  have hslice : (fun (i i' : Prod (Prod α β) E) =>
      ((Channel.reindex (Equiv.prodAssoc (Prod α β) E F).symm).map (Y.kronecker τ))
        (i, f) (i', f')) =
      fun i i' => Y i.1 i'.1 * τ (i.2, f) (i'.2, f') := by
    funext i i'
    rcases i with ⟨v, e1⟩
    rcases i' with ⟨v', e2⟩
    rw [reindex_map_apply, Matrix.submatrix_apply]
    change Matrix.kronecker Y τ (v, (e1, f)) (v', (e2, f')) =
      Y v v' * τ (e1, f) (e2, f')
    change Matrix.kroneckerMap (fun a b : ℂ => a * b) Y τ (v, (e1, f)) (v', (e2, f')) =
      Y v v' * τ (e1, f) (e2, f')
    rw [Matrix.kroneckerMap_apply]
  rw [hslice]
  rw [MatrixMap.kron_idChannel_apply_slice P
    (fun (i i' : Prod (Prod α β) E) => Y i.1 i'.1 * τ (i.2, f) (i'.2, f'))
    ((c, d), e) ((c', d'), e')]
  have hlin : (fun (v v' : Prod α β) => Y v v' * τ (e, f) (e', f')) =
      τ (e, f) (e', f') • Y := by
    funext v v'
    simp [Matrix.smul_apply, smul_eq_mul, mul_comm]
  rw [hlin, map_smul]
  rw [reindex_map_apply, Matrix.submatrix_apply]
  dsimp only
  change τ (e, f) (e', f') * P Y (c, d) (c', d') =
    Matrix.kronecker (P Y) τ ((c, d), (e, f)) ((c', d'), (e', f'))
  change τ (e, f) (e', f') * P Y (c, d) (c', d') =
    Matrix.kroneckerMap (fun a b : ℂ => a * b) (P Y) τ ((c, d), (e, f)) ((c', d'), (e', f'))
  rw [Matrix.kroneckerMap_apply]
  ring

private theorem reindex_reindex_apply {α β γ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (e : α ≃ β) (f : β ≃ γ) (X : CMatrix α) :
    (Channel.reindex f).map ((Channel.reindex e).map X) =
      (Channel.reindex (e.trans f)).map X := by
  rw [← LinearMap.comp_apply, reindex_comp_map]

private theorem kron_reindex_left_eq {α α' γ : Type} [Fintype α] [DecidableEq α]
    [Fintype α'] [DecidableEq α'] [Fintype γ] [DecidableEq γ]
    (e : α ≃ α') (Z : CMatrix α) (τ : CMatrix γ) :
    MatrixMap.kron (Channel.reindex e).map (Channel.idChannel γ).map (Z.kronecker τ) =
      ((Channel.reindex e).map Z).kronecker τ := by
  rw [MatrixMap.kron_apply_kronecker, idChannel_map_eq_id]
  rfl

private theorem kron_idR_Q_eq {xA xB yA yB K : Type}
    [Fintype xA] [DecidableEq xA] [Fintype xB] [DecidableEq xB]
    [Fintype yA] [DecidableEq yA] [Fintype yB] [DecidableEq yB]
    [Fintype K] [DecidableEq K]
    (Q : Channel (Prod (Prod xA K) (Prod xB K)) (Prod xA xB)) :
    MatrixMap.kron (Channel.idChannel (Prod yA yB)).map Q.map =
      (Channel.reindex (bOut xA xB yA yB)).map.comp
        ((MatrixMap.kron (MatrixMap.kron Q.map (Channel.idChannel yA).map)
            (Channel.idChannel yB).map).comp
          (Channel.reindex (bIn xA xB yA yB K).symm).map) := by
  apply LinearMap.ext
  intro X
  rw [MatrixMap.map_eq_sum_single
    (MatrixMap.kron (Channel.idChannel (Prod yA yB)).map Q.map) X]
  rw [MatrixMap.map_eq_sum_single
    ((Channel.reindex (bOut xA xB yA yB)).map.comp
      ((MatrixMap.kron (MatrixMap.kron Q.map (Channel.idChannel yA).map)
          (Channel.idChannel yB).map).comp
        (Channel.reindex (bIn xA xB yA yB K).symm).map)) X]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rcases i with ⟨⟨ya, yb⟩, ⟨⟨xa, ka⟩, ⟨xb, kb⟩⟩⟩
  rcases j with ⟨⟨ya', yb'⟩, ⟨⟨xa', ka'⟩, ⟨xb', kb'⟩⟩⟩
  have hL : (MatrixMap.kron (Channel.idChannel (Prod yA yB)).map Q.map)
      (Matrix.single ((ya, yb), ((xa, ka), (xb, kb)))
        ((ya', yb'), ((xa', ka'), (xb', kb'))) 1) =
      Matrix.kronecker (Matrix.single (ya, yb) (ya', yb') (1 : ℂ))
        (Q.map (Matrix.single ((xa, ka), (xb, kb))
          ((xa', ka'), (xb', kb')) 1)) := by
    rw [single_prod_eq_kronecker_single (ya, yb) (ya', yb')
        ((xa, ka), (xb, kb)) ((xa', ka'), (xb', kb')),
      MatrixMap.kron_apply_kronecker, idChannel_map_single]
  have hR : ((Channel.reindex (bOut xA xB yA yB)).map.comp
      ((MatrixMap.kron (MatrixMap.kron Q.map (Channel.idChannel yA).map)
          (Channel.idChannel yB).map).comp
        (Channel.reindex (bIn xA xB yA yB K).symm).map))
      (Matrix.single ((ya, yb), ((xa, ka), (xb, kb)))
        ((ya', yb'), ((xa', ka'), (xb', kb'))) 1) =
      (Channel.reindex (bOut xA xB yA yB)).map
        (Matrix.kronecker
          (Matrix.kronecker (Q.map (Matrix.single ((xa, ka), (xb, kb))
            ((xa', ka'), (xb', kb')) 1))
            (Matrix.single ya ya' (1 : ℂ)))
          (Matrix.single yb yb' (1 : ℂ))) := by
    simp only [LinearMap.comp_apply]
    rw [reindex_map_single (bIn xA xB yA yB K).symm]
    have hi : (bIn xA xB yA yB K).symm ((ya, yb), ((xa, ka), (xb, kb))) =
        ((((xa, ka), (xb, kb)), ya), yb) := by
      simp [bIn]
    have hj : (bIn xA xB yA yB K).symm ((ya', yb'), ((xa', ka'), (xb', kb'))) =
        ((((xa', ka'), (xb', kb')), ya'), yb') := by
      simp [bIn]
    rw [hi, hj]
    congr 1
    rw [single_prod_eq_kronecker_single (((xa, ka), (xb, kb)), ya)
        (((xa', ka'), (xb', kb')), ya') yb yb',
      MatrixMap.kron_apply_kronecker,
      single_prod_eq_kronecker_single ((xa, ka), (xb, kb))
        ((xa', ka'), (xb', kb')) ya ya',
      MatrixMap.kron_apply_kronecker, idChannel_map_single, idChannel_map_single]
  rw [hL, hR]
  ext p q
  rcases p with ⟨⟨yaO, ybO⟩, ⟨xaO, xbO⟩⟩
  rcases q with ⟨⟨yaO', ybO'⟩, ⟨xaO', xbO'⟩⟩
  rw [reindex_map_apply, Matrix.submatrix_apply]
  change Matrix.kronecker (Matrix.single (ya, yb) (ya', yb') (1 : ℂ))
        (Q.map (Matrix.single ((xa, ka), (xb, kb)) ((xa', ka'), (xb', kb')) 1))
        ((yaO, ybO), (xaO, xbO)) ((yaO', ybO'), (xaO', xbO')) =
    Matrix.kronecker
      (Matrix.kronecker (Q.map (Matrix.single ((xa, ka), (xb, kb))
        ((xa', ka'), (xb', kb')) 1)) (Matrix.single ya ya' (1 : ℂ)))
      (Matrix.single yb yb' (1 : ℂ))
      (((xaO, xbO), yaO), ybO) (((xaO', xbO'), yaO'), ybO')
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply]
  rw [single_prod_entry ya ya' yb yb' yaO yaO' ybO ybO']
  ring

private theorem kronecker_submatrix_right {α β β' : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype β'] [DecidableEq β']
    (X : CMatrix α) (M : CMatrix β) (e : β ≃ β') :
    X.kronecker (M.submatrix e.symm e.symm) =
      (Channel.reindex (Equiv.prodCongr (Equiv.refl α) e)).map (X.kronecker M) := by
  apply Matrix.ext
  rintro ⟨a, b'⟩ ⟨a', b''⟩
  rw [reindex_map_apply, Matrix.submatrix_apply]
  change Matrix.kronecker X (M.submatrix e.symm e.symm) (a, b') (a', b'') =
    Matrix.kronecker X M (a, e.symm b') (a', e.symm b'')
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.submatrix_apply]

private theorem kronecker_kronecker_assoc {α β γ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (X : CMatrix α) (M : CMatrix β) (τ : CMatrix γ) :
    (Channel.reindex (Equiv.prodAssoc α β γ)).map ((X.kronecker M).kronecker τ) =
      X.kronecker (M.kronecker τ) := by
  apply Matrix.ext
  rintro ⟨a, bc⟩ ⟨a', bc'⟩
  rcases bc with ⟨b, c⟩
  rcases bc' with ⟨b', c'⟩
  rw [reindex_map_apply, Matrix.submatrix_apply]
  change ((X.kronecker M).kronecker τ) ((a, b), c) ((a', b'), c') =
    (X.kronecker (M.kronecker τ)) (a, (b, c)) (a', (b', c'))
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply]
  ring

private theorem kronecker_reindex_left_map {α α' γ : Type} [Fintype α] [DecidableEq α]
    [Fintype α'] [DecidableEq α'] [Fintype γ] [DecidableEq γ]
    (e : α ≃ α') (Y : CMatrix α) (τ : CMatrix γ) :
    ((Channel.reindex e).map Y).kronecker τ =
      (Channel.reindex (Equiv.prodCongr e (Equiv.refl γ))).map (Y.kronecker τ) := by
  apply Matrix.ext
  rintro ⟨a', g⟩ ⟨a'', g'⟩
  rw [reindex_map_apply, reindex_map_apply, Matrix.submatrix_apply]
  change Matrix.kronecker (Y.submatrix e.symm e.symm) τ (a', g) (a'', g') =
    Matrix.kronecker Y τ (e.symm a', g) (e.symm a'', g')
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.submatrix_apply]


private def bellJoinEquiv (m k : ℕ) :
    Prod (Prod (BellHalf m) (BellHalf m)) (Prod (BellHalf k) (BellHalf k)) ≃
      Prod (BellHalf (m + k)) (BellHalf (m + k)) :=
  ((Equiv.prodCongr (TensorPower.takeDropEquiv (Fin 2) m k)
      (TensorPower.takeDropEquiv (Fin 2) m k)).trans
    (productOptimalityCutEquiv (BellHalf m) (BellHalf k) (BellHalf m) (BellHalf k))).symm

private theorem bellResource_add_reindex_join (m k : ℕ) :
    bellResource (m + k) =
      ((bellResource m).prod (bellResource k)).reindex (bellJoinEquiv m k) := by
  have h := bellResource_add_reindex m k
  have h3 := congrArg (fun σ : State (Prod (Prod (BellHalf m) (BellHalf m))
      (Prod (BellHalf k) (BellHalf k))) =>
      σ.reindex (bellJoinEquiv m k)) h
  rw [state_reindex_trans] at h3
  have hrefl : ((Equiv.prodCongr (TensorPower.takeDropEquiv (Fin 2) m k)
      (TensorPower.takeDropEquiv (Fin 2) m k)).trans
      (productOptimalityCutEquiv (BellHalf m) (BellHalf k) (BellHalf m) (BellHalf k))).trans
      (bellJoinEquiv m k) = Equiv.refl _ := by
    apply Equiv.ext
    rintro ⟨x, y⟩
    simp [bellJoinEquiv, Prod.map]
  rw [hrefl] at h3
  simpa [State.reindex_refl] using h3

private def joinResEquiv (PA PB : Type) (m k : ℕ) :
    Prod (Prod (Prod PA (BellHalf m)) (Prod PB (BellHalf m)))
      (Prod (BellHalf k) (BellHalf k)) ≃
      Prod (Prod PA (BellHalf (m + k))) (Prod PB (BellHalf (m + k))) :=
  (((Equiv.prodCongr (resourceInputEquiv PA PB (BellHalf m)).symm
        (Equiv.refl (Prod (BellHalf k) (BellHalf k)))).trans
      (Equiv.prodAssoc (Prod PA PB) (Prod (BellHalf m) (BellHalf m))
        (Prod (BellHalf k) (BellHalf k)))).trans
    (Equiv.prodCongr (Equiv.refl (Prod PA PB)) (bellJoinEquiv m k))).trans
    (resourceInputEquiv PA PB (BellHalf (m + k)))

private theorem appendBellResource_add_map {PA PB : Type} [Fintype PA] [DecidableEq PA]
    [Fintype PB] [DecidableEq PB] (m k : ℕ) (W : CMatrix (Prod PA PB)) :
    (appendBellResource (a := PA) (b := PB) (m + k)).map W =
      (Channel.reindex (joinResEquiv PA PB m k)).map
        (((appendBellResource (a := PA) (b := PB) m).map W).kronecker (bellResource k).matrix) := by
  have hjoin : (bellResource (m + k)).matrix =
      ((bellResource m).matrix.kronecker (bellResource k).matrix).submatrix
        (bellJoinEquiv m k).symm (bellJoinEquiv m k).symm := by
    rw [bellResource_add_reindex_join m k, State.reindex_matrix]
    simp only [State.prod, Matrix.kronecker]
  rw [appendBellResource_map_apply (a := PA) (b := PB) (m + k) W, hjoin]
  rw [kronecker_submatrix_right W
      ((bellResource m).matrix.kronecker (bellResource k).matrix) (bellJoinEquiv m k)]
  rw [← kronecker_kronecker_assoc W (bellResource m).matrix (bellResource k).matrix]
  have hWM : W.kronecker (bellResource m).matrix =
      (Channel.reindex (resourceInputEquiv PA PB (BellHalf m)).symm).map
        ((appendBellResource (a := PA) (b := PB) m).map W) := by
    rw [appendBellResource_map_apply (a := PA) (b := PB) m W, reindex_map_apply]
    ext i j
    simp [Matrix.submatrix_apply]
  rw [hWM, kronecker_reindex_left_map]
  let e1 := Equiv.prodCongr (resourceInputEquiv PA PB (BellHalf m)).symm
    (Equiv.refl (Prod (BellHalf k) (BellHalf k)))
  let e2 := Equiv.prodAssoc (Prod PA PB) (Prod (BellHalf m) (BellHalf m))
    (Prod (BellHalf k) (BellHalf k))
  let e3 := Equiv.prodCongr (Equiv.refl (Prod PA PB)) (bellJoinEquiv m k)
  let e4 := resourceInputEquiv PA PB (BellHalf (m + k))
  rw [reindex_reindex_apply e1 e2]
  rw [reindex_reindex_apply (e1.trans e2) e3]
  rw [← reindex_map_apply (resourceInputEquiv PA PB (BellHalf (m + k)))
    ((Channel.reindex ((e1.trans e2).trans e3)).map
      (Matrix.kronecker ((appendBellResource (a := PA) (b := PB) m).map W)
        (bellResource k).matrix))]
  rw [reindex_reindex_apply ((e1.trans e2).trans e3)
    (resourceInputEquiv PA PB (BellHalf (m + k)))]
  rfl

private theorem joinResEquiv_trans_prepIn
    {a₁ b₁ a₂ b₂ : Type}
    [Fintype a₁] [DecidableEq a₁] [Fintype b₁] [DecidableEq b₁]
    [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂]
    (n m k : ℕ) :
    (joinResEquiv (TensorPower (Prod a₁ a₂) n) (TensorPower (Prod b₁ b₂) n) m k).trans
      (prepInEquiv (TensorPower (Prod a₁ a₂) n) (TensorPower (Prod b₁ b₂) n) m k) =
    (Equiv.prodAssoc
      (Prod (Prod (TensorPower (Prod a₁ a₂) n) (BellHalf m))
        (Prod (TensorPower (Prod b₁ b₂) n) (BellHalf m)))
      (BellHalf k) (BellHalf k)).symm := by
  apply Equiv.ext
  rintro ⟨⟨⟨pA, bmA⟩, ⟨pB, bmB⟩⟩, ⟨kA, kB⟩⟩
  simp only [Equiv.trans_apply, joinResEquiv, prepInEquiv, splitBellLeft,
    resourceInputEquiv, loccReferenceRegroupEquiv, liftInEquiv, bellJoinEquiv,
    productOptimalityCutEquiv, TensorPower.takeDropEquiv, Equiv.prodAssoc, Equiv.prodCongr,
    Equiv.refl]
  simp

private theorem prepIn_appendBellResource_map
    {a₁ b₁ a₂ b₂ : Type}
    [Fintype a₁] [DecidableEq a₁] [Fintype b₁] [DecidableEq b₁]
    [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂]
    (n m k : ℕ) (W : CMatrix (Prod (TensorPower (Prod a₁ a₂) n)
      (TensorPower (Prod b₁ b₂) n))) :
    (Channel.reindex (prepInEquiv (TensorPower (Prod a₁ a₂) n)
        (TensorPower (Prod b₁ b₂) n) m k)).map
      ((appendBellResource (a := TensorPower (Prod a₁ a₂) n)
        (b := TensorPower (Prod b₁ b₂) n) (m + k)).map W) =
    (Channel.reindex ((Equiv.prodAssoc
        (Prod (Prod (TensorPower (Prod a₁ a₂) n) (BellHalf m))
          (Prod (TensorPower (Prod b₁ b₂) n) (BellHalf m)))
        (BellHalf k) (BellHalf k)).symm)).map
      (((appendBellResource (a := TensorPower (Prod a₁ a₂) n)
        (b := TensorPower (Prod b₁ b₂) n) m).map W).kronecker (bellResource k).matrix) := by
  rw [appendBellResource_add_map (PA := TensorPower (Prod a₁ a₂) n)
      (PB := TensorPower (Prod b₁ b₂) n) m k W]
  rw [← LinearMap.comp_apply]
  rw [reindex_comp_map (joinResEquiv (TensorPower (Prod a₁ a₂) n)
      (TensorPower (Prod b₁ b₂) n) m k)
      (prepInEquiv (TensorPower (Prod a₁ a₂) n)
        (TensorPower (Prod b₁ b₂) n) m k),
    joinResEquiv_trans_prepIn (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) n m k]


private def midEquiv (a₁ b₁ a₂ b₂ : Type) (n k : ℕ) :
    Prod (Prod (Prod (TensorPower (Prod a₁ a₂) n) (TensorPower (Prod b₁ b₂) n))
        (BellHalf k)) (BellHalf k) ≃
      Prod (Prod (Prod (Prod (TensorPower a₁ n) (BellHalf k))
          (Prod (TensorPower b₁ n) (BellHalf k))) (TensorPower a₂ n))
        (TensorPower b₂ n) :=
  (liftOutEquiv (TensorPower (Prod a₁ a₂) n) (TensorPower (Prod b₁ b₂) n)
      (BellHalf k) (BellHalf k)).trans
    (runInEquiv a₁ b₁ a₂ b₂ n k)

private def EReq (a₁ b₁ a₂ b₂ : Type) (n k : ℕ) :
    Prod (Prod (TensorPower (Prod a₁ a₂) n) (TensorPower (Prod b₁ b₂) n))
      (Prod (BellHalf k) (BellHalf k)) ≃
    Prod (Prod (Prod (Prod (TensorPower a₁ n) (BellHalf k))
        (Prod (TensorPower b₁ n) (BellHalf k))) (TensorPower a₂ n))
      (TensorPower b₂ n) :=
  (((Equiv.prodCongr (productOptimalityRefEquiv a₁ b₁ a₂ b₂ n)
        (Equiv.refl (Prod (BellHalf k) (BellHalf k)))).trans
      (Equiv.prodAssoc (Prod (TensorPower a₂ n) (TensorPower b₂ n))
        (Prod (TensorPower a₁ n) (TensorPower b₁ n))
        (Prod (BellHalf k) (BellHalf k)))).trans
    (Equiv.prodCongr (Equiv.refl (Prod (TensorPower a₂ n) (TensorPower b₂ n)))
      (resourceInputEquiv (TensorPower a₁ n) (TensorPower b₁ n) (BellHalf k)))).trans
    (bIn (TensorPower a₁ n) (TensorPower b₁ n) (TensorPower a₂ n)
      (TensorPower b₂ n) (BellHalf k)).symm

private theorem assoc_mid_eq_EReq (a₁ b₁ a₂ b₂ : Type) (n k : ℕ) :
    ((Equiv.prodAssoc (Prod (TensorPower (Prod a₁ a₂) n)
        (TensorPower (Prod b₁ b₂) n)) (BellHalf k) (BellHalf k)).symm).trans
      (midEquiv a₁ b₁ a₂ b₂ n k) = EReq a₁ b₁ a₂ b₂ n k := by
  apply Equiv.ext
  rintro ⟨⟨pA, pB⟩, ⟨kA, kB⟩⟩
  simp [EReq, midEquiv, liftOutEquiv, liftInEquiv, runInEquiv, regroupLeft,
    productOptimalityRefEquiv, bIn, resourceInputEquiv, loccReferenceRegroupEquiv,
    Equiv.prodAssoc]

private theorem runOutEquiv_eq_bOut_ref (a₁ b₁ a₂ b₂ : Type) (n k : ℕ) :
    runOutEquiv a₁ b₁ a₂ b₂ n k =
      (bOut (TensorPower a₁ n) (TensorPower b₁ n) (TensorPower a₂ n)
        (TensorPower b₂ n)).trans (productOptimalityRefEquiv a₁ b₁ a₂ b₂ n).symm := by
  apply Equiv.ext
  rintro ⟨⟨⟨xA, xB⟩, yA⟩, yB⟩
  simp [runOutEquiv, liftOutEquiv, bOut, productOptimalityRefEquiv,
    loccReferenceRegroupEquiv, Equiv.prodAssoc]

private theorem Edec_eq_EReq (a₁ b₁ a₂ b₂ : Type) (n k : ℕ) :
    ((Equiv.prodCongr (productOptimalityRefEquiv a₁ b₁ a₂ b₂ n)
        (Equiv.refl (Prod (BellHalf k) (BellHalf k)))).trans
      ((Equiv.prodAssoc (Prod (TensorPower a₂ n) (TensorPower b₂ n))
          (Prod (TensorPower a₁ n) (TensorPower b₁ n))
          (Prod (BellHalf k) (BellHalf k))).trans
        (Equiv.prodCongr (Equiv.refl (Prod (TensorPower a₂ n) (TensorPower b₂ n)))
          (resourceInputEquiv (TensorPower a₁ n) (TensorPower b₁ n) (BellHalf k))))).trans
      (bIn (TensorPower a₁ n) (TensorPower b₁ n) (TensorPower a₂ n)
        (TensorPower b₂ n) (BellHalf k)).symm =
    EReq a₁ b₁ a₂ b₂ n k := by
  apply Equiv.ext
  intro x
  rfl

private theorem compositeProtocol_effectiveChannel_map
    {a₁ b₁ a₂ b₂ : Type}
    [Fintype a₁] [DecidableEq a₁] [Fintype b₁] [DecidableEq b₁]
    [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂]
    (n m k : ℕ)
    (P : MultiRoundLOCC
      (Prod (TensorPower (Prod a₁ a₂) n) (BellHalf m))
      (Prod (TensorPower (Prod b₁ b₂) n) (BellHalf m))
      (TensorPower (Prod a₁ a₂) n) (TensorPower (Prod b₁ b₂) n))
    (Q : MultiRoundLOCC
      (Prod (TensorPower a₁ n) (BellHalf k))
      (Prod (TensorPower b₁ n) (BellHalf k))
      (TensorPower a₁ n) (TensorPower b₁ n)) :
    (effectiveChannel (m + k) (compositeProtocol n m k P Q)).map =
      (Channel.reindex (productOptimalityRefEquiv a₁ b₁ a₂ b₂ n).symm).map.comp
        (((MatrixMap.kron (Channel.idChannel
            (Prod (TensorPower a₂ n) (TensorPower b₂ n))).map
            (effectiveChannel k Q).map)).comp
          ((Channel.reindex (productOptimalityRefEquiv a₁ b₁ a₂ b₂ n)).map.comp
            (effectiveChannel m P).map)) := by
  unfold effectiveChannel compositeProtocol
  simp only [Channel.comp]
  rw [seqProtocol_realization_map, prepComposite_realization_map,
    runComposite_realization_map]
  apply LinearMap.ext
  intro X
  simp only [LinearMap.comp_apply]
  -- left-hand side
  rw [prepIn_appendBellResource_map n m k X]
  rw [kron_kron_apply_kronecker P.realization.map
      ((appendBellResource (a := TensorPower (Prod a₁ a₂) n)
        (b := TensorPower (Prod b₁ b₂) n) m).map X) ((bellResource k).matrix)]
  rw [reindex_reindex_apply
      ((Equiv.prodAssoc (Prod (TensorPower (Prod a₁ a₂) n)
        (TensorPower (Prod b₁ b₂) n)) (BellHalf k) (BellHalf k)).symm)
      (liftOutEquiv (TensorPower (Prod a₁ a₂) n) (TensorPower (Prod b₁ b₂) n)
        (BellHalf k) (BellHalf k))]
  rw [reindex_reindex_apply
      (((Equiv.prodAssoc (Prod (TensorPower (Prod a₁ a₂) n)
        (TensorPower (Prod b₁ b₂) n)) (BellHalf k) (BellHalf k)).symm).trans
        (liftOutEquiv (TensorPower (Prod a₁ a₂) n) (TensorPower (Prod b₁ b₂) n)
          (BellHalf k) (BellHalf k)))
      (runInEquiv a₁ b₁ a₂ b₂ n k)]
  have hmid : (liftOutEquiv (TensorPower (Prod a₁ a₂) n)
        (TensorPower (Prod b₁ b₂) n) (BellHalf k) (BellHalf k)).trans
      (runInEquiv a₁ b₁ a₂ b₂ n k) = midEquiv a₁ b₁ a₂ b₂ n k := rfl
  rw [Equiv.trans_assoc, hmid, assoc_mid_eq_EReq a₁ b₁ a₂ b₂ n k]
  -- right-hand side
  rw [kron_comp_id_left_map (A := Prod (TensorPower a₂ n) (TensorPower b₂ n))
    Q.realization.map (appendBellResource (a := TensorPower a₁ n)
      (b := TensorPower b₁ n) k).map]
  rw [LinearMap.comp_apply]
  rw [kron_id_appendBellResource_map (R := Prod (TensorPower a₂ n) (TensorPower b₂ n))
    (a := TensorPower a₁ n) (b := TensorPower b₁ n) k
    ((Channel.reindex (productOptimalityRefEquiv a₁ b₁ a₂ b₂ n)).map
      (P.realization.map ((appendBellResource (a := TensorPower (Prod a₁ a₂) n)
        (b := TensorPower (Prod b₁ b₂) n) m).map X)))]
  rw [← kron_reindex_left_eq (productOptimalityRefEquiv a₁ b₁ a₂ b₂ n)
    (P.realization.map ((appendBellResource (a := TensorPower (Prod a₁ a₂) n)
      (b := TensorPower (Prod b₁ b₂) n) m).map X)) ((bellResource k).matrix)]
  have hKR : MatrixMap.kron (Channel.reindex (productOptimalityRefEquiv a₁ b₁ a₂ b₂ n)).map
      (Channel.idChannel (Prod (BellHalf k) (BellHalf k))).map =
      (Channel.reindex (Equiv.prodCongr (productOptimalityRefEquiv a₁ b₁ a₂ b₂ n)
        (Equiv.refl (Prod (BellHalf k) (BellHalf k))))).map := by
    rw [idChannel_map_eq_reindex_refl (a := Prod (BellHalf k) (BellHalf k))]
    exact reindex_prod_map _ _
  rw [hKR]
  rw [reindex_reindex_apply
      (Equiv.prodCongr (productOptimalityRefEquiv a₁ b₁ a₂ b₂ n)
        (Equiv.refl (Prod (BellHalf k) (BellHalf k))))
      ((Equiv.prodAssoc (Prod (TensorPower a₂ n) (TensorPower b₂ n))
          (Prod (TensorPower a₁ n) (TensorPower b₁ n))
          (Prod (BellHalf k) (BellHalf k))).trans
        (Equiv.prodCongr (Equiv.refl (Prod (TensorPower a₂ n) (TensorPower b₂ n)))
          (resourceInputEquiv (TensorPower a₁ n) (TensorPower b₁ n) (BellHalf k))))]
  rw [kron_idR_Q_eq (xA := TensorPower a₁ n) (xB := TensorPower b₁ n)
    (yA := TensorPower a₂ n) (yB := TensorPower b₂ n)
    (K := BellHalf k) Q.realization]
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  rw [reindex_reindex_apply
      ((Equiv.prodCongr (productOptimalityRefEquiv a₁ b₁ a₂ b₂ n)
        (Equiv.refl (Prod (BellHalf k) (BellHalf k)))).trans
        ((Equiv.prodAssoc (Prod (TensorPower a₂ n) (TensorPower b₂ n))
          (Prod (TensorPower a₁ n) (TensorPower b₁ n))
          (Prod (BellHalf k) (BellHalf k))).trans
          (Equiv.prodCongr (Equiv.refl (Prod (TensorPower a₂ n) (TensorPower b₂ n)))
            (resourceInputEquiv (TensorPower a₁ n) (TensorPower b₁ n) (BellHalf k)))))
      (bIn (TensorPower a₁ n) (TensorPower b₁ n) (TensorPower a₂ n)
        (TensorPower b₂ n) (BellHalf k)).symm]
  rw [Edec_eq_EReq a₁ b₁ a₂ b₂ n k]
  rw [reindex_reindex_apply (bOut (TensorPower a₁ n) (TensorPower b₁ n)
      (TensorPower a₂ n) (TensorPower b₂ n)) (productOptimalityRefEquiv a₁ b₁ a₂ b₂ n).symm]
  rw [← runOutEquiv_eq_bOut_ref a₁ b₁ a₂ b₂ n k]

private theorem traceNorm_applyState_le {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (Φ : Channel a b) (ρ σ : State a) :
    traceNorm ((Φ.applyState ρ).matrix - (Φ.applyState σ).matrix) ≤
      traceNorm (ρ.matrix - σ.matrix) := by
  have h := Channel.normalizedTraceDistance_applyState_le Φ ρ σ
  simp only [State.normalizedTraceDistance, QIT.normalizedTraceDistance,
    QIT.traceNormDistance] at h
  linarith

private theorem traceNorm_reindex_sub {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (ρ σ : State α) (e : α ≃ β) :
    traceNorm ((ρ.reindex e).matrix - (σ.reindex e).matrix) =
      traceNorm (ρ.matrix - σ.matrix) := by
  have hsub : (ρ.reindex e).matrix - (σ.reindex e).matrix =
      (ρ.matrix - σ.matrix).submatrix e.symm e.symm := by
    ext i j
    simp [State.reindex_matrix, Matrix.submatrix_apply, Matrix.sub_apply]
  rw [hsub]
  exact traceNorm_submatrix_equiv e.symm (ρ.matrix - σ.matrix)

private theorem traceNorm_triangle_sub {a : Type} [Fintype a] [DecidableEq a]
    (A B C : CMatrix a) :
    traceNorm (A - C) ≤ traceNorm (A - B) + traceNorm (B - C) := by
  have h := traceNorm_add_le (A - B) (B - C)
  have h2 : (A - B) + (B - C) = A - C := by abel
  rwa [h2] at h

private theorem preparationError_compositeProtocol_bound
    {a₁ b₁ a₂ b₂ : Type}
    [Fintype a₁] [DecidableEq a₁] [Fintype b₁] [DecidableEq b₁]
    [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂]
    (ω : State (Prod (Prod a₁ b₁) (Prod a₂ b₂)))
    (n m k : ℕ)
    (P : MultiRoundLOCC
      (Prod (TensorPower (Prod a₁ a₂) n) (BellHalf m))
      (Prod (TensorPower (Prod b₁ b₂) n) (BellHalf m))
      (TensorPower (Prod a₁ a₂) n) (TensorPower (Prod b₁ b₂) n))
    (Q : MultiRoundLOCC
      (Prod (TensorPower a₁ n) (BellHalf k))
      (Prod (TensorPower b₁ n) (BellHalf k))
      (TensorPower a₁ n) (TensorPower b₁ n)) :
    preparationError (m + k) (compositeProtocol n m k P Q)
        (((ω.marginalA.prod ω.marginalB).reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)).tensorPowerBipartite n)
      ≤ preparationError m P ((ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)).tensorPowerBipartite n)
        + protocolError k Q (ω.marginalA.tensorPowerBipartite n) := by
  let PA := TensorPower (Prod a₁ a₂) n
  let PB := TensorPower (Prod b₁ b₂) n
  let xA := TensorPower a₁ n
  let xB := TensorPower b₁ n
  let yA := TensorPower a₂ n
  let yB := TensorPower b₂ n
  let R := Prod yA yB
  let X := Prod xA xB
  let ρCut : State (Prod PA PB) :=
    (ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)).tensorPowerBipartite n
  let ρProd : State (Prod PA PB) :=
    ((ω.marginalA.prod ω.marginalB).reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)).tensorPowerBipartite n
  let ρX : State X := ω.marginalA.tensorPowerBipartite n
  let ρY : State R := ω.marginalB.tensorPowerBipartite n
  let refE := productOptimalityRefEquiv a₁ b₁ a₂ b₂ n
  have hτ0_margB : (ρCut.reindex refE).marginalB = ρX := by
    simpa [ρCut, ρX, refE, PA, PB, xA, xB] using cut_tensor_reindex_marginalB ω n
  have hτ0_margA : (ρCut.reindex refE).marginalA = ρY := by
    simpa [ρCut, ρY, refE, PA, PB, yA, yB] using cut_tensor_reindex_marginalA ω n
  have hprod : (ρProd.reindex refE) = ρY.prod ρX := by
    simpa [ρProd, ρX, ρY, refE, PA, PB, xA, xB, yA, yB] using
      cut_product_tensor_reindex ω n
  have htarget : ρProd = (ρY.prod ρX).reindex refE.symm := by
    rw [← hprod, state_reindex_symm]
  have hprep : 0 ≤ preparationError m P ρCut := preparationError_nonneg m P ρCut
  have hdec : 0 ≤ protocolError k Q ρX := protocolError_nonneg k Q ρX
  apply preparationError_le_of_forall (m + k) (compositeProtocol n m k P Q) ρProd
    (add_nonneg hprep hdec)
  intro σ
  let τσ : State (Prod R X) := ((effectiveChannel m P).applyState σ).reindex refE
  let Qε : Channel X X := effectiveChannel k Q
  let Wσ : State (Prod R X) :=
    ((Channel.idChannel R).prod Qε).applyState τσ
  let W0 : State (Prod R X) :=
    ((Channel.idChannel R).prod Qε).applyState (ρCut.reindex refE)
  let Wt : State (Prod R X) := ρY.prod ρX
  have happ : (effectiveChannel (m + k) (compositeProtocol n m k P Q)).applyState σ =
      Wσ.reindex refE.symm := by
    apply State.ext
    simp only [Channel.applyState, State.reindex_matrix, Wσ, τσ, Qε]
    rw [compositeProtocol_effectiveChannel_map n m k P Q]
    simp only [LinearMap.comp_apply]
    rw [reindex_map_apply, reindex_map_apply]
    rfl
  rw [preparationErrorAt, happ, htarget]
  rw [traceNorm_reindex_sub Wσ Wt refE.symm]
  have htri := traceNorm_triangle_sub Wσ.matrix W0.matrix Wt.matrix
  have hterm1 : traceNorm (Wσ.matrix - W0.matrix) ≤
      preparationError m P ρCut := by
    have h1 : traceNorm (Wσ.matrix - W0.matrix) ≤
        traceNorm (τσ.matrix - (ρCut.reindex refE).matrix) :=
      traceNorm_applyState_le ((Channel.idChannel R).prod Qε) τσ (ρCut.reindex refE)
    have h2 : traceNorm (τσ.matrix - (ρCut.reindex refE).matrix) =
        traceNorm (((effectiveChannel m P).applyState σ).matrix - ρCut.matrix) :=
      traceNorm_reindex_sub ((effectiveChannel m P).applyState σ) ρCut refE
    have h3 : traceNorm (((effectiveChannel m P).applyState σ).matrix - ρCut.matrix) ≤
        preparationError m P ρCut :=
      preparationErrorAt_le_preparationError m P ρCut σ
    exact (h2 ▸ h1).trans h3
  have hterm2 : traceNorm (W0.matrix - Wt.matrix) ≤ protocolError k Q ρX := by
    have hext : traceNorm (W0.matrix - Wt.matrix) =
        extensionError Qε ρX (ρCut.reindex refE) := by
      unfold extensionError
      simp only [W0, Wt]
      rw [hτ0_margA]
    rw [hext]
    exact extensionError_le_canonicalPurificationError Qε ρX (ρCut.reindex refE) hτ0_margB
  linarith

/-! ## The asymptotic choice `h = ⌈n^{2/3}⌉` -/

private def paperH (n : ℕ) : ℕ := Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3))

private theorem paperH_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ paperH n := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hx : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hnpos _
  have hceil : 0 < paperH n := by
    simpa [paperH] using (Nat.ceil_pos.mpr hx)
  omega

private theorem paperH_le {n : ℕ} (hn : 1 ≤ n) : paperH n ≤ n := by
  rw [paperH, Nat.ceil_le]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    _ = (n : ℝ) := Real.rpow_one _

private theorem paperH_bounds {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) ^ ((2 : ℝ) / 3) ≤ (paperH n : ℝ)) ∧
      ((paperH n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) + 1) := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  constructor
  · have h : (n : ℝ) ^ ((2 : ℝ) / 3) ≤
        (Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3)) : ℝ) :=
      (Nat.ceil_le).mp le_rfl
    simpa [paperH] using h
  · have hxnonneg : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (le_of_lt hnpos) _
    have h := Nat.ceil_lt_add_one hxnonneg
    have h' : (Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3)) : ℝ) <
        (n : ℝ) ^ ((2 : ℝ) / 3) + 1 := by
      simpa using h
    exact le_of_lt (by simpa [paperH] using h')

private theorem paperH_ratio :
    Tendsto (fun n : ℕ => (paperH n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hlead : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 3)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hfun : (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 3)) =
        (fun x : ℝ => x ^ (-((1 : ℝ) / 3))) ∘ (Nat.cast : ℕ → ℝ) := by
      funext n
      congr 1
      ring
    rw [hfun]
    exact h
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hup : Tendsto (fun n : ℕ =>
      (n : ℝ) ^ (-(1 : ℝ) / 3) + (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa using hlead.add hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hxle, hupper⟩ := paperH_bounds hn
  have hdivle : (paperH n : ℝ) / (n : ℝ) ≤
      (((n : ℝ) ^ ((2 : ℝ) / 3) + 1) / (n : ℝ)) :=
    div_le_div_of_nonneg_right hupper (le_of_lt hnpos)
  refine hdivle.trans ?_
  have hxdiv : (n : ℝ) ^ ((2 : ℝ) / 3) / (n : ℝ) = (n : ℝ) ^ (-(1 : ℝ) / 3) := by
    have h := Real.rpow_sub hnpos ((2 : ℝ) / 3) (1 : ℝ)
    rw [Real.rpow_one] at h
    rw [← h]
    congr 1
    norm_num
  have hEq : ((n : ℝ) ^ ((2 : ℝ) / 3) + 1) / (n : ℝ) =
      (n : ℝ) ^ (-(1 : ℝ) / 3) + 1 / (n : ℝ) := by
    rw [add_div, hxdiv]
  exact le_of_eq hEq

private theorem paperH_sq_div :
    Tendsto (fun n : ℕ => (paperH n : ℝ) ^ 2 / (n : ℝ)) atTop atTop := by
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 3)).comp
      tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ hpow
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hxle, _⟩ := paperH_bounds hn
  have hxnonneg : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (le_of_lt hnpos) _
  have hsq : ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 ≤ (paperH n : ℝ) ^ 2 := by
    nlinarith
  have hcalc : ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 = (n : ℝ) ^ ((4 : ℝ) / 3) := by
      rw [sq, ← Real.rpow_add hnpos]
      congr 1
      norm_num
    rw [h1]
    have h := Real.rpow_sub hnpos ((4 : ℝ) / 3) (1 : ℝ)
    rw [Real.rpow_one] at h
    rw [← h]
    congr 1
    norm_num
  rw [← hcalc]
  exact div_le_div_of_nonneg_right hsq (le_of_lt hnpos)

private theorem paperH_exp {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.exp (-c * (paperH n : ℝ) ^ 2 / (n : ℝ)))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => -c * ((paperH n : ℝ) ^ 2 / (n : ℝ)))
      atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (r := -c)
      (f := fun n : ℕ => (paperH n : ℝ) ^ 2 / (n : ℝ)) (by linarith)).mpr paperH_sq_div
  have h2 : Tendsto (fun n : ℕ =>
      Real.exp (-c * ((paperH n : ℝ) ^ 2 / (n : ℝ)))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot).comp h1
    simpa [Function.comp_def] using h
  have hfun : (fun n : ℕ => Real.exp (-c * (paperH n : ℝ) ^ 2 / (n : ℝ))) =
      (fun n : ℕ => Real.exp (-c * ((paperH n : ℝ) ^ 2 / (n : ℝ)))) := by
    funext n
    congr 1
    ring
  rw [hfun]
  exact h2

/-! ## Corollary `cor:po`: product optimality of the entanglement cost -/

/-- Corollary `cor:po`, Eq. `eq:po`: across the cut `A₁ A₂ : B₁ B₂`,
`E_C(ω_XY) ≥ E_C(ω_X ⊗ ω_Y)`, under the paper's Eq. `eq:free` hypothesis
for the marginal state `ω_X` on `A₁ B₁`. -/
theorem entanglementCost_productOptimality
    {a₁ b₁ a₂ b₂ : Type}
    [Fintype a₁] [DecidableEq a₁] [Fintype b₁] [DecidableEq b₁]
    [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂]
    (ω : State (Prod (Prod a₁ b₁) (Prod a₂ b₂)))
    (hfree : eqFree ω.marginalA) :
    entanglementCost ((ω.marginalA.prod ω.marginalB).reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂))
      ≤ entanglementCost (ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)) := by
  rcases hfree with ⟨K, C, c, hC, hc, hfree⟩
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  by_cases hr_top : r = ⊤
  · rw [hr_top]
    exact le_top
  obtain ⟨δ, hδpos, hltδ⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hr
  let ε : NNReal := δ / 2
  have hεpos : 0 < ε := by
    dsimp [ε]
    exact half_pos hδpos
  have h2ε : ε + ε = δ := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_add, ε, NNReal.coe_div, NNReal.coe_ofNat]
    ring
  have h2ε_enn : (ε : ℝ≥0∞) + (ε : ℝ≥0∞) = (δ : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, h2ε]
  have hcost_ne_top : entanglementCost (ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)) ≠ ⊤ :=
    ne_top_of_lt (hr.trans (lt_top_iff_ne_top.mpr hr_top))
  have hε_enn_ne : (ε : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr hεpos.ne'
  have hrate_lt : entanglementCost (ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)) <
      entanglementCost (ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)) + (ε : ℝ≥0∞) :=
    ENNReal.lt_add_right hcost_ne_top hε_enn_ne
  obtain ⟨b, P, herrP, hbudgetP⟩ :=
    achievablePrepRate_of_lt_entanglementCost (ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)) hrate_lt
  have hQexists : ∀ n : ℕ, 1 ≤ n →
      ∃ Q : MultiRoundLOCC
        (Prod (TensorPower a₁ n) (BellHalf (K * paperH n)))
        (Prod (TensorPower b₁ n) (BellHalf (K * paperH n)))
        (TensorPower a₁ n) (TensorPower b₁ n),
        protocolError (K * paperH n) Q (ω.marginalA.tensorPowerBipartite n)
          ≤ C * Real.exp (-c * (paperH n : ℝ) ^ 2 / (n : ℝ)) := by
    intro n hn
    exact hfree n (paperH n) (paperH_pos hn) (paperH_le hn)
  let Q : ∀ n : ℕ, MultiRoundLOCC
      (Prod (TensorPower a₁ n) (BellHalf (K * paperH n)))
      (Prod (TensorPower b₁ n) (BellHalf (K * paperH n)))
      (TensorPower a₁ n) (TensorPower b₁ n) := fun n =>
    if hn : 1 ≤ n then (hQexists n hn).choose else identityProtocol (K * paperH n)
  have hQerr : ∀ (n : ℕ) (hn : 1 ≤ n),
      protocolError (K * paperH n) (Q n) (ω.marginalA.tensorPowerBipartite n)
        ≤ C * Real.exp (-c * (paperH n : ℝ) ^ 2 / (n : ℝ)) := by
    intro n hn
    simp only [Q, dite_eq_left hn]
    exact (hQexists n hn).choose_spec
  let R : ∀ n : ℕ, MultiRoundLOCC
      (Prod (TensorPower (Prod a₁ a₂) n) (BellHalf (b n + K * paperH n)))
      (Prod (TensorPower (Prod b₁ b₂) n) (BellHalf (b n + K * paperH n)))
      (TensorPower (Prod a₁ a₂) n) (TensorPower (Prod b₁ b₂) n) := fun n =>
    compositeProtocol n (b n) (K * paperH n) (P n) (Q n)
  apply entanglementCost_le_of_achievablePrepRate
  refine ⟨fun n => b n + K * paperH n, R, ?_, ?_⟩
  · -- error tends to zero
    have hsum : Tendsto (fun n : ℕ =>
        preparationError (b n) (P n)
            ((ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)).tensorPowerBipartite n) +
          C * Real.exp (-c * (paperH n : ℝ) ^ 2 / (n : ℝ))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n : ℕ =>
          C * Real.exp (-c * (paperH n : ℝ) ^ 2 / (n : ℝ))) atTop (𝓝 0) := by
        simpa using (paperH_exp hc).const_mul C
      simpa using herrP.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun n => preparationError_nonneg _ _ _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine (preparationError_compositeProtocol_bound ω n (b n) (K * paperH n)
      (P n) (Q n)).trans ?_
    have hQ := hQerr n hn
    linarith
  · -- budget rate
    have hExtra : ∀ᶠ n : ℕ in atTop,
        ((K * paperH n : ℕ) : ℝ≥0∞) ≤ (ε : ℝ≥0∞) * (n : ℝ≥0∞) := by
      have hKratio : Tendsto (fun n : ℕ => (K : ℝ) * ((paperH n : ℝ) / (n : ℝ)))
          atTop (𝓝 0) := by
        have h : Tendsto (fun _ : ℕ => (K : ℝ)) atTop (𝓝 (K : ℝ)) := tendsto_const_nhds
        simpa using h.mul paperH_ratio
      have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hεpos
      have hev : ∀ᶠ n : ℕ in atTop,
          (K : ℝ) * ((paperH n : ℝ) / (n : ℝ)) < (ε : ℝ) :=
        hKratio.eventually (Iio_mem_nhds hεR)
      filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
      have hnpos : (0 : ℝ) < (n : ℝ) := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        linarith
      have hmul := mul_lt_mul_of_pos_right hn hnpos
      rw [mul_assoc, div_mul_cancel₀ _ hnpos.ne'] at hmul
      have hleR : ((K * paperH n : ℕ) : ℝ) ≤ (ε : ℝ) * (n : ℝ) := by
        rw [Nat.cast_mul]
        exact le_of_lt (by simpa [mul_comm] using hmul)
      rw [← ENNReal.ofReal_natCast (K * paperH n)]
      refine (ENNReal.ofReal_le_ofReal hleR).trans ?_
      rw [ENNReal.ofReal_mul (le_of_lt hεR), ENNReal.ofReal_natCast]
      have hcoe : (ε : ℝ≥0∞) = ENNReal.ofReal (ε : ℝ) := ENNReal.coe_nnreal_eq ε
      rw [hcoe]
    filter_upwards [hbudgetP, hExtra] with n hbn hkn
    calc ((b n + K * paperH n : ℕ) : ℝ≥0∞)
        = (b n : ℝ≥0∞) + ((K * paperH n : ℕ) : ℝ≥0∞) := by rw [Nat.cast_add]
      _ ≤ (entanglementCost (ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)) + (ε : ℝ≥0∞)) * (n : ℝ≥0∞)
            + (ε : ℝ≥0∞) * (n : ℝ≥0∞) := add_le_add hbn hkn
      _ = (entanglementCost (ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)) + (ε : ℝ≥0∞) + (ε : ℝ≥0∞))
            * (n : ℝ≥0∞) := by rw [← add_mul]
      _ = (entanglementCost (ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)) + (δ : ℝ≥0∞))
            * (n : ℝ≥0∞) := by
          rw [add_assoc, h2ε_enn]
      _ ≤ r * (n : ℝ≥0∞) := mul_le_mul_of_nonneg_right (le_of_lt hltδ)
        (zero_le : (0 : ℝ≥0∞) ≤ (n : ℝ≥0∞))

end

end Decoupling.LOCC
