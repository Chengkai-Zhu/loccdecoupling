import Decoupling.LOCC.Core
import QIT.Classical.Ensemble
import QIT.Util.TensorPower
import QIT.Symmetry.TensorPowerSplit
import QIT.States.Product
import QIT.Entanglement.MaximallyEntangled
import QIT.Protocols.FQSW.Core
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fintype.Powerset

/-!
# Forced insertion of product pairs and the second-moment bound

This module formalizes the "shortage hidden by a random permutation"
computation of Supplement S6.2, Eq. `sm:eq:forced` (and the main-text
statement Eq. `eq:weight`):

* the convex decomposition `ρ = w χ + (1 - w) ω` of a state `ρ` whose support
  contains a unit product vector, with `0 < w < 1` below the smallest positive
  eigenvalue of `ρ` and `χ` the rank-one projector onto that product vector;
* the Bernoulli ensemble `ρ_z = ⊗_i ρ_{z_i}` (`ρ_1 = χ`, `ρ_0 = ω`) whose
  average is `α_n = ρ^{⊗n}`;
* the insertion-plus-shuffle state `β_k`, defined both as the uniform average
  over `k`-subsets of positions occupied by `χ` and as the uniform average
  over permutations of `α_{n-k} ⊗ χ^{⊗k}`, and the identity
  `β_k = E[W ρ_z]` with `W(z) = E_S w^{-k} 1_{z_i = 1 ∀ i ∈ S}`;
* the second-moment identities and inequalities
  `V = E W² = E_{S,T} w^{|S∪T|-2k} = E_{S,T} w^{-|S∩T|}`
  `≤ (1 + (w^{-1}-1) k/n)^k ≤ exp((w^{-1}-1) k²/n)`;
* an actual adaptive `MultiRoundLOCC` tree for insertion plus uniform shuffle
  with zero Bell cost, whose realization maps `α_{n-k}` to `β_k`;
* a sequential-composition operator for `MultiRoundLOCC` with a `maxBellCost`
  bound.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix NNReal Kronecker

open QIT

namespace Decoupling.Converse

noncomputable section

universe u v w x y z

/-! ## Probability weights and weighted averages of states -/

/-- A probability weight on a finite index type, as real numbers. -/
structure IsProbability {ι : Type w} [Fintype ι] (q : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ q i
  sum_eq_one : (∑ i, q i) = 1

/-- Weighted average of a finite family of states. -/
def probAverage {ι : Type w} [Fintype ι] {α : Type u} [Fintype α] [DecidableEq α]
    (q : ι → ℝ) (hq : IsProbability q) (σ : ι → State α) : State α where
  matrix := ∑ i, q i • (σ i).matrix
  pos := Matrix.posSemidef_sum Finset.univ fun i _ =>
    (σ i).pos.smul (hq.nonneg i)
  trace_eq_one := by
    simp only [Matrix.trace_sum, Matrix.trace_smul]
    have hsum : (∑ i, q i • (1 : ℂ)) = 1 := by
      calc
        (∑ i, q i • (1 : ℂ)) = ∑ i, ((q i : ℝ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Complex.real_smul]
          simp
        _ = ((∑ i, q i : ℝ) : ℂ) := by simp
        _ = 1 := by rw [hq.sum_eq_one]; norm_num
    calc
      (∑ i, q i • (σ i).matrix.trace) = ∑ i, q i • (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [(σ i).trace_eq_one]
      _ = 1 := hsum

@[simp]
theorem probAverage_matrix {ι : Type w} [Fintype ι] {α : Type u} [Fintype α]
    [DecidableEq α] (q : ι → ℝ) (hq : IsProbability q) (σ : ι → State α) :
    (probAverage q hq σ).matrix = ∑ i, q i • (σ i).matrix := rfl

/-- The weighted average of a constant family is that state. -/
theorem probAverage_const {ι : Type w} [Fintype ι] {α : Type u} [Fintype α]
    [DecidableEq α] (q : ι → ℝ) (hq : IsProbability q) (σ : State α) :
    probAverage q hq (fun _ => σ) = σ := by
  apply State.ext
  rw [probAverage_matrix]
  have h : (∑ i, q i • σ.matrix) = (∑ i, q i) • σ.matrix := by
    rw [Finset.sum_smul]
  rw [h, hq.sum_eq_one, one_smul]

/-! ## Tensor powers of states and products: entrywise formulas -/

/-- The product state over a finite sequence of states has entrywise product
matrix in the `tensorPowerEquiv` coordinate system. -/
theorem productState_matrix_apply {α : Type u} [Fintype α] [DecidableEq α] :
    (n : ℕ) → (states : Fin n → State α) → (x y : TensorPower α n) →
      (productState states).matrix x y =
        ∏ i : Fin n, (states i).matrix (tensorPowerEquiv n x i) (tensorPowerEquiv n y i)
  | 0, states, x, y => by
      cases x
      cases y
      change (State.unit.matrix PUnit.unit PUnit.unit) = 1
      rw [State.unit]
      simp
  | n + 1, states, x, y => by
      rcases x with ⟨x0, xs⟩
      rcases y with ⟨y0, ys⟩
      rw [productState_succ]
      change Matrix.kronecker (states 0).matrix (productState (states ·.succ)).matrix
          (x0, xs) (y0, ys) =
        ∏ i : Fin (n + 1), (states i).matrix
          (tensorPowerEquiv (n + 1) (x0, xs) i)
          (tensorPowerEquiv (n + 1) (y0, ys) i)
      rw [Matrix.kronecker, Matrix.kroneckerMap_apply]
      rw [productState_matrix_apply n (fun i => states i.succ) xs ys]
      rw [Fin.prod_univ_succ]
      rfl

/-- Coordinate reading of `tensorPowerProdEquiv.symm`. -/
theorem tensorPowerEquiv_prodEquiv_symm {a b : Type u} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (n : ℕ)
    (x : Prod (TensorPower a n) (TensorPower b n)) (t : Fin n) :
    tensorPowerEquiv (a := Prod a b) n ((tensorPowerProdEquiv a b n).symm x) t =
      (tensorPowerEquiv (a := a) n x.1 t, tensorPowerEquiv (a := b) n x.2 t) := by
  rcases x with ⟨xA, xB⟩
  have h1 := TensorPower.tensorPowerProdEquiv_fst n
    ((tensorPowerProdEquiv a b n).symm (xA, xB)) t
  have h2 := TensorPower.tensorPowerProdEquiv_snd n
    ((tensorPowerProdEquiv a b n).symm (xA, xB)) t
  simp only [Equiv.apply_symm_apply] at h1 h2
  exact Prod.ext h1.symm h2.symm

/-- Entrywise formula for the bipartite IID tensor power. -/
theorem tensorPowerBipartite_matrix_apply {a b : Type u} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) (n : ℕ)
    (x y : Prod (TensorPower a n) (TensorPower b n)) :
    (ρ.tensorPowerBipartite n).matrix x y =
      ∏ t : Fin n, ρ.matrix
        (tensorPowerEquiv (a := a) n x.1 t, tensorPowerEquiv (a := b) n x.2 t)
        (tensorPowerEquiv (a := a) n y.1 t, tensorPowerEquiv (a := b) n y.2 t) := by
  rcases x with ⟨xA, xB⟩
  rcases y with ⟨yA, yB⟩
  unfold State.tensorPowerBipartite
  rw [State.reindex_matrix]
  simp only [Matrix.submatrix_apply]
  rw [State.tensorPower_matrix_apply]
  apply Finset.prod_congr rfl
  intro t _
  rw [tensorPowerEquiv_prodEquiv_symm, tensorPowerEquiv_prodEquiv_symm]

/-- Compatibility of `tensorPowerProdEquiv` with the tensor-factor permutation
action `permEquiv`. -/
theorem tensorPowerProdEquiv_permEquiv {a b : Type u} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (n : ℕ) (π : Equiv.Perm (Fin n))
    (z : TensorPower (Prod a b) n) :
    tensorPowerProdEquiv a b n (permEquiv (a := Prod a b) n π z) =
      (permEquiv (a := a) n π (tensorPowerProdEquiv a b n z).1,
        permEquiv (a := b) n π (tensorPowerProdEquiv a b n z).2) := by
  apply Prod.ext
  · apply (tensorPowerEquiv (a := a) n).injective
    funext i
    calc
      tensorPowerEquiv (a := a) n (tensorPowerProdEquiv a b n
          (permEquiv (a := Prod a b) n π z)).1 i
          = (tensorPowerEquiv (a := Prod a b) n
              (permEquiv (a := Prod a b) n π z) i).1 :=
            TensorPower.tensorPowerProdEquiv_fst n
              (permEquiv (a := Prod a b) n π z) i
      _ = (tensorPowerEquiv (a := Prod a b) n z (π⁻¹ i)).1 := by
            rw [tensorPowerEquiv_permEquiv]
      _ = tensorPowerEquiv (a := a) n (tensorPowerProdEquiv a b n z).1 (π⁻¹ i) := by
            rw [TensorPower.tensorPowerProdEquiv_fst]
      _ = tensorPowerEquiv (a := a) n
            (permEquiv (a := a) n π (tensorPowerProdEquiv a b n z).1) i := by
            rw [tensorPowerEquiv_permEquiv]
  · apply (tensorPowerEquiv (a := b) n).injective
    funext i
    calc
      tensorPowerEquiv (a := b) n (tensorPowerProdEquiv a b n
          (permEquiv (a := Prod a b) n π z)).2 i
          = (tensorPowerEquiv (a := Prod a b) n
              (permEquiv (a := Prod a b) n π z) i).2 :=
            TensorPower.tensorPowerProdEquiv_snd n
              (permEquiv (a := Prod a b) n π z) i
      _ = (tensorPowerEquiv (a := Prod a b) n z (π⁻¹ i)).2 := by
            rw [tensorPowerEquiv_permEquiv]
      _ = tensorPowerEquiv (a := b) n (tensorPowerProdEquiv a b n z).2 (π⁻¹ i) := by
            rw [TensorPower.tensorPowerProdEquiv_snd]
      _ = tensorPowerEquiv (a := b) n
            (permEquiv (a := b) n π (tensorPowerProdEquiv a b n z).2) i := by
            rw [tensorPowerEquiv_permEquiv]

/-! ## Splitting, appending and permuting tensor positions -/

/-- Coordinate reading of `TensorPower.takeDropEquiv` on the first block. -/
theorem tensorPowerEquiv_takeDropEquiv_fst {α : Type u} [Fintype α] [DecidableEq α]
    (m k : ℕ) (z : TensorPower α (m + k)) (j : Fin m) :
    tensorPowerEquiv (a := α) m ((TensorPower.takeDropEquiv α m k z).1) j =
      tensorPowerEquiv (a := α) (m + k) z (Fin.castAdd k j) := by
  unfold TensorPower.takeDropEquiv TensorPower.finTakeDropEquiv
  simp [Equiv.trans_apply]

/-- Coordinate reading of `TensorPower.takeDropEquiv` on the second block. -/
theorem tensorPowerEquiv_takeDropEquiv_snd {α : Type u} [Fintype α] [DecidableEq α]
    (m k : ℕ) (z : TensorPower α (m + k)) (l : Fin k) :
    tensorPowerEquiv (a := α) k ((TensorPower.takeDropEquiv α m k z).2) l =
      tensorPowerEquiv (a := α) (m + k) z (Fin.natAdd m l) := by
  unfold TensorPower.takeDropEquiv TensorPower.finTakeDropEquiv
  simp [Equiv.trans_apply]

/-- Coordinate reading of the append equivalence. -/
theorem tensorPowerEquiv_appendEquiv_castAdd {α : Type u} [Fintype α] [DecidableEq α]
    (m k : ℕ) (x : TensorPower α m) (y : TensorPower α k) (j : Fin m) :
    tensorPowerEquiv (a := α) (m + k)
        (TensorPower.appendEquiv α m k (x, y)) (Fin.castAdd k j) =
      tensorPowerEquiv (a := α) m x j := by
  have h := tensorPowerEquiv_takeDropEquiv_fst (α := α) m k
    (TensorPower.appendEquiv α m k (x, y)) j
  simpa [TensorPower.appendEquiv] using h.symm

/-- Coordinate reading of the append equivalence on the second block. -/
theorem tensorPowerEquiv_appendEquiv_natAdd {α : Type u} [Fintype α] [DecidableEq α]
    (m k : ℕ) (x : TensorPower α m) (y : TensorPower α k) (l : Fin k) :
    tensorPowerEquiv (a := α) (m + k)
        (TensorPower.appendEquiv α m k (x, y)) (Fin.natAdd m l) =
      tensorPowerEquiv (a := α) k y l := by
  have h := tensorPowerEquiv_takeDropEquiv_snd (α := α) m k
    (TensorPower.appendEquiv α m k (x, y)) l
  simpa [TensorPower.appendEquiv] using h.symm

/-- The append equivalence is determined by its coordinates. -/
theorem tensorPower_appendEquiv_ext {α : Type u} [Fintype α] [DecidableEq α]
    (m k : ℕ) (x x' : TensorPower α m) (y y' : TensorPower α k)
    (hx : tensorPowerEquiv (a := α) m x = tensorPowerEquiv (a := α) m x')
    (hy : tensorPowerEquiv (a := α) k y = tensorPowerEquiv (a := α) k y') :
    TensorPower.appendEquiv α m k (x, y) = TensorPower.appendEquiv α m k (x', y') := by
  apply (tensorPowerEquiv (a := α) (m + k)).injective
  funext i
  induction i using Fin.addCases with
  | left j =>
      rw [tensorPowerEquiv_appendEquiv_castAdd, tensorPowerEquiv_appendEquiv_castAdd,
        hx]
  | right l =>
      rw [tensorPowerEquiv_appendEquiv_natAdd, tensorPowerEquiv_appendEquiv_natAdd,
        hy]

/-- Compatibility of `tensorPowerProdEquiv` with `TensorPower.appendEquiv`. -/
theorem tensorPowerProdEquiv_appendEquiv {a b : Type u} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (m k : ℕ)
    (u : TensorPower (Prod a b) m) (v : TensorPower (Prod a b) k) :
    tensorPowerProdEquiv a b (m + k) (TensorPower.appendEquiv (Prod a b) m k (u, v)) =
      (TensorPower.appendEquiv a m k
          ((tensorPowerProdEquiv a b m u).1, (tensorPowerProdEquiv a b k v).1),
        TensorPower.appendEquiv b m k
          ((tensorPowerProdEquiv a b m u).2, (tensorPowerProdEquiv a b k v).2)) := by
  apply Prod.ext
  · apply (tensorPowerEquiv (a := a) (m + k)).injective
    funext i
    induction i using Fin.addCases with
    | left j =>
        rw [TensorPower.tensorPowerProdEquiv_fst, tensorPowerEquiv_appendEquiv_castAdd,
          tensorPowerEquiv_appendEquiv_castAdd]
        exact (TensorPower.tensorPowerProdEquiv_fst m u j).symm
    | right l =>
        rw [TensorPower.tensorPowerProdEquiv_fst, tensorPowerEquiv_appendEquiv_natAdd,
          tensorPowerEquiv_appendEquiv_natAdd]
        exact (TensorPower.tensorPowerProdEquiv_fst k v l).symm
  · apply (tensorPowerEquiv (a := b) (m + k)).injective
    funext i
    induction i using Fin.addCases with
    | left j =>
        rw [TensorPower.tensorPowerProdEquiv_snd, tensorPowerEquiv_appendEquiv_castAdd,
          tensorPowerEquiv_appendEquiv_castAdd]
        exact (TensorPower.tensorPowerProdEquiv_snd m u j).symm
    | right l =>
        rw [TensorPower.tensorPowerProdEquiv_snd, tensorPowerEquiv_appendEquiv_natAdd,
          tensorPowerEquiv_appendEquiv_natAdd]
        exact (TensorPower.tensorPowerProdEquiv_snd k v l).symm

/-! ## Decomposition of a state around a pure vector in its support -/

/-- A pure vector lies in the support of `ρ` when it is orthogonal to the
kernel of `ρ`. -/
def InSupport {α : Type u} [Fintype α] [DecidableEq α] (ρ : State α) (ψ : PureVector α) : Prop :=
  ∀ v : α → ℂ, ρ.matrix *ᵥ v = 0 → ψ.state.matrix *ᵥ v = 0

/-- `w` is positive and strictly below every positive eigenvalue of `ρ`. -/
def BelowPositiveSpectrum {α : Type u} [Fintype α] [DecidableEq α]
    (ρ : State α) (w : ℝ) : Prop :=
  0 < w ∧ ∀ i : α, ρ.pos.isHermitian.eigenvalues i ≠ 0 →
    w < ρ.pos.isHermitian.eigenvalues i

/-- The eigenvalues of a state sum to one. -/
theorem stateEigenvalues_sum {α : Type u} [Fintype α] [DecidableEq α] (ρ : State α) :
    (∑ i : α, ρ.pos.isHermitian.eigenvalues i) = 1 := by
  have h : (∑ i : α, ((ρ.pos.isHermitian.eigenvalues i : ℝ) : ℂ)) = 1 :=
    (Matrix.IsHermitian.trace_eq_sum_eigenvalues (𝕜 := ℂ)
      (hA := ρ.pos.isHermitian)).symm.trans ρ.trace_eq_one
  exact Complex.ofReal_injective (by simpa using h)

/-- There is a weight `w ∈ (0,1)` below the smallest positive eigenvalue. -/
theorem exists_below_positive_spectrum {α : Type u} [Fintype α] [DecidableEq α]
    (ρ : State α) : ∃ w : ℝ, BelowPositiveSpectrum ρ w ∧ w < 1 := by
  classical
  have hne : Nonempty α := ρ.nonempty
  let lam : α → ℝ := ρ.pos.isHermitian.eigenvalues
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => ρ.pos.eigenvalues_nonneg i
  have hlamsum : (∑ i, lam i) = 1 := stateEigenvalues_sum ρ
  let g : α → ℝ := fun i => if lam i = 0 then 1 else lam i
  have hgpos : ∀ i, 0 < g i := by
    intro i
    by_cases h : lam i = 0
    · simp [g, h]
    · have hpos : 0 < lam i := lt_of_le_of_ne (hlam0 i) (Ne.symm h)
      simp [g, h, hpos]
  let m : ℝ := (Finset.univ : Finset α).inf' Finset.univ_nonempty g
  have hmpos : 0 < m := by
    refine (Finset.lt_inf'_iff _).mpr ?_
    intro i _
    exact hgpos i
  let w : ℝ := min (m / 2) (1 / 2)
  have hw0 : 0 < w := lt_min (by linarith) (by norm_num)
  have hw1 : w < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨w, ⟨hw0, ?_⟩, hw1⟩
  intro i hi
  have hgmi : m ≤ g i := Finset.inf'_le g (Finset.mem_univ i)
  have hne : lam i ≠ 0 := by simpa [lam] using hi
  have hgi : g i = lam i := by simp [g, hne]
  have hwle : w ≤ m / 2 := min_le_left _ _
  have hm2 : m / 2 < m := by linarith
  rw [hgi] at hgmi
  linarith

private lemma mul_star_eq_normSq (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def]
  exact Complex.mul_conj z

private lemma star_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def]
  exact Complex.normSq_eq_conj_mul_self.symm

private lemma pureVector_normSq_sum {α : Type u} [Fintype α] [DecidableEq α]
    (ψ : PureVector α) :
    (∑ i : α, Complex.normSq (ψ.amp i)) = 1 := by
  have h1 : (∑ i : α, ((Complex.normSq (ψ.amp i) : ℝ) : ℂ)) = 1 := by
    calc
      (∑ i : α, ((Complex.normSq (ψ.amp i) : ℝ) : ℂ))
          = ∑ i : α, ψ.amp i * star (ψ.amp i) := by
            apply Finset.sum_congr rfl
            intro i _
            exact (mul_star_eq_normSq (ψ.amp i)).symm
      _ = (rankOneMatrix ψ.amp).trace := by
            simp [Matrix.trace, rankOneMatrix_apply]
      _ = 1 := ψ.trace_rankOne_eq_one
  have h2 : Complex.ofReal (∑ i : α, Complex.normSq (ψ.amp i)) = Complex.ofReal (1 : ℝ) := by
    simpa only [Complex.ofReal_sum, Complex.ofReal_one] using h1
  exact Complex.ofReal_injective h2

private lemma state_spectral_decomposition {α : Type u} [Fintype α] [DecidableEq α]
    (ρ : State α) :
    ρ.matrix =
      (ρ.pos.isHermitian.eigenvectorUnitary : CMatrix α) *
        Matrix.diagonal (fun i => (ρ.pos.isHermitian.eigenvalues i : ℂ)) *
        star (ρ.pos.isHermitian.eigenvectorUnitary : CMatrix α) := by
  simpa [Matrix.IsHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply,
    Function.comp_def] using ρ.pos.isHermitian.spectral_theorem

private lemma eigenUnitary_mul_star {α : Type u} [Fintype α] [DecidableEq α]
    (ρ : State α) :
    (ρ.pos.isHermitian.eigenvectorUnitary : CMatrix α) *
      star (ρ.pos.isHermitian.eigenvectorUnitary : CMatrix α) = 1 := by
  have hmem : (ρ.pos.isHermitian.eigenvectorUnitary : CMatrix α) ∈
      Matrix.unitaryGroup α ℂ := ρ.pos.isHermitian.eigenvectorUnitary.2
  exact Matrix.mem_unitaryGroup_iff.mp hmem

private lemma eigenUnitary_star_mul {α : Type u} [Fintype α] [DecidableEq α]
    (ρ : State α) :
    star (ρ.pos.isHermitian.eigenvectorUnitary : CMatrix α) *
      (ρ.pos.isHermitian.eigenvectorUnitary : CMatrix α) = 1 := by
  have hmem : (ρ.pos.isHermitian.eigenvectorUnitary : CMatrix α) ∈
      Matrix.unitaryGroup α ℂ := ρ.pos.isHermitian.eigenvectorUnitary.2
  exact Matrix.mem_unitaryGroup_iff'.mp hmem

private lemma eigenUnitary_mulVec_star_mulVec {α : Type u} [Fintype α] [DecidableEq α]
    (ρ : State α) (v : α → ℂ) :
    (ρ.pos.isHermitian.eigenvectorUnitary : CMatrix α) *ᵥ
        (star (ρ.pos.isHermitian.eigenvectorUnitary : CMatrix α) *ᵥ v) = v := by
  let U : CMatrix α := (ρ.pos.isHermitian.eigenvectorUnitary : CMatrix α)
  change U *ᵥ (star U *ᵥ v) = v
  rw [Matrix.mulVec_mulVec, eigenUnitary_mul_star ρ, Matrix.one_mulVec]

private lemma eigenUnitary_star_mulVec_normSq_sum {α : Type u} [Fintype α] [DecidableEq α]
    (ρ : State α) (ψ : PureVector α) :
    (∑ i : α, Complex.normSq
      ((star (ρ.pos.isHermitian.eigenvectorUnitary : CMatrix α) *ᵥ ψ.amp) i)) = 1 := by
  let U : CMatrix α := (ρ.pos.isHermitian.eigenvectorUnitary : CMatrix α)
  let ψv : α → ℂ := star U *ᵥ ψ.amp
  have hcomplex : (∑ i : α, ((Complex.normSq (ψv i) : ℝ) : ℂ)) = 1 := by
    calc
      (∑ i : α, ((Complex.normSq (ψv i) : ℝ) : ℂ))
          = ∑ i : α, star (ψv i) * ψv i := by
            apply Finset.sum_congr rfl
            intro i _
            exact (star_mul_self_eq_normSq (ψv i)).symm
      _ = star ψv ⬝ᵥ ψv := rfl
      _ = star ψ.amp ⬝ᵥ ψ.amp := by
            have hstar : star ψv = star ψ.amp ᵥ* U := by
              change star (star U *ᵥ ψ.amp) = star ψ.amp ᵥ* U
              rw [Matrix.star_mulVec]
              change star ψ.amp ᵥ* (Uᴴ)ᴴ = star ψ.amp ᵥ* U
              rw [Matrix.conjTranspose_conjTranspose]
            rw [hstar]
            rw [← Matrix.dotProduct_mulVec (star ψ.amp) U ψv]
            have hmul : U *ᵥ ψv = ψ.amp := eigenUnitary_mulVec_star_mulVec ρ ψ.amp
            rw [hmul]
      _ = ∑ i : α, ψ.amp i * star (ψ.amp i) := by
            simp [dotProduct, mul_comm]
      _ = (rankOneMatrix ψ.amp).trace := by
            simp [Matrix.trace, rankOneMatrix_apply]
      _ = 1 := ψ.trace_rankOne_eq_one
  have h2 : Complex.ofReal (∑ i : α, Complex.normSq (ψv i)) = Complex.ofReal (1 : ℝ) := by
    simpa only [Complex.ofReal_sum, Complex.ofReal_one] using hcomplex
  exact Complex.ofReal_injective h2

private lemma eigenCoordinate_eq_zero_of_support {α : Type u} [Fintype α] [DecidableEq α]
    (ρ : State α) (ψ : PureVector α) (hsupp : InSupport ρ ψ)
    (i : α) (hlam : ρ.pos.isHermitian.eigenvalues i = 0) :
    (star (ρ.pos.isHermitian.eigenvectorUnitary : CMatrix α) *ᵥ ψ.amp) i = 0 := by
  classical
  let U : CMatrix α := (ρ.pos.isHermitian.eigenvectorUnitary : CMatrix α)
  let D : CMatrix α := Matrix.diagonal (fun j => (ρ.pos.isHermitian.eigenvalues j : ℂ))
  let v : α → ℂ := U *ᵥ Pi.single i 1
  have hkernel : ρ.matrix *ᵥ v = 0 := by
    have hρ : ρ.matrix = U * D * star U := state_spectral_decomposition ρ
    have hUU : star U *ᵥ (U *ᵥ Pi.single i 1) = Pi.single i 1 := by
      rw [Matrix.mulVec_mulVec, eigenUnitary_star_mul ρ, Matrix.one_mulVec]
    calc
      ρ.matrix *ᵥ (U *ᵥ Pi.single i 1)
          = (U * D * star U) *ᵥ (U *ᵥ Pi.single i 1) := by rw [hρ]
      _ = U *ᵥ (D *ᵥ (star U *ᵥ (U *ᵥ Pi.single i 1))) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = U *ᵥ (D *ᵥ Pi.single i 1) := by rw [hUU]
      _ = 0 := by
            dsimp [D]
            rw [Matrix.diagonal_mulVec_single]
            simp [hlam]
  have hψv : ψ.state.matrix *ᵥ v = 0 := hsupp v hkernel
  -- Extract the scalar `∑ j, star (ψ.amp j) * v j = 0` from the rank-one equation.
  have htrace := pureVector_normSq_sum ψ
  have hex : ∃ k : α, ψ.amp k ≠ 0 := by
    by_contra h
    push Not at h
    have : (∑ j : α, Complex.normSq (ψ.amp j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp [h j]
    rw [this] at htrace
    norm_num at htrace
  obtain ⟨k, hk⟩ := hex
  have hrow : ψ.amp k * (∑ j : α, star (ψ.amp j) * v j) = 0 := by
    have hkval := congrFun hψv k
    dsimp [PureVector.state, rankOneMatrix] at hkval
    rw [Matrix.mulVec, dotProduct] at hkval
    calc
      ψ.amp k * (∑ j : α, star (ψ.amp j) * v j)
          = ∑ j : α, ψ.amp k * star (ψ.amp j) * v j := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = (∑ j : α, ψ.amp k * star (ψ.amp j) * v j) := rfl
      _ = 0 := hkval
  have hsum : (∑ j : α, star (ψ.amp j) * v j) = 0 :=
    (mul_eq_zero.mp hrow).resolve_left hk
  -- The coordinate ψ̃ i is the conjugate of this sum.
  have hv : ∀ j : α, v j = U j i := by
    intro j
    change (U *ᵥ Pi.single i (1 : ℂ)) j = U j i
    rw [Matrix.mulVec_single_one]
    rfl
  have hcoord : (star U *ᵥ ψ.amp) i =
      star (∑ j : α, star (ψ.amp j) * v j) := by
    have h1 : (star U *ᵥ ψ.amp) i = ∑ j : α, star (U j i) * ψ.amp j := by
      simp [Matrix.mulVec, dotProduct, Matrix.star_apply]
    have h2 : star (∑ j : α, star (ψ.amp j) * v j) =
        ∑ j : α, star (U j i) * ψ.amp j := by
      calc
        star (∑ j : α, star (ψ.amp j) * v j)
            = ∑ j : α, star (star (ψ.amp j) * v j) := by
              change (starRingEnd ℂ) (∑ j : α, star (ψ.amp j) * v j) =
                ∑ j : α, (starRingEnd ℂ) (star (ψ.amp j) * v j)
              rw [map_sum]
        _ = ∑ j : α, star (U j i) * ψ.amp j := by
              apply Finset.sum_congr rfl
              intro j _
              change (starRingEnd ℂ) ((starRingEnd ℂ) (ψ.amp j) * v j) =
                (starRingEnd ℂ) (U j i) * ψ.amp j
              rw [map_mul]
              simp [hv j, mul_comm]
    rw [h1, h2]
  rw [hcoord, hsum, star_zero]

private lemma rankOne_quadratic_form {α : Type u} [Fintype α] [DecidableEq α]
    (c y : α → ℂ) :
    star y ⬝ᵥ (rankOneMatrix c *ᵥ y) =
      ((Complex.normSq (∑ i : α, star (c i) * y i) : ℝ) : ℂ) := by
  classical
  let s : ℂ := ∑ i : α, star (c i) * y i
  have hstar_s : star s = ∑ i : α, c i * star (y i) := by
    dsimp [s]
    change (starRingEnd ℂ) (∑ i : α, (starRingEnd ℂ) (c i) * y i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul]
    simp
  have hmulvec : rankOneMatrix c *ᵥ y = fun i => c i * s := by
    funext i
    simp only [Matrix.mulVec, dotProduct, rankOneMatrix_apply]
    dsimp [s]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hmulvec, dotProduct]
  calc
    (∑ i : α, star (y i) * (c i * s))
        = (∑ i : α, star (y i) * c i) * s := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = star s * s := by
          rw [hstar_s]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = ((Complex.normSq s : ℝ) : ℂ) := by
          rw [Complex.star_def]
          exact Complex.normSq_eq_conj_mul_self.symm

private lemma rankOne_quadratic_bound {α : Type u} [Fintype α] [DecidableEq α]
    (c y : α → ℂ) (lam : α → ℝ) (w : ℝ)
    (hlam0 : ∀ i, 0 ≤ lam i)
    (hc0 : ∀ i, lam i = 0 → c i = 0)
    (hc1 : (∑ i : α, Complex.normSq (c i)) = 1)
    (hw0 : 0 < w)
    (hw : ∀ i, lam i ≠ 0 → w ≤ lam i) :
    w * Complex.normSq (∑ i : α, star (c i) * y i) ≤
      ∑ i : α, lam i * Complex.normSq (y i) := by
  classical
  let s : ℂ := ∑ i : α, star (c i) * y i
  -- Build the real Cauchy-Schwarz sequences.
  let a : α → ℝ := fun i => if lam i = 0 then 0 else ‖c i‖ / Real.sqrt (lam i)
  let b : α → ℝ := fun i => if lam i = 0 then 0 else Real.sqrt (lam i) * ‖y i‖
  have hana : ∀ i, 0 ≤ a i := by
    intro i
    by_cases h : lam i = 0
    · simp [a, h]
    · have hpos : 0 < lam i := lt_of_le_of_ne (hlam0 i) (Ne.symm h)
      simp only [a, h, ite_false]
      positivity
  have hbnb : ∀ i, 0 ≤ b i := by
    intro i
    by_cases h : lam i = 0
    · simp [b, h]
    · have hpos : 0 < lam i := lt_of_le_of_ne (hlam0 i) (Ne.symm h)
      simp only [b, h, ite_false]
      positivity
  have hnorm_bound : ‖s‖ ≤ ∑ i : α, a i * b i := by
    calc
      ‖s‖ = ‖∑ i : α, star (c i) * y i‖ := rfl
      _ ≤ ∑ i : α, ‖star (c i) * y i‖ := norm_sum_le _ _
      _ = ∑ i : α, ‖c i‖ * ‖y i‖ := by
            apply Finset.sum_congr rfl
            intro i _
            rw [norm_mul, norm_star]
      _ = ∑ i : α, a i * b i := by
            apply Finset.sum_congr rfl
            intro i _
            by_cases h : lam i = 0
            · have hci : c i = 0 := hc0 i h
              simp [a, b, h, hci]
            · have hpos : 0 < lam i := lt_of_le_of_ne (hlam0 i) (Ne.symm h)
              have hsqrt : Real.sqrt (lam i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
              simp only [a, b, h, ite_false]
              field_simp [hsqrt]
  have hsq_bound : ‖s‖ ^ 2 ≤ (∑ i : α, a i * b i) ^ 2 := by
    have hnonneg : 0 ≤ ‖s‖ := norm_nonneg s
    exact pow_le_pow_left₀ hnonneg hnorm_bound 2
  have hcs : (∑ i : α, a i * b i) ^ 2 ≤
      (∑ i : α, a i ^ 2) * (∑ i : α, b i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have ha2 : (∑ i : α, a i ^ 2) ≤ (1 / w) * (∑ i : α, Complex.normSq (c i)) := by
    calc
      (∑ i : α, a i ^ 2) ≤ ∑ i : α, (1 / w) * Complex.normSq (c i) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases h : lam i = 0
        · have hci : c i = 0 := hc0 i h
          simp [a, h, hci]
        · have hpos : 0 < lam i := lt_of_le_of_ne (hlam0 i) (Ne.symm h)
          have hwle : w ≤ lam i := hw i h
          have hsqrt : Real.sqrt (lam i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
          simp only [a, h, ite_false]
          rw [div_pow, Real.sq_sqrt hpos.le, Complex.normSq_eq_norm_sq]
          have hle : 1 / lam i ≤ 1 / w := one_div_le_one_div_of_le hw0 hwle
          calc
            ‖c i‖ ^ 2 / lam i = ‖c i‖ ^ 2 * (1 / lam i) := by ring
            _ ≤ ‖c i‖ ^ 2 * (1 / w) := by
                  exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
            _ = (1 / w) * ‖c i‖ ^ 2 := by ring
      _ = (1 / w) * (∑ i : α, Complex.normSq (c i)) := by
            rw [Finset.mul_sum]
  have hb2 : (∑ i : α, b i ^ 2) = ∑ i : α, lam i * Complex.normSq (y i) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : lam i = 0
    · simp [b, h]
    · have hpos : 0 < lam i := lt_of_le_of_ne (hlam0 i) (Ne.symm h)
      simp only [b, h, ite_false]
      rw [mul_pow, Real.sq_sqrt hpos.le, Complex.normSq_eq_norm_sq]
  have hnorm_sq : Complex.normSq s = ‖s‖ ^ 2 := Complex.normSq_eq_norm_sq s
  have hsum_nonneg : 0 ≤ ∑ i : α, lam i * Complex.normSq (y i) := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (hlam0 i) (Complex.normSq_nonneg _)
  have hchain : w * Complex.normSq s ≤
      w * ((1 / w) * (∑ i : α, Complex.normSq (c i)) *
        (∑ i : α, lam i * Complex.normSq (y i))) := by
    rw [hnorm_sq]
    calc
      w * ‖s‖ ^ 2 = w * ‖s‖ ^ 2 := rfl
      _ ≤ w * (∑ i : α, a i * b i) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_bound hw0.le
      _ ≤ w * ((∑ i : α, a i ^ 2) * (∑ i : α, b i ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs hw0.le
      _ ≤ w * (((1 / w) * (∑ i : α, Complex.normSq (c i))) *
            (∑ i : α, lam i * Complex.normSq (y i))) := by
            apply mul_le_mul_of_nonneg_left _ hw0.le
            exact mul_le_mul ha2 (le_of_eq hb2)
              (by apply Finset.sum_nonneg; intro i _; exact sq_nonneg _)
              (by rw [hc1]; positivity)
      _ = w * ((1 / w) * (∑ i : α, Complex.normSq (c i)) *
            (∑ i : α, lam i * Complex.normSq (y i))) := by ring
  have hwpos : w ≠ 0 := ne_of_gt hw0
  have hsimp : w * ((1 / w) * (∑ i : α, Complex.normSq (c i))) = 1 := by
    rw [hc1]
    field_simp [hwpos]
  have hchain' : w * ‖s‖ ^ 2 ≤
      (w * ((1 / w) * (∑ i : α, Complex.normSq (c i)))) *
        (∑ i : α, lam i * Complex.normSq (y i)) := by
    calc
      w * ‖s‖ ^ 2 ≤ w * ((1 / w) * (∑ i : α, Complex.normSq (c i)) *
          (∑ i : α, lam i * Complex.normSq (y i))) := by
            rw [← hnorm_sq]
            exact hchain
      _ = (w * ((1 / w) * (∑ i : α, Complex.normSq (c i)))) *
          (∑ i : α, lam i * Complex.normSq (y i)) := by ring
  rw [hsimp, one_mul] at hchain'
  have hgoal : w * Complex.normSq s ≤ ∑ i : α, lam i * Complex.normSq (y i) := by
    rw [hnorm_sq]
    exact hchain'
  simpa [s] using hgoal

private lemma diagonal_sub_rankOne_posSemidef {α : Type u} [Fintype α] [DecidableEq α]
    (lam : α → ℝ) (c : α → ℂ) (w : ℝ)
    (hlam0 : ∀ i, 0 ≤ lam i)
    (hc0 : ∀ i, lam i = 0 → c i = 0)
    (hc1 : (∑ i : α, Complex.normSq (c i)) = 1)
    (hw0 : 0 < w)
    (hw : ∀ i, lam i ≠ 0 → w ≤ lam i) :
    (Matrix.diagonal (fun i => (lam i : ℂ)) - w • rankOneMatrix c).PosSemidef := by
  classical
  have hdiag_herm : (Matrix.diagonal (fun i => (lam i : ℂ))).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    by_cases h : i = j
    · subst h
      simp [Matrix.diagonal]
    · have hji : ¬ j = i := fun h' => h h'.symm
      simp [Matrix.diagonal, h, hji]
  have hR_herm : (rankOneMatrix c).IsHermitian := rankOneMatrix_isHermitian c
  have hsmul_herm : (w • rankOneMatrix c).IsHermitian := by
    have hwself : IsSelfAdjoint w := by
      change star w = w
      rfl
    exact hR_herm.smul hwself
  have hHerm : (Matrix.diagonal (fun i => (lam i : ℂ)) - w • rankOneMatrix c).IsHermitian :=
    hdiag_herm.sub hsmul_herm
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm
  intro y
  let D : CMatrix α := Matrix.diagonal (fun i => (lam i : ℂ))
  let R : CMatrix α := rankOneMatrix c
  let s : ℂ := ∑ i : α, star (c i) * y i
  have hquad : star y ⬝ᵥ ((D - w • R) *ᵥ y) =
      ((∑ i : α, lam i * Complex.normSq (y i) - w * Complex.normSq s : ℝ) : ℂ) := by
    have hsub : (D - w • R) *ᵥ y = D *ᵥ y - w • (R *ᵥ y) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
    rw [hsub, dotProduct_sub, dotProduct_smul]
    have hD : star y ⬝ᵥ (D *ᵥ y) =
        ((∑ i : α, lam i * Complex.normSq (y i) : ℝ) : ℂ) := by
      dsimp [D]
      rw [dotProduct]
      have hmv : ∀ i, ((Matrix.diagonal (fun j => (lam j : ℂ))) *ᵥ y) i = (lam i : ℂ) * y i := by
        intro i
        rw [Matrix.mulVec_diagonal]
      simp_rw [hmv]
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hterm : star (y i) * ((lam i : ℂ) * y i) =
          ((lam i * Complex.normSq (y i) : ℝ) : ℂ) := by
        calc
          star (y i) * ((lam i : ℂ) * y i)
              = (star (y i) * (lam i : ℂ)) * y i := (mul_assoc _ _ _).symm
          _ = ((lam i : ℂ) * star (y i)) * y i := by
                rw [mul_comm (star (y i)) (lam i : ℂ)]
          _ = (lam i : ℂ) * (star (y i) * y i) := mul_assoc _ _ _
          _ = (lam i : ℂ) * (Complex.normSq (y i) : ℂ) := by
                rw [star_mul_self_eq_normSq]
          _ = ((lam i * Complex.normSq (y i) : ℝ) : ℂ) := by
                rw [← Complex.ofReal_mul]
      exact hterm
    have hR : star y ⬝ᵥ (R *ᵥ y) = ((Complex.normSq s : ℝ) : ℂ) := by
      dsimp [R, s]
      exact rankOne_quadratic_form c y
    rw [hD, hR]
    have hsmulc : w • ((Complex.normSq s : ℝ) : ℂ) =
        ((w * Complex.normSq s : ℝ) : ℂ) := by
      rw [Complex.real_smul]
      push_cast
      ring
    rw [hsmulc]
    push_cast
    ring
  have hbound : w * Complex.normSq s ≤ ∑ i : α, lam i * Complex.normSq (y i) :=
    rankOne_quadratic_bound c y lam w hlam0 hc0 hc1 hw0 hw
  have hnonneg : 0 ≤ ∑ i : α, lam i * Complex.normSq (y i) - w * Complex.normSq s := by
    linarith
  rw [hquad]
  rw [Complex.le_def]
  constructor
  · simpa using hnonneg
  · simp

/-- The residual matrix `ρ - w |ψ⟩⟨ψ|` is positive semidefinite. -/
theorem state_decomposition_posSemidef {α : Type u} [Fintype α] [DecidableEq α]
    (ρ : State α) (ψ : PureVector α) (w : ℝ)
    (hw : BelowPositiveSpectrum ρ w) (hsupp : InSupport ρ ψ) :
    (ρ.matrix - w • ψ.state.matrix).PosSemidef := by
  classical
  let U : CMatrix α := (ρ.pos.isHermitian.eigenvectorUnitary : CMatrix α)
  let lam : α → ℝ := ρ.pos.isHermitian.eigenvalues
  let c : α → ℂ := star U *ᵥ ψ.amp
  let D : CMatrix α := Matrix.diagonal (fun i => (lam i : ℂ))
  let R : CMatrix α := rankOneMatrix c
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => ρ.pos.eigenvalues_nonneg i
  have hc0 : ∀ i, lam i = 0 → c i = 0 := by
    intro i hi
    exact eigenCoordinate_eq_zero_of_support ρ ψ hsupp i hi
  have hc1 : (∑ i : α, Complex.normSq (c i)) = 1 :=
    eigenUnitary_star_mulVec_normSq_sum ρ ψ
  have hwle : ∀ i, lam i ≠ 0 → w ≤ lam i := by
    intro i hi
    exact (hw.2 i hi).le
  have hDsub : (D - w • R).PosSemidef :=
    diagonal_sub_rankOne_posSemidef lam c w hlam0 hc0 hc1 hw.1 hwle
  have hχ : ψ.state.matrix = U * R * star U := by
    have hconv := QIT.rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose U c
    have hmul : U *ᵥ c = ψ.amp := eigenUnitary_mulVec_star_mulVec ρ ψ.amp
    rw [hmul] at hconv
    simpa [PureVector.state, R, Matrix.star_eq_conjTranspose] using hconv
  have hconj : ρ.matrix - w • ψ.state.matrix = U * (D - w • R) * star U := by
    have hρ : ρ.matrix = U * D * star U := state_spectral_decomposition ρ
    rw [hρ, hχ]
    symm
    calc
      U * (D - w • R) * star U
          = (U * D - U * (w • R)) * star U := by rw [Matrix.mul_sub]
      _ = (U * D - w • (U * R)) * star U := by rw [Matrix.mul_smul]
      _ = U * D * star U - (w • (U * R)) * star U := by rw [Matrix.sub_mul]
      _ = U * D * star U - w • ((U * R) * star U) := by rw [Matrix.smul_mul]
      _ = U * D * star U - w • (U * R * star U) := rfl
  rw [hconj]
  exact hDsub.mul_mul_conjTranspose_same U

/-- The trace of the residual matrix is `1 - w`. -/
theorem state_decomposition_trace {α : Type u} [Fintype α] [DecidableEq α]
    (ρ : State α) (ψ : PureVector α) (w : ℝ) :
    (ρ.matrix - w • ψ.state.matrix).trace = ((1 - w : ℝ) : ℂ) := by
  rw [Matrix.trace_sub, Matrix.trace_smul, ρ.trace_eq_one, ψ.state.trace_eq_one]
  simp [Complex.real_smul, Complex.ofReal_sub]

private lemma state_decomposition_residual_trace_ne_zero {α : Type u} [Fintype α]
    [DecidableEq α] (ρ : State α) (ψ : PureVector α) (w : ℝ) (hw1 : w < 1) :
    (ρ.matrix - w • ψ.state.matrix).trace.re ≠ 0 := by
  rw [state_decomposition_trace ρ ψ w]
  simp only [Complex.ofReal_re]
  exact ne_of_gt (sub_pos.mpr hw1)

/-- The normalized state `ω` in the decomposition `ρ = w χ + (1 - w) ω`. -/
def stateDecompositionOmega {α : Type u} [Fintype α] [DecidableEq α]
    (ρ : State α) (ψ : PureVector α) (w : ℝ)
    (hw : BelowPositiveSpectrum ρ w) (hw1 : w < 1) (hsupp : InSupport ρ ψ) :
    State α :=
  State.normalizePSD (ρ.matrix - w • ψ.state.matrix)
    (state_decomposition_posSemidef ρ ψ w hw hsupp)
    (state_decomposition_residual_trace_ne_zero ρ ψ w hw1)

/-- The decomposition `ρ = w |ψ⟩⟨ψ| + (1 - w) ω` at the state level. -/
theorem state_decomposition_eq {α : Type u} [Fintype α] [DecidableEq α]
    (ρ : State α) (ψ : PureVector α) (w : ℝ)
    (hw : BelowPositiveSpectrum ρ w) (hw1 : w < 1) (hsupp : InSupport ρ ψ) :
    ρ.matrix = w • ψ.state.matrix + (1 - w) •
      (stateDecompositionOmega ρ ψ w hw hw1 hsupp).matrix := by
  have htr : (ρ.matrix - w • ψ.state.matrix).trace.re = 1 - w := by
    rw [state_decomposition_trace ρ ψ w]
    simp
  rw [stateDecompositionOmega, State.normalizePSD_matrix, htr]
  have hsmul : (1 - w) • ((1 - w)⁻¹ • (ρ.matrix - w • ψ.state.matrix)) =
      ρ.matrix - w • ψ.state.matrix := by
    rw [smul_smul]
    have : (1 - w) * (1 - w)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt (sub_pos.mpr hw1))
    rw [this, one_smul]
  rw [hsmul]
  abel

/-- Existence of a state `ω` with `ρ = w χ + (1 - w) ω`. -/
theorem exists_state_decomposition {α : Type u} [Fintype α] [DecidableEq α]
    (ρ : State α) (ψ : PureVector α) (w : ℝ)
    (hw : BelowPositiveSpectrum ρ w) (hw1 : w < 1) (hsupp : InSupport ρ ψ) :
    ∃ ω : State α, ρ.matrix = w • ψ.state.matrix + (1 - w) • ω.matrix :=
  ⟨stateDecompositionOmega ρ ψ w hw hw1 hsupp,
    state_decomposition_eq ρ ψ w hw hw1 hsupp⟩

/-- Every state whose support contains a pure vector decomposes as
`ρ = w |ψ⟩⟨ψ| + (1 - w) ω` for some `0 < w < 1` below its positive spectrum. -/
theorem exists_state_decomposition_of_support {α : Type u} [Fintype α] [DecidableEq α]
    (ρ : State α) (ψ : PureVector α) (hsupp : InSupport ρ ψ) :
    ∃ (w : ℝ) (ω : State α), 0 < w ∧ w < 1 ∧ BelowPositiveSpectrum ρ w ∧
      ρ.matrix = w • ψ.state.matrix + (1 - w) • ω.matrix := by
  obtain ⟨w, hw, hw1⟩ := exists_below_positive_spectrum ρ
  obtain ⟨ω, hω⟩ := exists_state_decomposition ρ ψ w hw hw1 hsupp
  exact ⟨w, ω, hw.1, hw1, hw, hω⟩

/-! ## Bit mixtures and the Bernoulli ensemble -/

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Bernoulli probability of a bit. -/
def bitProb (w : ℝ) : Bool → ℝ
  | true => w
  | false => 1 - w

@[simp] theorem bitProb_true (w : ℝ) : bitProb w true = w := rfl
@[simp] theorem bitProb_false (w : ℝ) : bitProb w false = 1 - w := rfl

theorem bitProb_nonneg {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (b : Bool) :
    0 ≤ bitProb w b := by
  cases b <;> simp [bitProb, hw0, sub_nonneg.mpr hw1]

/-- Weight of a bit string under the IID Bernoulli(`w`) law. -/
def bernoulliBitWeight (w : ℝ) (n : ℕ) (z : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, bitProb w (z i)

theorem bitWeight_nonneg {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (n : ℕ)
    (z : Fin n → Bool) : 0 ≤ bernoulliBitWeight w n z := by
  apply Finset.prod_nonneg
  intro i _
  exact bitProb_nonneg hw0 hw1 (z i)

theorem sum_bitProb (w : ℝ) : (∑ b : Bool, bitProb w b) = 1 := by
  rw [Fintype.sum_bool]
  simp [bitProb]

theorem sum_bitWeight_eq_one {w : ℝ} (_hw0 : 0 ≤ w) (_hw1 : w ≤ 1) (n : ℕ) :
    (∑ z : Fin n → Bool, bernoulliBitWeight w n z) = 1 := by
  have h : (∑ z : Fin n → Bool, ∏ i : Fin n, bitProb w (z i)) =
      ∏ i : Fin n, ∑ b : Bool, bitProb w b :=
    (Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => bitProb w b)).symm
  simp only [bernoulliBitWeight]
  rw [h]
  simp

/-- State selected by a mixture bit: `true ↦ χ`, `false ↦ ω`. -/
def bitState (χ ω : State α) : Bool → State α
  | true => χ
  | false => ω

@[simp] theorem bitState_true (χ ω : State α) : bitState χ ω true = χ := rfl
@[simp] theorem bitState_false (χ ω : State α) : bitState χ ω false = ω := rfl

/-- Product state over all positions selected by a bit string. -/
def bitProductState (χ ω : State α) {n : ℕ} (z : Fin n → Bool) :
    State (TensorPower α n) :=
  productState (fun i => bitState χ ω (z i))

theorem bitProductState_matrix_apply (χ ω : State α) {n : ℕ} (z : Fin n → Bool)
    (x y : TensorPower α n) :
    (bitProductState χ ω z).matrix x y =
      ∏ i : Fin n, (bitState χ ω (z i)).matrix
        (tensorPowerEquiv (a := α) n x i) (tensorPowerEquiv (a := α) n y i) :=
  productState_matrix_apply n (fun i => bitState χ ω (z i)) x y

private def bernoulliProb (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : Bool → ℝ≥0
  | true => ⟨w, hw0⟩
  | false => ⟨1 - w, sub_nonneg.mpr hw1⟩

private lemma bernoulliProb_coe (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (b : Bool) :
    ((bernoulliProb w hw0 hw1 b : ℝ≥0) : ℝ) = bitProb w b := by
  cases b <;> rfl

/-- The finite ensemble of Bernoulli tensor-product states
`ρ_z = ⊗_i (z_i = 1 ? χ : ω)`. -/
def bernoulliEnsemble (χ ω : State α) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (n : ℕ) :
    Ensemble (Fin n → Bool) (TensorPower α n) where
  probs z := ∏ i : Fin n, bernoulliProb w hw0 hw1 (z i)
  weights_sum := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sum, NNReal.coe_one]
    have hcoeprod : ∀ z : Fin n → Bool,
        ((∏ i : Fin n, bernoulliProb w hw0 hw1 (z i) : ℝ≥0) : ℝ) =
          ∏ i : Fin n, ((bernoulliProb w hw0 hw1 (z i) : ℝ≥0) : ℝ) := by
      intro z
      exact NNReal.coe_prod Finset.univ (fun i => bernoulliProb w hw0 hw1 (z i))
    simp_rw [hcoeprod, bernoulliProb_coe]
    exact sum_bitWeight_eq_one hw0 hw1 n
  states z := bitProductState χ ω z

theorem bernoulliEnsemble_probs_coe (χ ω : State α) (w : ℝ) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) (n : ℕ) (z : Fin n → Bool) :
    ((bernoulliEnsemble χ ω w hw0 hw1 n).probs z : ℝ) = bernoulliBitWeight w n z := by
  change ((∏ i : Fin n, bernoulliProb w hw0 hw1 (z i) : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_prod]
  simp [bernoulliProb_coe, bernoulliBitWeight]

theorem bernoulliEnsemble_averageState_eq_tensorPower
    (χ ω ρ : State α) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hdecomp : ρ.matrix = w • χ.matrix + (1 - w) • ω.matrix) (n : ℕ) :
    (bernoulliEnsemble χ ω w hw0 hw1 n).averageState = ρ.tensorPower n := by
  apply State.ext
  ext x y
  rw [State.tensorPower_matrix_apply]
  rw [Ensemble.averageState_matrix]
  simp only [Matrix.sum_apply, Matrix.smul_apply, NNReal.smul_def]
  simp_rw [Complex.real_smul]
  simp_rw [bernoulliEnsemble_probs_coe]
  have hsum : (∑ z : Fin n → Bool, ((bernoulliBitWeight w n z : ℝ) : ℂ) *
      ((bernoulliEnsemble χ ω w hw0 hw1 n).states z).matrix x y) =
      ∑ z : Fin n → Bool, ((bernoulliBitWeight w n z : ℝ) : ℂ) *
        (bitProductState χ ω z).matrix x y := rfl
  rw [hsum]
  have hfactor : ∀ i : Fin n,
      (∑ b : Bool, ((bitProb w b : ℝ) : ℂ) *
          (bitState χ ω b).matrix (tensorPowerEquiv (a := α) n x i)
            (tensorPowerEquiv (a := α) n y i)) =
        ρ.matrix (tensorPowerEquiv (a := α) n x i)
          (tensorPowerEquiv (a := α) n y i) := by
    intro i
    rw [Fintype.sum_bool]
    simp only [bitProb_true, bitProb_false, bitState_true, bitState_false]
    calc
      ((w : ℂ) * χ.matrix (tensorPowerEquiv (a := α) n x i)
            (tensorPowerEquiv (a := α) n y i) +
          ((1 - w : ℝ) : ℂ) * ω.matrix (tensorPowerEquiv (a := α) n x i)
            (tensorPowerEquiv (a := α) n y i))
          = (w • χ.matrix + (1 - w) • ω.matrix)
              (tensorPowerEquiv (a := α) n x i) (tensorPowerEquiv (a := α) n y i) := by
            simp [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_sub]
      _ = ρ.matrix (tensorPowerEquiv (a := α) n x i)
            (tensorPowerEquiv (a := α) n y i) :=
            congrArg (fun M : CMatrix α =>
              M (tensorPowerEquiv (a := α) n x i) (tensorPowerEquiv (a := α) n y i))
              hdecomp.symm
  calc
    (∑ z : Fin n → Bool, ((bernoulliBitWeight w n z : ℝ) : ℂ) *
        (bitProductState χ ω z).matrix x y)
        = ∑ z : Fin n → Bool, ∏ i : Fin n, ((bitProb w (z i) : ℝ) : ℂ) *
            (bitState χ ω (z i)).matrix (tensorPowerEquiv (a := α) n x i)
              (tensorPowerEquiv (a := α) n y i) := by
          apply Finset.sum_congr rfl
          intro z _
          rw [bitProductState_matrix_apply]
          rw [bernoulliBitWeight, Complex.ofReal_prod, Finset.prod_mul_distrib]
    _ = ∏ i : Fin n, ∑ b : Bool, ((bitProb w b : ℝ) : ℂ) *
          (bitState χ ω b).matrix (tensorPowerEquiv (a := α) n x i)
            (tensorPowerEquiv (a := α) n y i) :=
          (Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
            ((bitProb w b : ℝ) : ℂ) *
              (bitState χ ω b).matrix (tensorPowerEquiv (a := α) n x i)
                (tensorPowerEquiv (a := α) n y i))).symm
    _ = ∏ i : Fin n, ρ.matrix (tensorPowerEquiv (a := α) n x i)
          (tensorPowerEquiv (a := α) n y i) := by
          apply Finset.prod_congr rfl
          intro i _
          exact hfactor i

/-! ## Subset states, uniform weights and the insertion state -/

/-- State with `χ` on the positions of `S` and `ρ` on the complement. -/
def chiOnState (χ ρ : State α) {n : ℕ} (S : Finset (Fin n)) :
    State (TensorPower α n) :=
  productState (fun i => if i ∈ S then χ else ρ)

theorem chiOnState_matrix_apply (χ ρ : State α) {n : ℕ} (S : Finset (Fin n))
    (x y : TensorPower α n) :
    (chiOnState χ ρ S).matrix x y =
      ∏ i : Fin n, (if i ∈ S then χ.matrix else ρ.matrix)
        (tensorPowerEquiv (a := α) n x i) (tensorPowerEquiv (a := α) n y i) := by
  unfold chiOnState
  rw [productState_matrix_apply]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i ∈ S <;> simp [h]

/-- The uniform weight on a nonempty finite index type. -/
def uniformWeight {ι : Type w} [Fintype ι] : ι → ℝ :=
  fun _ => (Fintype.card ι : ℝ)⁻¹

theorem isProbability_uniformWeight {ι : Type w} [Fintype ι] [Nonempty ι] :
    IsProbability (uniformWeight (ι := ι)) := by
  constructor
  · intro i
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero (α := ι)
    simp only [uniformWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard

/-- Uniform weight on the `k`-subsets of `Fin n`, viewed as a weight on all
finsets (zero outside `powersetCard k`). -/
def uniformSubsetWeight (n k : ℕ) : Finset (Fin n) → ℝ :=
  fun S => if S ∈ (Finset.univ : Finset (Fin n)).powersetCard k then
    (Nat.choose n k : ℝ)⁻¹ else 0

private lemma card_filter_fin_lt_local {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun j : Fin n => (j : ℕ) < k)).card = k := by
  classical
  let f : Fin k → Fin n := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact congrArg (fun x : Fin n => x.val) hij
  have hS : (Finset.univ.filter (fun j : Fin n => (j : ℕ) < k)) =
      Finset.univ.image f := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hj
      exact ⟨⟨j.val, hj⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  rw [hS, Finset.card_image_of_injective _ hf]
  simp

private lemma exists_subset_card_eq {n k : ℕ} (hk : k ≤ n) :
    ∃ S0 : Finset (Fin n), S0 ∈ (Finset.univ : Finset (Fin n)).powersetCard k := by
  refine ⟨Finset.univ.filter (fun j : Fin n => (j : ℕ) < k), ?_⟩
  rw [Finset.mem_powersetCard]
  exact ⟨Finset.subset_univ _, card_filter_fin_lt_local hk⟩

theorem isProbability_uniformSubsetWeight {n k : ℕ} (hk : k ≤ n) :
    IsProbability (uniformSubsetWeight n k) := by
  classical
  have hCpos : 0 < Nat.choose n k := Nat.choose_pos hk
  constructor
  · intro S
    unfold uniformSubsetWeight
    split_ifs
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_refl 0
  · unfold uniformSubsetWeight
    have hsum : (∑ S : Finset (Fin n),
        (if S ∈ (Finset.univ : Finset (Fin n)).powersetCard k then
          (Nat.choose n k : ℝ)⁻¹ else 0)) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (Nat.choose n k : ℝ)⁻¹ := by
      rw [← Finset.sum_filter]
      congr 1
      ext S
      simp
    rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hC : (Nat.choose n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hCpos)
    exact mul_inv_cancel₀ hC

/-- The last `k` positions of `Fin (m + k)`. -/
def appendBlock (m k : ℕ) : Finset (Fin (m + k)) :=
  Finset.univ.image (Fin.natAdd m)

theorem appendBlock_card (m k : ℕ) : (appendBlock m k).card = k := by
  unfold appendBlock
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j h
    exact (Fin.natAdd_inj m).mp h

theorem mem_appendBlock_natAdd {m k : ℕ} (l : Fin k) :
    Fin.natAdd m l ∈ appendBlock m k :=
  Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩

theorem not_mem_appendBlock_castAdd {m k : ℕ} (j : Fin m) :
    Fin.castAdd k j ∉ appendBlock m k := by
  intro h
  rcases Finset.mem_image.mp h with ⟨l, _, heq⟩
  have hval := congrArg Fin.val heq
  simp [Fin.castAdd, Fin.natAdd] at hval
  omega

theorem mem_image_perm_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (B : Finset (Fin n))
    (i : Fin n) : π i ∈ B.image π ↔ i ∈ B := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨j, hj, hji⟩
    have hji' : j = i := π.injective hji
    simpa [hji'] using hj
  · intro h
    exact Finset.mem_image.mpr ⟨i, h, rfl⟩

/-- The state `α_{n-k} ⊗ χ^{⊗k}` appended into `n = m + k` positions. -/
def appendStateWithChi (χ ρ : State α) (m k : ℕ) : State (TensorPower α (m + k)) :=
  ((ρ.tensorPower m).prod (χ.tensorPower k)).reindex (TensorPower.appendEquiv α m k)

/-- Uniform average over permutations of the appended state. -/
def permutationAverageState (χ ρ : State α) (m k : ℕ) :
    State (TensorPower α (m + k)) :=
  probAverage (uniformWeight (ι := Equiv.Perm (Fin (m + k))))
    (isProbability_uniformWeight (ι := Equiv.Perm (Fin (m + k))))
    (fun π => (appendStateWithChi χ ρ m k).reindex (permEquiv (a := α) (m + k) π))

/-- Uniform average over `k`-subsets of the states with `χ` on the subset. -/
def subsetAverageState (χ ρ : State α) (m k : ℕ) :
    State (TensorPower α (m + k)) :=
  probAverage (uniformSubsetWeight (m + k) k)
    (isProbability_uniformSubsetWeight (by omega))
    (fun S => chiOnState χ ρ S)

theorem appendStateWithChi_reindex_permEquiv (χ ρ : State α) (m k : ℕ)
    (π : Equiv.Perm (Fin (m + k))) :
    (appendStateWithChi χ ρ m k).reindex (permEquiv (a := α) (m + k) π) =
      chiOnState χ ρ ((appendBlock m k).image π) := by
  classical
  apply State.ext
  ext x y
  rw [chiOnState_matrix_apply]
  rw [State.reindex_matrix, Matrix.submatrix_apply]
  unfold appendStateWithChi
  rw [State.reindex_matrix]
  -- rewrite (permEquiv π).symm as permEquiv π.symm
  rw [← permEquiv_symm (a := α) (m + k) π]
  -- matrix of a reindexed matrix
  change ((ρ.tensorPower m).prod (χ.tensorPower k)).matrix
      (TensorPower.takeDropEquiv α m k (permEquiv (a := α) (m + k) π.symm x))
      (TensorPower.takeDropEquiv α m k (permEquiv (a := α) (m + k) π.symm y)) = _
  rw [State.prod]
  change Matrix.kronecker (ρ.tensorPower m).matrix (χ.tensorPower k).matrix
      (TensorPower.takeDropEquiv α m k (permEquiv (a := α) (m + k) π.symm x))
      (TensorPower.takeDropEquiv α m k (permEquiv (a := α) (m + k) π.symm y)) = _
  rw [Matrix.kronecker, Matrix.kroneckerMap_apply]
  rw [State.tensorPower_matrix_apply, State.tensorPower_matrix_apply]
  -- reindex the right product by the permutation π
  rw [show (∏ i : Fin (m + k), (if i ∈ (appendBlock m k).image π then χ.matrix else ρ.matrix)
        (tensorPowerEquiv (a := α) (m + k) x i)
        (tensorPowerEquiv (a := α) (m + k) y i)) =
      ∏ i : Fin (m + k), (if π i ∈ (appendBlock m k).image π then χ.matrix else ρ.matrix)
        (tensorPowerEquiv (a := α) (m + k) x (π i))
        (tensorPowerEquiv (a := α) (m + k) y (π i)) from
    (Equiv.prod_comp π (fun i => (if i ∈ (appendBlock m k).image π then χ.matrix else ρ.matrix)
      (tensorPowerEquiv (a := α) (m + k) x i)
      (tensorPowerEquiv (a := α) (m + k) y i))).symm]
  -- split the right product over Fin (m+k) into m + k
  rw [Fin.prod_univ_add]
  congr 1
  · -- the m-block
    apply Finset.prod_congr rfl
    intro j _
    have hcoord : tensorPowerEquiv (a := α) m
        ((TensorPower.takeDropEquiv α m k
          (permEquiv (a := α) (m + k) π.symm x)).1) j =
        tensorPowerEquiv (a := α) (m + k) x (π (Fin.castAdd k j)) := by
      rw [tensorPowerEquiv_takeDropEquiv_fst]
      rw [tensorPowerEquiv_permEquiv]
      rw [Equiv.Perm.inv_def]
      rfl
    have hcoord' : tensorPowerEquiv (a := α) m
        ((TensorPower.takeDropEquiv α m k
          (permEquiv (a := α) (m + k) π.symm y)).1) j =
        tensorPowerEquiv (a := α) (m + k) y (π (Fin.castAdd k j)) := by
      rw [tensorPowerEquiv_takeDropEquiv_fst]
      rw [tensorPowerEquiv_permEquiv]
      rw [Equiv.Perm.inv_def]
      rfl
    rw [hcoord, hcoord']
    have hnot : π (Fin.castAdd k j) ∉ (appendBlock m k).image π := by
      rw [mem_image_perm_iff]
      exact not_mem_appendBlock_castAdd j
    simp [hnot]
  · apply Finset.prod_congr rfl
    intro l _
    have hcoord : tensorPowerEquiv (a := α) k
        ((TensorPower.takeDropEquiv α m k
          (permEquiv (a := α) (m + k) π.symm x)).2) l =
        tensorPowerEquiv (a := α) (m + k) x (π (Fin.natAdd m l)) := by
      rw [tensorPowerEquiv_takeDropEquiv_snd]
      rw [tensorPowerEquiv_permEquiv]
      rw [Equiv.Perm.inv_def]
      rfl
    have hcoord' : tensorPowerEquiv (a := α) k
        ((TensorPower.takeDropEquiv α m k
          (permEquiv (a := α) (m + k) π.symm y)).2) l =
        tensorPowerEquiv (a := α) (m + k) y (π (Fin.natAdd m l)) := by
      rw [tensorPowerEquiv_takeDropEquiv_snd]
      rw [tensorPowerEquiv_permEquiv]
      rw [Equiv.Perm.inv_def]
      rfl
    rw [hcoord, hcoord']
    have hmem : π (Fin.natAdd m l) ∈ (appendBlock m k).image π := by
      rw [mem_image_perm_iff]
      exact mem_appendBlock_natAdd l
    simp [hmem]

private lemma subtypeCongr_apply_of_mem {β : Type*} {p q : β → Prop} [DecidablePred p]
    [DecidablePred q] (e : {x // p x} ≃ {x // q x}) (f : {x // ¬p x} ≃ {x // ¬q x})
    {x : β} (h : p x) : Equiv.subtypeCongr e f x = (e ⟨x, h⟩ : β) := by
  classical
  unfold Equiv.subtypeCongr
  simp [Equiv.trans_apply, Equiv.sumCongr_apply, h]

private lemma subtypeCongr_apply_of_not_mem {β : Type*} {p q : β → Prop} [DecidablePred p]
    [DecidablePred q] (e : {x // p x} ≃ {x // q x}) (f : {x // ¬p x} ≃ {x // ¬q x})
    {x : β} (h : ¬p x) : Equiv.subtypeCongr e f x = (f ⟨x, h⟩ : β) := by
  classical
  unfold Equiv.subtypeCongr
  simp [Equiv.trans_apply, Equiv.sumCongr_apply, h]

private lemma exists_perm_image_eq_of_card {n k : ℕ} {B S : Finset (Fin n)}
    (hB : B.card = k) (hS : S.card = k) :
    ∃ σ : Equiv.Perm (Fin n), B.image σ = S := by
  classical
  let e : {x : Fin n // x ∈ B} ≃ {x : Fin n // x ∈ S} :=
    Finset.equivOfCardEq (s := B) (t := S) (hB.trans hS.symm)
  have hBc : Fintype.card {x : Fin n // ¬ x ∈ B} = n - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hB, Fintype.card_fin]
  have hSc : Fintype.card {x : Fin n // ¬ x ∈ S} = n - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hS, Fintype.card_fin]
  let eC : {x : Fin n // ¬ x ∈ B} ≃ {x : Fin n // ¬ x ∈ S} :=
    Fintype.equivOfCardEq (hBc.trans hSc.symm)
  let σ : Equiv.Perm (Fin n) := Equiv.subtypeCongr e eC
  refine ⟨σ, ?_⟩
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    rw [subtypeCongr_apply_of_mem e eC hy]
    exact (e ⟨y, hy⟩).2
  · intro hx
    refine Finset.mem_image.mpr ⟨σ.symm x, ?_, ?_⟩
    · by_contra hy
      have h := subtypeCongr_apply_of_not_mem e eC hy
      have hx' : x = (eC ⟨σ.symm x, hy⟩ : Fin n) :=
        (Equiv.apply_symm_apply σ x).symm.trans h
      have hnot : ¬ x ∈ S := by
        rw [hx']
        exact (eC ⟨σ.symm x, hy⟩).2
      exact hnot hx
    · exact (Equiv.apply_symm_apply σ x)

private lemma image_perm_mul {α : Type*} [DecidableEq α] (B : Finset α)
    (σ π : Equiv.Perm α) :
    B.image (σ * π) = (B.image π).image σ := by
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨π y, ⟨y, hy, rfl⟩, ?_⟩
    simp [Equiv.Perm.mul_def, Equiv.trans_apply]
  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨y, hy, ?_⟩
    simp [Equiv.Perm.mul_def, Equiv.trans_apply]

private lemma fiber_card_eq_finset {n k : ℕ} {B S T : Finset (Fin n)}
    (hS : S.card = k) (hT : T.card = k) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => B.image π = S)).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => B.image π = T)).card := by
  classical
  obtain ⟨σ, hσ⟩ := exists_perm_image_eq_of_card (B := S) (S := T) hS hT
  have hσinv : T.image σ.symm = S := by
    rw [← hσ, Finset.image_image]
    have hcomp : (σ.symm ∘ σ) = id := by
      funext x
      exact Equiv.symm_apply_apply σ x
    rw [hcomp, Finset.image_id]
  let F : Finset (Fin n) → Finset (Equiv.Perm (Fin n)) :=
    fun U => Finset.univ.filter (fun π => B.image π = U)
  refine Finset.card_bij (fun π _ => σ * π) ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    rw [image_perm_mul, hπ, hσ]
  · intro π1 _ π2 _ h
    exact mul_left_cancel h
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    refine ⟨σ⁻¹ * τ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [image_perm_mul, hτ, Equiv.Perm.inv_def, hσinv]
    · show σ * (σ⁻¹ * τ) = τ
      rw [← mul_assoc, mul_inv_cancel σ, one_mul]

private lemma matrix_entry_probAverage {ι : Type w} [Fintype ι] {β : Type u}
    [Fintype β] [DecidableEq β] (q : ι → ℝ) (hq : IsProbability q)
    (σ : ι → State β) (i j : β) :
    (probAverage q hq σ).matrix i j =
      ∑ k : ι, ((q k : ℝ) : ℂ) * (σ k).matrix i j := by
  rw [probAverage_matrix]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]

/-- The uniform average over `k`-subsets equals the uniform average over all
permutations of `α_{n-k} ⊗ χ^{⊗k}`. -/
theorem subsetAverageState_eq_permutationAverageState (χ ρ : State α) (m k : ℕ) :
    subsetAverageState χ ρ m k = permutationAverageState χ ρ m k := by
  classical
  let n := m + k
  let B := appendBlock m k
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  let Φ : Finset (Fin n) → State (TensorPower α n) := fun S => chiOnState χ ρ S
  let imag : Equiv.Perm (Fin n) → Finset (Fin n) := fun π => B.image π
  let fib : Finset (Fin n) → Finset (Equiv.Perm (Fin n)) :=
    fun S => Finset.univ.filter (fun π => imag π = S)
  have himag_mem : ∀ π : Equiv.Perm (Fin n), imag π ∈ P := by
    intro π
    dsimp [imag, P, B]
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective]
    · exact appendBlock_card m k
    · exact π.injective
  have hB_mem : B ∈ P := by
    dsimp [P, B]
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, appendBlock_card m k⟩
  have hB_card : B.card = k := appendBlock_card m k
  have hCpos : 0 < Nat.choose n k := Nat.choose_pos (by omega : k ≤ n)
  have hCne : (Nat.choose n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hCpos)
  have hK_eq : ∀ S ∈ P, (fib S).card = (fib B).card := by
    intro S hS
    apply fiber_card_eq_finset (B := B)
    · exact (Finset.mem_powersetCard.mp hS).2
    · exact hB_card
  have htot : (∑ S ∈ P, (fib S).card) = Fintype.card (Equiv.Perm (Fin n)) := by
    calc
      (∑ S ∈ P, (fib S).card)
          = ∑ S ∈ P, ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => imag π = S),
              (1 : ℕ) := by
            apply Finset.sum_congr rfl
            intro S _
            rw [Finset.sum_const, Finset.card_eq_sum_ones]
            simp [fib]
      _ = ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), (1 : ℕ) := by
            rw [Finset.sum_fiberwise_of_maps_to (fun π _ => himag_mem π)
              (fun _ => (1 : ℕ))]
      _ = Fintype.card (Equiv.Perm (Fin n)) := by simp
  have hPcard : P.card = Nat.choose n k := by
    dsimp [P, n]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hKsum : (∑ S ∈ P, (fib S).card) = Nat.choose n k * (fib B).card := by
    rw [Finset.sum_congr rfl hK_eq]
    simp [Finset.sum_const, hPcard]
  have hNat : Nat.choose n k * (fib B).card = Fintype.card (Equiv.Perm (Fin n)) := by
    rw [← hKsum, htot]
  have hKreal : ((fib B).card : ℝ) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (Nat.choose n k : ℝ)⁻¹ := by
    have hcast : (Nat.choose n k : ℝ) * ((fib B).card : ℝ) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
      exact_mod_cast hNat
    calc
      ((fib B).card : ℝ) = ((Nat.choose n k : ℝ) * ((fib B).card : ℝ)) /
            (Nat.choose n k : ℝ) := by field_simp [hCne]
      _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / (Nat.choose n k : ℝ) := by rw [hcast]
      _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (Nat.choose n k : ℝ)⁻¹ := by
            rw [div_eq_mul_inv]
  have hcK : (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ((fib B).card : ℝ) =
      (Nat.choose n k : ℝ)⁻¹ := by
    rw [hKreal, ← mul_assoc]
    have hcardne : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
      have : Nonempty (Equiv.Perm (Fin n)) := ⟨1⟩
      exact_mod_cast Fintype.card_ne_zero (α := Equiv.Perm (Fin n))
    rw [inv_mul_cancel₀ hcardne, one_mul]
  apply State.ext
  ext x y
  unfold subsetAverageState permutationAverageState
  rw [matrix_entry_probAverage, matrix_entry_probAverage]
  -- LHS: subset average
  have hL : (∑ S : Finset (Fin n), ((uniformSubsetWeight n k S : ℝ) : ℂ) *
      (chiOnState χ ρ S).matrix x y) =
      ∑ S ∈ P, (((Nat.choose n k : ℝ)⁻¹ : ℝ) : ℂ) * (Φ S).matrix x y := by
    calc
      (∑ S : Finset (Fin n), ((uniformSubsetWeight n k S : ℝ) : ℂ) *
          (chiOnState χ ρ S).matrix x y)
          = ∑ S : Finset (Fin n),
              (if S ∈ P then (((Nat.choose n k : ℝ)⁻¹ : ℝ) : ℂ) * (Φ S).matrix x y else 0) := by
            apply Finset.sum_congr rfl
            intro S _
            by_cases hS : S ∈ P
            · simp [uniformSubsetWeight, P, n, hS, Φ]
            · simp [uniformSubsetWeight, P, n, hS]
      _ = ∑ S ∈ P, (((Nat.choose n k : ℝ)⁻¹ : ℝ) : ℂ) * (Φ S).matrix x y := by
            rw [← Finset.sum_filter]
            congr 1
            ext S
            simp [P]
  -- RHS: permutation average
  have hR : (∑ π : Equiv.Perm (Fin n),
      ((uniformWeight (ι := Equiv.Perm (Fin n)) π : ℝ) : ℂ) *
        ((appendStateWithChi χ ρ m k).reindex
          (permEquiv (a := α) n π)).matrix x y) =
      ∑ S ∈ P, ((uniformWeight (ι := Equiv.Perm (Fin n)) (1 : Equiv.Perm (Fin n)) : ℝ) : ℂ) *
        (((fib B).card : ℕ) : ℂ) * (Φ S).matrix x y := by
    have hstep1 : (∑ π : Equiv.Perm (Fin n),
        ((uniformWeight (ι := Equiv.Perm (Fin n)) π : ℝ) : ℂ) *
          ((appendStateWithChi χ ρ m k).reindex (permEquiv (a := α) n π)).matrix x y) =
        ((uniformWeight (ι := Equiv.Perm (Fin n)) (1 : Equiv.Perm (Fin n)) : ℝ) : ℂ) *
          ∑ π : Equiv.Perm (Fin n), (Φ (imag π)).matrix x y := by
      have hconst : ∀ π : Equiv.Perm (Fin n),
          ((uniformWeight (ι := Equiv.Perm (Fin n)) π : ℝ) : ℂ) =
            ((uniformWeight (ι := Equiv.Perm (Fin n)) (1 : Equiv.Perm (Fin n)) : ℝ) : ℂ) := by
        intro π; rfl
      simp_rw [hconst]
      rw [← Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro π _
      rw [appendStateWithChi_reindex_permEquiv]
    have hsum : (∑ π : Equiv.Perm (Fin n), (Φ (imag π)).matrix x y) =
        ∑ S ∈ P, (((fib B).card : ℕ) : ℂ) * (Φ S).matrix x y := by
      calc
        (∑ π : Equiv.Perm (Fin n), (Φ (imag π)).matrix x y)
            = ∑ S ∈ P, ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => imag π = S),
                (Φ S).matrix x y := by
              rw [Finset.sum_fiberwise_of_maps_to' (fun π _ => himag_mem π)
                (fun S => (Φ S).matrix x y)]
        _ = ∑ S ∈ P, ((fib S).card : ℂ) * (Φ S).matrix x y := by
              apply Finset.sum_congr rfl
              intro S _
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ S ∈ P, (((fib B).card : ℕ) : ℂ) * (Φ S).matrix x y := by
              apply Finset.sum_congr rfl
              intro S hS
              rw [hK_eq S hS]
    rw [hstep1, hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    rw [mul_assoc]
  rw [hL, hR]
  -- compare the two scalar coefficients
  have hcoef : ((uniformWeight (ι := Equiv.Perm (Fin n)) (1 : Equiv.Perm (Fin n)) : ℝ) : ℂ) *
      (((fib B).card : ℕ) : ℂ) =
      (((Nat.choose n k : ℝ)⁻¹ : ℝ) : ℂ) := by
    have h1 : uniformWeight (ι := Equiv.Perm (Fin n)) (1 : Equiv.Perm (Fin n)) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ := rfl
    rw [h1]
    have hcast : (((fib B).card : ℕ) : ℂ) = (((fib B).card : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, ← Complex.ofReal_mul, hcK]
  apply Finset.sum_congr rfl
  intro S _
  rw [hcoef]

/-! ## Conditional laws and the forced-insertion likelihood -/

/-- Local weight of a bit at position `i` when the positions in `S` are forced
to be `1`. -/
def condLocalWeight (w : ℝ) {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (b : Bool) : ℝ :=
  if i ∈ S then (if b then 1 else 0) else bitProb w b

/-- Weight of a bit string under the conditional law that all bits in `S`
are `1` (up to the overall likelihood factor `w^{-|S|}`). -/
def condWeight (w : ℝ) {n : ℕ} (S : Finset (Fin n)) (z : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, condLocalWeight w S i (z i)

theorem condWeight_isProbability {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {n : ℕ}
    (S : Finset (Fin n)) : IsProbability (condWeight w S) := by
  classical
  constructor
  · intro z
    unfold condWeight
    apply Finset.prod_nonneg
    intro i _
    unfold condLocalWeight
    by_cases h : i ∈ S
    · simp only [h, ite_true]
      cases z i <;> norm_num
    · simp only [h, ite_false]
      exact bitProb_nonneg hw0 hw1 (z i)
  · unfold condWeight
    calc
      (∑ z : Fin n → Bool, ∏ i : Fin n,
          (if i ∈ S then (if z i then (1 : ℝ) else 0) else bitProb w (z i)))
          = ∏ i : Fin n, ∑ b : Bool,
              (if i ∈ S then (if b then (1 : ℝ) else 0) else bitProb w b) :=
            (Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
              if i ∈ S then (if b then (1 : ℝ) else 0) else bitProb w b)).symm
      _ = 1 := by
            apply Finset.prod_eq_one
            intro i _
            by_cases h : i ∈ S
            · simp [h]
            · simp [h]

/-- The indicator that all bits in `S` are `1`. -/
def forcedIndicator {n : ℕ} (z : Fin n → Bool) (S : Finset (Fin n)) : ℝ :=
  ∏ i ∈ S, if z i then (1 : ℝ) else 0

theorem forcedIndicator_nonneg {n : ℕ} (z : Fin n → Bool) (S : Finset (Fin n)) :
    0 ≤ forcedIndicator z S := by
  unfold forcedIndicator
  apply Finset.prod_nonneg
  intro i _
  split_ifs <;> norm_num

theorem condWeight_eq_indicator_mul {n : ℕ} (w : ℝ) (hw : w ≠ 0)
    (z : Fin n → Bool) (S : Finset (Fin n)) :
    condWeight w S z = forcedIndicator z S * (w⁻¹) ^ S.card * bernoulliBitWeight w n z := by
  classical
  have hsplit_cond : condWeight w S z =
      (∏ i ∈ S, (if z i then (1 : ℝ) else 0)) * ∏ i ∈ Sᶜ, bitProb w (z i) := by
    unfold condWeight condLocalWeight
    rw [← Finset.prod_mul_prod_compl S]
    congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      simp [hi]
    · apply Finset.prod_congr rfl
      intro i hi
      have hni : i ∉ S := Finset.mem_compl.mp hi
      simp [hni]
  rw [hsplit_cond]
  unfold forcedIndicator
  have hbitW : bernoulliBitWeight w n z =
      (∏ i ∈ S, bitProb w (z i)) * ∏ i ∈ Sᶜ, bitProb w (z i) := by
    unfold bernoulliBitWeight
    rw [← Finset.prod_mul_prod_compl S]
  by_cases hZ : (∏ i ∈ S, if z i then (1 : ℝ) else 0) = 0
  · simp [hZ]
  · have hall : ∀ i ∈ S, z i = true := by
      intro i hi
      by_contra hzi
      have hzi' : z i = false := Bool.eq_false_iff.mpr hzi
      have hzero : (∏ j ∈ S, if z j then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero hi (by simp [hzi'])
      exact hZ hzero
    have hpi : (∏ i ∈ S, if z i then (1 : ℝ) else 0) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      simp [hall i hi]
    have hbitS : (∏ i ∈ S, bitProb w (z i)) = w ^ S.card := by
      calc
        (∏ i ∈ S, bitProb w (z i)) = ∏ i ∈ S, w := by
          apply Finset.prod_congr rfl
          intro i hi
          simp [hall i hi, bitProb]
        _ = w ^ S.card := by rw [Finset.prod_const]
    have hpow : (w⁻¹) ^ S.card * w ^ S.card = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hw, one_pow]
    rw [hbitW, hbitS, hpi]
    simp only [one_mul]
    rw [← mul_assoc, hpow, one_mul]

/-- For a fixed inserted set `S`, the state with `χ` on `S` and `ρ` on the
complement is the conditional-law mixture over `z`. -/
theorem chiOnState_eq_conditionalMixture (χ ω ρ : State α) (w : ℝ) (hw0 : 0 < w)
    (hw1 : w < 1) (hdecomp : ρ.matrix = w • χ.matrix + (1 - w) • ω.matrix)
    {n : ℕ} (S : Finset (Fin n)) :
    chiOnState χ ρ S =
      probAverage (condWeight w S) (condWeight_isProbability hw0.le hw1.le S)
        (fun z => bitProductState χ ω z) := by
  classical
  apply State.ext
  ext x y
  rw [matrix_entry_probAverage]
  rw [chiOnState_matrix_apply]
  have hfactor : ∀ i : Fin n,
      (∑ b : Bool, ((condLocalWeight w S i b : ℝ) : ℂ) *
          (bitState χ ω b).matrix (tensorPowerEquiv (a := α) n x i)
            (tensorPowerEquiv (a := α) n y i)) =
        (if i ∈ S then χ.matrix else ρ.matrix)
          (tensorPowerEquiv (a := α) n x i) (tensorPowerEquiv (a := α) n y i) := by
    intro i
    set a := tensorPowerEquiv (a := α) n x i
    set b := tensorPowerEquiv (a := α) n y i
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      simp only [condLocalWeight, hi, ite_true]
      rw [Fintype.sum_bool]
      simp [bitState]
    · rw [ite_eq_right hi]
      simp only [condLocalWeight, hi, ite_false]
      rw [Fintype.sum_bool]
      simp only [bitProb_true, bitProb_false, bitState_true, bitState_false]
      calc
        ((w : ℂ) * χ.matrix a b + ((1 - w : ℝ) : ℂ) * ω.matrix a b)
            = (w • χ.matrix + (1 - w) • ω.matrix) a b := by
              simp [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_sub]
        _ = ρ.matrix a b := congrArg (fun M : CMatrix α => M a b) hdecomp.symm
  symm
  calc
    (∑ z : Fin n → Bool, ((condWeight w S z : ℝ) : ℂ) * (bitProductState χ ω z).matrix x y)
        = ∑ z : Fin n → Bool, ∏ i : Fin n, ((condLocalWeight w S i (z i) : ℝ) : ℂ) *
            (bitState χ ω (z i)).matrix (tensorPowerEquiv (a := α) n x i)
              (tensorPowerEquiv (a := α) n y i) := by
          apply Finset.sum_congr rfl
          intro z _
          rw [bitProductState_matrix_apply]
          unfold condWeight
          rw [Complex.ofReal_prod, Finset.prod_mul_distrib]
    _ = ∏ i : Fin n, ∑ b : Bool, ((condLocalWeight w S i b : ℝ) : ℂ) *
          (bitState χ ω b).matrix (tensorPowerEquiv (a := α) n x i)
            (tensorPowerEquiv (a := α) n y i) :=
          (Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
            ((condLocalWeight w S i b : ℝ) : ℂ) *
              (bitState χ ω b).matrix (tensorPowerEquiv (a := α) n x i)
                (tensorPowerEquiv (a := α) n y i))).symm
    _ = ∏ i : Fin n, (if i ∈ S then χ.matrix else ρ.matrix)
          (tensorPowerEquiv (a := α) n x i) (tensorPowerEquiv (a := α) n y i) := by
          apply Finset.prod_congr rfl
          intro i _
          exact hfactor i

/-- The forced-insertion likelihood `W(z)` of Eq. `sm:eq:forced`. -/
def forcedWeight (w : ℝ) (n k : ℕ) (z : Fin n → Bool) : ℝ :=
  (Nat.choose n k : ℝ)⁻¹ *
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (w⁻¹) ^ k * forcedIndicator z S

/-- The reweighted Bernoulli probability `q(z) W(z)` of the mixture
`E[W ρ_z]`. -/
def bitMixtureWeight (w : ℝ) (n k : ℕ) (z : Fin n → Bool) : ℝ :=
  bernoulliBitWeight w n z * forcedWeight w n k z

theorem forcedWeight_nonneg {w : ℝ} (hw0 : 0 ≤ w) (n k : ℕ) (z : Fin n → Bool) :
    0 ≤ forcedWeight w n k z := by
  unfold forcedWeight
  apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply Finset.sum_nonneg
  intro S _
  exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hw0) k) (forcedIndicator_nonneg z S)

theorem sum_bitWeight_mul_indicator (w : ℝ) {n : ℕ} (S : Finset (Fin n)) :
    (∑ z : Fin n → Bool, bernoulliBitWeight w n z * forcedIndicator z S) = w ^ S.card := by
  classical
  have hprod : ∀ z : Fin n → Bool,
      (∏ i : Fin n, bitProb w (z i)) * (∏ i ∈ S, if z i then (1 : ℝ) else 0) =
      ∏ i : Fin n,
        (if i ∈ S then bitProb w (z i) * (if z i then (1 : ℝ) else 0)
          else bitProb w (z i)) := by
    intro z
    rw [← Finset.prod_mul_prod_compl S (fun i => bitProb w (z i))]
    have h1 : (∏ i ∈ S, bitProb w (z i)) * (∏ i ∈ Sᶜ, bitProb w (z i)) *
        (∏ i ∈ S, if z i then (1 : ℝ) else 0) =
        (∏ i ∈ S, bitProb w (z i) * (if z i then (1 : ℝ) else 0)) *
          ∏ i ∈ Sᶜ, bitProb w (z i) := by
      calc
        (∏ i ∈ S, bitProb w (z i)) * (∏ i ∈ Sᶜ, bitProb w (z i)) *
            (∏ i ∈ S, if z i then (1 : ℝ) else 0)
            = (∏ i ∈ S, bitProb w (z i)) *
                (∏ i ∈ S, if z i then (1 : ℝ) else 0) * ∏ i ∈ Sᶜ, bitProb w (z i) := by
                  ring
        _ = (∏ i ∈ S, bitProb w (z i) * (if z i then (1 : ℝ) else 0)) *
              ∏ i ∈ Sᶜ, bitProb w (z i) := by
                rw [← Finset.prod_mul_distrib]
    rw [h1]
    rw [← Finset.prod_mul_prod_compl S
      (fun i => if i ∈ S then bitProb w (z i) * (if z i then (1 : ℝ) else 0)
        else bitProb w (z i))]
    congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      simp [hi]
    · apply Finset.prod_congr rfl
      intro i hi
      have hni : i ∉ S := Finset.mem_compl.mp hi
      simp [hni]
  calc
    (∑ z : Fin n → Bool, bernoulliBitWeight w n z * forcedIndicator z S)
        = ∑ z : Fin n → Bool, ∏ i : Fin n,
            (if i ∈ S then bitProb w (z i) * (if z i then (1 : ℝ) else 0)
              else bitProb w (z i)) := by
          apply Finset.sum_congr rfl
          intro z _
          rw [bernoulliBitWeight, forcedIndicator]
          exact hprod z
    _ = ∏ i : Fin n, ∑ b : Bool,
          (if i ∈ S then bitProb w b * (if b then (1 : ℝ) else 0)
            else bitProb w b) :=
          (Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
            if i ∈ S then bitProb w b * (if b then (1 : ℝ) else 0)
              else bitProb w b)).symm
    _ = ∏ i : Fin n, (if i ∈ S then w else 1) := by
          apply Finset.prod_congr rfl
          intro i _
          by_cases hi : i ∈ S
          · simp [hi, bitProb]
          · simp [hi]
    _ = w ^ S.card := by
          rw [← Finset.prod_mul_prod_compl S]
          have h1 : (∏ i ∈ S, (if i ∈ S then w else 1)) = w ^ S.card := by
            calc
              (∏ i ∈ S, (if i ∈ S then w else 1)) = ∏ i ∈ S, w := by
                apply Finset.prod_congr rfl
                intro i hi
                simp [hi]
              _ = w ^ S.card := by rw [Finset.prod_const]
          have h2 : (∏ i ∈ Sᶜ, (if i ∈ S then w else 1)) = 1 := by
            apply Finset.prod_eq_one
            intro i hi
            simp [Finset.mem_compl.mp hi]
          rw [h1, h2, mul_one]

theorem sum_bitWeight_mul_forcedWeight_eq_one {w : ℝ} (hw0 : 0 < w) (_hw1 : w < 1)
    {n k : ℕ} (hk : k ≤ n) :
    (∑ z : Fin n → Bool, bitMixtureWeight w n k z) = 1 := by
  classical
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  have hCpos : 0 < Nat.choose n k := Nat.choose_pos hk
  have hCne : (Nat.choose n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hCpos)
  unfold bitMixtureWeight forcedWeight
  have hswap : (∑ z : Fin n → Bool, bernoulliBitWeight w n z *
      ((Nat.choose n k : ℝ)⁻¹ * ∑ S ∈ P, (w⁻¹) ^ k * forcedIndicator z S)) =
      (Nat.choose n k : ℝ)⁻¹ * ∑ S ∈ P, (w⁻¹) ^ k *
        (∑ z : Fin n → Bool, bernoulliBitWeight w n z * forcedIndicator z S) := by
    calc
      (∑ z : Fin n → Bool, bernoulliBitWeight w n z *
          ((Nat.choose n k : ℝ)⁻¹ * ∑ S ∈ P, (w⁻¹) ^ k * forcedIndicator z S))
          = ∑ z : Fin n → Bool, ∑ S ∈ P,
              (Nat.choose n k : ℝ)⁻¹ * ((w⁻¹) ^ k *
                (bernoulliBitWeight w n z * forcedIndicator z S)) := by
            apply Finset.sum_congr rfl
            intro z _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro S _
            ring
      _ = ∑ S ∈ P, ∑ z : Fin n → Bool,
              (Nat.choose n k : ℝ)⁻¹ * ((w⁻¹) ^ k *
                (bernoulliBitWeight w n z * forcedIndicator z S)) := by
            rw [Finset.sum_comm]
      _ = (Nat.choose n k : ℝ)⁻¹ * ∑ S ∈ P, (w⁻¹) ^ k *
            (∑ z : Fin n → Bool, bernoulliBitWeight w n z * forcedIndicator z S) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro S _
            rw [Finset.mul_sum, Finset.mul_sum]
  rw [hswap]
  have hinner : ∀ S ∈ P, (w⁻¹) ^ k *
      (∑ z : Fin n → Bool, bernoulliBitWeight w n z * forcedIndicator z S) = 1 := by
    intro S hS
    rw [sum_bitWeight_mul_indicator, (Finset.mem_powersetCard.mp hS).2, ← mul_pow,
      inv_mul_cancel₀ hw0.ne', one_pow]
  have hsum1 : (∑ S ∈ P, (w⁻¹) ^ k *
      (∑ z : Fin n → Bool, bernoulliBitWeight w n z * forcedIndicator z S)) =
      (Nat.choose n k : ℝ) := by
    rw [Finset.sum_congr rfl hinner]
    calc
      (∑ S ∈ P, (1 : ℝ)) = (P.card : ℝ) := by simp
      _ = (Nat.choose n k : ℝ) := by
            dsimp [P]
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hsum1, inv_mul_cancel₀ hCne]

theorem bitMixtureWeight_isProbability {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {n k : ℕ} (hk : k ≤ n) : IsProbability (bitMixtureWeight w n k) where
  nonneg z := mul_nonneg (bitWeight_nonneg hw0.le hw1.le n z)
    (forcedWeight_nonneg hw0.le n k z)
  sum_eq_one := sum_bitWeight_mul_forcedWeight_eq_one hw0 hw1 hk

/-- The mixture `E[W ρ_z]` of Eq. `sm:eq:forced`. -/
def forcedMixtureState (χ ω : State α) (w : ℝ) (hw0 : 0 < w) (hw1 : w < 1)
    (n k : ℕ) (hk : k ≤ n) : State (TensorPower α n) :=
  probAverage (bitMixtureWeight w n k) (bitMixtureWeight_isProbability hw0 hw1 hk)
    (fun z => bitProductState χ ω z)

theorem sum_condWeight_eq_bitMixtureWeight {w : ℝ} (hw0 : 0 < w) {n k : ℕ} (_hk : k ≤ n)
    (z : Fin n → Bool) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (Nat.choose n k : ℝ)⁻¹ * condWeight w S z) = bitMixtureWeight w n k z := by
  classical
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  have hterm : ∀ S ∈ P, condWeight w S z =
      forcedIndicator z S * ((w⁻¹) ^ k * bernoulliBitWeight w n z) := by
    intro S hS
    rw [condWeight_eq_indicator_mul w hw0.ne' z S]
    have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    rw [hcard]
    ring
  calc
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (Nat.choose n k : ℝ)⁻¹ * condWeight w S z)
        = (Nat.choose n k : ℝ)⁻¹ *
            ∑ S ∈ P, (forcedIndicator z S * ((w⁻¹) ^ k * bernoulliBitWeight w n z)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro S hS
          rw [hterm S hS]
    _ = (Nat.choose n k : ℝ)⁻¹ * ((∑ S ∈ P, forcedIndicator z S) *
          ((w⁻¹) ^ k * bernoulliBitWeight w n z)) := by
          rw [Finset.sum_mul]
    _ = bitMixtureWeight w n k z := by
          unfold bitMixtureWeight forcedWeight
          rw [← Finset.mul_sum]
          ring

/-- The forced-insertion identity `β_k = E[W ρ_z]` of Eq. `sm:eq:forced`,
stated as an equality of states. -/
theorem subsetAverageState_eq_forcedMixtureState (χ ω ρ : State α) (w : ℝ)
    (hw0 : 0 < w) (hw1 : w < 1)
    (hdecomp : ρ.matrix = w • χ.matrix + (1 - w) • ω.matrix) (m k : ℕ) :
    subsetAverageState χ ρ m k =
      forcedMixtureState χ ω w hw0 hw1 (m + k) k (by omega) := by
  classical
  let P : Finset (Finset (Fin (m + k))) :=
    (Finset.univ : Finset (Fin (m + k))).powersetCard k
  apply State.ext
  ext x y
  unfold subsetAverageState forcedMixtureState
  rw [matrix_entry_probAverage, matrix_entry_probAverage]
  have hL1 : (∑ S : Finset (Fin (m + k)),
      ((uniformSubsetWeight (m + k) k S : ℝ) : ℂ) * (chiOnState χ ρ S).matrix x y) =
      ∑ S : Finset (Fin (m + k)), if S ∈ P then
        ∑ z : Fin (m + k) → Bool, (((Nat.choose (m + k) k : ℝ)⁻¹ : ℝ) : ℂ) *
          (((condWeight w S z : ℝ) : ℂ) * (bitProductState χ ω z).matrix x y) else 0 := by
    apply Finset.sum_congr rfl
    intro S _
    by_cases hS : S ∈ P
    · rw [ite_eq_left hS]
      have hwS : uniformSubsetWeight (m + k) k S = (Nat.choose (m + k) k : ℝ)⁻¹ := by
        simp [uniformSubsetWeight, P, hS]
      rw [hwS]
      have hchi := chiOnState_eq_conditionalMixture χ ω ρ w hw0 hw1 hdecomp S
      rw [hchi, matrix_entry_probAverage]
      rw [Finset.mul_sum]
    · rw [ite_eq_right hS]
      have hwS : uniformSubsetWeight (m + k) k S = 0 := by
        simp [uniformSubsetWeight, P, hS]
      rw [hwS, Complex.ofReal_zero, zero_mul]
  have hL2 : (∑ S : Finset (Fin (m + k)), if S ∈ P then
        ∑ z : Fin (m + k) → Bool, (((Nat.choose (m + k) k : ℝ)⁻¹ : ℝ) : ℂ) *
          (((condWeight w S z : ℝ) : ℂ) * (bitProductState χ ω z).matrix x y) else 0) =
      ∑ z : Fin (m + k) → Bool,
        ((bitMixtureWeight w (m + k) k z : ℝ) : ℂ) *
          (bitProductState χ ω z).matrix x y := by
    have hreal : ∀ z : Fin (m + k) → Bool,
        (∑ S ∈ P, (Nat.choose (m + k) k : ℝ)⁻¹ * condWeight w S z) =
          bitMixtureWeight w (m + k) k z := by
      intro z
      have h := sum_condWeight_eq_bitMixtureWeight (w := w) hw0
        (by omega : k ≤ m + k) z
      simpa [P] using h
    have hcomplex : ∀ z : Fin (m + k) → Bool,
        (∑ S ∈ P, (((Nat.choose (m + k) k : ℝ)⁻¹ : ℝ) : ℂ) *
            ((condWeight w S z : ℝ) : ℂ)) =
          ((bitMixtureWeight w (m + k) k z : ℝ) : ℂ) := by
      intro z
      have h := congrArg (fun r : ℝ => (r : ℂ)) (hreal z)
      simpa [Complex.ofReal_sum, Complex.ofReal_mul] using h
    calc
      (∑ S : Finset (Fin (m + k)), if S ∈ P then
          ∑ z : Fin (m + k) → Bool, (((Nat.choose (m + k) k : ℝ)⁻¹ : ℝ) : ℂ) *
            (((condWeight w S z : ℝ) : ℂ) * (bitProductState χ ω z).matrix x y) else 0)
          = ∑ S : Finset (Fin (m + k)), ∑ z : Fin (m + k) → Bool,
              if S ∈ P then (((Nat.choose (m + k) k : ℝ)⁻¹ : ℝ) : ℂ) *
                (((condWeight w S z : ℝ) : ℂ) * (bitProductState χ ω z).matrix x y) else 0 := by
            apply Finset.sum_congr rfl
            intro S _
            by_cases hS : S ∈ P
            · rw [ite_eq_left hS]
              apply Finset.sum_congr rfl
              intro z _
              rw [ite_eq_left hS]
            · rw [ite_eq_right hS]
              simp [hS]
      _ = ∑ z : Fin (m + k) → Bool, ∑ S : Finset (Fin (m + k)),
              if S ∈ P then (((Nat.choose (m + k) k : ℝ)⁻¹ : ℝ) : ℂ) *
                (((condWeight w S z : ℝ) : ℂ) * (bitProductState χ ω z).matrix x y) else 0 := by
            rw [Finset.sum_comm]
      _ = ∑ z : Fin (m + k) → Bool,
            (∑ S ∈ P, (((Nat.choose (m + k) k : ℝ)⁻¹ : ℝ) : ℂ) *
              ((condWeight w S z : ℝ) : ℂ)) *
              (bitProductState χ ω z).matrix x y := by
            apply Finset.sum_congr rfl
            intro z _
            calc
              (∑ S : Finset (Fin (m + k)), if S ∈ P then
                  (((Nat.choose (m + k) k : ℝ)⁻¹ : ℝ) : ℂ) *
                    (((condWeight w S z : ℝ) : ℂ) *
                      (bitProductState χ ω z).matrix x y) else 0)
                  = ∑ S ∈ P, ((((Nat.choose (m + k) k : ℝ)⁻¹ : ℝ) : ℂ) *
                      ((condWeight w S z : ℝ) : ℂ)) *
                      (bitProductState χ ω z).matrix x y := by
                    rw [← Finset.sum_filter]
                    have hfilt : (Finset.univ : Finset (Finset (Fin (m + k)))).filter
                        (fun S => S ∈ P) = P := by
                      ext S
                      simp
                    rw [hfilt]
                    apply Finset.sum_congr rfl
                    intro S _
                    ring
              _ = (∑ S ∈ P, (((Nat.choose (m + k) k : ℝ)⁻¹ : ℝ) : ℂ) *
                      ((condWeight w S z : ℝ) : ℂ)) *
                      (bitProductState χ ω z).matrix x y := by
                    rw [Finset.sum_mul]
      _ = ∑ z : Fin (m + k) → Bool,
            ((bitMixtureWeight w (m + k) k z : ℝ) : ℂ) *
              (bitProductState χ ω z).matrix x y := by
            apply Finset.sum_congr rfl
            intro z _
            rw [hcomplex z]
  rw [hL1, hL2]

/-! ## Second-moment identities -/

private lemma forcedIndicator_eq_zero_or_one {n : ℕ} (z : Fin n → Bool)
    (S : Finset (Fin n)) :
    forcedIndicator z S = 0 ∨ forcedIndicator z S = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => right; simp [forcedIndicator]
  | @insert a s ha ih =>
      have hprod : forcedIndicator z (insert a s) =
          (if z a then (1 : ℝ) else 0) * forcedIndicator z s := by
        unfold forcedIndicator
        rw [Finset.prod_insert ha]
      rw [hprod]
      cases z a <;> rcases ih with h | h <;> simp [h]

private lemma forcedIndicator_eq_one_iff {n : ℕ} (z : Fin n → Bool)
    (S : Finset (Fin n)) :
    forcedIndicator z S = 1 ↔ ∀ i ∈ S, z i = true := by
  classical
  constructor
  · intro h i hi
    by_contra hzi
    have hzi' : z i = false := by cases hbit : z i <;> simp_all
    have h0 : forcedIndicator z S = 0 := by
      unfold forcedIndicator
      exact Finset.prod_eq_zero hi (by simp [hzi'])
    rw [h0] at h
    norm_num at h
  · intro h
    unfold forcedIndicator
    apply Finset.prod_eq_one
    intro i hi
    simp [h i hi]

private lemma forcedIndicator_eq_zero_iff {n : ℕ} (z : Fin n → Bool)
    (S : Finset (Fin n)) :
    forcedIndicator z S = 0 ↔ ∃ i ∈ S, z i = false := by
  classical
  constructor
  · intro h0
    by_contra hnone
    have hall : ∀ i ∈ S, z i = true := by
      intro i hi
      cases hbit : z i with
      | true => rfl
      | false => exact absurd ⟨i, hi, hbit⟩ hnone
    have h1 := (forcedIndicator_eq_one_iff z S).mpr hall
    rw [h0] at h1
    norm_num at h1
  · rintro ⟨i, hi, hzi⟩
    unfold forcedIndicator
    exact Finset.prod_eq_zero hi (by simp [hzi])

private lemma forcedIndicator_mul_union {n : ℕ} (z : Fin n → Bool)
    (S T : Finset (Fin n)) :
    forcedIndicator z S * forcedIndicator z T = forcedIndicator z (S ∪ T) := by
  classical
  rcases forcedIndicator_eq_zero_or_one z S with hS | hS <;>
  rcases forcedIndicator_eq_zero_or_one z T with hT | hT
  · rw [hS, hT, zero_mul]
    rcases (forcedIndicator_eq_zero_iff z S).mp hS with ⟨i, hi, hzi⟩
    symm
    rw [forcedIndicator_eq_zero_iff]
    exact ⟨i, Finset.mem_union_left T hi, hzi⟩
  · rw [hS, hT, zero_mul]
    rcases (forcedIndicator_eq_zero_iff z S).mp hS with ⟨i, hi, hzi⟩
    symm
    rw [forcedIndicator_eq_zero_iff]
    exact ⟨i, Finset.mem_union_left T hi, hzi⟩
  · rw [hS, hT, mul_zero]
    rcases (forcedIndicator_eq_zero_iff z T).mp hT with ⟨i, hi, hzi⟩
    symm
    rw [forcedIndicator_eq_zero_iff]
    exact ⟨i, Finset.mem_union_right S hi, hzi⟩
  · rw [hS, hT, mul_one]
    have hallS := (forcedIndicator_eq_one_iff z S).mp hS
    have hallT := (forcedIndicator_eq_one_iff z T).mp hT
    symm
    rw [forcedIndicator_eq_one_iff]
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact hallS i h
    · exact hallT i h

/-- Uniform average over pairs of `k`-subsets of `Fin n`. -/
def uniformPairAverage (n k : ℕ)
    (g : Finset (Fin n) → Finset (Fin n) → ℝ) : ℝ :=
  ((Nat.choose n k : ℝ) ^ 2)⁻¹ *
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k, g S T

/-- The second moment `V = E W²` of the forced-insertion likelihood. -/
def forcedSecondMoment (w : ℝ) (n k : ℕ) : ℝ :=
  ∑ z : Fin n → Bool, bernoulliBitWeight w n z * (forcedWeight w n k z) ^ 2

private lemma forcedWeight_sq (w : ℝ) (n k : ℕ) (z : Fin n → Bool) :
    (forcedWeight w n k z) ^ 2 =
      ((Nat.choose n k : ℝ) ^ 2)⁻¹ *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (w⁻¹) ^ (2 * k) * forcedIndicator z (S ∪ T) := by
  classical
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  change ((Nat.choose n k : ℝ)⁻¹ *
      ∑ S ∈ P, (w⁻¹) ^ k * forcedIndicator z S) ^ 2 = _
  rw [mul_pow, inv_pow]
  congr 1
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro T _
  calc
    ((w⁻¹) ^ k * forcedIndicator z S) * ((w⁻¹) ^ k * forcedIndicator z T)
        = ((w⁻¹) ^ k * (w⁻¹) ^ k) * (forcedIndicator z S * forcedIndicator z T) := by
          ring
    _ = (w⁻¹) ^ (2 * k) * forcedIndicator z (S ∪ T) := by
          rw [← pow_add, two_mul, forcedIndicator_mul_union]

/-- `V = E_{S,T} w^{|S∪T|-2k}`. -/
theorem forcedSecondMoment_eq_union (w : ℝ) (n k : ℕ) :
    forcedSecondMoment w n k =
      uniformPairAverage n k (fun S T => (w⁻¹) ^ (2 * k) * w ^ (S ∪ T).card) := by
  classical
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  unfold forcedSecondMoment uniformPairAverage
  change (∑ z : Fin n → Bool, bernoulliBitWeight w n z * (forcedWeight w n k z) ^ 2) =
    ((Nat.choose n k : ℝ) ^ 2)⁻¹ *
      ∑ S ∈ P, ∑ T ∈ P, (w⁻¹) ^ (2 * k) * w ^ (S ∪ T).card
  calc
    (∑ z : Fin n → Bool, bernoulliBitWeight w n z * (forcedWeight w n k z) ^ 2)
        = ∑ z : Fin n → Bool, ∑ S ∈ P, ∑ T ∈ P,
            (((Nat.choose n k : ℝ) ^ 2)⁻¹) *
              ((w⁻¹) ^ (2 * k) * (bernoulliBitWeight w n z * forcedIndicator z (S ∪ T))) := by
          apply Finset.sum_congr rfl
          intro z _
          rw [forcedWeight_sq]
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro S _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro T _
          ring
    _ = ∑ S ∈ P, ∑ T ∈ P, ∑ z : Fin n → Bool,
            (((Nat.choose n k : ℝ) ^ 2)⁻¹) *
              ((w⁻¹) ^ (2 * k) * (bernoulliBitWeight w n z * forcedIndicator z (S ∪ T))) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro S _
          rw [Finset.sum_comm]
    _ = ((Nat.choose n k : ℝ) ^ 2)⁻¹ *
          ∑ S ∈ P, ∑ T ∈ P, (w⁻¹) ^ (2 * k) * w ^ (S ∪ T).card := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro S _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro T _
          calc
            (∑ z : Fin n → Bool, (((Nat.choose n k : ℝ) ^ 2)⁻¹) *
                ((w⁻¹) ^ (2 * k) * (bernoulliBitWeight w n z * forcedIndicator z (S ∪ T))))
                = (((Nat.choose n k : ℝ) ^ 2)⁻¹) * ((w⁻¹) ^ (2 * k) *
                    ∑ z : Fin n → Bool, bernoulliBitWeight w n z * forcedIndicator z (S ∪ T)) := by
                  rw [Finset.mul_sum, Finset.mul_sum]
            _ = (((Nat.choose n k : ℝ) ^ 2)⁻¹) *
                  ((w⁻¹) ^ (2 * k) * w ^ (S ∪ T).card) := by
                  rw [sum_bitWeight_mul_indicator]

private lemma forced_power_eq {w : ℝ} (hw : w ≠ 0) {a b k : ℕ} (h : a + b = 2 * k) :
    (w⁻¹) ^ (2 * k) * w ^ a = (w⁻¹) ^ b := by
  rw [← h, pow_add]
  have hpow : (w⁻¹) ^ a * w ^ a = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hw, one_pow]
  calc
    (w⁻¹) ^ a * (w⁻¹) ^ b * w ^ a
        = ((w⁻¹) ^ a * w ^ a) * (w⁻¹) ^ b := by
          rw [mul_assoc, mul_comm ((w⁻¹) ^ b) (w ^ a), ← mul_assoc]
    _ = (w⁻¹) ^ b := by rw [hpow, one_mul]

/-- `V = E_{S,T} w^{-|S∩T|}`. -/
theorem forcedSecondMoment_eq_inter {w : ℝ} (hw : w ≠ 0) (n k : ℕ) :
    forcedSecondMoment w n k =
      uniformPairAverage n k (fun S T => (w⁻¹) ^ (S ∩ T).card) := by
  classical
  rw [forcedSecondMoment_eq_union]
  unfold uniformPairAverage
  congr 1
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  have hS_card : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hT_card : T.card = k := (Finset.mem_powersetCard.mp hT).2
  have hcard := Finset.card_union_add_card_inter S T
  have hab : (S ∪ T).card + (S ∩ T).card = 2 * k := by omega
  exact forced_power_eq hw hab

/-! ## Combinatorial bounds for Eq. `sm:eq:forced` -/

private lemma choose_sub_ratio_eq_prod {n k l : ℕ} (hk : k ≤ n) (hl : l ≤ k) :
    (Nat.choose (n - l) (k - l) : ℝ) / (Nat.choose n k : ℝ) =
      ∏ i ∈ Finset.range l, ((k - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ) := by
  induction l with
  | zero =>
      simp [Nat.choose_ne_zero hk]
  | succ l ih =>
      have hl' : l ≤ k := Nat.le_of_succ_le hl
      have hln : l < n := by omega
      have hCne : (Nat.choose n k : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hk)
      have hstep : (Nat.choose (n - (l + 1)) (k - (l + 1)) : ℝ) /
          (Nat.choose n k : ℝ) =
          ((Nat.choose (n - l) (k - l) : ℝ) / (Nat.choose n k : ℝ)) *
            (((k - l : ℕ) : ℝ) / ((n - l : ℕ) : ℝ)) := by
        have hmul := Nat.choose_mul (n := n - l) (k := k - l) (s := 1)
          (by omega : 1 ≤ k - l)
        rw [Nat.choose_one_right, Nat.choose_one_right] at hmul
        have hsub1 : n - l - 1 = n - (l + 1) := by omega
        have hsub2 : k - l - 1 = k - (l + 1) := by omega
        rw [hsub1, hsub2] at hmul
        have hmne : ((n - l : ℕ) : ℝ) ≠ 0 := by
          have hpos : 0 < n - l := by omega
          exact_mod_cast (ne_of_gt hpos)
        have hmulR : (Nat.choose (n - l) (k - l) : ℝ) * ((k - l : ℕ) : ℝ) =
            ((n - l : ℕ) : ℝ) *
              (Nat.choose (n - (l + 1)) (k - (l + 1)) : ℝ) := by
          exact_mod_cast hmul
        field_simp [hmne, hCne]
        nlinarith [hmulR]
      rw [Finset.prod_range_succ, ← ih hl']
      exact hstep

private lemma choose_ratio_factor_le {n k l : ℕ} (hk : k ≤ n) (hl : l < k) :
    ((k - l : ℕ) : ℝ) / ((n - l : ℕ) : ℝ) ≤ (k : ℝ) / (n : ℝ) := by
  have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le l) hl
  have hnpos : 0 < n := lt_of_lt_of_le hkpos hk
  have hln : l ≤ n := le_trans (le_of_lt hl) hk
  have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hnsub : (0 : ℝ) < ((n - l : ℕ) : ℝ) := by
    have hpos : 0 < n - l := by omega
    exact_mod_cast hpos
  rw [div_le_div_iff₀ hnsub hnp]
  have hkcast : ((k - l : ℕ) : ℝ) = (k : ℝ) - l := by
    rw [Nat.cast_sub (le_of_lt hl)]
  have hncast : ((n - l : ℕ) : ℝ) = (n : ℝ) - l := by
    rw [Nat.cast_sub hln]
  rw [hkcast, hncast]
  have hkl : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hl0 : (0 : ℝ) ≤ l := by exact_mod_cast Nat.zero_le l
  nlinarith

private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f g : ι → ℝ} (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
      have hfg_a : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
      have hga0 : 0 ≤ g a := le_trans hfa hfg_a
      have ih' : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := ih
        (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      have hf0s : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul hfg_a ih' hf0s hga0

private lemma choose_sub_ratio_le_pow {n k l : ℕ} (hk : k ≤ n) (hl : l ≤ k)
    (_hn : 0 < n) :
    (Nat.choose (n - l) (k - l) : ℝ) / (Nat.choose n k : ℝ) ≤
      ((k : ℝ) / (n : ℝ)) ^ l := by
  rw [choose_sub_ratio_eq_prod hk hl]
  have hfac : ∀ i ∈ Finset.range l,
      ((k - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ) ≤ (k : ℝ) / (n : ℝ) := by
    intro i hi
    have hi_l : i < l := Finset.mem_range.mp hi
    exact choose_ratio_factor_le hk (lt_of_lt_of_le hi_l hl)
  have hnonneg : ∀ i ∈ Finset.range l,
      (0 : ℝ) ≤ ((k - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ) := by
    intro i _
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc
    (∏ i ∈ Finset.range l, ((k - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ))
        ≤ ∏ _i ∈ Finset.range l, ((k : ℝ) / (n : ℝ)) :=
          prod_le_prod_nonneg (Finset.range l) hnonneg (fun i hi => hfac i hi)
    _ = ((k : ℝ) / (n : ℝ)) ^ l := by
          rw [Finset.prod_const, Finset.card_range]

private lemma inv_pow_inter_eq_sum_subsets {n : ℕ} (w : ℝ) (S T : Finset (Fin n)) :
    (w⁻¹) ^ (S ∩ T).card =
      ∑ A ∈ S.powerset, (w⁻¹ - 1) ^ A.card * (if A ⊆ T then (1 : ℝ) else 0) := by
  classical
  calc
    (w⁻¹) ^ (S ∩ T).card
        = ∏ i ∈ S, (if i ∈ T then w⁻¹ else 1) := by
          rw [Finset.prod_ite_mem S T (fun _ => w⁻¹), Finset.prod_const]
    _ = ∏ i ∈ S, (1 + (w⁻¹ - 1) * (if i ∈ T then (1 : ℝ) else 0)) := by
          apply Finset.prod_congr rfl
          intro i _
          by_cases hi : i ∈ T <;> simp [hi]
    _ = ∑ A ∈ S.powerset,
          ∏ i ∈ A, (w⁻¹ - 1) * (if i ∈ T then (1 : ℝ) else 0) := by
          rw [Finset.prod_one_add (f := fun i =>
            (w⁻¹ - 1) * (if i ∈ T then (1 : ℝ) else 0)) S]
    _ = ∑ A ∈ S.powerset, (w⁻¹ - 1) ^ A.card * (if A ⊆ T then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro A hA
          rw [Finset.prod_mul_distrib, Finset.prod_const]
          congr 1
          by_cases h : A ⊆ T
          · rw [ite_eq_left h]
            apply Finset.prod_eq_one
            intro i hi
            simp [h hi]
          · rw [ite_eq_right h]
            by_contra hprod
            have hmem : ∀ i ∈ A, i ∈ T := by
              intro i hi
              by_contra hiT
              have hzero : (∏ j ∈ A, (if j ∈ T then (1 : ℝ) else 0)) = 0 :=
                Finset.prod_eq_zero hi (by simp [hiT])
              exact hprod hzero
            exact h (Finset.subset_iff.mpr hmem)

private lemma fixedS_expect_le_pow {n k : ℕ} {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hk : k ≤ n) (hn : 0 < n) (S : Finset (Fin n)) (hS : S.card = k) :
    (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (w⁻¹) ^ (S ∩ T).card) / (Nat.choose n k : ℝ) ≤
      (1 + (w⁻¹ - 1) * (k : ℝ) / (n : ℝ)) ^ k := by
  classical
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  let c : ℝ := w⁻¹ - 1
  have hc0 : 0 ≤ c := by
    have hle : (1 : ℝ) ≤ w⁻¹ := (one_le_inv₀ hw0).mpr hw1.le
    dsimp [c]; linarith
  have hCne : (Nat.choose n k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hk)
  -- expand each term and exchange sums
  have hsum_eq : (∑ T ∈ P, (w⁻¹) ^ (S ∩ T).card) =
      ∑ A ∈ S.powerset, c ^ A.card *
        ((P.filter (fun T => A ⊆ T)).card : ℝ) := by
    calc
      (∑ T ∈ P, (w⁻¹) ^ (S ∩ T).card)
          = ∑ T ∈ P, ∑ A ∈ S.powerset,
              c ^ A.card * (if A ⊆ T then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro T _
            rw [inv_pow_inter_eq_sum_subsets]
      _ = ∑ A ∈ S.powerset, ∑ T ∈ P,
              c ^ A.card * (if A ⊆ T then (1 : ℝ) else 0) := by
            rw [Finset.sum_comm]
      _ = ∑ A ∈ S.powerset, c ^ A.card *
            ((P.filter (fun T => A ⊆ T)).card : ℝ) := by
            apply Finset.sum_congr rfl
            intro A _
            rw [← Finset.mul_sum]
            congr 1
            rw [← Finset.sum_filter]
            simp
  rw [hsum_eq, Finset.sum_div]
  have hterm : ∀ A ∈ S.powerset,
      c ^ A.card * ((P.filter (fun T => A ⊆ T)).card : ℝ) /
          (Nat.choose n k : ℝ) ≤
        c ^ A.card * ((k : ℝ) / (n : ℝ)) ^ A.card := by
    intro A hA
    have hAS : A ⊆ S := Finset.mem_powerset.mp hA
    have hA_k : A.card ≤ k := by
      have := Finset.card_le_card hAS
      omega
    have hcard : (P.filter (fun T => A ⊆ T)).card =
        Nat.choose (n - A.card) (k - A.card) := by
      have h := Finset.card_filter_powersetCard_subset A
        (Finset.univ : Finset (Fin n)) k (Finset.subset_univ A) (by omega)
      simpa [P, Finset.card_univ, Fintype.card_fin] using h
    have hratio : ((P.filter (fun T => A ⊆ T)).card : ℝ) /
        (Nat.choose n k : ℝ) ≤ ((k : ℝ) / (n : ℝ)) ^ A.card := by
      rw [hcard]
      exact choose_sub_ratio_le_pow hk hA_k hn
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hratio (pow_nonneg hc0 _)
  calc
    (∑ A ∈ S.powerset, c ^ A.card * ((P.filter (fun T => A ⊆ T)).card : ℝ) /
        (Nat.choose n k : ℝ))
        ≤ ∑ A ∈ S.powerset, c ^ A.card * ((k : ℝ) / (n : ℝ)) ^ A.card := by
          apply Finset.sum_le_sum
          intro A hA
          exact hterm A hA
    _ = ∑ A ∈ S.powerset, (c * ((k : ℝ) / (n : ℝ))) ^ A.card := by
          apply Finset.sum_congr rfl
          intro A _
          rw [mul_pow]
    _ = ∑ A ∈ S.powerset, ∏ i ∈ A, c * ((k : ℝ) / (n : ℝ)) := by
          apply Finset.sum_congr rfl
          intro A _
          rw [Finset.prod_const]
    _ = ∏ i ∈ S, (1 + c * ((k : ℝ) / (n : ℝ))) := by
          rw [Finset.prod_one_add (f := fun _ => c * ((k : ℝ) / (n : ℝ))) S]
    _ = (1 + (w⁻¹ - 1) * (k : ℝ) / (n : ℝ)) ^ k := by
          rw [Finset.prod_const, hS]
          congr 1
          dsimp [c]
          ring

/-- First inequality of Eq. `sm:eq:forced`:
`V ≤ (1 + (w^{-1}-1) k/n)^k`. -/
theorem forcedSecondMoment_le_pow {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {n k : ℕ} (hk : k ≤ n) (hn : 0 < n) :
    forcedSecondMoment w n k ≤
      (1 + (w⁻¹ - 1) * (k : ℝ) / (n : ℝ)) ^ k := by
  classical
  rw [forcedSecondMoment_eq_inter hw0.ne']
  unfold uniformPairAverage
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  let C : ℝ := (Nat.choose n k : ℝ)
  let B : ℝ := (1 + (w⁻¹ - 1) * (k : ℝ) / (n : ℝ)) ^ k
  have hCpos : 0 < C := by
    dsimp [C]
    exact_mod_cast Nat.choose_pos hk
  have hCne : C ≠ 0 := ne_of_gt hCpos
  have hPcard : P.card = Nat.choose n k := by
    dsimp [P]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hPcardR : (P.card : ℝ) = C := by
    dsimp [C]
    rw [hPcard]
  change ((C ^ 2)⁻¹ * ∑ S ∈ P, ∑ T ∈ P, (w⁻¹) ^ (S ∩ T).card) ≤ B
  have hSbound : ∀ S ∈ P,
      (∑ T ∈ P, (w⁻¹) ^ (S ∩ T).card) ≤ C * B := by
    intro S hS
    have hS_card : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have h := fixedS_expect_le_pow (w := w) hw0 hw1 hk hn S hS_card
    have h' : (∑ T ∈ P, (w⁻¹) ^ (S ∩ T).card) ≤ B * C :=
      (div_le_iff₀ hCpos).mp h
    simpa [mul_comm] using h'
  have hsum_le : (∑ S ∈ P, ∑ T ∈ P, (w⁻¹) ^ (S ∩ T).card) ≤
      (P.card : ℝ) * (C * B) := by
    calc
      (∑ S ∈ P, ∑ T ∈ P, (w⁻¹) ^ (S ∩ T).card)
          ≤ ∑ S ∈ P, (C * B) := by
            apply Finset.sum_le_sum
            intro S hS
            exact hSbound S hS
      _ = (P.card : ℝ) * (C * B) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hinv_nonneg : 0 ≤ (C ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg C)
  calc
    (C ^ 2)⁻¹ * ∑ S ∈ P, ∑ T ∈ P, (w⁻¹) ^ (S ∩ T).card
        ≤ (C ^ 2)⁻¹ * ((P.card : ℝ) * (C * B)) :=
          mul_le_mul_of_nonneg_left hsum_le hinv_nonneg
    _ = B := by
          rw [hPcardR]
          field_simp [hCne]

/-- Second inequality of Eq. `sm:eq:forced`:
`(1 + (w^{-1}-1) k/n)^k ≤ exp((w^{-1}-1) k²/n)`. -/
theorem forced_pow_le_exp {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {n k : ℕ} (_hk : k ≤ n) (hn : 0 < n) :
    (1 + (w⁻¹ - 1) * (k : ℝ) / (n : ℝ)) ^ k ≤
      Real.exp ((w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ)) := by
  let c : ℝ := w⁻¹ - 1
  let x : ℝ := c * (k : ℝ) / (n : ℝ)
  have hc0 : 0 ≤ c := by
    have hle : (1 : ℝ) ≤ w⁻¹ := (one_le_inv₀ hw0).mpr hw1.le
    dsimp [c]
    linarith
  have hx0 : 0 ≤ x := by
    dsimp [x]
    positivity
  have hbase : 1 + x ≤ Real.exp x := by
    linarith [Real.add_one_le_exp x]
  calc
    (1 + (w⁻¹ - 1) * (k : ℝ) / (n : ℝ)) ^ k
        = (1 + x) ^ k := rfl
    _ ≤ (Real.exp x) ^ k := pow_le_pow_left₀ (by linarith) hbase k
    _ = Real.exp (k * x) := (Real.exp_nat_mul x k).symm
    _ = Real.exp ((w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ)) := by
          congr 1
          dsimp [x, c]
          field_simp [hn.ne']

/-- The second-moment bound `V ≤ exp((w^{-1}-1) k²/n)`. -/
theorem forcedSecondMoment_le_exp {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {n k : ℕ} (hk : k ≤ n) (hn : 0 < n) :
    forcedSecondMoment w n k ≤
      Real.exp ((w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ)) :=
  (forcedSecondMoment_le_pow hw0 hw1 hk hn).trans (forced_pow_le_exp hw0 hw1 hk hn)


end

end Decoupling.Converse


/-! ## Sequential composition of adaptive LOCC trees -/

namespace Decoupling.LOCC

noncomputable section

namespace MultiRoundLOCC

private lemma seq_id_map_comp {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (Φ : MatrixMap α β) :
    (Channel.idChannel β).map.comp Φ = Φ := by
  apply LinearMap.ext
  intro X
  ext i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

private lemma seq_map_comp_id {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (Φ : MatrixMap α β) :
    Φ.comp (Channel.idChannel α).map = Φ := by
  apply LinearMap.ext
  intro X
  ext i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

/-- Sequential composition: run the adaptive tree `P` and then the adaptive tree
`Q` on its output registers. -/
def seq {a b c d e f : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype e] [DecidableEq e] [Fintype f] [DecidableEq f]
    (P : MultiRoundLOCC a b c d) (Q : MultiRoundLOCC c d e f) :
    MultiRoundLOCC a b e f := by
  induction P with
  | terminal A B => exact (Q.prependBob B).prependAlice A
  | alice M cost next ih => exact .alice M cost (fun o => ih o Q)
  | bob M cost next ih => exact .bob M cost (fun o => ih o Q)

/-- The realization of the sequential composition is the composition of the
realizations. -/
theorem seq_realization_map {a b c d e f : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype e] [DecidableEq e] [Fintype f] [DecidableEq f]
    (P : MultiRoundLOCC a b c d) (Q : MultiRoundLOCC c d e f) :
    (seq P Q).realization.map = Q.realization.map.comp P.realization.map := by
  induction P with
  | terminal A B =>
      change ((Q.prependBob B).prependAlice A).realization.map =
        Q.realization.map.comp (A.prod B).map
      rw [prependAlice_realization_map, prependBob_realization_map]
      apply LinearMap.ext
      intro X
      simp only [LinearMap.comp_apply, Channel.prod]
      rw [MatrixMap.kron_comp_apply_general]
      rw [seq_id_map_comp A.map, seq_map_comp_id B.map]
  | alice M cost next ih =>
      apply LinearMap.ext
      intro X
      simp only [seq, realization, instrumentChannel, LinearMap.comp_apply,
        LinearMap.sum_apply]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro o _
      exact LinearMap.congr_fun (ih o Q) _
  | bob M cost next ih =>
      apply LinearMap.ext
      intro X
      simp only [seq, realization, instrumentChannel, LinearMap.comp_apply,
        LinearMap.sum_apply]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro o _
      exact LinearMap.congr_fun (ih o Q) _

/-- Applying the sequentially composed realization is applying `P` then `Q`. -/
theorem seq_realization_applyState {a b c d e f : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype e] [DecidableEq e] [Fintype f] [DecidableEq f]
    (P : MultiRoundLOCC a b c d) (Q : MultiRoundLOCC c d e f)
    (σ : State (Prod a b)) :
    (seq P Q).realization.applyState σ =
      Q.realization.applyState (P.realization.applyState σ) := by
  apply State.ext
  change (seq P Q).realization.map σ.matrix =
    Q.realization.map (P.realization.map σ.matrix)
  rw [seq_realization_map]
  rfl

/-- The Bell-pair cost of a sequential composition is at most the sum of the
two deterministic caps. -/
theorem seq_maxBellCost_le {a b c d e f : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype e] [DecidableEq e] [Fintype f] [DecidableEq f]
    (P : MultiRoundLOCC a b c d) (Q : MultiRoundLOCC c d e f) :
    (seq P Q).maxBellCost ≤ P.maxBellCost + Q.maxBellCost := by
  induction P with
  | terminal A B =>
      change ((Q.prependBob B).prependAlice A).maxBellCost ≤ 0 + Q.maxBellCost
      rw [prependAlice_maxBellCost, prependBob_maxBellCost]
      simp
  | alice M cost next ih =>
      simp only [seq, maxBellCost]
      calc
        Finset.univ.sup (fun o => cost o + (seq (next o) Q).maxBellCost)
            ≤ Finset.univ.sup
                (fun o => cost o + ((next o).maxBellCost + Q.maxBellCost)) := by
              apply Finset.sup_le
              intro o _
              exact (Nat.add_le_add_left (ih o Q) (cost o)).trans
                (Finset.le_sup
                  (f := fun o => cost o + ((next o).maxBellCost + Q.maxBellCost))
                  (Finset.mem_univ o))
        _ ≤ Finset.univ.sup (fun o => cost o + (next o).maxBellCost) +
              Q.maxBellCost := by
              apply Finset.sup_le
              intro o _
              have hle : cost o + (next o).maxBellCost ≤
                  Finset.univ.sup (fun o => cost o + (next o).maxBellCost) :=
                Finset.le_sup (f := fun o => cost o + (next o).maxBellCost)
                  (Finset.mem_univ o)
              calc
                cost o + ((next o).maxBellCost + Q.maxBellCost)
                    = cost o + (next o).maxBellCost + Q.maxBellCost := by
                      rw [Nat.add_assoc]
                _ ≤ Finset.univ.sup (fun o => cost o + (next o).maxBellCost) +
                      Q.maxBellCost := Nat.add_le_add_right hle Q.maxBellCost
  | bob M cost next ih =>
      simp only [seq, maxBellCost]
      calc
        Finset.univ.sup (fun o => cost o + (seq (next o) Q).maxBellCost)
            ≤ Finset.univ.sup
                (fun o => cost o + ((next o).maxBellCost + Q.maxBellCost)) := by
              apply Finset.sup_le
              intro o _
              exact (Nat.add_le_add_left (ih o Q) (cost o)).trans
                (Finset.le_sup
                  (f := fun o => cost o + ((next o).maxBellCost + Q.maxBellCost))
                  (Finset.mem_univ o))
        _ ≤ Finset.univ.sup (fun o => cost o + (next o).maxBellCost) +
              Q.maxBellCost := by
              apply Finset.sup_le
              intro o _
              have hle : cost o + (next o).maxBellCost ≤
                  Finset.univ.sup (fun o => cost o + (next o).maxBellCost) :=
                Finset.le_sup (f := fun o => cost o + (next o).maxBellCost)
                  (Finset.mem_univ o)
              calc
                cost o + ((next o).maxBellCost + Q.maxBellCost)
                    = cost o + (next o).maxBellCost + Q.maxBellCost := by
                      rw [Nat.add_assoc]
                _ ≤ Finset.univ.sup (fun o => cost o + (next o).maxBellCost) +
                      Q.maxBellCost := Nat.add_le_add_right hle Q.maxBellCost

/-- Sequential composition respects deterministic Bell-pair budgets. -/
theorem seq_withinBellBudget {a b c d e f : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype e] [DecidableEq e] [Fintype f] [DecidableEq f]
    (P : MultiRoundLOCC a b c d) (Q : MultiRoundLOCC c d e f)
    {bp bq : ℕ} (hP : P.WithinBellBudget bp) (hQ : Q.WithinBellBudget bq) :
    (seq P Q).WithinBellBudget (bp + bq) :=
  (seq_maxBellCost_le P Q).trans (Nat.add_le_add hP hQ)

end MultiRoundLOCC

end

end Decoupling.LOCC


/-! ## The insertion-plus-shuffle LOCC protocol -/

namespace Decoupling.Converse

noncomputable section

universe u v w x y z

private lemma star_ite_one' (c : Prop) [Decidable c] :
    star (if c then (1 : ℂ) else 0) = if c then (1 : ℂ) else 0 := by
  split_ifs <;> simp

private lemma reindex_map_apply' {α : Type u} {β : Type v} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (Y : CMatrix α) (i j : β) :
    (Channel.reindex e).map Y i j = Y (e.symm i) (e.symm j) := by
  classical
  have hi : ∀ x : α, (if i = e x then (1 : ℂ) else 0) =
      (if x = e.symm i then 1 else 0) := by
    intro x
    by_cases h : x = e.symm i
    · subst h
      simp
    · rw [ite_eq_right h, ite_eq_right]
      intro hie
      have hx : x = e.symm i := by rw [← Equiv.symm_apply_apply e x, hie]
      exact h hx
  have hj : ∀ k : α, star (if j = e k then (1 : ℂ) else 0) =
      (if k = e.symm j then 1 else 0) := by
    intro k
    rw [star_ite_one']
    by_cases h : k = e.symm j
    · subst h
      simp
    · rw [ite_eq_right h, ite_eq_right]
      intro hje
      have hk : k = e.symm j := by rw [← Equiv.symm_apply_apply e k, hje]
      exact h hk
  simp only [Channel.reindex, MatrixMap.ofReferenceIsometry_apply, ReferenceIsometry.ofEquiv,
    Matrix.mul_apply]
  change (∑ k : α, (∑ x : α, (if i = e x then (1 : ℂ) else 0) * Y x k) *
      star (if j = e k then (1 : ℂ) else 0)) = Y (e.symm i) (e.symm j)
  simp only [hi, hj]
  rw [Finset.sum_eq_single (e.symm j)]
  · rw [Finset.sum_eq_single (e.symm i)]
    · simp
    · intro x _ hx
      simp [hx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma appendStateRight_map {α : Type u} [Fintype α] [DecidableEq α]
    {β : Type v} [Fintype β] [DecidableEq β] (τ : State β) (X : CMatrix α) :
    (fqswAppendStateRight (α := α) τ).map X = Matrix.kronecker X τ.matrix := by
  unfold fqswAppendStateRight
  change ((Channel.idChannel α).prod (Channel.prepare (fun _ : PUnit => τ))).map
      ((Channel.reindex (fqswAppendRightUnitEquiv α)).map X) = _
  have hunit : (Channel.reindex (fqswAppendRightUnitEquiv α)).map X =
      Matrix.kronecker X (1 : CMatrix PUnit) := by
    ext i j
    rw [reindex_map_apply']
    rcases i with ⟨i, u⟩
    rcases j with ⟨j, v⟩
    simp [fqswAppendRightUnitEquiv, Matrix.kronecker, Matrix.kroneckerMap_apply]
  rw [hunit, Channel.prod_map_kronecker]
  have hid : (Channel.idChannel α).map X = X := by
    ext i j
    simp [Channel.idChannel, MatrixMap.ofKraus]
  have hprep : (Channel.prepare (fun _ : PUnit => τ)).map
      (1 : CMatrix PUnit) = τ.matrix := by
    rw [Channel.prepare_map]
    simp
  rw [hid, hprep]

/-- Append `k` copies of a fixed state and permute the `m + k` positions by
the equivalence `e`. -/
def appendPermuteEquiv (X : Type u) [Fintype X] [DecidableEq X] (m k : ℕ)
    (π : Equiv.Perm (Fin (m + k))) :
    Prod (TensorPower X m) (TensorPower X k) ≃ TensorPower X (m + k) :=
  (TensorPower.appendEquiv X m k).trans (permEquiv (a := X) (m + k) π)

/-- Local channel: append `ψ^{⊗k}` and apply the tensor-factor permutation
`π`. -/
def appendPermuteChannel {X : Type u} [Fintype X] [DecidableEq X]
    (ψ : PureVector X) (m k : ℕ) (π : Equiv.Perm (Fin (m + k))) :
    Channel (TensorPower X m) (TensorPower X (m + k)) :=
  (Channel.reindex (appendPermuteEquiv X m k π)).comp
    (fqswAppendStateRight (α := TensorPower X m) (ψ.state.tensorPower k))

theorem appendPermuteChannel_map {X : Type u} [Fintype X] [DecidableEq X]
    (ψ : PureVector X) (m k : ℕ) (π : Equiv.Perm (Fin (m + k)))
    (Y : CMatrix (TensorPower X m)) :
    (appendPermuteChannel ψ m k π).map Y =
      (Matrix.kronecker Y (ψ.state.tensorPower k).matrix).submatrix
        (appendPermuteEquiv X m k π).symm (appendPermuteEquiv X m k π).symm := by
  unfold appendPermuteChannel
  change (Channel.reindex (appendPermuteEquiv X m k π)).map
      ((fqswAppendStateRight (α := TensorPower X m) (ψ.state.tensorPower k)).map Y) = _
  rw [appendStateRight_map]
  ext i j
  rw [reindex_map_apply']
  rfl

private lemma appendPermuteEquiv_symm_apply {X : Type u} [Fintype X] [DecidableEq X]
    (m k : ℕ) (π : Equiv.Perm (Fin (m + k))) (x : TensorPower X (m + k)) :
    (appendPermuteEquiv X m k π).symm x =
      TensorPower.takeDropEquiv X m k (permEquiv (a := X) (m + k) π.symm x) := by
  unfold appendPermuteEquiv TensorPower.appendEquiv
  simp [Equiv.trans_apply, permEquiv_symm]

private lemma appendPermuteEquiv_symm_fst_coord {X : Type u} [Fintype X] [DecidableEq X]
    (m k : ℕ) (π : Equiv.Perm (Fin (m + k))) (x : TensorPower X (m + k))
    (j : Fin m) :
    tensorPowerEquiv (a := X) m ((appendPermuteEquiv X m k π).symm x).1 j =
      tensorPowerEquiv (a := X) (m + k) x (π (Fin.castAdd k j)) := by
  rw [appendPermuteEquiv_symm_apply, tensorPowerEquiv_takeDropEquiv_fst,
    tensorPowerEquiv_permEquiv, Equiv.Perm.inv_def]
  rfl

private lemma appendPermuteEquiv_symm_snd_coord {X : Type u} [Fintype X] [DecidableEq X]
    (m k : ℕ) (π : Equiv.Perm (Fin (m + k))) (x : TensorPower X (m + k))
    (l : Fin k) :
    tensorPowerEquiv (a := X) k ((appendPermuteEquiv X m k π).symm x).2 l =
      tensorPowerEquiv (a := X) (m + k) x (π (Fin.natAdd m l)) := by
  rw [appendPermuteEquiv_symm_apply, tensorPowerEquiv_takeDropEquiv_snd,
    tensorPowerEquiv_permEquiv, Equiv.Perm.inv_def]
  rfl

private lemma appendPermuteChannel_map_single {X : Type u} [Fintype X] [DecidableEq X]
    (ψ : PureVector X) (m k : ℕ) (π : Equiv.Perm (Fin (m + k)))
    (i i' : TensorPower X m) (xA yA : TensorPower X (m + k)) :
    (appendPermuteChannel ψ m k π).map (Matrix.single i i' 1) xA yA =
      Matrix.kronecker (Matrix.single i i' 1) (ψ.state.tensorPower k).matrix
        ((appendPermuteEquiv X m k π).symm xA)
        ((appendPermuteEquiv X m k π).symm yA) := by
  rw [appendPermuteChannel_map]
  rfl

open Decoupling.LOCC

private lemma smul_id_traceNonincreasingCP {α : Type u} [Fintype α] [DecidableEq α]
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    MatrixMap.TraceNonincreasingCP ((c : ℂ) • (Channel.idChannel α).map) where
  completelyPositive := by
    rw [MatrixMap.IsCompletelyPositive]
    have hchoi : MatrixMap.choi ((c : ℂ) • (Channel.idChannel α).map) =
        (c : ℂ) • MatrixMap.choi (Channel.idChannel α).map := by
      ext i j
      simp [MatrixMap.choi]
    rw [hchoi]
    have hcC : (0 : ℂ) ≤ (c : ℂ) := by
      rw [Complex.le_def]
      exact ⟨by simpa using hc0, by simp⟩
    exact Matrix.PosSemidef.smul (Channel.idChannel α).completelyPositive hcC
  traceNonincreasing := by
    intro X hX
    rw [LinearMap.smul_apply]
    have hid : (Channel.idChannel α).map X = X := by
      ext i j
      simp [Channel.idChannel, MatrixMap.ofKraus]
    rw [hid]
    change (Matrix.trace ((c : ℂ) • X)).re ≤ X.trace.re
    rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have htr : 0 ≤ X.trace.re := (Matrix.PosSemidef.trace_nonneg hX).1
    nlinarith [hc0, hc1, htr]

def uniformPermScalar (n : ℕ) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹

private lemma uniformPermScalar_nonneg (n : ℕ) : 0 ≤ uniformPermScalar n := by
  unfold uniformPermScalar
  exact inv_nonneg.mpr (Nat.cast_nonneg _)

private lemma uniformPermScalar_le_one (n : ℕ) : uniformPermScalar n ≤ 1 := by
  unfold uniformPermScalar
  have hcardpos : 0 < Fintype.card (Equiv.Perm (Fin n)) := by
    have : Nonempty (Equiv.Perm (Fin n)) := ⟨1⟩
    exact Fintype.card_pos
  have hcard1 : (1 : ℝ) ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast hcardpos
  exact inv_le_one_of_one_le₀ hcard1

private lemma uniformPermScalar_sum {n : ℕ} :
    (∑ _π : Equiv.Perm (Fin n), (uniformPermScalar n : ℂ)) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (uniformPermScalar n : ℂ) =
      ((Fintype.card (Equiv.Perm (Fin n)) : ℂ))⁻¹ := by
    unfold uniformPermScalar
    push_cast
    rfl
  rw [hc]
  have hcard : ((Fintype.card (Equiv.Perm (Fin n)) : ℂ)) ≠ 0 := by
    have : Nonempty (Equiv.Perm (Fin n)) := ⟨1⟩
    exact_mod_cast (Fintype.card_ne_zero (α := Equiv.Perm (Fin n)))
  exact mul_inv_cancel₀ hcard

private def uniformPermInstrument (X : Type u) [Fintype X] [DecidableEq X] (m k : ℕ) :
    FiniteInstrument (TensorPower X m) (TensorPower X m)
      (Equiv.Perm (Fin (m + k))) where
  branch π := ((uniformPermScalar (m + k) : ℂ) •
    (Channel.idChannel (TensorPower X m)).map)
  branchTraceNonincreasingCP π :=
    smul_id_traceNonincreasingCP (uniformPermScalar_nonneg (m + k))
      (uniformPermScalar_le_one (m + k))
  total := Channel.idChannel (TensorPower X m)
  sum_branch_eq_total := by
    apply LinearMap.ext
    intro Y
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply]
    rw [← Finset.sum_smul, uniformPermScalar_sum, one_smul]

/-- Alice samples a uniformly random permutation, broadcasts it, and both
parties append local halves of the product state `χ` and apply the same
local permutation.  All runs use zero Bell pairs. -/
def insertionShuffleProtocol {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b]
    (ψA : PureVector a) (ψB : PureVector b) (m k : ℕ) :
    MultiRoundLOCC (TensorPower a m) (TensorPower b m)
      (TensorPower a (m + k)) (TensorPower b (m + k)) :=
  .alice (uniformPermInstrument a m k) (fun _ => 0)
    (fun π => .terminal (appendPermuteChannel ψA m k π) (appendPermuteChannel ψB m k π))

/-- The insertion-plus-shuffle protocol uses no Bell pairs. -/
theorem insertionShuffleProtocol_maxBellCost {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ψA : PureVector a) (ψB : PureVector b) (m k : ℕ) :
    (insertionShuffleProtocol ψA ψB m k).maxBellCost = 0 := by
  simp [insertionShuffleProtocol, MultiRoundLOCC.maxBellCost]

private lemma sum_ite_nested_four {A B : Type u} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]
    (a a' : A) (b b' : B) (F : A → A → B → B → ℂ) :
    (∑ j : B, ∑ j' : B, ∑ i : A, ∑ i' : A,
      if j = b then if j' = b' then if i = a then if i' = a' then
        F i i' j j' else 0 else 0 else 0 else 0) = F a a' b b' := by
  classical
  rw [Finset.sum_eq_single b]
  · simp only [ite_true]
    rw [Finset.sum_eq_single b']
    · simp only [ite_true]
      rw [Finset.sum_eq_single a]
      · simp only [ite_true]
        rw [Finset.sum_eq_single a']
        · simp only [ite_true]
        · intro i' _ hi'
          simp [hi']
        · intro h
          exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        simp [hi]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro j' _ hj'
      simp [hj']
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma kron_apply_entry {α β γ δ : Type u}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    (Φ : MatrixMap α β) (Ψ : MatrixMap γ δ)
    (X : CMatrix (Prod α γ)) (b b' : β) (d d' : δ) :
    MatrixMap.kron Φ Ψ X (b, d) (b', d') =
      ∑ j : γ, ∑ j' : γ, ∑ i : α, ∑ i' : α,
        X (i, j) (i', j') * Φ (Matrix.single i i' 1) b b' *
          Ψ (Matrix.single j j' 1) d d' := rfl

private lemma idChannel_map_apply {α : Type u} [Fintype α] [DecidableEq α]
    (X : CMatrix α) : (Channel.idChannel α).map X = X := by
  ext i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

private lemma kron_smul_id_id_single {α β : Type u} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (c : ℂ) (i j : Prod α β) :
    MatrixMap.kron (c • (Channel.idChannel α).map)
      (Channel.idChannel β).map (Matrix.single i j 1) =
      c • Matrix.single i j 1 := by
  rcases i with ⟨i1, i2⟩
  rcases j with ⟨j1, j2⟩
  rw [single_prod_eq_kronecker_single i1 j1 i2 j2]
  rw [MatrixMap.kron_apply_kronecker]
  have hA : (c • (Channel.idChannel α).map) (Matrix.single i1 j1 1) =
      c • Matrix.single i1 j1 1 := by
    rw [LinearMap.smul_apply, idChannel_map_apply]
  have hB : (Channel.idChannel β).map (Matrix.single i2 j2 1) =
      Matrix.single i2 j2 1 := by
    rw [idChannel_map_apply]
  rw [hA, hB]
  have hk : Matrix.kronecker (c • Matrix.single i1 j1 (1 : ℂ))
      (Matrix.single i2 j2 (1 : ℂ)) =
      c • Matrix.kronecker (Matrix.single i1 j1 (1 : ℂ))
        (Matrix.single i2 j2 (1 : ℂ)) := by
    simpa [Matrix.kronecker] using
      Matrix.smul_kronecker (R := ℂ) c (Matrix.single i1 j1 (1 : ℂ))
        (Matrix.single i2 j2 (1 : ℂ))
  exact hk

private lemma kron_smul_id_id_apply {α β : Type u} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (c : ℂ) (X : CMatrix (Prod α β)) :
    MatrixMap.kron (c • (Channel.idChannel α).map)
      (Channel.idChannel β).map X = c • X := by
  classical
  apply Matrix.ext
  intro p q
  rw [kron_apply_entry]
  have hΦ : ∀ i i' : α,
      (c • (Channel.idChannel α).map) (Matrix.single i i' 1) p.1 q.1 =
        c * (if i = p.1 ∧ i' = q.1 then (1 : ℂ) else 0) := by
    intro i i'
    rw [LinearMap.smul_apply, idChannel_map_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.single_apply]
  have hΨ : ∀ j j' : β,
      (Channel.idChannel β).map (Matrix.single j j' 1) p.2 q.2 =
        if j = p.2 ∧ j' = q.2 then (1 : ℂ) else 0 := by
    intro j j'
    rw [idChannel_map_apply, Matrix.single_apply]
  simp_rw [hΦ, hΨ]
  have hterm : ∀ (j j' : β) (i i' : α),
      X (i, j) (i', j') * (c * (if i = p.1 ∧ i' = q.1 then (1 : ℂ) else 0)) *
        (if j = p.2 ∧ j' = q.2 then (1 : ℂ) else 0) =
      if j = p.2 ∧ j' = q.2 then
        (if i = p.1 ∧ i' = q.1 then c * X (i, j) (i', j') else 0) else 0 := by
    intro j j' i i'
    by_cases hj : j = p.2 ∧ j' = q.2
    · by_cases hi : i = p.1 ∧ i' = q.1
      · simp [hj, hi]
        ring
      · simp [hj, hi]
    · simp [hj]
  simp_rw [hterm]
  simp_rw [ite_and]
  rw [sum_ite_nested_four p.1 q.1 p.2 q.2
    (fun i i' j j' => c * X (i, j) (i', j'))]
  rfl

private lemma prod_appendPermuteChannel_applyState_matrix {a b : Type u}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψA : PureVector a) (ψB : PureVector b) (m k : ℕ)
    (π : Equiv.Perm (Fin (m + k))) (ρ : State (Prod a b))
    (xA yA : TensorPower a (m + k)) (xB yB : TensorPower b (m + k)) :
    (((appendPermuteChannel ψA m k π).prod
        (appendPermuteChannel ψB m k π)).applyState
      (ρ.tensorPowerBipartite m)).matrix (xA, xB) (yA, yB) =
    (ρ.tensorPowerBipartite m).matrix
        (((appendPermuteEquiv a m k π).symm xA).1,
          ((appendPermuteEquiv b m k π).symm xB).1)
        (((appendPermuteEquiv a m k π).symm yA).1,
          ((appendPermuteEquiv b m k π).symm yB).1) *
      (ψA.state.tensorPower k).matrix
        ((appendPermuteEquiv a m k π).symm xA).2
        ((appendPermuteEquiv a m k π).symm yA).2 *
      (ψB.state.tensorPower k).matrix
        ((appendPermuteEquiv b m k π).symm xB).2
        ((appendPermuteEquiv b m k π).symm yB).2 := by
  classical
  change (MatrixMap.kron (appendPermuteChannel ψA m k π).map
      (appendPermuteChannel ψB m k π).map
      (ρ.tensorPowerBipartite m).matrix) (xA, xB) (yA, yB) = _
  rw [kron_apply_entry]
  have hA : ∀ i i' : TensorPower a m,
      (appendPermuteChannel ψA m k π).map (Matrix.single i i' 1) xA yA =
        (if i = ((appendPermuteEquiv a m k π).symm xA).1 ∧
            i' = ((appendPermuteEquiv a m k π).symm yA).1 then (1 : ℂ) else 0) *
          (ψA.state.tensorPower k).matrix
            ((appendPermuteEquiv a m k π).symm xA).2
            ((appendPermuteEquiv a m k π).symm yA).2 := by
    intro i i'
    rw [appendPermuteChannel_map_single]
    simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.single_apply]
  have hB : ∀ j j' : TensorPower b m,
      (appendPermuteChannel ψB m k π).map (Matrix.single j j' 1) xB yB =
        (if j = ((appendPermuteEquiv b m k π).symm xB).1 ∧
            j' = ((appendPermuteEquiv b m k π).symm yB).1 then (1 : ℂ) else 0) *
          (ψB.state.tensorPower k).matrix
            ((appendPermuteEquiv b m k π).symm xB).2
            ((appendPermuteEquiv b m k π).symm yB).2 := by
    intro j j'
    rw [appendPermuteChannel_map_single]
    simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.single_apply]
  simp only [hA, hB]
  have hterm : ∀ (j j' : TensorPower b m) (i i' : TensorPower a m),
      (ρ.tensorPowerBipartite m).matrix (i, j) (i', j') *
        ((if i = ((appendPermuteEquiv a m k π).symm xA).1 ∧
            i' = ((appendPermuteEquiv a m k π).symm yA).1 then (1 : ℂ) else 0) *
          (ψA.state.tensorPower k).matrix
            ((appendPermuteEquiv a m k π).symm xA).2
            ((appendPermuteEquiv a m k π).symm yA).2) *
        ((if j = ((appendPermuteEquiv b m k π).symm xB).1 ∧
            j' = ((appendPermuteEquiv b m k π).symm yB).1 then (1 : ℂ) else 0) *
          (ψB.state.tensorPower k).matrix
            ((appendPermuteEquiv b m k π).symm xB).2
            ((appendPermuteEquiv b m k π).symm yB).2) =
      if j = ((appendPermuteEquiv b m k π).symm xB).1 ∧
          j' = ((appendPermuteEquiv b m k π).symm yB).1 then
        (if i = ((appendPermuteEquiv a m k π).symm xA).1 ∧
            i' = ((appendPermuteEquiv a m k π).symm yA).1 then
          (ρ.tensorPowerBipartite m).matrix (i, j) (i', j') *
            (ψA.state.tensorPower k).matrix
              ((appendPermuteEquiv a m k π).symm xA).2
              ((appendPermuteEquiv a m k π).symm yA).2 *
            (ψB.state.tensorPower k).matrix
              ((appendPermuteEquiv b m k π).symm xB).2
              ((appendPermuteEquiv b m k π).symm yB).2
        else 0)
      else 0 := by
    intro j j' i i'
    by_cases hj : j = ((appendPermuteEquiv b m k π).symm xB).1 ∧
        j' = ((appendPermuteEquiv b m k π).symm yB).1
    · by_cases hi : i = ((appendPermuteEquiv a m k π).symm xA).1 ∧
          i' = ((appendPermuteEquiv a m k π).symm yA).1
      · simp [hj, hi]
      · simp [hj, hi]
    · simp [hj]
  simp_rw [hterm]
  simp_rw [ite_and]
  rw [sum_ite_nested_four
    (((appendPermuteEquiv a m k π).symm xA).1)
    (((appendPermuteEquiv a m k π).symm yA).1)
    (((appendPermuteEquiv b m k π).symm xB).1)
    (((appendPermuteEquiv b m k π).symm yB).1)
    (fun i i' j j' => (ρ.tensorPowerBipartite m).matrix (i, j) (i', j') *
      (ψA.state.tensorPower k).matrix
        ((appendPermuteEquiv a m k π).symm xA).2
        ((appendPermuteEquiv a m k π).symm yA).2 *
      (ψB.state.tensorPower k).matrix
        ((appendPermuteEquiv b m k π).symm xB).2
        ((appendPermuteEquiv b m k π).symm yB).2)]

private lemma permutedAppend_reindex_matrix_apply
    {a b : Type u} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (χ ρ : State (Prod a b)) (m k : ℕ) (π : Equiv.Perm (Fin (m + k)))
    (xA yA : TensorPower a (m + k)) (xB yB : TensorPower b (m + k)) :
    ((((appendStateWithChi χ ρ m k).reindex
        (permEquiv (a := Prod a b) (m + k) π)).reindex
      (tensorPowerProdEquiv a b (m + k))).matrix (xA, xB) (yA, yB)) =
      (∏ j : Fin m, ρ.matrix
        (tensorPowerEquiv (a := a) (m + k) xA (π (Fin.castAdd k j)),
         tensorPowerEquiv (a := b) (m + k) xB (π (Fin.castAdd k j)))
        (tensorPowerEquiv (a := a) (m + k) yA (π (Fin.castAdd k j)),
         tensorPowerEquiv (a := b) (m + k) yB (π (Fin.castAdd k j)))) *
      (∏ l : Fin k, χ.matrix
        (tensorPowerEquiv (a := a) (m + k) xA (π (Fin.natAdd m l)),
         tensorPowerEquiv (a := b) (m + k) xB (π (Fin.natAdd m l)))
        (tensorPowerEquiv (a := a) (m + k) yA (π (Fin.natAdd m l)),
         tensorPowerEquiv (a := b) (m + k) yB (π (Fin.natAdd m l)))) := by
  classical
  rw [State.reindex_matrix]
  simp only [Matrix.submatrix_apply]
  rw [State.reindex_matrix]
  simp only [Matrix.submatrix_apply]
  rw [← permEquiv_symm (a := Prod a b) (m + k) π]
  unfold appendStateWithChi
  rw [State.reindex_matrix]
  simp only [Matrix.submatrix_apply]
  change ((ρ.tensorPower m).prod (χ.tensorPower k)).matrix
      (TensorPower.takeDropEquiv (Prod a b) m k
        (permEquiv (a := Prod a b) (m + k) π.symm
          ((tensorPowerProdEquiv a b (m + k)).symm (xA, xB))))
      (TensorPower.takeDropEquiv (Prod a b) m k
        (permEquiv (a := Prod a b) (m + k) π.symm
          ((tensorPowerProdEquiv a b (m + k)).symm (yA, yB)))) = _
  rw [State.prod]
  change Matrix.kronecker (ρ.tensorPower m).matrix (χ.tensorPower k).matrix
      (TensorPower.takeDropEquiv (Prod a b) m k
        (permEquiv (a := Prod a b) (m + k) π.symm
          ((tensorPowerProdEquiv a b (m + k)).symm (xA, xB))))
      (TensorPower.takeDropEquiv (Prod a b) m k
        (permEquiv (a := Prod a b) (m + k) π.symm
          ((tensorPowerProdEquiv a b (m + k)).symm (yA, yB)))) = _
  rw [Matrix.kronecker, Matrix.kroneckerMap_apply]
  rw [State.tensorPower_matrix_apply, State.tensorPower_matrix_apply]
  have hcoord1 : ∀ j : Fin m,
      tensorPowerEquiv (a := Prod a b) m
        ((TensorPower.takeDropEquiv (Prod a b) m k
          (permEquiv (a := Prod a b) (m + k) π.symm
            ((tensorPowerProdEquiv a b (m + k)).symm (xA, xB)))).1) j =
        (tensorPowerEquiv (a := a) (m + k) xA (π (Fin.castAdd k j)),
         tensorPowerEquiv (a := b) (m + k) xB (π (Fin.castAdd k j))) := by
    intro j
    rw [tensorPowerEquiv_takeDropEquiv_fst, tensorPowerEquiv_permEquiv,
      Equiv.Perm.inv_def]
    simp only [Equiv.symm_symm]
    exact tensorPowerEquiv_prodEquiv_symm (m + k) (xA, xB) (π (Fin.castAdd k j))
  have hcoord1' : ∀ j : Fin m,
      tensorPowerEquiv (a := Prod a b) m
        ((TensorPower.takeDropEquiv (Prod a b) m k
          (permEquiv (a := Prod a b) (m + k) π.symm
            ((tensorPowerProdEquiv a b (m + k)).symm (yA, yB)))).1) j =
        (tensorPowerEquiv (a := a) (m + k) yA (π (Fin.castAdd k j)),
         tensorPowerEquiv (a := b) (m + k) yB (π (Fin.castAdd k j))) := by
    intro j
    rw [tensorPowerEquiv_takeDropEquiv_fst, tensorPowerEquiv_permEquiv,
      Equiv.Perm.inv_def]
    simp only [Equiv.symm_symm]
    exact tensorPowerEquiv_prodEquiv_symm (m + k) (yA, yB) (π (Fin.castAdd k j))
  have hcoord2 : ∀ l : Fin k,
      tensorPowerEquiv (a := Prod a b) k
        ((TensorPower.takeDropEquiv (Prod a b) m k
          (permEquiv (a := Prod a b) (m + k) π.symm
            ((tensorPowerProdEquiv a b (m + k)).symm (xA, xB)))).2) l =
        (tensorPowerEquiv (a := a) (m + k) xA (π (Fin.natAdd m l)),
         tensorPowerEquiv (a := b) (m + k) xB (π (Fin.natAdd m l))) := by
    intro l
    rw [tensorPowerEquiv_takeDropEquiv_snd, tensorPowerEquiv_permEquiv,
      Equiv.Perm.inv_def]
    simp only [Equiv.symm_symm]
    exact tensorPowerEquiv_prodEquiv_symm (m + k) (xA, xB) (π (Fin.natAdd m l))
  have hcoord2' : ∀ l : Fin k,
      tensorPowerEquiv (a := Prod a b) k
        ((TensorPower.takeDropEquiv (Prod a b) m k
          (permEquiv (a := Prod a b) (m + k) π.symm
            ((tensorPowerProdEquiv a b (m + k)).symm (yA, yB)))).2) l =
        (tensorPowerEquiv (a := a) (m + k) yA (π (Fin.natAdd m l)),
         tensorPowerEquiv (a := b) (m + k) yB (π (Fin.natAdd m l))) := by
    intro l
    rw [tensorPowerEquiv_takeDropEquiv_snd, tensorPowerEquiv_permEquiv,
      Equiv.Perm.inv_def]
    simp only [Equiv.symm_symm]
    exact tensorPowerEquiv_prodEquiv_symm (m + k) (yA, yB) (π (Fin.natAdd m l))
  simp_rw [hcoord1, hcoord1', hcoord2, hcoord2']

private theorem prod_appendPermuteChannel_applyState_eq_permutedAppend
    {a b : Type u} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψA : PureVector a) (ψB : PureVector b) (m k : ℕ)
    (π : Equiv.Perm (Fin (m + k))) (ρ : State (Prod a b)) :
    ((appendPermuteChannel ψA m k π).prod (appendPermuteChannel ψB m k π)).applyState
        (ρ.tensorPowerBipartite m) =
      (((appendStateWithChi (ψA.state.prod ψB.state) ρ m k).reindex
          (permEquiv (a := Prod a b) (m + k) π)).reindex
        (tensorPowerProdEquiv a b (m + k))) := by
  classical
  apply State.ext
  ext x y
  rcases x with ⟨xA, xB⟩
  rcases y with ⟨yA, yB⟩
  rw [prod_appendPermuteChannel_applyState_matrix]
  rw [permutedAppend_reindex_matrix_apply]
  have hρ : (ρ.tensorPowerBipartite m).matrix
        (((appendPermuteEquiv a m k π).symm xA).1,
         ((appendPermuteEquiv b m k π).symm xB).1)
        (((appendPermuteEquiv a m k π).symm yA).1,
         ((appendPermuteEquiv b m k π).symm yB).1) =
      ∏ j : Fin m, ρ.matrix
        (tensorPowerEquiv (a := a) (m + k) xA (π (Fin.castAdd k j)),
         tensorPowerEquiv (a := b) (m + k) xB (π (Fin.castAdd k j)))
        (tensorPowerEquiv (a := a) (m + k) yA (π (Fin.castAdd k j)),
         tensorPowerEquiv (a := b) (m + k) yB (π (Fin.castAdd k j))) := by
    rw [tensorPowerBipartite_matrix_apply]
    apply Finset.prod_congr rfl
    intro j _
    rw [appendPermuteEquiv_symm_fst_coord (X := a) m k π xA j,
      appendPermuteEquiv_symm_fst_coord (X := b) m k π xB j,
      appendPermuteEquiv_symm_fst_coord (X := a) m k π yA j,
      appendPermuteEquiv_symm_fst_coord (X := b) m k π yB j]
  have hτA : (ψA.state.tensorPower k).matrix
        ((appendPermuteEquiv a m k π).symm xA).2
        ((appendPermuteEquiv a m k π).symm yA).2 =
      ∏ l : Fin k, ψA.state.matrix
        (tensorPowerEquiv (a := a) (m + k) xA (π (Fin.natAdd m l)))
        (tensorPowerEquiv (a := a) (m + k) yA (π (Fin.natAdd m l))) := by
    rw [State.tensorPower_matrix_apply]
    apply Finset.prod_congr rfl
    intro l _
    rw [appendPermuteEquiv_symm_snd_coord (X := a) m k π xA l,
      appendPermuteEquiv_symm_snd_coord (X := a) m k π yA l]
  have hτB : (ψB.state.tensorPower k).matrix
        ((appendPermuteEquiv b m k π).symm xB).2
        ((appendPermuteEquiv b m k π).symm yB).2 =
      ∏ l : Fin k, ψB.state.matrix
        (tensorPowerEquiv (a := b) (m + k) xB (π (Fin.natAdd m l)))
        (tensorPowerEquiv (a := b) (m + k) yB (π (Fin.natAdd m l))) := by
    rw [State.tensorPower_matrix_apply]
    apply Finset.prod_congr rfl
    intro l _
    rw [appendPermuteEquiv_symm_snd_coord (X := b) m k π xB l,
      appendPermuteEquiv_symm_snd_coord (X := b) m k π yB l]
  have hχprod : (∏ l : Fin k, (ψA.state.prod ψB.state).matrix
        (tensorPowerEquiv (a := a) (m + k) xA (π (Fin.natAdd m l)),
         tensorPowerEquiv (a := b) (m + k) xB (π (Fin.natAdd m l)))
        (tensorPowerEquiv (a := a) (m + k) yA (π (Fin.natAdd m l)),
         tensorPowerEquiv (a := b) (m + k) yB (π (Fin.natAdd m l)))) =
      (∏ l : Fin k, ψA.state.matrix
        (tensorPowerEquiv (a := a) (m + k) xA (π (Fin.natAdd m l)))
        (tensorPowerEquiv (a := a) (m + k) yA (π (Fin.natAdd m l)))) *
      (∏ l : Fin k, ψB.state.matrix
        (tensorPowerEquiv (a := b) (m + k) xB (π (Fin.natAdd m l)))
        (tensorPowerEquiv (a := b) (m + k) yB (π (Fin.natAdd m l)))) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro l _
    change Matrix.kronecker ψA.state.matrix ψB.state.matrix
      (tensorPowerEquiv (a := a) (m + k) xA (π (Fin.natAdd m l)),
       tensorPowerEquiv (a := b) (m + k) xB (π (Fin.natAdd m l)))
      (tensorPowerEquiv (a := a) (m + k) yA (π (Fin.natAdd m l)),
       tensorPowerEquiv (a := b) (m + k) yB (π (Fin.natAdd m l))) = _
    rw [Matrix.kronecker, Matrix.kroneckerMap_apply]
  rw [hρ, hτA, hτB, hχprod]
  ring

theorem insertionShuffleProtocol_realization_map {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ψA : PureVector a) (ψB : PureVector b) (m k : ℕ)
    (Y : CMatrix (Prod (TensorPower a m) (TensorPower b m))) :
    (insertionShuffleProtocol ψA ψB m k).realization.map Y =
      ∑ π : Equiv.Perm (Fin (m + k)),
        ((uniformPermScalar (m + k) : ℂ) •
          ((appendPermuteChannel ψA m k π).prod
            (appendPermuteChannel ψB m k π)).map) Y := by
  classical
  change (instrumentChannel
      ((uniformPermInstrument a m k).prodIdRight (R := TensorPower b m))
      (fun π => (MultiRoundLOCC.terminal (appendPermuteChannel ψA m k π)
        (appendPermuteChannel ψB m k π)).realization)).map Y = _
  simp only [instrumentChannel, LinearMap.sum_apply, LinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro π _
  have hterminal : (MultiRoundLOCC.terminal (appendPermuteChannel ψA m k π)
        (appendPermuteChannel ψB m k π)).realization =
      (appendPermuteChannel ψA m k π).prod (appendPermuteChannel ψB m k π) := rfl
  rw [hterminal]
  rw [FiniteInstrument.prodIdRight_branch]
  rw [show (uniformPermInstrument a m k).branch π =
      ((uniformPermScalar (m + k) : ℂ) •
        (Channel.idChannel (TensorPower a m)).map) from rfl]
  rw [kron_smul_id_id_apply, map_smul, LinearMap.smul_apply]

/-- The realization of the insertion-plus-shuffle protocol maps `α_{n-k}` to
the insertion state `β_k` on the bipartite registers `A^n B^n`. -/
theorem insertionShuffleProtocol_realization_applyState_beta
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψA : PureVector a) (ψB : PureVector b) (m k : ℕ) (ρ : State (Prod a b)) :
    (insertionShuffleProtocol ψA ψB m k).realization.applyState
        (ρ.tensorPowerBipartite m) =
      (subsetAverageState (ψA.state.prod ψB.state) ρ m k).reindex
        (tensorPowerProdEquiv a b (m + k)) := by
  classical
  apply State.ext
  ext x y
  rcases x with ⟨xA, xB⟩
  rcases y with ⟨yA, yB⟩
  change ((insertionShuffleProtocol ψA ψB m k).realization.map
    (ρ.tensorPowerBipartite m).matrix) (xA, xB) (yA, yB) = _
  rw [insertionShuffleProtocol_realization_map]
  rw [State.reindex_matrix, Matrix.submatrix_apply]
  rw [subsetAverageState_eq_permutationAverageState]
  unfold permutationAverageState
  rw [matrix_entry_probAverage]
  simp only [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro π _
  have hentry := congrArg
    (fun S : State (Prod (TensorPower a (m + k)) (TensorPower b (m + k))) =>
      S.matrix (xA, xB) (yA, yB))
    (prod_appendPermuteChannel_applyState_eq_permutedAppend ψA ψB m k π ρ)
  rw [State.reindex_matrix, Matrix.submatrix_apply] at hentry
  change ((uniformPermScalar (m + k) : ℂ) *
      (((appendPermuteChannel ψA m k π).prod
        (appendPermuteChannel ψB m k π)).applyState
          (ρ.tensorPowerBipartite m)).matrix (xA, xB) (yA, yB)) =
    ((uniformPermScalar (m + k) : ℂ) *
      (((appendStateWithChi (ψA.state.prod ψB.state) ρ m k).reindex
        (permEquiv (a := Prod a b) (m + k) π)).matrix
        ((tensorPowerProdEquiv a b (m + k)).symm (xA, xB))
        ((tensorPowerProdEquiv a b (m + k)).symm (yA, yB))))
  rw [hentry]

end

end Decoupling.Converse
