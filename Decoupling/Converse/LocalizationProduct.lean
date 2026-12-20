import Decoupling.Converse.ProjectionGap
import QIT.States.Purification.Canonical
import QIT.Util.TensorPower

/-!
# Local projections for the IID purification

A single site comprises a reference pair and a data pair. The word coordinates
below move the four registers into that order at every site. The operator
`localizationProj ρ i` tests the canonical purification on that site and leaves
all remaining factors unchanged. The product of the tests is the rank-one
projection onto an explicit purification of `ρ.tensorPowerBipartite n`.
-/

open scoped MatrixOrder ComplexOrder
open QIT QIT.TensorPower QIT.WireFam Matrix

namespace Decoupling.Converse

noncomputable section

/-- One bipartite block, used for the reference and the data. -/
abbrev LocalizationPair (a b : Type) (n : ℕ) := TensorPower a n × TensorPower b n

variable {m n : ℕ}

/-- Extract position `i`, keeping all other factors in their original relative order. -/
def localizationSplit (a : Type) (i : Fin (m + 1)) :
    TensorPower a (m + 1) ≃ a × TensorPower a m :=
  (tensorPowerEquiv (m + 1)).trans
    ((extractAt (fun _ : Fin (m + 1) ↦ a) i).trans
      ((Equiv.refl a).prodCongr (tensorPowerEquiv m).symm))

/-- Simultaneous extraction in Alice's and Bob's blocks. -/
def localizationPairSplit (a b : Type) (i : Fin (m + 1)) :
    LocalizationPair a b (m + 1) ≃ (a × b) × LocalizationPair a b m :=
  ((localizationSplit a i).prodCongr (localizationSplit b i)).trans
    (Equiv.prodProdProdComm _ _ _ _)

/-- Simultaneous extraction in the reference and data blocks. -/
def localizationSiteSplit (a b : Type) (i : Fin (m + 1)) :
    LocalizationPair a b (m + 1) × LocalizationPair a b (m + 1) ≃
      ((a × b) × (a × b)) × (LocalizationPair a b m × LocalizationPair a b m) :=
  ((localizationPairSplit a b i).prodCongr (localizationPairSplit a b i)).trans
    (Equiv.prodProdProdComm _ _ _ _)

private def groupSites (a b : Type) (n : ℕ) :
    TensorPower ((a × b) × (a × b)) n ≃
      LocalizationPair a b n × LocalizationPair a b n :=
  (tensorPowerProdEquiv (a × b) (a × b) n).trans
    ((tensorPowerProdEquiv a b n).prodCongr (tensorPowerProdEquiv a b n))

private def siteWords (a b : Type) (n : ℕ) :
    LocalizationPair a b n × LocalizationPair a b n ≃
      (Fin n → (a × b) × (a × b)) :=
  (groupSites a b n).symm.trans (tensorPowerEquiv n)

private theorem pair_word_apply {a b : Type} (x : LocalizationPair a b n) (i : Fin n) :
    tensorPowerEquiv n ((tensorPowerProdEquiv a b n).symm x) i =
      (tensorPowerEquiv n x.1 i, tensorPowerEquiv n x.2 i) := by
  rw [tensorPowerProdEquiv_apply, Equiv.apply_symm_apply]

private theorem siteWords_apply {a b : Type}
    (x : LocalizationPair a b n × LocalizationPair a b n) (i : Fin n) :
    siteWords a b n x i =
      ((tensorPowerEquiv n x.1.1 i, tensorPowerEquiv n x.1.2 i),
        (tensorPowerEquiv n x.2.1 i, tensorPowerEquiv n x.2.2 i)) := by
  simp only [siteWords, groupSites, Equiv.trans_apply, Equiv.symm_trans_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map, pair_word_apply]

private theorem split_tail_apply {a : Type} (x : TensorPower a (m + 1))
    (i : Fin (m + 1)) (j : Fin m) :
    tensorPowerEquiv m (localizationSplit a i x).2 j =
      tensorPowerEquiv (m + 1) x (i.succAbove j) := by
  change tensorPowerEquiv m ((tensorPowerEquiv m).symm
    (fun k ↦ tensorPowerEquiv (m + 1) x (i.succAbove k))) j = _
  rw [Equiv.apply_symm_apply]

private theorem siteWords_tail {a b : Type} (i : Fin (m + 1))
    (x : LocalizationPair a b (m + 1) × LocalizationPair a b (m + 1)) :
    (fun j ↦ siteWords a b (m + 1) x (i.succAbove j)) =
      siteWords a b m (localizationSiteSplit a b i x).2 := by
  funext j
  rw [siteWords_apply, siteWords_apply]
  change _ = ((tensorPowerEquiv m (localizationSplit a i x.1.1).2 j,
    tensorPowerEquiv m (localizationSplit b i x.1.2).2 j),
    (tensorPowerEquiv m (localizationSplit a i x.2.1).2 j,
    tensorPowerEquiv m (localizationSplit b i x.2.2).2 j))
  simp only [split_tail_apply]

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The reference-first tensor power of a one-site canonical purification. -/
def localizationPurification (ρ : State (a × b)) (n : ℕ) :
    PureVector (LocalizationPair a b n × LocalizationPair a b n) :=
  (ρ.canonicalPurification.tensorPower n).reindex (groupSites a b n)

private theorem marginal_reindex_same {Y Z : Type} [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] (e : Y ≃ Z) (σ : State (Y × Y)) :
    (σ.reindex (e.prodCongr e)).marginalB = σ.marginalB.reindex e := by
  apply State.ext
  ext i j
  change (∑ k : Z, σ.matrix (e.symm k, e.symm i) (e.symm k, e.symm j)) =
    ∑ k : Y, σ.matrix (k, e.symm i) (k, e.symm j)
  exact Equiv.sum_comp e.symm (fun k ↦ σ.matrix (k, e.symm i) (k, e.symm j))

theorem localizationPurification_purifies (ρ : State (a × b)) (n : ℕ) :
    (localizationPurification ρ n).Purifies (ρ.tensorPowerBipartite n) := by
  have hm : ρ.canonicalPurification.state.marginalB = ρ :=
    State.ext ρ.canonicalPurification_purifies
  suffices h : (localizationPurification ρ n).state.marginalB = ρ.tensorPowerBipartite n from
    congrArg State.matrix h
  rw [localizationPurification, PureVector.reindex_state, PureVector.tensorPower_state]
  let e := tensorPowerProdEquiv a b n
  change ((ρ.canonicalPurification.state.tensorPowerBipartite n).reindex
    (e.prodCongr e)).marginalB = _
  rw [marginal_reindex_same, State.tensorPowerBipartite_marginalB, hm]
  rfl

/-- The lifted one-site purification projector in grouped coordinates. -/
def localizationProj (ρ : State (a × b)) (i : Fin (m + 1)) :
    CMatrix (LocalizationPair a b (m + 1) × LocalizationPair a b (m + 1)) :=
  matReindex (siteWords a b (m + 1)).symm
    (liftAt (fun _ : Fin (m + 1) ↦ (a × b) × (a × b)) i ρ.canonicalPurification.state.matrix)

/-- After extracting site `i`, the projection acts only on that site. -/
theorem localizationProj_eq_site (ρ : State (a × b)) (i : Fin (m + 1)) :
    localizationProj ρ i = matReindex (localizationSiteSplit a b i).symm
      (Matrix.kronecker ρ.canonicalPurification.state.matrix
        (1 : CMatrix (LocalizationPair a b m × LocalizationPair a b m))) := by
  ext x y
  rw [localizationProj, matReindex_apply, matReindex_apply, Equiv.symm_symm, Equiv.symm_symm,
    liftAt_apply, siteWords_tail, siteWords_tail]
  have hx : siteWords a b (m + 1) x i = (localizationSiteSplit a b i x).1 :=
    siteWords_apply x i
  have hy : siteWords a b (m + 1) y i = (localizationSiteSplit a b i y).1 :=
    siteWords_apply y i
  simp only [hx, hy, Matrix.one_apply, Equiv.apply_eq_iff_eq,
    Matrix.kronecker, Matrix.kroneckerMap_apply]

theorem localizationProj_isHermitian (ρ : State (a × b)) (i : Fin (m + 1)) :
    (localizationProj ρ i).IsHermitian :=
  (matReindex_posSemidef _ (liftAt_posSemidef (W := fun _ : Fin (m + 1) ↦
    (a × b) × (a × b)) i ρ.canonicalPurification.state.pos)).isHermitian

theorem localizationProj_idempotent (ρ : State (a × b)) (i : Fin (m + 1)) :
    localizationProj ρ i * localizationProj ρ i = localizationProj ρ i := by
  unfold localizationProj
  rw [← matReindex_mul, liftAt_idempotent i ρ.canonicalPurification.state_matrix_mul_self]

theorem localizationProj_commute (ρ : State (a × b)) (i j : Fin (m + 1)) :
    Commute (localizationProj ρ i) (localizationProj ρ j) := by
  by_cases h : i = j
  · rw [h]
  exact (liftAt_commute (W := fun _ : Fin (m + 1) ↦ (a × b) × (a × b)) i j h
    ρ.canonicalPurification.state.matrix ρ.canonicalPurification.state.matrix).map
      (matReindexMonoidHom (siteWords a b (m + 1)).symm)

private theorem tensorPower_matrix_local {Y : Type} [Fintype Y] [DecidableEq Y]
    (σ : State Y) (n : ℕ) : (σ.tensorPower n).matrix = tensorPowMatrix σ.matrix n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Matrix.kronecker σ.matrix (σ.tensorPower n).matrix =
      Matrix.kronecker σ.matrix (tensorPowMatrix σ.matrix n)
    rw [ih]

/-- The intersection is exactly the rank-one projection onto the IID purification. -/
theorem projectionIntersection_localizationProj (ρ : State (a × b)) (m : ℕ) :
    projectionIntersection (localizationProj (m := m) ρ) (localizationProj_commute ρ) =
      (localizationPurification ρ (m + 1)).state.matrix := by
  rw [localizationPurification, PureVector.reindex_state, PureVector.tensorPower_state]
  change _ = matReindex (groupSites a b (m + 1))
    (ρ.canonicalPurification.state.tensorPower (m + 1)).matrix
  rw [tensorPower_matrix_local, tensorPowMatrix_eq_prod_liftAt_reindex, matReindex_symm,
    ← matReindex_trans_apply, matReindex_noncommProd]
  rfl

/-- Witnesses for localization of an arbitrary positive number of copies. -/
theorem localizationProduct_exists (ρ : State (a × b)) (hn : 1 ≤ n) :
    ∃ θ : PureVector (LocalizationPair a b n × LocalizationPair a b n),
      θ.Purifies (ρ.tensorPowerBipartite n) ∧
      ∃ p : Fin n → CMatrix (LocalizationPair a b n × LocalizationPair a b n),
        (∀ i, (p i).IsHermitian) ∧ (∀ i, p i * p i = p i) ∧
        ∃ hc : ∀ i j, Commute (p i) (p j), projectionIntersection p hc = θ.state.matrix := by
  cases n with
  | zero => exact (Nat.not_succ_le_zero _ hn).elim
  | succ m =>
    exact ⟨localizationPurification ρ (m + 1), localizationPurification_purifies ρ _,
      localizationProj ρ, localizationProj_isHermitian ρ, localizationProj_idempotent ρ,
      localizationProj_commute ρ, projectionIntersection_localizationProj ρ m⟩

end

end Decoupling.Converse
