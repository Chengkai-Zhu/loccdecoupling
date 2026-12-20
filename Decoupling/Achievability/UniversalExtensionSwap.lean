import Decoupling.LOCC.AppendMatrix
import Decoupling.LOCC.FlaggedPure
import QIT.Channels.Diamond

/-!
# Exchanging the two laboratories

The relabeling invoked before the universal protocol construction acts on
the entire adaptive LOCC tree. It preserves the branch costs and exchanges
the two halves of each physical Bell pair. We also carry an arbitrary
reference along the relabeling to compare the errors.
-/

open scoped BigOperators ComplexOrder MatrixOrder
open QIT Decoupling.LOCC

namespace Decoupling.Achievability

noncomputable section

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

/-- Exchange local actions, preserving every transcript and its cost. -/
def swapProtocol (P : MultiRoundLOCC a b c d) : MultiRoundLOCC b a d c := by
  induction P with
  | terminal Φ Ψ => exact .terminal Ψ Φ
  | alice M cost _ ih => exact .bob M cost ih
  | bob M cost _ ih => exact .alice M cost ih

@[simp] theorem swapProtocol_maxBellCost (P : MultiRoundLOCC a b c d) :
    (swapProtocol P).maxBellCost = P.maxBellCost := by
  induction P with
  | terminal => rfl
  | alice M cost T ih | bob M cost T ih =>
    simp only [swapProtocol, MultiRoundLOCC.maxBellCost]
    exact Finset.sup_congr rfl fun i _ => congrArg (cost i + ·) (ih i)

omit [DecidableEq a] [DecidableEq b] in
private theorem sum_pairs_comm (f : a → a → b → b → ℂ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := (Finset.univ : Finset (a × a)))
      (t := (Finset.univ : Finset (b × b))) (f := fun x y => f x.1 x.2 y.1 y.2))

private theorem kron_swap (F : MatrixMap a c) (G : MatrixMap b d) (X : CMatrix (a × b)) :
    MatrixMap.kron G F (X.submatrix Prod.swap Prod.swap) =
      (MatrixMap.kron F G X).submatrix Prod.swap Prod.swap := by
  ext i j
  change (∑ x : a, ∑ y : a, ∑ z : b, ∑ w : b, X (x,z) (y,w) *
    G (Matrix.single z w 1) i.1 j.1 * F (Matrix.single x y 1) i.2 j.2) =
    ∑ z : b, ∑ w : b, ∑ x : a, ∑ y : a, X (x,z) (y,w) *
      F (Matrix.single x y 1) i.2 j.2 * G (Matrix.single z w 1) i.1 j.1
  rw [sum_pairs_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  exact mul_right_comm _ _ _

/-- The tree with roles exchanged realizes the conjugate channel, on every matrix. -/
theorem swapProtocol_realization (P : MultiRoundLOCC a b c d) (X : CMatrix (a × b)) :
    (swapProtocol P).realization.map (X.submatrix Prod.swap Prod.swap) =
      (P.realization.map X).submatrix Prod.swap Prod.swap := by
  induction P with
  | terminal Φ Ψ => exact kron_swap Φ.map Ψ.map X
  | alice M cost T ih | bob M cost T ih =>
    simp only [swapProtocol, MultiRoundLOCC.realization, instrumentChannel,
      LinearMap.sum_apply, LinearMap.comp_apply, FiniteInstrument.prodIdRight_branch,
      prodIdLeft_branch]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro o _
    rw [kron_swap]
    exact congrArg (fun Y => Y i j) (ih o _)

/-- Swapping commutes with collecting IID copies by laboratory. -/
theorem tensorPowerBipartite_swap (ρ : State (a × b)) (n : ℕ) :
    (ρ.reindex (Equiv.prodComm a b)).tensorPowerBipartite n =
      (ρ.tensorPowerBipartite n).reindex (Equiv.prodComm _ _) := by
  apply State.ext
  ext ⟨i,j⟩ ⟨k,l⟩
  change _ = (ρ.tensorPowerBipartite n).matrix (j,i) (l,k)
  rw [tensorPowerBipartite_matrix_coord, tensorPowerBipartite_matrix_coord]
  rfl

/-- Exchanging the laboratories also exchanges the supplied Bell halves. -/
theorem bellResource_swap (n : ℕ) :
    (bellResource n).reindex (Equiv.prodComm _ _) = bellResource n := by
  unfold bellResource
  rw [← tensorPowerBipartite_swap]
  congr 1
  apply State.ext
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [State.reindex_matrix, rankOneMatrix_apply, PureVector.maximallyEntangled, eq_comm]

theorem appendBellResource_swap (m : ℕ) (X : CMatrix (a × b)) :
    (appendBellResource m).map (X.submatrix Prod.swap Prod.swap) =
      ((appendBellResource m).map X).submatrix Prod.swap Prod.swap := by
  ext i j
  rw [Matrix.submatrix_apply, appendBellResource_apply, appendBellResource_apply]
  exact congrArg (X (i.2.1,i.1.1) (j.2.1,j.1.1) * ·)
    (congrArg (fun σ => σ.matrix (i.1.2, i.2.2) (j.1.2, j.2.2)) (bellResource_swap m).symm)

theorem effectiveChannel_swap (m : ℕ)
    (P : MultiRoundLOCC (a × BellHalf m) (b × BellHalf m) a b) (X : CMatrix (a × b)) :
    (effectiveChannel m (swapProtocol P)).map (X.submatrix Prod.swap Prod.swap) =
      ((effectiveChannel m P).map X).submatrix Prod.swap Prod.swap := by
  simp only [effectiveChannel, Channel.comp, LinearMap.comp_apply]
  rw [appendBellResource_swap, swapProtocol_realization]

/-- Equality holds pointwise for every extension, leaving the reference untouched. -/
theorem extensionError_swap {r : Type} [Fintype r] [DecidableEq r] (m : ℕ)
    (P : MultiRoundLOCC (a × BellHalf m) (b × BellHalf m) a b)
    (ρ : State (a × b)) (τ : State (r × (a × b))) :
    extensionError (effectiveChannel m (swapProtocol P)) (ρ.reindex (Equiv.prodComm a b))
      (τ.reindex (Equiv.prodCongr (Equiv.refl r) (Equiv.prodComm a b))) =
    extensionError (effectiveChannel m P) ρ τ := by
  let e := Equiv.prodCongr (Equiv.refl r) (Equiv.prodComm a b)
  have hmap :
      (((Channel.idChannel r).prod (effectiveChannel m (swapProtocol P))).applyState
        (τ.reindex e)).matrix =
      (((Channel.idChannel r).prod (effectiveChannel m P)).applyState τ).matrix.submatrix
        e.symm e.symm := by
    ext i j
    change MatrixMap.kron (Channel.idChannel r).map
      (effectiveChannel m (swapProtocol P)).map (τ.reindex e).matrix i j =
      MatrixMap.kron (Channel.idChannel r).map (effectiveChannel m P).map τ.matrix
        (e.symm i) (e.symm j)
    rw [MatrixMap.kron_idChannel_left_apply_slice, MatrixMap.kron_idChannel_left_apply_slice]
    exact congrArg (fun Y => Y i.2 j.2) (effectiveChannel_swap m P
      (fun x y => τ.matrix (i.1,x) (j.1,y)))
  unfold extensionError
  rw [hmap, State.marginalA_reindex_prodCongr, State.reindex_refl]
  exact traceNorm_submatrix_equiv e.symm
    ((((Channel.idChannel r).prod (effectiveChannel m P)).applyState τ).matrix -
      (τ.marginalA.prod ρ).matrix)

/-- Relabeling both parties gives exactly the same worst-extension error. -/
theorem protocolError_swap (m : ℕ)
    (P : MultiRoundLOCC (a × BellHalf m) (b × BellHalf m) a b) (ρ : State (a × b)) :
    protocolError m (swapProtocol P) (ρ.reindex (Equiv.prodComm a b)) =
      protocolError m P ρ := by
  let e := Equiv.prodCongr (Equiv.refl (a × b)) (Equiv.prodComm a b)
  have hpur : (ρ.canonicalPurification.reindex e).Purifies (ρ.reindex (Equiv.prodComm a b)) := by
    rw [PureVector.purifies_iff, PureVector.reindex_state]
    ext i j
    exact congrFun (congrFun ρ.canonicalPurification_purifies i.swap) j.swap
  unfold protocolError
  rw [← extensionError_eq_canonicalPurificationError_of_purifies _ _ _ hpur,
    PureVector.reindex_state]
  exact extensionError_swap m P ρ ρ.canonicalPurification.state

end
end Decoupling.Achievability
