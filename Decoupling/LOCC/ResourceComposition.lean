import Decoupling.LOCC.ExactReplacementBlock
import Decoupling.LOCC.GateSimulationTree
import Decoupling.LOCC.ConversionRepair

/-!
# Composition on physical bipartite resource registers

Two independent registers are stored locally by each party. An adaptive tree
on the first register acts on that factor alone, even if the idle halves are
entangled with each other. A tree on the second register also leaves arbitrary
reference extensions of the data untouched.
-/

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] [Fintype r] [DecidableEq r]

/-- Interleave two bipartite matrices in Alice/Bob register order. -/
def localPair (M : CMatrix (a × b)) (W : CMatrix (c × d)) :
    CMatrix ((a × c) × (b × d)) :=
  Matrix.of fun u v ↦ M (u.1.1, u.2.1) (v.1.1, v.2.1) *
    W (u.1.2, u.2.2) (v.1.2, v.2.2)

/-- Run a tree without consuming its entangled reserve. -/
theorem MultiRoundLOCC.withIdle_localPair (P : MultiRoundLOCC a b c d)
    (M : CMatrix (a × b)) (W : CMatrix (x × y)) :
    (P.withIdle x y).realization.map (localPair M W) = localPair (P.realization.map M) W := by
  rw [MultiRoundLOCC.withIdle_realization_map]
  ext ⟨⟨i, s⟩, j, t⟩ ⟨⟨i', s'⟩, j', t'⟩
  erw [Matrix.submatrix_apply, MatrixMap.kron_idChannel_apply_slice,
    MatrixMap.kron_idChannel_apply_slice]
  have he : (fun u v : a × b ↦ M u v * W (s,t) (s',t')) = W (s,t) (s',t') • M := by
    funext u v
    exact mul_comm _ _
  change P.realization.map (fun u v ↦ M u v * W (s,t) (s',t')) (i,j) (i',j') =
    P.realization.map M (i,j) (i',j') * W (s,t) (s',t')
  rw [he, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- Act on the resource registers only. -/
def MultiRoundLOCC.onResource (P : MultiRoundLOCC x x y y) (a b : Type)
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    MultiRoundLOCC (a × x) (b × x) (a × y) (b × y) :=
  (P.withIdle a b).reindex (Equiv.prodComm a x) (Equiv.prodComm b x)
    (Equiv.prodComm y a) (Equiv.prodComm y b)

theorem MultiRoundLOCC.onResource_cost (P : MultiRoundLOCC x x y y) :
    (P.onResource a b).maxBellCost = P.maxBellCost := by
  rw [onResource, reindex_maxBellCost, withIdle_maxBellCost]

theorem MultiRoundLOCC.onResource_localPair (P : MultiRoundLOCC x x y y)
    (M : CMatrix (a × b)) (W : CMatrix (x × x)) :
    (P.onResource a b).realization.map (localPair M W) = localPair M (P.realization.map W) := by
  have swap {u v z : Type} [Fintype u] [DecidableEq u] [Fintype v] [DecidableEq v]
      [Fintype z] [DecidableEq z] (N : CMatrix (u × v)) (S : CMatrix (z × z)) :
      (Channel.reindex (Equiv.prodCongr (Equiv.prodComm u z) (Equiv.prodComm v z))).map
        (localPair N S) = localPair S N := by
    ext p q
    rw [reindex_map_apply]
    exact mul_comm _ _
  rw [onResource, reindex_realization_map, LinearMap.comp_apply, LinearMap.comp_apply,
    swap, withIdle_localPair]
  ext p q
  rw [reindex_map_apply]
  exact mul_comm _ _

/-- Local splitting of the supplied Bell pairs retains the exact product state. -/
theorem splitBellResource (k t : ℕ) :
    let e := TensorPower.takeDropEquiv (Fin 2) k t
    (Channel.reindex (Equiv.prodCongr e e)).map (bellResource (k+t)).matrix =
      localPair (bellResource k).matrix (bellResource t).matrix := by
  dsimp only
  unfold bellResource
  rw [← tensorPowerBipartite_prod_reindex_pairAppend]
  ext p q
  rw [reindex_map_apply, State.reindex_matrix, Matrix.submatrix_apply]
  simp only [pairAppendEquiv_symm_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Prod.map_fst, Prod.map_snd, Equiv.apply_symm_apply]
  rfl

/-- Split the Bell supply, act on its first part, and perform two local channels. -/
theorem exists_with_reserve {k t : ℕ}
    (P : MultiRoundLOCC (BellHalf k) (BellHalf k) x x)
    (L : Channel (x × BellHalf t) y) :
    ∃ Q : MultiRoundLOCC (BellHalf (k+t)) (BellHalf (k+t)) y y,
      Q.maxBellCost ≤ P.maxBellCost ∧
      Q.realization.applyState (bellResource (k+t)) =
        (L.prod L).applyState ((appendBellResource t).applyState
          (P.realization.applyState (bellResource k))) := by
  let e := TensorPower.takeDropEquiv (Fin 2) k t
  let A : MultiRoundLOCC (BellHalf (k+t)) (BellHalf (k+t))
      (BellHalf k × BellHalf t) (BellHalf k × BellHalf t) :=
    .terminal (Channel.reindex e) (Channel.reindex e)
  let B := P.withIdle (BellHalf t) (BellHalf t)
  let C : MultiRoundLOCC (x × BellHalf t) (x × BellHalf t) y y := .terminal L L
  refine ⟨(A.seq' B).seq' C, ?_, ?_⟩
  · have h₁ := A.seq'_maxBellCost_le B
    have h₂ := (A.seq' B).seq'_maxBellCost_le C
    have h₃ : B.maxBellCost = P.maxBellCost := P.withIdle_maxBellCost _ _
    have h₄ : A.maxBellCost = 0 := rfl
    have h₅ : C.maxBellCost = 0 := rfl
    omega
  have ha : A.realization.map (bellResource (k+t)).matrix =
      localPair (bellResource k).matrix (bellResource t).matrix := by
    change ((Channel.reindex e).prod (Channel.reindex e)).map _ = _
    rw [reindex_prod_eq_prodCongr]
    exact splitBellResource k t
  apply State.ext
  change ((A.seq' B).seq' C).realization.map _ =
    C.realization.map ((appendBellResource t).map (P.realization.map _))
  rw [MultiRoundLOCC.seq'_realization_map, MultiRoundLOCC.seq'_realization_map,
    LinearMap.comp_apply, LinearMap.comp_apply, ha]
  unfold B
  rw [MultiRoundLOCC.withIdle_localPair]
  congr 1
  ext p q
  rw [appendBellResource_apply]
  rfl

/-- Prepare a shared state with a physical Bell budget, then run a data protocol.
The preparation stage acts trivially on the data and its arbitrary reference. -/
theorem run_prepared_resource {k : ℕ}
    (P : MultiRoundLOCC (BellHalf k) (BellHalf k) x x)
    (Q : MultiRoundLOCC (a × x) (b × x) a b) (τ : State (r × (a × b))) :
    ((Channel.idChannel r).prod
      (effectiveChannel k ((P.onResource a b).seq' Q))).map τ.matrix =
    ((Channel.idChannel r).prod Q.realization).map
      (inOf τ.matrix (P.realization.applyState (bellResource k)).matrix) := by
  ext p q
  change MatrixMap.kron (Channel.idChannel r).map _ _ p q =
    MatrixMap.kron (Channel.idChannel r).map _ _ p q
  rw [MatrixMap.kron_idChannel_left_apply_slice, MatrixMap.kron_idChannel_left_apply_slice]
  let M : CMatrix (a × b) := fun i j ↦ τ.matrix (p.1,i) (q.1,j)
  change ((P.onResource a b).seq' Q).realization.map ((appendBellResource k).map M) p.2 q.2 =
    Q.realization.map (localPair M (P.realization.map (bellResource k).matrix)) p.2 q.2
  have he : (appendBellResource k).map M = localPair M (bellResource k).matrix := by
    ext i j
    rw [appendBellResource_apply]
    rfl
  rw [MultiRoundLOCC.seq'_realization_map, LinearMap.comp_apply, he,
    MultiRoundLOCC.onResource_localPair]

/-- Injecting a fixed reference and input and running the protocol cannot
increase the trace norm of the resource substitution error. -/
theorem run_resource_error_le (Q : MultiRoundLOCC (a × x) (b × x) a b)
    (τ : State (r × (a × b))) (ω σ : State (x × x)) :
    let Φ := (Channel.idChannel r).prod Q.realization
    traceNorm (Φ.map (inOf τ.matrix ω.matrix) - Φ.map (inOf τ.matrix σ.matrix)) ≤
      traceNorm (ω.matrix - σ.matrix) := by
  let e := (Equiv.prodComm (x × x) (r × (a × b))).trans (inputEquiv r a b x)
  let L := (Channel.reindex e).comp (fqswAppendStateRight τ)
  have hL (ρ : State (x × x)) : L.map ρ.matrix = inOf τ.matrix ρ.matrix := by
    change (L.applyState ρ).matrix = _
    unfold L
    rw [Channel.applyState_comp, fqswAppendStateRight_applyState,
      Channel.reindex_applyState, State.reindex_matrix]
    ext p q
    exact mul_comm _ _
  dsimp only
  rw [← hL, ← hL, ← map_sub, ← map_sub]
  exact (traceNorm_channel_map_le' _ _).trans (traceNorm_channel_map_le' _ _)

end
end Decoupling.LOCC
