import Decoupling.LOCC.GateSimulationTree

/-!
Regression checks for the tree combinators and the channel algebra: the
public interface, the lemmas restated verbatim, and the two layout
equivalences on concrete tuples.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix

open QIT

namespace Decoupling.LOCC

#check MultiRoundLOCC.seq'
#check idleEquiv
#check MultiRoundLOCC.withIdle
#check MultiRoundLOCC.reindex
#check inputEquiv
#check inOf

/-- The realization of a sequential composition is the composition of the
realizations, restated verbatim. -/
example {a b c d e f : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
    [Fintype f] [DecidableEq f] (P : MultiRoundLOCC a b c d) (Q : MultiRoundLOCC c d e f) :
    (P.seq' Q).realization.map = Q.realization.map.comp P.realization.map :=
  MultiRoundLOCC.seq'_realization_map P Q

/-- The Bell cost of a sequential composition is at most the sum of the two
costs, restated verbatim. -/
example {a b c d e f : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
    [Fintype f] [DecidableEq f] (P : MultiRoundLOCC a b c d) (Q : MultiRoundLOCC c d e f) :
    (P.seq' Q).maxBellCost ≤ P.maxBellCost + Q.maxBellCost :=
  MultiRoundLOCC.seq'_maxBellCost_le P Q

/-- Idling spectators do not change the Bell cost, restated verbatim. -/
example {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c]
    [DecidableEq c] [Fintype d] [DecidableEq d] (P : MultiRoundLOCC a b c d) (a₂ b₂ : Type)
    [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂] :
    (P.withIdle a₂ b₂).maxBellCost = P.maxBellCost :=
  MultiRoundLOCC.withIdle_maxBellCost P a₂ b₂

/-- Relabelling does not change the Bell cost, restated verbatim. -/
example {a b c d a' b' c' d' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype a'] [DecidableEq a']
    [Fintype b'] [DecidableEq b'] [Fintype c'] [DecidableEq c'] [Fintype d'] [DecidableEq d']
    (P : MultiRoundLOCC a b c d) (eA : a' ≃ a) (eB : b' ≃ b) (eC : c ≃ c') (eD : d ≃ d') :
    (P.reindex eA eB eC eD).maxBellCost = P.maxBellCost :=
  MultiRoundLOCC.reindex_maxBellCost P eA eB eC eD

/-- A tree commutes with an untouched reference register, restated verbatim. -/
example {a b c d r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c]
    [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    (P : MultiRoundLOCC a b c d) (Y : CMatrix r) (Z : CMatrix (Prod a b)) :
    ((Channel.idChannel r).prod P.realization).map (Matrix.kronecker Y Z) =
      Matrix.kronecker Y (P.realization.map Z) :=
  MultiRoundLOCC.realization_map_kronecker P Y Z

/-- Every channel is trace-norm contractive, for a channel between two
different systems, restated verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (Φ : Channel a b) (X : CMatrix a) : traceNorm (Φ.map X) ≤ traceNorm X :=
  traceNorm_channel_map_le' Φ X

/-- The Bell-resource append on arbitrary matrices, restated verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (budget : ℕ)
    (X : CMatrix (Prod a b)) :
    (appendBellResource (a := a) (b := b) budget).map X =
      (Matrix.kronecker X (bellResource budget).matrix).submatrix
        (resourceInputEquiv a b (BellHalf budget)).symm
        (resourceInputEquiv a b (BellHalf budget)).symm :=
  appendBellResource_map budget X

/-- The input layout used by every node lemma, on a concrete tuple. -/
example :
    inputEquiv (Fin 2) (Fin 2) (Fin 3) (Fin 4) ((0, (1, 2)), (3, 0)) =
      (0, ((1, 3), (2, 0))) := rfl

/-- The layout equivalence of `withIdle`, on a concrete tuple. -/
example :
    idleEquiv (Fin 2) (Fin 2) (Fin 3) (Fin 3)
        (((0 : Fin 2), (2 : Fin 3)), ((1 : Fin 2), (0 : Fin 3))) =
      ((((0 : Fin 2), (1 : Fin 2)), (2 : Fin 3)), (0 : Fin 3)) := rfl

end Decoupling.LOCC
