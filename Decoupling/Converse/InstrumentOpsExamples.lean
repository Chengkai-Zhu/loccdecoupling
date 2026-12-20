import Decoupling.Converse.InstrumentOps
import Decoupling.LOCC.SignCorrectionStage

/-!
Regression checks for the instrument and POVM combinators: the public
interface, the definitional identities, and a concrete relabelling of the
controlled-involution instrument of the sign-correction stage.
-/

open scoped BigOperators ComplexOrder MatrixOrder

open QIT Decoupling.LOCC

namespace Decoupling.Converse

#check instrumentReindex
#check instrumentReindex_branch
#check instrumentReindex_trace
#check instrumentReindexOutcome
#check instrumentSeq
#check povmReindexOutcome
#check instrumentReindexOutcome_branch
#check instrumentSeq_branch
#check channel_reindex_map_apply
#check channel_reindex_map_eq_matReindex

/-- The branch of a reindexed instrument, restated verbatim. -/
example {a b a' b' o : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b'] [Fintype o]
    (M : FiniteInstrument a b o) (ea : a' ≃ a) (eb : b ≃ b') (r : o) :
    (instrumentReindex M ea eb).branch r =
      (Channel.reindex eb).map.comp ((M.branch r).comp (Channel.reindex ea).map) :=
  instrumentReindex_branch M ea eb r

/-- Reindexing preserves the trace of every branch. -/
example {a b a' b' o : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b'] [Fintype o]
    (M : FiniteInstrument a b o) (ea : a' ≃ a) (eb : b ≃ b') (r : o) (X : CMatrix a') :
    ((instrumentReindex M ea eb).branch r X).trace =
      (M.branch r ((Channel.reindex ea).map X)).trace :=
  instrumentReindex_trace M ea eb r X

/-- The branches of a relabelled instrument and of a sequential composition. -/
example {a b o o' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype o] [Fintype o'] (M : FiniteInstrument a b o) (e : o ≃ o') (r : o') :
    (instrumentReindexOutcome M e).branch r = M.branch (e.symm r) :=
  instrumentReindexOutcome_branch M e r

example {a b c o o' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype o] [Fintype o']
    (M : FiniteInstrument a b o) (N : o → FiniteInstrument b c o') (p : o × o') :
    (instrumentSeq M N).branch p = ((N p.1).branch p.2).comp (M.branch p.1) :=
  instrumentSeq_branch M N p

/-- `Channel.reindex` acts entrywise by `e.symm` and is `WireFam.matReindex`. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (e : a ≃ b) (Y : CMatrix a) (i j : b) :
    (Channel.reindex e).map Y i j = Y (e.symm i) (e.symm j) :=
  channel_reindex_map_apply e Y i j

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (e : a ≃ b) (Y : CMatrix a) :
    (Channel.reindex e).map Y = WireFam.matReindex e Y :=
  channel_reindex_map_eq_matReindex e Y

/-- Relabelling the outcomes does not change the total channel. -/
example {a b o o' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype o] [Fintype o'] (M : FiniteInstrument a b o) (e : o ≃ o') :
    (instrumentReindexOutcome M e).total = M.total := rfl

/-- The total of a sequential composition is the repository's instrument channel. -/
example {a b c o o' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype o] [Fintype o']
    (M : FiniteInstrument a b o) (N : o → FiniteInstrument b c o') :
    (instrumentSeq M N).total = Decoupling.LOCC.instrumentChannel M (fun o => (N o).total) := rfl

/-- A concrete relabelling: swapping the two outcomes of the controlled-involution
instrument exchanges its branches. -/
example {a : Type} [Fintype a] [DecidableEq a] (A : CMatrix a)
    (hA : A.IsHermitian) (hA2 : A * A = 1) :
    (instrumentReindexOutcome (controlledXInstrument A hA hA2)
      (Equiv.swap (0 : Fin 2) (1 : Fin 2))).branch 0 =
      (controlledXInstrument A hA hA2).branch 1 := by
  simp [instrumentReindexOutcome, Equiv.swap_apply_left]

end Decoupling.Converse
