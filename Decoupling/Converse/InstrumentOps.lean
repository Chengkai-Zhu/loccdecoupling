import Decoupling.LOCC.Core
import QIT.Channels.Diamond
import QIT.Measurements.Instrument
import QIT.Core.Measurement
import QIT.Util.Wires

/-!
# Instrument and POVM combinators (issue #21 remainder, task T2)

Reindexing, outcome relabelling and sequential composition of finite quantum
instruments, and outcome relabelling of a POVM.  These are the combinators used
by the concrete local test of Lemma `sm:lem:gain`: the test instrument is built
by `instrumentSeq`, transported between register models by `instrumentReindex`,
and the separating measurement is relabelled by `povmReindexOutcome`.
-/

open scoped BigOperators ComplexOrder MatrixOrder

open QIT

namespace Decoupling.Converse

noncomputable section

/-- Reindex the input and output registers of an instrument.  The input side is
`Channel.reindex ea` for `ea : a' ≃ a`, so that a matrix on `a'` is first
transported to `a` along `ea` and then fed to the branch. -/
def instrumentReindex {a b a' b' o : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b'] [Fintype o]
    (M : FiniteInstrument a b o) (ea : a' ≃ a) (eb : b ≃ b') : FiniteInstrument a' b' o where
  branch r := (Channel.reindex eb).map.comp ((M.branch r).comp (Channel.reindex ea).map)
  branchTraceNonincreasingCP r :=
    (MatrixMap.ofReferenceIsometry_traceNonincreasingCP (ReferenceIsometry.ofEquiv eb)).comp
      ((M.branchTraceNonincreasingCP r).comp
        (MatrixMap.ofReferenceIsometry_traceNonincreasingCP (ReferenceIsometry.ofEquiv ea)))
  total := (Channel.reindex eb).comp (M.total.comp (Channel.reindex ea))
  sum_branch_eq_total := by
    apply LinearMap.ext
    intro X
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    rw [← map_sum, ← LinearMap.sum_apply, M.sum_branch_eq_total]
    rfl

@[simp]
theorem instrumentReindex_branch {a b a' b' o : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b'] [Fintype o]
    (M : FiniteInstrument a b o) (ea : a' ≃ a) (eb : b ≃ b') (r : o) :
    (instrumentReindex M ea eb).branch r =
      (Channel.reindex eb).map.comp ((M.branch r).comp (Channel.reindex ea).map) := rfl

@[simp]
theorem instrumentReindex_trace {a b a' b' o : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b'] [Fintype o]
    (M : FiniteInstrument a b o) (ea : a' ≃ a) (eb : b ≃ b') (r : o) (X : CMatrix a') :
    ((instrumentReindex M ea eb).branch r X).trace =
      (M.branch r ((Channel.reindex ea).map X)).trace := by
  change (MatrixMap.ofReferenceIsometry (ReferenceIsometry.ofEquiv eb)
    (M.branch r ((Channel.reindex ea).map X))).trace = _
  exact MatrixMap.ofReferenceIsometry_isTracePreserving (ReferenceIsometry.ofEquiv eb) _

/-- Relabel the outcome type of an instrument. -/
def instrumentReindexOutcome {a b o o' : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype o] [Fintype o']
    (M : FiniteInstrument a b o) (e : o ≃ o') : FiniteInstrument a b o' where
  branch r := M.branch (e.symm r)
  branchTraceNonincreasingCP r := M.branchTraceNonincreasingCP (e.symm r)
  total := M.total
  sum_branch_eq_total := by
    rw [← M.sum_branch_eq_total]
    exact Equiv.sum_comp e.symm (fun r => M.branch r)

/-- Sequential composition of instruments: outcomes are concatenated. -/
def instrumentSeq {a b c o o' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype o] [Fintype o']
    (M : FiniteInstrument a b o) (N : o → FiniteInstrument b c o') : FiniteInstrument a c (o × o') where
  branch p := ((N p.1).branch p.2).comp (M.branch p.1)
  branchTraceNonincreasingCP p :=
    ((N p.1).branchTraceNonincreasingCP p.2).comp (M.branchTraceNonincreasingCP p.1)
  total := Decoupling.LOCC.instrumentChannel M (fun o => (N o).total)
  sum_branch_eq_total := by
    apply LinearMap.ext
    intro X
    simp only [Decoupling.LOCC.instrumentChannel, LinearMap.sum_apply, LinearMap.comp_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact (N x).sum_branch_apply (M.branch x X)

/-- Relabel the outcome type of a POVM. -/
def povmReindexOutcome {x y a : Type} [Fintype x] [Fintype y] [Fintype a] [DecidableEq a]
    (M : POVM x a) (e : x ≃ y) : POVM y a where
  effects r := M.effects (e.symm r)
  pos r := M.pos (e.symm r)
  sum_eq_one := by
    rw [← M.sum_eq_one]
    exact Equiv.sum_comp e.symm (fun r => M.effects r)

end

end Decoupling.Converse

/-!
## Addendum (revised design, task T2): the `branch` simp lemmas and the bridge
between `Channel.reindex` and `WireFam.matReindex`.

`instrumentReindex` builds its branches from `Channel.reindex`, whose `map` is
`MatrixMap.ofReferenceIsometry (ReferenceIsometry.ofEquiv e)` and not
`WireFam.matReindex`; the last two lemmas make the transport of `SubSeparable`,
traces and positivity through `instrumentReindex` possible.
-/

namespace Decoupling.Converse

noncomputable section

open Matrix

/-- The branches of `instrumentReindexOutcome` are those of `M`, relabelled by
`e.symm`. -/
@[simp]
theorem instrumentReindexOutcome_branch {a b o o' : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype o] [Fintype o']
    (M : FiniteInstrument a b o) (e : o ≃ o') (r : o') :
    (instrumentReindexOutcome M e).branch r = M.branch (e.symm r) := rfl

/-- The branches of `instrumentSeq` are the compositions of the branches. -/
@[simp]
theorem instrumentSeq_branch {a b c o o' : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype o] [Fintype o']
    (M : FiniteInstrument a b o) (N : o → FiniteInstrument b c o') (p : o × o') :
    (instrumentSeq M N).branch p = ((N p.1).branch p.2).comp (M.branch p.1) := rfl

/-- `Channel.reindex` acts on matrices entrywise by `e.symm` … -/
theorem channel_reindex_map_apply {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (e : a ≃ b) (Y : CMatrix a) (i j : b) :
    (Channel.reindex e).map Y i j = Y (e.symm i) (e.symm j) := by
  have hi : ∀ x : a, (if i = e x then (1 : ℂ) else 0) = (if x = e.symm i then 1 else 0) := by
    intro x
    by_cases h : x = e.symm i
    · subst h
      simp
    · have hie : i ≠ e x := fun h' => h (by rw [← Equiv.symm_apply_apply e x, h'])
      simp [hie, h]
  have hj : ∀ k : a, star (if j = e k then (1 : ℂ) else 0) = (if k = e.symm j then 1 else 0) := by
    intro k
    by_cases h : k = e.symm j
    · subst h
      simp
    · have hje : j ≠ e k := fun h' => h (by rw [← Equiv.symm_apply_apply e k, h'])
      simp [hje, h]
  simp only [Channel.reindex, MatrixMap.ofReferenceIsometry_apply, ReferenceIsometry.ofEquiv,
    Matrix.mul_apply]
  change (∑ k : a, (∑ x : a, (if i = e x then (1 : ℂ) else 0) * Y x k) *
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

/-- … hence it is `WireFam.matReindex`.  This is the bridge that the transport of
`SubSeparable`, traces and positivity through `instrumentReindex` needs; the
previous design's risk register named `WireFam.matReindex_*` lemmas, which do
not rewrite `MatrixMap.ofReferenceIsometry (ReferenceIsometry.ofEquiv e)`. -/
theorem channel_reindex_map_eq_matReindex {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (e : a ≃ b) (Y : CMatrix a) :
    (Channel.reindex e).map Y = WireFam.matReindex e Y := by
  ext i j
  rw [channel_reindex_map_apply, WireFam.matReindex_apply]

end

end Decoupling.Converse
