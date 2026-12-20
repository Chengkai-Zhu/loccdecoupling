import QIT.Measurements.Instrument
import QIT.Core.Map.QuantumOperation

/-!
# Heisenberg image of an effect

The Heisenberg image of an effect `E` under a trace-nonincreasing completely
positive map `Φ` is `MatrixMap.krausAdjoint hΦ.kraus E`; no new adjoint theory
is introduced. The trace duality, positivity, monotonicity and the unital
property for channels are all read off the pinned Lean-QIT API.
-/

open scoped BigOperators ComplexOrder MatrixOrder NNReal

open QIT

namespace Decoupling.Converse

noncomputable section

/-- The Heisenberg image of an effect `E` under a trace-nonincreasing
completely positive map `Φ`. -/
def heisenberg {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {Φ : MatrixMap a b} (hΦ : MatrixMap.TraceNonincreasingCP Φ) (E : CMatrix b) : CMatrix a :=
  MatrixMap.krausAdjoint hΦ.kraus E

/-- Every channel is in particular a trace-nonincreasing completely positive
map. -/
theorem channelOperation {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (Λ : Channel a b) : MatrixMap.TraceNonincreasingCP Λ.map :=
  MatrixMap.traceNonincreasingCP_of_tracePreserving Λ.completelyPositive Λ.tracePreserving

/-- Trace duality: pairing the Heisenberg image with `X` is pairing `E` with
`Φ X`. -/
theorem trace_mul_heisenberg {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {Φ : MatrixMap a b} (hΦ : MatrixMap.TraceNonincreasingCP Φ) (X : CMatrix a) (E : CMatrix b) :
    (X * heisenberg hΦ E).trace = (Φ X * E).trace := by
  rw [heisenberg, ← MatrixMap.ofKraus_trace_duality, MatrixMap.TraceNonincreasingCP.ofKraus_kraus]

/-- The Heisenberg image of a positive semidefinite effect is positive
semidefinite. -/
theorem heisenberg_pos {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {Φ : MatrixMap a b} (hΦ : MatrixMap.TraceNonincreasingCP Φ) {E : CMatrix b} (hE : 0 ≤ E) :
    0 ≤ heisenberg hΦ E :=
  Matrix.nonneg_iff_posSemidef.mpr (MatrixMap.krausAdjoint_mapsPositive hΦ.kraus E
    (Matrix.nonneg_iff_posSemidef.mp hE))

/-- The Heisenberg image of an effect is an effect: it is bounded by the
identity. -/
theorem heisenberg_le_one {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {Φ : MatrixMap a b} (hΦ : MatrixMap.TraceNonincreasingCP Φ) {E : CMatrix b} (hE : E ≤ 1) :
    heisenberg hΦ E ≤ 1 := by
  rw [heisenberg]
  refine (MatrixMap.krausAdjoint_mono hΦ.kraus hE).trans ?_
  have hTNI : MatrixMap.IsTraceNonincreasing (MatrixMap.ofKraus hΦ.kraus) := by
    rw [hΦ.ofKraus_kraus]
    exact hΦ.traceNonincreasing
  exact MatrixMap.krausAdjoint_one_le_of_traceNonincreasing hΦ.kraus hTNI

/-- The Heisenberg image is monotone in the Loewner order. -/
theorem heisenberg_mono {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {Φ : MatrixMap a b} (hΦ : MatrixMap.TraceNonincreasingCP Φ) {E F : CMatrix b} (h : E ≤ F) :
    heisenberg hΦ E ≤ heisenberg hΦ F := by
  rw [heisenberg]
  exact MatrixMap.krausAdjoint_mono hΦ.kraus h

/-- The Heisenberg image is additive. -/
theorem heisenberg_add {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {Φ : MatrixMap a b} (hΦ : MatrixMap.TraceNonincreasingCP Φ) (E F : CMatrix b) :
    heisenberg hΦ (E + F) = heisenberg hΦ E + heisenberg hΦ F := by
  simp only [heisenberg, MatrixMap.krausAdjoint, Matrix.mul_add, Matrix.add_mul,
    Finset.sum_add_distrib]

/-- The Heisenberg image is real-linear in the effect. -/
theorem heisenberg_smul {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {Φ : MatrixMap a b} (hΦ : MatrixMap.TraceNonincreasingCP Φ) (c : ℝ) (E : CMatrix b) :
    heisenberg hΦ (c • E) = c • heisenberg hΦ E := by
  simp only [heisenberg, MatrixMap.krausAdjoint, Matrix.mul_smul, Matrix.smul_mul,
    Finset.smul_sum]

/-- The Heisenberg image of a channel is unital. -/
theorem heisenberg_one {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (Λ : Channel a b) : heisenberg (channelOperation Λ) 1 = 1 := by
  rw [heisenberg]
  refine MatrixMap.krausAdjoint_one_of_tracePreserving _ ?_
  rw [(channelOperation Λ).ofKraus_kraus]
  exact Λ.tracePreserving

/-- The Heisenberg image is determined by trace duality: any matrix `Y` that
pairs with every `X` like `Φ X` pairs with `E` is `heisenberg hΦ E`. -/
theorem heisenberg_eq_of_trace_dual {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {Φ : MatrixMap a b} (hΦ : MatrixMap.TraceNonincreasingCP Φ) (E : CMatrix b)
    {Y : CMatrix a} (h : ∀ X : CMatrix a, (X * Y).trace = (Φ X * E).trace) :
    Y = heisenberg hΦ E :=
  Matrix.ext_iff_trace_mul_left.mpr fun X => (h X).trans (trace_mul_heisenberg hΦ X E).symm

/-- Summing the Heisenberg images of the unit over the branches of a finite
instrument gives back the unit. -/
theorem sum_heisenberg_branch_one {a b o : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype o] (M : FiniteInstrument a b o) :
    (∑ r : o, heisenberg (M.branchTraceNonincreasingCP r) (1 : CMatrix b)) = 1 := by
  let K : o × (a × b) → Matrix b a ℂ := fun p => (M.branchTraceNonincreasingCP p.1).kraus p.2
  have hadj : (∑ r : o, heisenberg (M.branchTraceNonincreasingCP r) (1 : CMatrix b)) =
      MatrixMap.krausAdjoint K (1 : CMatrix b) := by
    simp only [heisenberg, MatrixMap.krausAdjoint, K, Fintype.sum_prod_type]
  have hmap (X : CMatrix a) : MatrixMap.ofKraus K X = ∑ r : o, M.branch r X := by
    change (∑ p : o × (a × b), K p * X * (K p).conjTranspose) = ∑ r : o, M.branch r X
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact congrArg (fun f : MatrixMap a b => f X)
      (MatrixMap.TraceNonincreasingCP.ofKraus_kraus (M.branchTraceNonincreasingCP r))
  rw [hadj]
  refine MatrixMap.krausAdjoint_one_of_tracePreserving K fun X => ?_
  rw [hmap X, M.sum_branch_apply]
  exact M.total.tracePreserving X

end

end Decoupling.Converse
