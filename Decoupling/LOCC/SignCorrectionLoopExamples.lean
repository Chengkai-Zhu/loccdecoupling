import Decoupling.LOCC.SignCorrectionLoop

/-!
Regression checks for the adaptive sign-correction loop tree and its closed
form. The `#check` lines pin the public interface, the `example` blocks restate
the principal signatures and the concrete regression example runs the tree on a
one-gate list with a stock of two pairs and evaluates its overflow weight. The
`#print axioms` lines record the logical footprint of the main results.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix
open QIT

namespace Decoupling.LOCC

noncomputable section

#check overflowState
#check loopTree
#check loopTree_maxBellCost
#check loopTree_closedForm
#check loopTree_error_le

/-- The fixed product state output by an overflow leaf. -/
example (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] : State (a × b) :=
  overflowState a b

/-- The adaptive tree is a genuine `MultiRoundLOCC` tree. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] {m : ℕ} (st : LoopState a b m)
    (hinv : ∀ g ∈ st.gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) :
    MultiRoundLOCC (a × Slot m) (b × Slot m) a b :=
  loopTree st hinv

/-- Every internal cost label of the tree is zero. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] {m : ℕ} (st : LoopState a b m)
    (hinv : ∀ g ∈ st.gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) :
    (loopTree st hinv).maxBellCost = 0 :=
  loopTree_maxBellCost st hinv

/-- The exact closed form of the tree for arbitrary matrices. -/
example {a b r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] [Fintype r] [DecidableEq r] {m : ℕ}
    (st : LoopState a b m)
    (hinv : ∀ g ∈ st.gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) (X : CMatrix (r × (a × b))) :
    ((Channel.idChannel r).prod (loopTree st hinv).realization).map
        (inOf X st.cfg.pure.state.matrix) =
      ((1 - om st : ℝ) : ℂ) •
          (Matrix.kronecker (1 : CMatrix r) st.idealUnitary * X *
            (Matrix.kronecker (1 : CMatrix r) st.idealUnitary)ᴴ) +
        ((om st : ℝ) : ℂ) •
          Matrix.kronecker (MatrixMap.partialTraceB r (a × b) X)
            (overflowState a b).matrix :=
  loopTree_closedForm st hinv X

/-- The state-level error bound `≤ 2 · om`. -/
example {a b r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] [Fintype r] [DecidableEq r] {m : ℕ}
    (st : LoopState a b m)
    (hinv : ∀ g ∈ st.gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) (τ : State (r × (a × b))) :
    traceNorm
      (((((Channel.idChannel r).prod (loopTree st hinv).realization).applyState
          ((τ.prod st.cfg.pure.state).reindex (inputEquiv r a b (Slot m)))).matrix) -
        ((Matrix.kronecker (1 : CMatrix r) st.idealUnitary) * τ.matrix *
          (Matrix.kronecker (1 : CMatrix r) st.idealUnitary)ᴴ)) ≤ 2 * om st :=
  loopTree_error_le st hinv τ

/-! ## Concrete regression: one gate and a stock of two pairs -/

/-- Two reserved weak pairs of angle `1/2` (no Bell reserve). -/
private def twoPairCfg : SlotCfg 2 where
  tele := 0
  k := 2
  ang := fun _ => 1 / 2
  pos := ⟨fun i => i, fun _ _ h => h⟩
  hpos := fun _ => Nat.zero_le _
  hfit := by norm_num

/-- The single gate `(x, A, B) = (1/2, 1, 1)` on one-dimensional systems. -/
private def sampleGate : Gate (Fin 1) (Fin 1) := (1 / 2, 1, 1)

/-- One gate at stage zero with a stock of two pairs of angle `1/2`. -/
private def sampleState : LoopState (Fin 1) (Fin 1) 2 :=
  ⟨[sampleGate], 0, twoPairCfg⟩

private theorem sampleState_hinv :
    ∀ g ∈ sampleState.gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1 := by
  intro g hg
  simp only [sampleState, List.mem_singleton] at hg
  subst hg
  dsimp only [sampleGate]
  exact ⟨Matrix.isHermitian_one, by rw [Matrix.mul_one], Matrix.isHermitian_one,
    by rw [Matrix.mul_one]⟩

private theorem groupOf_half : groupOf (1 / 2 : ℝ) = 1 := by
  unfold groupOf
  have h1 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [h1]
  have h2 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
  rw [h2, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num

/-- The concrete state has overflow weight `1/2`: the first pair is consumed
at the stage node, the success child is terminal (`0`) and the failing child
requests the high-angle branch with no reserved Bell pair (`1`). -/
private theorem sampleState_om : om sampleState = 1 / 2 := by
  have htheta : sampleState.theta = 1 / 2 := by
    simp [sampleState, sampleGate, LoopState.theta, correctionAngle]
  have hgof : groupOf sampleState.theta = 1 := by
    rw [htheta]
    exact groupOf_half
  have hne : sampleState.theta ≠ 0 := by
    rw [htheta]
    norm_num
  have hle : |sampleState.theta| ≤ 1 / 2 := by
    rw [htheta]
    norm_num
  cases hfg : sampleState.cfg.findGroup (groupOf sampleState.theta) with
  | none =>
      exfalso
      let q0 : Fin sampleState.cfg.k := ⟨0, by simp [sampleState, twoPairCfg]⟩
      have hnone := SlotCfg.findGroup_none hfg q0
      apply hnone
      rw [hgof]
      simp [sampleState, twoPairCfg, q0]
  | some q =>
      have hstage : om sampleState =
          (om ((sampleState.consume q).advance []) +
            om (sampleState.consume q).double) / 2 :=
        om_stage (g := sampleGate) (gs := []) sampleState hne hle rfl hfg
      have hsucc : om ((sampleState.consume q).advance []) = 0 := by
        change om (⟨[], 0, sampleState.cfg.consume q⟩ :
          LoopState (Fin 1) (Fin 1) 2) = 0
        exact om_nil 0 _
      have hfail : om (sampleState.consume q).double = 1 := by
        have htheta1 : (sampleState.consume q).double.theta = 1 := by
          simp [LoopState.theta, LoopState.consume, LoopState.double, sampleState, sampleGate,
            correctionAngle]
        have hgates : (sampleState.consume q).double.gates = sampleGate :: [] := rfl
        have htel : (sampleState.consume q).double.cfg.tele = 0 := rfl
        exact om_overflow_tele (sampleState.consume q).double
          (g := sampleGate) (gs := []) (by rw [htheta1]; norm_num) hgates htel
      rw [hstage, hsucc, hfail]
      norm_num

/-- The tree built on the concrete one-gate, two-pair state is well-typed and
has zero Bell cost. -/
example : (loopTree sampleState sampleState_hinv).maxBellCost = 0 :=
  loopTree_maxBellCost sampleState sampleState_hinv

/-- The concrete overflow weight is exactly `1/2`. -/
example : om sampleState = 1 / 2 :=
  sampleState_om

#check (loopTree sampleState sampleState_hinv)
#check (om sampleState)

#print axioms overflowState
#print axioms loopTree
#print axioms loopTree_maxBellCost
#print axioms loopTree_closedForm
#print axioms loopTree_error_le
#print axioms sampleState_om

end

end Decoupling.LOCC
